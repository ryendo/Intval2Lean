using Intval2Lean
using LinearAlgebra
using SparseArrays
using Printf
using Random: Xoshiro
using IntervalArithmetic: bareinterval

# Each fixture supplies the result independently. Timing excludes fixture construction.
function sparse_product(n)
    a=spdiagm(0=>[2+i%2 for i in 1:n],1=>[(-1)^i for i in 1:n-1])
    b=spdiagm(0=>ones(Int,n),-1=>fill(2,n-1))
    c=a*b
    ()->product_proof(a,b,c;name="BandedProduct")
end
function irregular_entrywise(op,n)
    # Two sparsity patterns include intersections, implicit zeros and cancellations.
    a=sparse(1:n,[mod(19*i+7,n)+1 for i in 1:n],[i%7-3 for i in 1:n],n,n)
    b=sparse(1:n,[mod(31*i+13,n)+1 for i in 1:n],[i%5+1 for i in 1:n],n,n)
    c=op===:add ? a+b : a-b
    ()->formalize(op,a,b;result=c,name="SparseEntrywise")
end
function dense_product(n)
    a=UniformMatrix(n,n,(-1,2))
    b=UniformMatrix(n,n,(3,4))
    c=UniformMatrix(n,n,(-4*n,8*n))
    ()->product_proof(a,b,c;name="DenseProduct")
end
function random_product(n)
    n > 0 || throw(ArgumentError("matrix order must be positive"))
    function factor(seed)
        rng = Xoshiro(seed)
        map(CartesianIndices((n, n))) do _
            lo = rand(rng, -32:32)
            bareinterval(Float64(lo), Float64(lo + rand(rng, 1:8)))
        end
    end
    a = factor(20261204)
    b = factor(20261205)
    # Evaluate the natural interval enclosure independently for each dot product.
    c = [sum(a[i,k] * b[k,j] for k in 1:n) for i in 1:n, j in 1:n]
    () -> product_proof(a,b,c; name="RandomDenseProduct")
end
function tiled_product(n)
    iseven(n) || throw(ArgumentError("tiled_product requires an even order"))
    k=n÷2
    a=TiledMatrix([(1,2) (-1,0); (0,1) (2,3)],k,k)
    b=TiledMatrix([2 -1; 1 3],k,k)
    c=TiledMatrix([(k,4k) (-5k,-k); (2k,5k) (5k,9k)],k,k)
    ()->product_proof(a,b,c;name="TiledProduct")
end
function irregular_eigen(n)
    n>=5 || throw(ArgumentError("irregular_eigen requires at least five rows"))
    weights=((-1//2,0),(-1//4,1//4),(1//4,1//2))
    entries=Tuple{Int,Int,Bounds}[]
    state=UInt32(19477)
    for i in 1:n
        push!(entries,(i,i,Bounds(4,9//2)))
        state=UInt32(1664525)*state+UInt32(1013904223)
        base=Int(state)%(n-1)
        for k in 1:3
            j=mod1(i+1+(base+k)%(n-1),n)
            push!(entries,(i,j,Bounds(weights[k]...)))
        end
    end
    a=sparse_bounds(n,n,entries)
    result=fill((11//4,23//4),n)
    ()->eigen_proof(a,result;name="IrregularSpectrum")
end
function diagonal_quotient(n)
    a=spdiagm(0=>ones(Int,n),1=>fill(2,n-1))
    d=Diagonal([isodd(i) ? -2 : 4 for i in 1:n])
    c=a*Diagonal(1 .// d.diag)
    ()->quotient_proof(a,d,c;name="DiagonalQuotient")
end
function interval_quotient(n)
    identity=Diagonal(ones(Int,n))
    b=sparse_bounds(n,n,Iterators.flatten((((i,i,1) for i in 1:n),
        ((i,i+1,(-1//256,1//256)) for i in 1:n-1))))
    radius=1//100
    output=background_bounds(n,n,(-radius,radius),((i,i,(1-radius,1+radius)) for i in 1:n))
    witness=ResidualCertificate(identity,identity,radius)
    ()->quotient_proof(identity,b,output;certificate=witness,name="IntervalQuotient")
end

function bidiagonal_reduction(op,n)
    A=spdiagm(0=>ones(Int,n),1=>fill(-2,n-1))
    op===:trace ? ()->reduction_proof(:trace,A,n) : ()->determinant_proof(A,1)
end
function indexed_tridiagonal(n)
    n>=4 || throw(ArgumentError("indexed-tridiagonal requires at least four rows"))
    k=n÷2
    diagvals=vcat(fill(Bounds(1,11//10),k-1),[Bounds(3,3)],fill(Bounds(5,51//10),n-k))
    edges=fill(Bounds(1//2_000_000,1//1_000_000),n-1)
    A=SymTridiagonal(diagvals,edges)
    B=Diagonal(fill(2,n))
    ()->indexed_eigen_proof(A,k,(1499999//1000000,1500001//1000000);mass=B)
end
const fixtures=Dict("indexed-tridiagonal"=>indexed_tridiagonal,"frobenius"=>n->(()->norm_proof(UniformMatrix(n,n,(3,4)),(3n,4n))),
    "spectral-norm"=>n->(()->opnorm_proof(Diagonal(fill((2,3),n)),(2,3))),
    "det"=>n->bidiagonal_reduction(:det,n),"trace"=>n->bidiagonal_reduction(:trace,n),"sparse-add"=>n->irregular_entrywise(:add,n),
    "sparse-sub"=>n->irregular_entrywise(:sub,n),"sparse-product"=>sparse_product,"dense-product"=>dense_product,"tiled-product"=>tiled_product,
    "random-product"=>random_product,"irregular-eigen"=>irregular_eigen,"diagonal-quotient"=>diagonal_quotient,
    "interval-quotient"=>interval_quotient)
function benchmark_case(label,n)
    prepare=fixtures[label](n)
    generation=@elapsed proof=prepare()
    replay=@elapsed verify(proof)
    info=proof_info(proof)
    @printf("%s\t%d\t%d\t%d\t%.3f\t%.3f\n",label,n,info.source_bytes,info.named_subproofs,generation,replay)
    flush(stdout)
end
if abspath(PROGRAM_FILE)==@__FILE__
    length(ARGS)==2 || error("Usage: julia --project=benchmark benchmark/scaling.jl CASE DIMENSION")
    println("case\tdimension\tsource_bytes\tprivate_theorems\tgeneration_s\tkernel_replay_s")
    benchmark_case(ARGS[1],parse(Int,ARGS[2]))
end
