function transposeblocks!(b,x)
    get!(b.memo,(:transpose,x)) do
        a=b.nodes[x]
        if a.value!==nothing
            s=leaf!(b,a.n,a.m,a.value)
            body="rfl"
        else
            children=map(i->transposeblocks!(b,i),a.children)
            ordered=children[[1,3,2,4]]
            s=branch!(b,a.n,a.m,Tuple(first.(ordered)))
            body="transpose_node "*join(last.(children)," ")
        end
        s,proof!(b,"(b$x).transpose = b$s",body)
    end
end

function transpose_proof(A,result;name="transpose")
    checked_name(name)
    !isempty(A) && size(result)==reverse(size(A)) || throw(DimensionMismatch("transpose output shape"))
    b=QuadBuilder(); x=model!(b,A); s=model!(b,result)
    xt,ht=transposeblocks!(b,x)
    _,inc=inclusion!(b,xt,s); _,va=validproof!(b,x)
    io=IOBuffer()
    quad_preamble(io,b,name,"Transforms")
    println(io,"def inputA := b$x\ndef output := b$s\ntheorem inputA_valid : Valid inputA := $va")
    println(io,"theorem result (A : Family inputA) : Encloses output A.val.transpose := $inc _ ($ht ▸ transpose_mem A.property)")
    finish_artifact(io,:transpose,QuadMatrix(b.nodes,s),name)
end

function transposed(A::AbstractMatrix)
    A isa Diagonal && return A
    A isa SparseMatrixCSC && return permutedims(A)
    A isa UniformMatrix && return UniformMatrix(size(A,2),size(A,1),A.entry)
    A isa TiledMatrix && return TiledMatrix(permutedims(A.tile),size(A,2)÷size(A.tile,2),size(A,1)÷size(A.tile,1))
    A isa BackgroundMatrix && return background_bounds(size(A,2),size(A,1),A.background,((j,i,v) for ((i,j),v) in A.overrides))
    if A isa QuadMatrix
        b=QuadBuilder()
        cache=Dict{Int,Int}()
        function visit(x)
            get!(cache,x) do
                t=A.nodes[x]
                t.value===nothing ? branch!(b,t.n,t.m,Tuple(visit(t.children[k]) for k in (1,3,2,4))) :
                                    leaf!(b,t.n,t.m,t.value)
            end
        end
        return QuadMatrix(b.nodes,visit(A.root))
    end
    PermutedDimsArray(A,(2,1))
end

# Reuse a checked certificate inside the same module, under an isolated namespace.
function wrapped(p,name)
    start="namespace Intval2Lean.Generated.Case_$name\n"
    a=findfirst(start,p.source)
    header=strip(SubString(p.source,1,first(a)-1))
    z=findlast("#intval2lean_check result",p.source)
    io=IOBuffer()
    println(io,header,"\nimport Intval2Lean.Transforms\n\n",start,"namespace Evidence")
    print(io,SubString(p.source,last(a)+1,first(z)-1))
    println(io,"end Evidence\nopen Intval2Lean.Quad")
    io
end

"""Prove regularity and an enclosure for the inverse of every matrix in the input family."""
function inverse_proof(A::AbstractMatrix,result::AbstractMatrix;name="inverse",certificate=nothing)
    checked_name(name); n=size(A,1)
    n>0 && size(A)==size(result)==(n,n) || throw(DimensionMismatch("inverse requires matching square matrices"))
    I=Diagonal(fill(1,n))
    p=A isa Diagonal && isnothing(certificate) ? diagonal_division(I,A.diag,result,name;identity_numerator=true) :
        residual_formalize(I,A,result,name,certificate;identity_numerator=true)
    io=wrapped(p,name)
    println(io,"def inputA := Evidence.inputB\ndef output := Evidence.output")
    println(io,"theorem inputA_valid : Valid inputA := Evidence.inputB_valid")
    println(io,"theorem result (A : Family inputA) : A.val.det ≠ 0 ∧ Encloses output A.val⁻¹ :=")
    println(io,"  inverse_via_quotient Evidence.identity_mem Evidence.result A")
    finish_artifact(io,:inverse,p.result,name)
end

"""Prove unique solvability of A*X=B for all admissible A and B. Multiple right-hand sides are supported.
An optional ResidualCertificate uses the orientation of Bᵀ / Aᵀ."""
function solve_proof(A::AbstractMatrix,B::AbstractMatrix,result::AbstractMatrix;name="solve",certificate=nothing)
    checked_name(name); n=size(A,1)
    n>0 && size(A,2)==size(B,1)==n && size(B)==size(result) || throw(DimensionMismatch("solve requires square A and matching B, X"))
    p=quotient_proof(transposed(B),transposed(A),transposed(result);name,certificate)
    io=wrapped(p,name)
    println(io,"def inputA := Evidence.inputB.transpose\ndef inputB := Evidence.inputA.transpose\ndef output := Evidence.output.transpose")
    println(io,"theorem inputA_valid : Valid inputA := fun i j => Evidence.inputB_valid j i")
    println(io,"theorem inputB_valid : Valid inputB := fun i j => Evidence.inputA_valid j i")
    println(io,"theorem result (K : Family inputA) (F : Family inputB) : K.val.det ≠ 0 ∧ Encloses output (K.val⁻¹ * F.val) ∧")
    println(io,"    ∀ X, K.val * X = F.val ↔ X = K.val⁻¹ * F.val := solve_via_transpose Evidence.result K F")
    finish_artifact(io,:solve,transposed(p.result),name)
end
function solve_proof(A::AbstractMatrix,B::AbstractVector,result::AbstractVector;kw...)
    p=solve_proof(A,column(B),column(result);kw...)
    generated(:solve,Base.vec(p.result),p.source)
end

"""Certify a real dot product, using a row-times-column block certificate."""
function dot_proof(a::AbstractVector,b::AbstractVector,result;name="dot")
    s=asbounds(result)
    p=product_proof(transposed(column(a)),column(b),fill(s,1,1);name,backend=:quad)
    io=wrapped(p,name)
    println(io,"def inputA := Evidence.inputA\ndef inputB := Evidence.inputB\ndef output : Box := $(lit(s))")
    println(io,"theorem result (A : Family inputA) (B : Family inputB) : output.Holds (∑ i, A.val 0 i * B.val i 0) := Evidence.result A B 0 0")
    finish_artifact(io,:dot,s,name)
end
function matvec_proof(A::AbstractMatrix,v::AbstractVector,result::AbstractVector;kw...)
    p=product_proof(A,column(v),column(result);kw...)
    generated(:matvec,Base.vec(p.result),p.source)
end
function outer_proof(x::AbstractVector,y::AbstractVector,result::AbstractMatrix;kw...)
    p=product_proof(column(x),transposed(column(y)),result;kw...)
    generated(:outer,p.result,p.source)
end
