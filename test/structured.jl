using SparseArrays
using LinearAlgebra: Diagonal

@testset "global and row-wise real spectral enclosures" begin
    A = Diagonal([-1,1])
    global_box = eigen_proof(A,(-2,2))
    global_point = eigen_proof(Diagonal(fill(3,3)),3)
    row_points = eigen_proof(A,[-1,1])
    row_boxes = eigen_proof(A,((-2,-1),(1,2)))
    @test global_box.result == Bounds(-2,2)
    @test global_point.result == Bounds(3,3)
    @test row_points.result == [Bounds(-1,-1),Bounds(1,1)]
    @test row_boxes.result == [Bounds(-2,-1),Bounds(1,2)]
    @test verify([global_box,global_point,row_points,row_boxes])
    @test_throws ProcessFailedException verify(eigen_proof(A,(0,2)))
end

@testset "compressed proofs preserve external data" begin
    a=sparse([1,1,2],[1,3,5],[2,-1,4],3,5)
    b=sparse([1,3,5],[2,2,1],[3,-1,5],5,2)
    c=a*b
    q=product_proof(a,b,c)
    @test size(q.result)==(3,2)
    @test all(q.result[i,j]==Bounds(c[i,j],c[i,j]) for i in 1:3,j in 1:2)
    @test_throws DimensionMismatch formalize(:sub,a,b;result=a)
    @test_throws ArgumentError sparse_bounds(3,2,[(2,1,1),(2,1,2)])
    @test_throws ArgumentError background_bounds(3,2,0,[(1,3,0)])
    @test_throws ArgumentError formalize(:mul,a,b;result=c,backend=:palette)
    x=background_bounds(2,3,(-1,1),[(2,3,0)])
    @test x[2,3]==Bounds(0,0)
    @test x[1,3]==Bounds(-1,1)
    y=UniformMatrix(2,3,0)
    pa=formalize(:add,x,y;result=x,name="SparsePalette")
    pd=formalize(:sub,Matrix(x),Matrix(y);result=Matrix(x),backend=:palette,name="DensePalette")
    @test all(pa.result[i]==pd.result[i]==x[i] for i in eachindex(x))
    v=reshape([2,-1,3],1,3)
    col=reshape([1,2,3],3,1)
    w=product_proof(v,col,v*col;backend=:quad)
    dd=Diagonal([Bounds(-3,-2),Bounds(1,2)])
    dp=quotient_proof(Diagonal([2,2]),dd,Diagonal([(-1,-2//3),(1,2)]))
    eqp=eigen_proof(sparse([2 1; 0 3]),[(1,3),(3,3)];name="Gersh")
    @test proof_info(q).checker=="Quad"
    @test proof_info(pa).checker=="Palette"
    @test verify([q,pa,pd,w,dp,eqp])
    bbad=copy(c); bbad[3,2]=1
    @test_throws ProcessFailedException verify(product_proof(a,b,bbad))
    @test_throws ProcessFailedException verify(formalize(:sub,a,a;result=a))
    @test_throws ProcessFailedException verify(quotient_proof(Diagonal([0,0]),Diagonal([(-1,1),(1,1)]),Diagonal([0,0])))
    @test_throws ProcessFailedException verify(eigen_proof(sparse([2 1; 0 3]),[(2,2),(3,3)]))

    # Bind the generated Lean definitions back to external coordinates, including
    # absent entries and the last irregular sparse column. These are kernel checks.
    mktempdir() do dir
        path=joinpath(dir,"Coordinates.lean")
        write_lean(path,pa)
        open(path,"a") do io
            println(io,"open Intval2Lean.Generated.Case_SparsePalette")
            println(io,"example : (inputA 0 2).lo = -1 ∧ (inputA 1 2).hi = 0 ∧ (output 1 0).hi = 1 := by decide +kernel")
        end
        @test success(Cmd(`lake env lean -DwarningAsError=true $path`;dir=dirname(@__DIR__)))
    end
end

@testset "residual right division and input adapters" begin
    n=5
    a=Diagonal(ones(Int,n))
    b=sparse_bounds(n,n,Iterators.flatten((((i,i,1) for i in 1:n),((i,i+1,(-1//16,1//16)) for i in 1:n-1))))
    c=background_bounds(n,n,(-1//4,1//4),((i,i,(3//4,5//4)) for i in 1:n))
    cert=ResidualCertificate(a,a,1//4)
    p=quotient_proof(a,b,c;certificate=cert)
    @test verify([p,quotient_proof(a,b,c)])
    @test_throws ArgumentError ResidualCertificate(a,a,-1)
    @test_throws ProofWitnessUnavailable quotient_proof(a,b,c;certificate=ResidualCertificate(UniformMatrix(n,n,0),a,1))
    @test_throws ProcessFailedException verify(quotient_proof(a,b,c;certificate=ResidualCertificate(a,a,0)))
    @test_throws ProcessFailedException verify(quotient_proof(a,b,UniformMatrix(n,n,(0,0));certificate=cert))
    f=read_claim(joinpath(@__DIR__,"..","examples","product.toml"))
    @test verify(f)
end

@testset "portable large layouts and exact coordinate decoding" begin
    tiled=read_claim(joinpath(@__DIR__,"..","examples","tiled.toml"))
    @test size(tiled.result)==(32768,32768)
    @test tiled.result[32768,32767]==Bounds(32768,81920)
    @test sizeof(tiled.source)<60_000
    inverse=read_claim(joinpath(@__DIR__,"..","examples","quotient.toml"))
    globalproof=eigen_proof(UniformMatrix(20000,20000,(-1,1)),Bounds(-20000,20000))
    @test verify([tiled,inverse,globalproof])
    @test_throws ProcessFailedException verify(eigen_proof(UniformMatrix(6,6,(-1,1)),Bounds(-5,6)))

    # Many different column positions share one numerical row certificate.
    n=47
    target(i)=mod1(i+1+mod(11*i,n-1),n)
    a=sparse_bounds(n,n,Iterators.flatten((((i,i,2) for i in 1:n),
                                          ((i,target(i),(-1,0)) for i in 1:n))))
    p=eigen_proof(a,fill((1,3),n);name="Moved")
    @test occursin("relocate",p.source)
    mktempdir() do dir
        path=write_lean(joinpath(dir,"Slices.lean"),p)
        open(path,"a") do io
            println(io,"open Intval2Lean.Generated.Case_Moved")
            for i in (1,5,29,n)
                j=target(i)
                println(io,"example : (inputA $(i-1) $(j-1)).lo = -1 ∧ (inputA $(i-1) $(i-1)).lo = 2 := by decide +kernel")
            end
        end
        @test success(Cmd(`lake env lean -DwarningAsError=true $path`;dir=dirname(@__DIR__)))
    end
end

@testset "large row selector" begin
    n=10_000
    a=spdiagm(0=>fill(2,n),1=>ones(Int,n-1))
    p=eigen_proof(a,fill((1,3),n))
    @test sizeof(p.source)<3000
    @test verify(p)
end

@testset "compact public interfaces" begin
    n=20_000
    a=spdiagm(0=>fill(0.5,n))
    b=sparse(1:n,[mod(31*i+13,n)+1 for i in 1:n],ones(Int,n),n,n)
    p=sum_proof(a,b,a+b)
    q=difference_proof(a,b,a-b)
    spec=eigen_proof(UniformMatrix(n,n,(-1,1)),fill((-n,n),n))
    @test size(spec.result)==(n,)
    @test proof_info(p).source_bytes < 500_000
    @test verify([p,q,spec])
end
