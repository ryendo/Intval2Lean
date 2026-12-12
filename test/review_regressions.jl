using Test, Intval2Lean
using LinearAlgebra: SymTridiagonal, Diagonal
using SparseArrays: sparse

@testset "claim binding and strict schema" begin
    a=fill(1,1,1); b=fill(2,1,1); c=copy(b)
    p=product_proof(a,b,c)
    p.result[1,1]=Bounds(8,8)
    c[1]=9
    @test p.result[1,1]==Bounds(2,2)
    @test verify(p;expected=(a,b,b))
    @test_throws ProcessFailedException verify(p;expected=(a,b,c))
    empty=Formalization(:mul,p.result,"import Intval2Lean.Audit\nnamespace Intval2Lean.Generated.Case_X\nend Intval2Lean.Generated.Case_X\n")
    @test_throws ArgumentError verify(empty)
    @test_throws ArgumentError verify([empty,p])
    with_verifier() do s
        @test_throws ArgumentError verify(s,empty)
        @test verify(s,[p,p];batch_size=2)
        bad=product_proof(a,b,fill(0,1,1))
        failure=try verify(s,[p,bad,p]); nothing catch e; e end
        @test failure isa ErrorException && occursin("index 2",failure.msg)
        @test verify(s,p)
    end
    src=read(joinpath(@__DIR__,"..","examples","product.toml"),String)
    @test_throws ArgumentError read_claim(IOBuffer(replace(src,"[[2], [3]]"=>"[[true], [3]]")))
    @test_throws ArgumentError read_claim(IOBuffer("backned=\"auto\"\n"*src))
    @test_throws ArgumentError read_claim(IOBuffer(replace(src,"[A]"=>"[A]\nsize=3")))
    @test_logs (:warn,r"backned") read_claim(IOBuffer("backned=\"auto\"\n"*src);strict=false)
    mktempdir() do dir
        path=write_lean(joinpath(dir,"Proof.lean"),p)
        @test replay(path,p)
        write(path,replace(p.source,"theorem result"=>"theorem unrelated"))
        @test_throws ArgumentError replay(path,p)
    end
end

@testset "independent panels and corrections" begin
    a=[(-i//17,j//11) for i in 1:5,j in 1:5]; b=copy(a); c=fill((-5,5),5,5)
    q=product_proof(a,b,c)
    @test proof_info(q).checker=="PackedInterval"
    @test q.source==product_proof(PermutedDimsArray(permutedims(a),(2,1)),b,c).source
    @test sizeof(q.source)<sizeof(product_proof(a,b,c;backend=:dense).source)
    @test correction_work(a,b).candidates==125
    @test correction_work([(-1,1) (0,1)],reshape([(0,1),(-1,1)],2,1)).candidates==0
    zero=product_proof(fill(0,1,1),[(10,20) (30,40)],fill(0,1,2);backend=:packed)
    zero8=product_proof(fill(0,8,8),fill((10,20),8,8),fill(0,8,8))
    corrected=product_proof([(-1,1) (-2,3)],reshape([(-1,1),(-2,1)],2,1),fill((-7,5),1,1);backend=:corrected)
    @test verify([zero,zero8,corrected])
    @test_throws ProcessFailedException verify(product_proof(fill((-1,1),1,1),fill((-1,1),1,1),fill((-1,0),1,1);backend=:corrected))
    L=fill((-1.0,1.0),8,8); L[1,1]=(nextfloat(0.0),1.0)
    R=fill((1.0,2.0),8,8); C=fill((-16.0,16.0),8,8)
    auto=product_proof(L,R,C)
    @test product_plan(L,R,C).rows==[1:1,2:8]
    @test sizeof(auto.source)<sizeof(product_proof(L,R,C;backend=:packed).source)
    @test verify(auto)
    x=[1 2; 3 4]
    @test verify(product_proof(x,x,x*x;row_block=1,column_block=1);expected=(x,x,x*x))
    mktempdir() do dir
        a=fill((-1,1),1,1); b=[(-1,1) (2,3)]; c=[(-1,1) (-4,4)]
        f=product_proof(a,b,c;directory=joinpath(dir,"parts"))
        @test verify(f;expected=(a,b,c))
        @test isfile(joinpath(f.directory,"panels.toml"))
        write(joinpath(f.directory,"extra.bin"),"1234")
        @test_throws ErrorException verify(f)
    end
end

@testset "shift reuse, strict separation and structured radii" begin
    path(n)=SymTridiagonal(fill(2,n),fill(-1,n-1))
    p=indexed_eigen_proof(path(65),33,2)
    s=indexed_eigen_proof(path(5),3,2;method=:sturm)
    g=indexed_eigen_proof(path(3),2,1;mass=path(3),method=:sparse)
    @test_throws ProofWitnessUnavailable indexed_eigen_proof(path(3),2,1;mass=Diagonal([0,1,1]),method=:sparse)
    @test_throws ProofWitnessUnavailable multiplicity_proof(Diagonal([2,2,4]),1:1,2;above=3)
    cluster=multiplicity_proof(Diagonal([2,2,4]),1:2,2)
    @test count("private theorem countShift",cluster.source)==3
    repeated=indexed_eigen_proof(sparse([2 0 0;0 2 0;0 0 4]),[1,2],[2,2])
    @test count("private theorem countShift",repeated.source)==2
    pd=pd_proof([(2,2) (-10,10);(0,0) (2,2)];margin=1)
    @test verify([p,s,g,cluster,repeated,pd])
    cert=ResidualCertificate(fill(1//2,1,1),reshape([0,1],2,1),[0,1])
    r=quotient_proof(reshape([0,2],2,1),fill((1,2),1,1),reshape([(0,0),(0,2)],2,1);certificate=cert)
    @test verify(r)
    jac=jacobian_proof([:(x*y+x*y),:(x*y+x*y)],(x=(1,2),y=(2,3)),[(4,6) (2,4);(4,6) (2,4)];components=false)
    @test occursin("private def shared",jac.source) && !occursin("D1.result",jac.source)
    @test verify(jac)
end

@testset "row error bounds and non-grid panels" begin
    K=[(1,1) (0,0); (0,0) (1,2)]
    R=Diagonal([1,1//2])
    X=[1 0;0 1]
    S=[(1,1) (0,0);(-1,1) (0,2)]
    h=ResidualCertificate(R,X,[0,1])
    p=inverse_proof(K,S;certificate=h)
    q=solve_proof(K,X,permutedims(S);certificate=h)
    a=quotient_proof(X,K,S;backend=:quad)
    @test occursin("finish_rows",a.source)
    @test verify([p,q,a])
    mktempdir() do t
        L=fill((1//3,1//2),1,1);M=[(2//3,1) (-2,-1)]; C=[(0,1) (-3,0)]
        f=product_proof(L,M,C;directory=joinpath(t,"fraction"),column_block=1,bits=4)
        @test verify(f;expected=(L,M,C))
    end
end
