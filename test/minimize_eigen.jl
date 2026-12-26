using LinearAlgebra: Diagonal, SymTridiagonal
using SparseArrays: sparse

@testset "Minimum endpoint certificates" begin
    A=SymTridiagonal([2,2,2],[-1,-1])
    B=SymTridiagonal([1,2,1],[-1,-1])
    C=SymTridiagonal([2,1,2],[-1,-1])
    prior=fill((1,2),3)
    p=minimal_eigen_proof(A;prior,lower=0)
    @test p.result.retained==[2]
    @test p.result.cover==[Bounds(1,2),Bounds(2,2),Bounds(1,2)]
    @test occursin("Problem.checkChain",p.source)
    p.result.retained[1]=1
    @test p.result.retained==[2]
    @test p.source==minimal_eigen_proof(sparse(A);prior,lower=0).source
    @test p.source==formalize(:minimal_eigen,Matrix(A);prior,side=:lower,result=0).source
    toml=read(joinpath(@__DIR__,"..","examples","minimal-eigen.toml"),String)
    cli=read_claim(IOBuffer(toml))
    @test cli.result==p.result
    @test_throws ArgumentError read_claim(IOBuffer(replace(toml,"lower"=>"wrong")))
    @test_throws ArgumentError read_claim(IOBuffer(replace(toml,"value = 0"=>"value = [0,1]")))

    # Same hash for all inputs. C needs a different family, B can share A's.
    batch=minimal_eigen_proof([A,C,B];prior,lower=0,key=_->0)
    @test batch.source==minimal_eigen_proof([A,C,B];prior,lower=0).source
    @test [r.retained for r in batch.result]==[[2],[1,3],[2]]
    @test count("apply Problem.checkChain",batch.source)==2
    @test occursin("transfer",batch.source)
    cover=eigen_cover_proof(A;prior,lower=0)
    @test cover.source==eigen_cover_proof(B;prior,lower=0).source
    @test !occursin("problem1",cover.source) && sizeof(cover.source)<sizeof(p.source)
    # Interior coupled zero pivot, disconnected zero pivot and empty support.
    pair=minimal_eigen_proof([0 1;1 0];prior=[0,(0,2)],upper=0)
    @test occursin("factor1Support",pair.source)
    @test isempty(pair.result.retained)
    free=minimal_eigen_proof(Diagonal([0,0,2]);prior=[0,0,(1,2)],lower=0)
    @test isempty(free.result.retained)
    isolated=minimal_eigen_proof(Diagonal([2,0]);prior=[(1,2),(0,1)],upper=0)
    @test isolated.result.retained==[2]
    exact=minimal_eigen_proof(fill((1//4,1//2),1,1);prior=[(0,1)],upper=1//2)
    @test exact.result.cover==[Bounds(0,1//2)]
    # Both directions on an interval family. The unused endpoint remains free.
    boxes=SymTridiagonal(fill(Bounds(2,3),3),fill(Bounds(-1,-1),2))
    lo=minimal_eigen_proof(boxes;prior=fill((1,4),3),lower=0)
    @test lo.result.retained==[2] && lo.result.cover[2]==Bounds(2,4)
    # This path needs three pins. Check the cost independently on all 16
    # choices using Sylvester's criterion on the upper corner minus 0 I.
    x=[2,2,1,2]
    hi=minimal_eigen_proof(SymTridiagonal(x,[1,-1,1]);prior=fill((0,3),4),upper=0)
    function passes(mask)
        d0,d1=0,1
        for i in 1:4
            a=isodd(mask>>(i-1)) ? x[i] : 3
            d0,d1=d1,a*d1-d0
            d1<=0 && return true
        end
        false
    end
    @test length(hi.result.retained)==minimum(count_ones(m) for m in 0:15 if passes(m))==3
    @test passes(sum(1<<(i-1) for i in hi.result.retained))
    @test_throws ProofWitnessUnavailable minimal_eigen_proof(A;prior,upper=0)
    @test_throws ProofWitnessUnavailable minimal_eigen_proof(A;prior,lower=1)
    @test_throws ArgumentError minimal_eigen_proof(A;prior,lower=0,upper=1)
    @test_throws ArgumentError minimal_eigen_proof(A;prior)
    @test_throws ArgumentError minimal_eigen_proof(A;prior=fill((0,1),3),lower=0)
    @test_throws ArgumentError minimal_eigen_proof([1 0;1 1];prior=[1,1],lower=0)
    @test isempty(minimal_eigen_proof(ones(Int,3,3);prior,lower=0).result.retained)
    @test isempty(minimal_eigen_proof(SymTridiagonal([(1,2),(1,2)],[(0,1)]);prior=prior[1:2],upper=2).result.retained)
    @test_throws DimensionMismatch minimal_eigen_proof(A;prior=[1],lower=0)
    @test_throws ArgumentError minimal_eigen_proof(A;prior,lower=0,name="bad.name")

    bound=with_checks(p,"""
    example : FirstBound (representative problem1.input) false 0 := result.concrete
    example (X : SymmetricFamily problem1.input) : FirstBound X.val false 0 :=
      result.bound X
    example (X : SymmetricFamily (band cover1 problem1.edges)) : FirstBound X.val false 0 :=
      result.uniform X
    example (s : Finset (Fin 3)) (h : problem1.Pass s) : 1 ≤ s.card := by
      rw [← result.cost]
      exact result.minimum s h
    """)
    @test verify([bound,cli,batch,cover,pair,free,isolated,exact,lo,hi])

    # This still proves the spectral bound, but the submitted mask is not minimal.
    waste=replace(p.source," := {1}"=>" := {0,1}","keep1 1"=>"keep1 2")
    @test occursin(" := {0,1}",waste)
    @test_throws ProcessFailedException verify(Formalization(p.operation,p.result,waste))
    # Force reuse of C's proof for B despite the failed inclusion check.
    wrong=replace(batch.source,"(cover := cover1) certificate1.uniform"=>"(cover := cover2) certificate2.uniform")
    @test wrong!=batch.source
    @test_throws ProcessFailedException verify(Formalization(batch.operation,batch.result,wrong))
end
