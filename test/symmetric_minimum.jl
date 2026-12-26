using LinearAlgebra: Symmetric, SymTridiagonal, det
using SparseArrays: sparse

@testset "Minimum endpoints for symmetric matrices" begin
    A=ones(Int,3,3)
    prior=fill((1,2),3)
    p=minimal_eigen_proof(A;prior,upper=0)
    @test p.result.retained==[1,2]
    @test p.result.cover==[Bounds(1,1),Bounds(1,1),Bounds(1,2)]
    @test occursin("apply SymmetricProblem.bind",p.source)
    @test p.source==minimal_eigen_proof(sparse(A);prior,upper=0).source
    @test p.source==minimal_eigen_proof(Symmetric(A);prior,upper=0).source
    @test p.source==formalize(:minimal_eigen,A;prior,side=:upper,result=0).source
    cli=read_claim(joinpath(@__DIR__,"..","examples","symmetric-minimum.toml"))
    @test cli.result==p.result
    # With one or zero pins the form (sum x)^2 + sum(unpinned x_i^2)
    # is positive definite. Two pins give a kernel vector e_i - e_j.
    bound=with_checks(p,"""
    example : FirstBound (representative problem1.input) true 0 := result.concrete
    example (X : SymmetricFamily problem1.input) : FirstBound X.val true 0 := result.bound X
    example (X : SymmetricFamily cover1) : FirstBound X.val true 0 := result.uniform X
    example : problem1.Pass Finset.univ := by decide +kernel
    example : ¬problem1.Tight 3 := by decide +kernel
    example (s : Finset (Fin 3)) (h : problem1.Pass s) : 2 ≤ s.card := by
      rw [← result.cost]
      exact result.minimum s h
    """)
    B=copy(A)
    B[3,3]=2
    D=[1 1 -1; 1 1 -1; -1 -1 1]
    path=SymTridiagonal([1,1,1],[1,1])
    mixed=[A,D,B,path]
    batch=minimal_eigen_proof(mixed;prior,upper=0,key=_->0)
    @test batch.source==minimal_eigen_proof(mixed;prior,upper=0).source
    @test count("apply SymmetricProblem.bind",batch.source)==2
    @test count("reuseFull",batch.source)==1
    @test occursin("certificate1.pass",batch.source)
    @test occursin("Problem.checkChain",batch.source)
    cover=eigen_cover_proof(A;prior,upper=0)
    @test cover.source==eigen_cover_proof(B;prior,upper=0).source
    @test !occursin("problem1",cover.source) && !occursin("prior",cover.source)
    @test verify([bound,cli,batch,cover])

    # A sparse cycle is outside the tridiagonal band. Either missing pin
    # makes the quadratic form negative on the vector of all ones.
    cycle=sparse([2 -1 0 -1; -1 2 -1 0; 0 -1 2 -1; -1 0 -1 2])
    lap=minimal_eigen_proof(cycle;prior=[(1,2),2,2,(1,2)],lower=0)
    @test lap.result.retained==[1,4]
    # The all-zero diagonal forces a non-coordinate elimination direction.
    zero_diag=minimal_eigen_proof([0 1 1; 1 0 1; 1 1 0];prior=[0,0,0],upper=0)
    @test isempty(zero_diag.result.retained)
    # Nonzero radii and both signs. The shifted minorant is singular.
    boxes=[(3,4) (0,1) (-1,0); (0,1) (3,4) (0,1); (-1,0) (0,1) (3,4)]
    lo=minimal_eigen_proof(boxes;prior=[(0,5),(3,5),(3,5)],lower=1)
    @test lo.result.retained==[1] && lo.result.cover[1]==Bounds(3,5)
    edge=SymTridiagonal([(1,2),(1,2)],[(0,1)])
    hi=minimal_eigen_proof(edge;prior=[(1,2),(1,2)],upper=2)
    @test isempty(hi.result.retained)
    @test verify([lap,zero_diag,lo,hi])

    # All six independent entries differ. Check the two budgets separately
    # using principal minors of each rational endpoint matrix.
    R=[7 2 -1; 2 6 1; -1 1 8] .// 3
    wide=fill((1,3),3)
    rlo=minimal_eigen_proof(R;prior=wide,lower=1)
    rhi=minimal_eigen_proof(R;prior=wide,upper=3//2)
    function by_minors(mask,upper)
        shifted=copy(R)
        for i in 1:3
            pinned=isodd(mask>>(i-1))
            d=pinned ? R[i,i] : (upper ? 3 : 1)
            shifted[i,i]=d-(upper ? 3//2 : 1)
        end
        if upper
            return any(i->det(shifted[1:i,1:i])<=0,1:3)
        end
        for m in 1:7
            ix=filter(i->isodd(m>>(i-1)),1:3)
            det(shifted[ix,ix])<0 && return false
        end
        true
    end
    for (proof,upper,cost) in ((rlo,false,3),(rhi,true,2))
        pins=proof.result.retained
        @test length(pins)==minimum(count_ones(m) for m in 0:7 if by_minors(m,upper))==cost
        @test by_minors(sum(1<<(i-1) for i in pins),upper)
    end
    @test verify([rlo,rhi])

    @test_throws ArgumentError minimal_eigen_proof([1 0 1; 0 1 0; 0 0 1];prior,lower=0)
    @test_throws ArgumentError minimal_eigen_proof([(2,2) (0,1); (0,2) (2,2)];prior=prior[1:2],lower=0)
    @test_throws ProofWitnessUnavailable minimal_eigen_proof(A;prior,lower=1//2)
    @test_throws ProofWitnessUnavailable minimal_eigen_proof(A;prior,upper=-1//2)
    # The full set is feasible but costs too much.
    waste=replace(p.source," := {0,1}"=>" := {0,1,2}","keep1 2"=>"keep1 3")
    @test waste!=p.source
    @test_throws ProcessFailedException verify(Formalization(p.operation,p.result,waste))
    # An invalid equality at a forced collision must fail in Lean.
    wrong=replace(batch.source,"a := cover1"=>"a := cover2","certificate1.pass"=>"certificate2.pass")
    @test wrong!=batch.source
    @test_throws ProcessFailedException verify(Formalization(batch.operation,batch.result,wrong))
end
