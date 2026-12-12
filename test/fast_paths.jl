using SparseArrays
using LinearAlgebra: Diagonal
@testset "precomputed product and norm certificates" begin
    X=[(-1)^i * (2i-j)//6 for i in 1:5,j in 1:8]
    Y=[(j-2i)//15 for i in 1:8,j in 1:7]
    Z=X*Y
    p=product_proof(X,Y,Z)
    @test proof_info(p).checker=="RadixProduct"
    @test p.result==Intval2Lean.boxmatrix(Z)
    # Repeated entries, holes on two offsets, a rectangular shape and implicit zeros.
    b=sparse_bounds(5,7,[(1,1,(-2,-1)),(3,3,(1,3)),(1,3,1),(4,6,-1)])
    band=opnorm_proof(b,(1,4))
    @test proof_info(band).checker=="BandNorm"
    emptyband=opnorm_proof(spzeros(Int,3,4),0)
    f=norm_proof(b,(1,4))
    @test proof_info(f).checker=="BlockSum"
    T=repeat([1 -2 1 3],33,8)
    Ybig=reshape([(-1)^i for i in 1:32],32,1)
    rowcert=product_proof(T,Ybig,T*Ybig)
    @test proof_info(rowcert).checker=="RadixRows"
    @test verify([p,band,emptyband,f,rowcert])
    wrong=copy(Z); wrong[3,4]+=1
    @test_throws ProcessFailedException verify(product_proof(X,Y,wrong))
    # At base 1 the wrong answer digits [-1,1] cancel. Its packed identity
    # holds, but the proof of digit uniqueness must reject that base.
    collision=product_proof(zeros(Int,1,1),zeros(Int,1,2),[-1 1];backend=:radix)
    forged=replace(collision.source,"scores 2 0 0 1"=>"scores 1 0 0 1")
    @test forged!=collision.source
    @test_throws ProcessFailedException verify(Formalization(:mul,collision.result,forged))
    @test_throws ProofWitnessUnavailable product_proof(fill((1,2),1,1),ones(Int,1,1),fill(2,1,1);backend=:radix)
end

@testset "periodic product and shared derivative checks" begin
    # Distinct entries in a tile and unequal outer copy counts detect swapped indices.
    A = TiledMatrix([(1,2) (-1,0)], 3, 2)
    B = TiledMatrix([2 1; 3 -1], 2, 3)
    C = TiledMatrix([(-2,8) (2,6)], 3, 3)
    tiled = product_proof(A,B,C)
    @test proof_info(tiled).checker == "TiledProduct"
    @test size(tiled.result) == (3,6)
    @test verify(tiled)
    narrow = TiledMatrix([(-2,7) (2,6)], 3, 3)
    @test_throws ProcessFailedException verify(product_proof(A,B,narrow))
    # A different but compatible stored period must still use the block fallback.
    alternate = TiledMatrix([(-2,8) (2,6) (-2,8) (2,6) (-2,8) (2,6)], 3, 1)
    @test proof_info(product_proof(A,B,alternate)).checker == "Quad"
    @test verify(product_proof(A,B,alternate))
    xy = (x=(1,2),y=(3,4))
    @test_throws ProcessFailedException verify(jacobian_proof([:(x*y),:(x+y)],xy,[(3,4) (1,2);1 0]))
    @test_throws ProcessFailedException verify(gradient_proof(:(x+1/y),(x=1,y=(-1,1)),[1,(-100,100)]))
    @test verify([scalar_proof(:sin,(-100,100);result=(-1,1)),
                  map_proof(:cos,[(1,2),(2,3)];result=[(-1,1),(-1,1)])])
end

@testset "row dominance and diagonal positivity" begin
    # Crossing zero is permitted for semidefiniteness. A positive margin is strict.
    low = Diagonal([Bounds(0,1), Bounds(2,3)])
    p = psd_proof(low)
    @test proof_info(p).checker == "Dominance"
    @test_throws ProofWitnessUnavailable pd_proof(low; margin=1//10)
    mixed = Diagonal([Bounds(2+mod(i,3),5) for i in 1:65])
    diagonal = pd_proof(mixed; margin=2)
    coordinate = "example : (inputA 0 0).lo = 3 ∧ (inputA 2 2).lo = 2 ∧ (inputA 1 2).hi = 0 := by decide +kernel\n"
    direct = pd_proof([4 1;1 3]; margin=1)
    fallback = pd_proof([2 3;3 6]; margin=1//4)
    @test proof_info(direct).checker == "Dominance"
    @test proof_info(fallback).checker == "Positivity"
    @test !occursin("theorem margin_result",p.source)
    function use_margin(artifact,q)
        client = """
        example : margin = $q := by decide +kernel
        example (A : Family inputA) (h : A.val.IsHermitian) :
            (A.val - (margin : ℝ) • 1).PosSemidef := margin_result A h
        """
        with_checks(artifact,client)
    end
    @test verify([p,use_margin(with_checks(diagonal,coordinate),"2"),use_margin(direct,"1"),use_margin(fallback,"1/4")])
    overstated = replace(direct.source,"def margin : ℚ := 1"=>"def margin : ℚ := 4")
    @test overstated != direct.source
    @test_throws ProcessFailedException verify(Formalization(:pd,true,overstated))
    forged = replace(diagonal.source,"DiagonalBound 2"=>"DiagonalBound 6")
    @test forged != diagonal.source
    @test_throws ProcessFailedException verify(Formalization(:pd,true,forged))
end

@testset "nonnegative dense interval product" begin
    L = [i+j for i in 1:4,j in 1:5]
    R = [2i+j for i in 1:5,j in 1:4]
    A, B = tuple.(L,L.+1), tuple.(R,R.+2)
    low, high = L*R, (L.+1)*(R.+2)
    C = tuple.(low,high)
    p = product_proof(A,B,C)
    @test proof_info(p).checker == "NonnegativeProduct"
    @test verify(p)
    bad = copy(C)
    bad[4,3] = (low[4,3],high[4,3]-1)
    @test_throws ProcessFailedException verify(product_proof(A,B,bad))
    forged = replace(p.source,"⟨2, 3⟩"=>"⟨(-2), 3⟩";count=1)
    @test forged != p.source
    @test_throws ProcessFailedException verify(Formalization(:mul,p.result,forged))
end
