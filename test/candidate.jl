using Test, Intval2Lean
using LinearAlgebra: Symmetric, eigvals

@testset "ordinary Float64 proposals and literal endpoint verification" begin
    A = [(1.249,1.25) (0.249,0.25); (0.249,0.25) (1.249,1.25)]
    B = [(-0.002,0.002) (-0.001,0.001); (-0.001,0.001) (-0.002,0.002)]
    C = product_candidate(A,B)
    @test eltype(C) == Tuple{Float64,Float64}
    p = product_proof(A,B; name="FloatProduct")
    @test p.result == Intval2Lean.asbounds.(C)
    @test verify(p;expected=(A,B,C))
    # The fixed-output path must never repair or replace a bad proposal.
    wrong = copy(C)
    wrong[1,1] = (0.0,0.0)
    bad = product_proof(A,B,wrong)
    @test bad.result[1,1] == Bounds(0,0)
    @test_throws ProcessFailedException verify(bad)

    a = [1//3 -2//7 1//5]
    b = [3 -1; 5 2; 0 4]
    q = product_proof(a,b)
    @test size(q.result) == (1,2)
    @test verify(q;expected=(a,b,q.result))
    @test verify(product_proof([1.0e12 1.0 -1.0e12],ones(3,1)))
    @test_throws ArgumentError product_candidate(zeros(0,1),ones(1,1))
    @test_throws DimensionMismatch product_candidate(ones(2,3),ones(2,1))
    for cell in ((2.0,1.0),(NaN,1.0),(-Inf,0.0))
        @test_throws ArgumentError product_candidate(fill(cell,1,1),ones(1,1))
    end
    @test_throws ProofWitnessUnavailable product_candidate(fill(floatmax(Float64),1,1),fill(2.0,1,1))

    H = [2 1; 1 3]
    λ = eigvals(Symmetric(Float64.(H)))[1]
    @test verify(indexed_eigen_proof(H,1,(λ-1e-10,λ+1e-10)))
end

@testset "dense certificate with a large rectangular witness row" begin
    a = reshape(collect(-7:9),1,17)
    b = [k-2j for k in 1:17, j in 1:16]
    c = a*b
    p = product_proof(a,b,c; backend=:dense)
    @test verify(p; expected=(a,b,c))
end

@testset "reuse four products to propose C" begin
    mktempdir() do root
        a = [(-0.1,0.3) (0.25,1.0); (-0.5,0.75) (1.0,1.0)]
        b = reshape([(0.1,0.2),(-1.0,2.0)],2,1)
        channels = joinpath(root,"channels")
        c = write_product_channels(channels,a,b;bits=8,panel_rows=1)
        @test size(c)==(2,1)
        @test all(pair->all(x->isinteger(ldexp(x,16)),pair),c)
        @test_throws ArgumentError write_product_channels(channels,a,b)
        @test_throws ArgumentError write_product_channels(joinpath(root,"bad"),a,b;bits=-1)
        @test_throws ArgumentError write_product_channels(joinpath(root,"bad"),a,b;panel_rows=0)
        @test_throws ProofWitnessUnavailable write_product_channels(joinpath(root,"bad"),a,b;bits=45)
        @test !ispath(joinpath(root,"bad"))
        # Compare the signed rounding of both endpoints against exact integer arithmetic.
        Intval2Lean.foreach_channel_row(channels,size(c)...) do i,rows
            x,y,u,v=map(only,rows)
            @test c[i,1] == (floor((x+y-u-v)//4)/2^16,ceil((x+y+u+v)//4)/2^16)
        end
        direct=product_proof(a,b,c;directory=joinpath(root,"direct"),channels,bits=8,name="Auto")
        auto=product_proof(a,b;directory=joinpath(root,"auto"),bits=8,panel_rows=1,name="Auto")
        @test auto.modules==direct.modules
        @test auto.payloads==direct.payloads
        @test all(f->read(joinpath(auto.directory,f))==read(joinpath(direct.directory,f)),readdir(auto.directory))
        @test verify(auto;expected=(a,b,c))
        @test verify(product_proof(a,b,c;backend=:packed);expected=(a,b,c))
        @test_throws ArgumentError product_proof(a,b;directory=auto.directory)
    end
end
