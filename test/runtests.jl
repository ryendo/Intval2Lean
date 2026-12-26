using Test
using Intval2Lean
using LinearAlgebra: I

@testset "external results and kernel replay" begin
    a = [(1,2) (-1,1) (0,0); (2,3) (1,1) (4,5)]
    b = [1 0; 0 -1; 2 1]
    expected = [(1,2) (-1,1); (10,13) (3,4)]
    f = formalize(:mul,a,b;result=expected)
    @test f.result[2,1].lo == 10
    @test f.result[2,1].hi == 13
    @test formalize(:add,fill((1,2),1,1),fill((2,3),1,1);result=fill((0,10),1,1)).result[1].lo == 0
    @test_throws ArgumentError formalize(:add,a,a;result=a,name="invalid.name")
    @test_throws DimensionMismatch formalize(:mul,a,b;result=b)
    @test_throws ArgumentError formalize(:add,fill((2,1),1,1),ones(Int,1,1);result=ones(Int,1,1))
    z = fill((0.1,0.1),1,1)
    floatproof = formalize(:add,z,zeros(Int,1,1);result=z)
    @test floatproof.result[1].lo == Rational{BigInt}(0.1)
    @test floatproof.result[1].lo != 1//10

    identity3 = Matrix{Int}(I,3,3)
    perm = [0 1 0; 0 0 1; 1 0 0]
    d = formalize(:rdiv,identity3,perm;result=transpose(perm))
    @test_throws ProofWitnessUnavailable formalize(:rdiv,identity3,zeros(Int,3,3);result=identity3)
    @test_throws ProofWitnessUnavailable formalize(:rdiv,fill(1,1,1),fill((-1,2),1,1);result=fill((-10,10),1,1))
    g = formalize(:eigen,perm;result=fill((-1,1),3))
    h = formalize(:eigpair,[2 1; 1 3];result=[(1,3//2),(7//2,4)])
    @test verify([f,d,g,h,floatproof,f])

    # Verify supplied dot-product witnesses too. The only difference between
    # the passing and failing cases is one submitted certificate endpoint.
    u = fill((1,2),1,1)
    good = fill((1,4),1,1,1)
    @test verify(formalize(:mul,u,u;result=fill((0,5),1,1),certificate=good))
    one = fill(1,1,1)
    three = fill(3,1,1)
    trace = (R=one, X=three, C=one, ct=reshape(one,1,1,1),
             ar=three, at=reshape(three,1,1,1), xc=three, xt=reshape(three,1,1,1),
             e=zero(three), w=one, d=1, r=[0])
    @test verify(formalize(:rdiv,three,one;result=three,certificate=trace))
    @test_throws ProcessFailedException verify(formalize(:rdiv,three,one;result=zero(three),certificate=trace))
    @test_throws ProcessFailedException verify(formalize(:mul,u,u;result=fill((1,3),1,1)))
    @test_throws ProcessFailedException verify(formalize(:mul,u,u;result=fill((0,5),1,1),certificate=fill((1,3),1,1,1)))
    @test_throws ProcessFailedException verify(formalize(:eigpair,[2 1; 1 3];result=[(1,11//10),(7//2,4)]))
end

include("candidate.jl")
include("structured.jl")

include("basics.jl")

include("indexed_eigen.jl")
include("minimize_eigen.jl")
include("symmetric_minimum.jl")
@test success(`lake env lean -DwarningAsError=true $(joinpath(@__DIR__, "..", "examples", "SymmetricMinimum.lean"))`)
@test success(`lake env lean -DwarningAsError=true $(joinpath(@__DIR__, "..", "examples", "MinimalEigen.lean"))`)
include("fast_paths.jl")

include("interop.jl")

include("bulk_rows.jl")
include("channel_products.jl")
@test success(`lake env lean -DwarningAsError=true $(joinpath(@__DIR__, "LiteralDot.lean"))`)
include("channel_bounds.jl")
include("convolution_words.jl")
include("product_bundles.jl")
include("checkpoint_verify.jl")
include("review_regressions.jl")
include("kernel_products.jl")
