# Run with the separate benchmark environment. Import the optional dependency first.
using Test, IntervalArithmetic, Intval2Lean
using LinearAlgebra: Diagonal

@testset "IntervalArithmetic extension" begin
    @test !isnothing(Base.get_extension(Intval2Lean,:Intval2LeanIntervalArithmeticExt))
    for box in (bareinterval,interval)
        z=box(0.1)
        @test Intval2Lean.asbounds(z)==Bounds(0.1,0.1)
        @test Intval2Lean.float_cell(typeof(z))
        @test Intval2Lean.float_ends(z)==(0.1,0.1)
        @test Intval2Lean.point_denominator(fill(z,1,1))==denominator(Rational{BigInt}(0.1))
        @test eigen_proof(Diagonal([1,2]),box(0,3)).result==Bounds(0,3)
        p=product_proof(fill(z,1,1),fill(1,1,1),fill(z,1,1))
        @test p.source==product_proof(fill(0.1,1,1),fill(1,1,1),fill(0.1,1,1)).source
    end
    @test_throws ArgumentError Intval2Lean.asbounds(emptyinterval())
end

include("dense_products.jl")
include("directed_grid.jl")
include("separable_product.jl")
include("convolution_product.jl")
