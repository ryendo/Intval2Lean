using Test, IntervalArithmetic, Intval2Lean

@testset "four signed channel products certify the submitted endpoints" begin
    # Dyadic endpoints make this small candidate reproducible with every supported BLAS.
    a = [interval(-0.5,0.25) interval(0.125,0.5) interval(-2,-1)]
    b = [interval((mod(17k+11j,83)+1)/64,(mod(17k+11j,83)+5)/64) for k in 1:3,j in 1:24]
    c = a*b
    mktempdir() do dir
        channels = joinpath(dir,"channels")
        info = write_product_channels(channels,a,b,c;bits=7)
        @test info["failed_entries"] == 0
        function generate(label,output;kwargs...)
            write_separable_product(joinpath(dir,label),a,b,output;bits=7,channels,
                                    name="SuppliedBounds",rows_per_module=2,kwargs...)
        end
        f = generate("good",c)
        # Compare actual caller endpoints and generated theorem definitions in Lean.
        open(joinpath(f.directory,last(f.modules)*".lean"),"a") do io
            println(io,"namespace Intval2Lean.Generated.Case_SuppliedBounds")
            for (label,M) in (("inputA",a),("inputB",b),("output",c))
                for i in axes(M,1),j in axes(M,2)
                    box = Intval2Lean.lit(Intval2Lean.asbounds(M[i,j]))
                    println(io,"example : ($label $(i-1) $(j-1) : Box) = $box := by decide +kernel")
                end
            end
            println(io,"end Intval2Lean.Generated.Case_SuppliedBounds")
        end
        @test verify(f)
        @test verify(generate("compact",c;dot_strategy=:compact,block_size=2))
        invalid = copy(c)
        invalid[1,end] = interval(100,101)
        @test_throws ErrorException verify(generate("incorrect_output",invalid))
        file = joinpath(channels,"mid_mid.i64le")
        open(file,"r+") do io
            word = ltoh(read(io,Int64))
            seekstart(io)
            write(io,htol(word+1))
        end
        @test_throws ErrorException verify(generate("incorrect_witness",c))
        @test_throws ErrorException verify(generate("compact_incorrect_witness",c;dot_strategy=:compact,block_size=2))
    end
end
