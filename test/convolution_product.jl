using IntervalArithmetic, Test, Intval2Lean

@testset "convolution proof preserves interval endpoints and rejects a false product" begin
    a = [interval((mod(5i+17k,41)-24)/8,(mod(5i+17k,41)-18)/8) for i in 1:2,k in 1:8]
    b = [interval((mod(3j+7k,29)+1)/8,(mod(3j+7k,29)+4)/8) for k in 1:8,j in 1:5]
    c = a*b
    mktempdir() do root
        ch = joinpath(root,"channels")
        write_product_channels(ch,a,b,c;bits=8)
        function emit(label,candidate;arithmetic=:signed,compact_output=false)
            write_convolution_product(joinpath(root,label),a,b,candidate;bits=8,channels=ch,
                                      rows_per_module=1,block_size=4,name="ConvolutionTest",arithmetic,compact_output)
        end
        f = emit("good",c)
        open(joinpath(f.directory,last(f.modules)*".lean"),"a") do io
            println(io,"namespace Intval2Lean.Generated.Case_ConvolutionTest")
            for (label,data) in (("inputA",a),("inputB",b),("output",c))
                for i in axes(data,1),j in axes(data,2)
                    box = Intval2Lean.lit(Intval2Lean.asbounds(data[i,j]))
                    println(io,"example : ($label $(i-1) $(j-1) : Box) = $box := by decide +kernel")
                end
            end
            println(io,"end Intval2Lean.Generated.Case_ConvolutionTest")
        end
        @test verify(ProductFiles(f.directory))
        @test verify(emit("natural",c;arithmetic=:natural,compact_output=true))
        wrong = copy(c)
        wrong[end,end] = interval(1000,1001)
        @test_throws ErrorException verify(emit("wrong_endpoint",wrong))
        file = joinpath(ch,"diff_diff.i64le")
        open(file,"r+") do io
            pos = filesize(io)-sizeof(Int64)
            seek(io,pos)
            x = ltoh(read(io,Int64))
            seek(io,pos)
            write(io,htol(x+1))
        end
        @test_throws ErrorException verify(emit("wrong_integer_product",c))
        @test_throws ErrorException verify(emit("wrong_natural_product",c;arithmetic=:natural,compact_output=true))
    end
end

include("product_bundles.jl")
include("checkpoint_verify.jl")
