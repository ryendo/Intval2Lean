using Test, Intval2Lean

@testset "Bulk endpoint words preserve the numerical product claim" begin
    A = [(-2,1) (0,2); (3,3) (1,4); (0,0) (-1,1)]
    B = [(1//3,1//2) (-3,-1); (-1,2) (-2,1)]
    C = [(-3,5) (-7,10); (-4,10) (-18,2); (-2,2) (-2,2)]
    mktempdir() do d
        bundle = write_bulk_packed_product(joinpath(d,"good"),A,B,C;name="BulkTest",rows_per_module=2)
        open(joinpath(bundle.directory,last(bundle.modules)*".lean"),"a") do f
            println(f,"namespace Intval2Lean.Generated.Case_BulkTest")
            for (label,data) in (("inputA",A),("inputB",B),("output",C))
                for i in axes(data,1), j in axes(data,2)
                    val = Intval2Lean.lit(Intval2Lean.asbounds(data[i,j]))
                    println(f,"example : ($label $(i-1) $(j-1) : Box) = $val := by decide +kernel")
                end
            end
            println(f,"end Intval2Lean.Generated.Case_BulkTest")
        end
        @test verify(bundle)
        # Supplying an incorrect word-level negative-part score must fail.
        right_file=joinpath(bundle.directory,first(filter(x -> endswith(x,"RightGroup1"),bundle.modules))*".lean")
        source=read(right_file,String)
        forged=replace(source,r"\([^\n()]*\(-0x[0-9a-f]+\),\(-0x[0-9a-f]+\)\) \(by decide" =>
            "(0,0) (by decide";count=1)
        @test forged != source
        write(right_file,forged)
        @test_throws ErrorException verify(bundle)
        C[1,1] = (0,0)
        @test_throws ErrorException verify(write_bulk_packed_product(joinpath(d,"tight"),A,B,C))
    end
end
