using Intval2Lean, Test

@testset "automatic bundle fallback and public theorem audit" begin
    mktempdir() do root
        a = fill((-1,1),1,1)
        c = copy(a)
        forced = joinpath(root,"forced")
        @test_throws ProofWitnessUnavailable product_proof(a,a,c;backend=:convolution,directory=forced)
        @test !ispath(forced)
        files = product_proof(a,a,c;name="TightProduct",directory=joinpath(root,"tight"))
        @test verify(ProductFiles(files.directory;name="TightProduct",family=:product))
        @test_throws ArgumentError ProductFiles(files.directory;name="DifferentCase")
        @test_throws ArgumentError ProductFiles(files.directory;family=:channel_bounds)

        # A point with no representation on the inward dyadic grid.
        q = fill(1//3,1,1)
        rational = product_proof(q,q,fill(1//9,1,1);name="Rational",directory=joinpath(root,"rational"))
        @test verify(rational)
        large = fill(big(1)<<50,1,1)
        wide = product_proof(large,large,large.*large;name="Large",directory=joinpath(root,"wide"))
        @test occursin("PackedInterval",read(joinpath(wide.directory,first(wide.modules)*".lean"),String))

        # A specified witness remains part of the requested verification.
        channels = joinpath(root,"channels")
        opts = write_product_channels(channels,a,a,c)
        @test opts["failed_entries"] == 1
        external = product_proof(a,a,c;directory=joinpath(root,"external"),channels)
        @test_throws ErrorException verify(external)

        index = joinpath(files.directory,"modules.txt")
        original_index = read(index,String)
        # A corrected one-row product can have just one module. A duplicate
        # always changes the index, even for that case.
        write(index,original_index,first(files.modules),"\n")
        @test_throws ArgumentError ProductFiles(files.directory)
        @test_throws ArgumentError verify(files)
        write(index,original_index)

        target = joinpath(files.directory,"root-module.txt")
        original_target = read(target,String)
        write(target,last(files.modules)*"\nchannel_bounds\n1\n")
        @test_throws ArgumentError verify(files)
        rm(target)
        @test ProductFiles(files.directory;family=:product).root == last(files.modules)
        write(target,original_target)

        source = joinpath(files.directory,last(files.modules)*".lean")
        original = read(source,String)
        weaker = replace(original,"theorem result ("=>"theorem productResult (",
            "#intval2lean_check result"=>"theorem result : True := trivial\n#intval2lean_check result")
        write(source,weaker)
        @test_throws ErrorException verify(files)
    end
end
