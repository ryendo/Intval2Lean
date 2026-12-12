using Test, Intval2Lean

@testset "exact output bounds from four stored channels" begin
    mktempdir() do root
        a = reshape([(-2,0),(1,3)],2,1)
        b = reshape([(-1,1),(3,4)],1,2)
        c = [(-2.02,2.04) (-8.04,0.01); (-3.04,3.07) (2.95,12.05)]
        witnesses = joinpath(root,"witnesses")
        Intval2Lean.write_product_channels(witnesses,a,b,c;bits=4)
        proof = Intval2Lean.write_channel_bounds(joinpath(root,"bounds"),witnesses,c;rows_per_module=1)
        @test verify(proof)
        # Old bundles have no separate root metadata. Their theorem carries the scale.
        rm(joinpath(proof.directory,"root-module.txt"))
        @test ProductFiles(proof.directory;family=:channel_bounds).root == proof.root
        # Tighten an entry in original row 2 enough to invalidate the upper
        # inequality while leaving a nonempty interval on the chosen grid.
        bad = copy(c)
        bad[2,2]=(2.95,11.90)
        wrong = Intval2Lean.write_channel_bounds(joinpath(root,"bad"),witnesses,bad;name="BadBounds",source_rows=2:2)
        @test_throws ErrorException verify(wrong)
    end
end
