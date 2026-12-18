@testset "weighted graph least squares" begin
    # The observations around the cycle are inconsistent. The infimum is 3.
    e = [(1,2,1),(2,3,1),(3,1,1)]
    z = [1,1,1]
    x = [1,0,0]
    prove(;edges=e,point=x,trial=[0,0,0],flow=[-1,-1,-1],result=2,name="cycle") =
        graph_least_squares_proof(edges,z,point;trial,flow,result,name)
    p = prove()
    @test p.result == Bounds(2,2)
    @test verify([p,prove(point=[1//2,0,0],result=1//2)])
    @test_throws ProcessFailedException verify(prove(flow=[0,-1,-1],result=(0,100)))
    @test_throws ProcessFailedException verify(prove(result=(0,1)))
    @test_throws ProcessFailedException verify(prove(result=(3,4)))
    @test_throws ArgumentError prove(edges=[(0,2,1),e[2],e[3]])
    @test_throws ArgumentError prove(edges=[(1,2,0),e[2],e[3]])
    @test_throws ArgumentError prove(name="n.unsafe")
    @test_throws DimensionMismatch prove(flow=[0])
    mktemp() do path,io
        write(io, "trial = [\"0\",\"0\",\"0\"]\nflow = [\"-1\",\"-1\",\"-1\"]\nlower = \"2\"\nupper = \"4/2\"\n")
        close(io)
        @test prove(;graph_witness(path)...).source == p.source
        write(path, replace(read(path,String),"4/2"=>"4/0"))
        @test_throws ArgumentError graph_witness(path)
    end
end
