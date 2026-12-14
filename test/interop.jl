@testset "portable interval endpoints" begin
    decode = Intval2Lean.literal_endpoint
    @test decode("f64:3fb999999999999a") == big(3602879701896397)//big(36028797018963968)
    @test decode("f64:8000000000000000") == decode("f64:0000000000000000") == 0
    @test decode("f64:0000000000000001") == 1//(big(1)<<1074)
    @test decode("f64:7FEFFFFFFFFFFFFF") == Rational{BigInt}(floatmax(Float64))
    @test decode("-5/33") == -5//33
    for bad in ("f64:7ff0000000000000", "f64:fff0000000000000", "f64:7ff8000000000001",
                "f64:garbage", "f64:3fb999999999999", "f64:03fb999999999999a", 0.1)
        @test_throws ArgumentError decode(bad)
    end
    @test_throws ArgumentError Intval2Lean.literal_box(["f64:0000000000000001", 0])

    # Pin the statement and proof to the exact dyadic value supplied by the producer.
    claim(answer) = """
    operation = "mul"
    name = "ExactTenth"
    [A]
    format = "dense"
    values = [["f64:3fb999999999999a"]]
    [B]
    format = "dense"
    values = [[1]]
    [result]
    format = "dense"
    values = [["$answer"]]
    """
    external = read_claim(IOBuffer(claim("f64:3fb999999999999a")))
    native = product_proof(fill((0.1,0.1),1,1), fill(1,1,1), fill(0.1,1,1); name="ExactTenth")
    @test external.source == native.source
    @test verify(external)
    # The decimal rational 1/10 is strictly smaller than this binary64 value.
    @test_throws ProcessFailedException verify(read_claim(IOBuffer(claim("1/10"))))
end
