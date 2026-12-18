using Intval2Lean, Test

@testset "fused convolution, row boundaries and exact fallback" begin
    a = [1 2; 3 4; -5 6; 7 -8; 9 10]
    b = [2 1 0; -3 1 1]
    c = a*b
    make(x,y,z;kw...) = product_proof(x,y,z;backend=:convolution,kw...)
    proofs = Formalization[]
    for arithmetic in (:fused,:residue,:zero_channel), block_size in (1,2)
        p = make(a,b,c;arithmetic,block_size,rows_per_check=2,bits=2)
        @test occursin("private def rows3 : Rows 1 ",p.source)
        @test p.result == Intval2Lean.asbounds.(c)
        push!(proofs,Intval2Lean.check_endpoints(p,(a,b,c)))
    end
    @test verify(proofs)
    @test_throws ArgumentError make(a,b,c;arithmetic=:kernel,rows_per_check=2)
    @test_throws ArgumentError make(a,b,c;arithmetic=:residue,rows_per_check=0)
    @test_throws ArgumentError make(a,b,c;arithmetic=:residue,block_size=3)

    cross = fill((-1,1),1,1)
    @test_throws ProofWitnessUnavailable make(cross,cross,cross;arithmetic=:residue)
    exact = product_proof(cross,cross,cross;backend=:adaptive)
    @test exact.source == product_proof(cross,cross,cross;name="Product",backend=:structural).source
    @test verify(exact;expected=(cross,cross,cross))
    @test_throws ArgumentError product_proof(a,b,c;backend=:adaptive,block_size=0)
    @test_throws ArgumentError product_proof(a,b,c;backend=:adaptive,grids=(-1,))

    # At ten bits the output contains no grid point. The second grid is exact.
    q = fill(1//4096,1,1)
    p = product_proof(q,q,q.*q;backend=:adaptive,grids=(10,12))
    @test occursin("Coarse",p.source)
    @test verify(p;expected=(q,q,q.*q))

    # The first edit changes C from [0,2] to [0,0]. The second makes an
    # operand word exceed its declared length. Both must fail inside Lean.
    unit = fill(1,1,1)
    wide = fill((0,2),1,1)
    p = make(unit,unit,wide;arithmetic=:residue)
    @test verify(p;expected=(unit,unit,wide))
    @test_throws ProcessFailedException verify(p;expected=(unit,unit,fill((0,3),1,1)))
    mktempdir() do d
        edits = (r"(  \(\(0x\w+, 0x\w+\), \(0x\w+, )0x\w+"=>s"\g<1>0x0",
                 r"(private def rightWords[^\n]*\n  \()0x\w+"=>s"\g<1>0xffffffffffffffffffffffffffffffff")
        for (i,edit) in enumerate(edits)
            bad = replace(p.source,edit;count=1)
            @test bad != p.source
            path = joinpath(d,"Wrong$i.lean")
            write(path,bad)
            out = IOBuffer()
            proc = run(pipeline(ignorestatus(`lake env lean -DwarningAsError=true $path`),stdout=out,stderr=out))
            @test !success(proc)
            @test occursin("decide",String(take!(out)))
        end
        path = joinpath(d,"Words.lean")
        open(path,"w") do io
            println(io,"import Intval2Lean.HexWord")
            for n in (1,127,128,511,512,513,1024,1025,4097)
                token = "0x1" * "0"^(n-1) * "a"
                println(io,"example : (packed_nat% $token) = ($token : Nat) := rfl")
            end
        end
        @test success(`lake env lean -DwarningAsError=true $path`)
        write(path,"import Intval2Lean.HexWord\ndef broken := packed_nat% 0xa_b\n")
        @test !success(pipeline(`lake env lean $path`,stdout=devnull,stderr=devnull))
    end
end
