using Test, Intval2Lean

@testset "column covers and exact reconstruction" begin
    build(x,y,z;kw...) = product_proof(x,y,z;backend=:envelope,kw...)
    a = [1 -2 3; 2 1 -1]
    v = [1 -3; 2 4; -3 5]
    s = [1,1,2,3,4]
    b = [v[k,mod1(j,2)]*s[j] for k in 1:3,j in 1:5]
    c = a*b
    @test_throws ProofWitnessUnavailable build(a,b,c;scales=s,fallback=false)
    f = build(a,b,c;scales=s,groups=2,fallback=false)
    @test verify(f;expected=(a,b,c))
    @test f.result == Intval2Lean.asbounds.(c)
    @test !occursin("ColumnCover",build(a,b,c;scales=s).source)
    @test verify(build(a,b,c;scales=s);expected=(a,b,c))
    @test_throws ArgumentError build(a,b,c;groups=0)
    @test_throws ArgumentError build(a,b,c;scales=[0,1,1,1,1])
    @test_throws ArgumentError build(a,b,c;scales=[1,2])
    @test_throws ArgumentError build(a,b,c;rows_per_check=0)
    @test_throws DimensionMismatch build(a,b,c[:,1:2])
    u = fill(1,1,1)
    y = [(1,4) (3,7) (4,12)]
    z = [(1,4) (0,11) (3,13)]
    q = build(u,y,z;scales=[1,2,3],fallback=false)
    @test occursin("ColumnCover.pairs",q.source)
    @test verify(q;expected=(u,y,z))
    @test_throws ProcessFailedException verify(q;expected=(u,y,[(1,4) (0,11) (3,11)]))
    @test_throws ProcessFailedException verify(q;expected=(u,[(1,4) (3,6) (4,12)],z))
    @test_throws ProcessFailedException verify(q;expected=(2u,y,z))
    @test verify(build(u,y,z;scales=[1,2,3],compact=false,fallback=false);expected=(u,y,z))
    # Fractional corrections on top of the integer cover, including C.
    x = fill(1//3,1,1)
    yy = [(1//2,2//3) (2//3,1//1)]
    zz = [(-1//3,3//2) (-19//2,11//3)]
    @test verify(build(x,yy,zz;fallback=false);expected=(x,yy,zz))
    cross = fill((-1,1),1,1)
    @test verify(build(cross,cross,cross);expected=(cross,cross,cross))
    @test_throws ProofWitnessUnavailable build(u,u,zero(u);fallback=false)
    @test_throws ProcessFailedException verify(build(u,u,zero(u)))
    # Even a well-formed edit to the thin product must be checked.
    bad = replace(q.source,r"(  \(\(0x\w+, 0x\w+\), \(0x\w+, )0x\w+"=>s"\g<1>0x0";count=1)
    @test bad != q.source
    @test_throws ProcessFailedException verify(Formalization(:mul,q.result,bad))
end

@testset "compact source words on rectangular matrices" begin
    a = [1 -3 4 7 8; -2 3 5 6 4; 2 4 7 6 -1]
    b = [3 4; 1 7; 6 -2; 4 3; 0 1]
    c = a*b
    for arithmetic in (:fused,:residue,:zero_channel)
        z = product_proof(a,b,c;backend=:convolution,bits=0,block_size=5,
                          compact_rows=true,arithmetic,rows_per_check=2)
        @test occursin("row_words%",z.source)
        @test verify(z;expected=(a,b,c))
    end
    z = product_proof(a,b,c;backend=:envelope,groups=2,compact_rows=true,fallback=false)
    @test verify(z;expected=(a,b,c))
    @test_throws ArgumentError product_proof(a,b,c;backend=:convolution,compact_rows=true)
    broken = replace(z.source,r"(row_words% [^\n]+\[\n  )0x\w+, "=>s"\g<1>";count=1)
    @test broken != z.source
    @test_throws ProcessFailedException verify(Formalization(:mul,z.result,broken))
end
