using Test, Intval2Lean
using IntervalArithmetic: interval

@testset "directed witnesses preserve the original numerical bounds" begin
    A = [(1//3,5//6) (-1//3,1//9); (1//5,7//8) (61//63,511//512)]
    B = [(-2//3,1//7) (0//1,1//101); (-8//9,11//12) (22//23,7//6)]
    C = [(-11//7,29//12) (-11//7,14//9); (-45//21,17//13) (-37//19,72//29)]
    function literal_checks(name,matrices)
        io = IOBuffer()
        println(io,"namespace Intval2Lean.Generated.Case_",name)
        for (key,M) in zip(("inputA","inputB","output"),matrices), ix in CartesianIndices(M)
            i,j = Tuple(ix)
            println(io,"example : ($key ",i-1," ",j-1," : Box) = ",
                    Intval2Lean.lit(Intval2Lean.asbounds(M[ix]))," := by decide +kernel")
        end
        println(io,"end Intval2Lean.Generated.Case_",name)
        String(take!(io))
    end
    p = Intval2Lean.directed_grid_product(A,B,C;bits=6,name="RationalGrid")
    @test p.result == Intval2Lean.asbounds.(C)
    @test verify(with_checks(p,literal_checks("RationalGrid",(A,B,C));outside=true))

    L = [interval(-0.3123,0.151) interval(-0.0,0.25); interval(-0.74,-0.31) interval(0.25,0.7)]
    R = [interval(-0.81,-0.53) interval(-0.25,0.1); interval(0.61,0.72) interval(-0.32,-0.2)]
    answer = L*R
    # The narrow C at high grid precision includes all outward-rounded witness products.
    p = Intval2Lean.directed_grid_product(L,R,answer;bits=64,name="FloatGrid")
    @test p.result == Intval2Lean.asbounds.(answer)
    @test verify(with_checks(p,literal_checks("FloatGrid",(L,R,answer));outside=true))

    # Exercise fractional binary64 fields on both sides of zero and zero-width payloads.
    wide = map(x->Intval2Lean.Bounds(x.lo-1,x.hi+1),Intval2Lean.asbounds.(answer))
    mktempdir() do tmp
        bundle = Intval2Lean.write_directed_grid_product(joinpath(tmp,"proof"),L,R,wide;
                     bits=10,name="StreamGrid",rows_per_module=2,gap_rows=1)
        root = joinpath(bundle.directory,last(bundle.modules)*".lean")
        open(io->print(io,literal_checks("StreamGrid",(L,R,wide))),root,"a")
        @test verify(bundle)
    end
    # Check the exact serializer fallback for a fraction with a 1074-bit
    # denominator. The kernel need not expand this literal to prove containment.
    a = fill(interval(-nextfloat(0.0),nextfloat(0.0)),1,1)
    id = fill(1,1,1)
    c = fill((-1,1),1,1)
    p = Intval2Lean.directed_grid_product(a,id,c;bits=12,name="TinyGrid")
    grid = Intval2Lean.DirectedGridMatrix(a,big(1)<<12,false)
    gaps = Intval2Lean.grid_gaps(grid)
    d = gaps.digits
    l = parse(BigInt,SubString(gaps.payload,1,d);base=16)//gaps.denominator
    h = parse(BigInt,SubString(gaps.payload,d+1,2d);base=16)//gaps.denominator
    @test Intval2Lean.Bounds(grid[1,1].lo+l,grid[1,1].hi-h) == Intval2Lean.asbounds(a[1,1])
    @test verify(p)

    @test_throws ProofWitnessUnavailable Intval2Lean.directed_grid_product(id,id,fill(1//3,1,1);bits=6)
    bad = Intval2Lean.directed_grid_product(id,id,fill((0,1//2),1,1);bits=6)
    @test_throws ProcessFailedException verify(bad)
end
