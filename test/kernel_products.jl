using Test, Intval2Lean

@testset "packed kernel transfer and exact endpoint binding" begin
    a = [(-1//3,2//3) (1,2) (-3,-2) (0,0); (3,3) (-2,1) (-1,0) (1,4)]
    b = [(1,3) (-1,1); (-1,2) (0,0); (2,4) (-2,-1); (1,2) (-3,0)]
    c = fill((-40,40),2,2)
    variants = (:packed,:kernel,:biased,:hybrid,:derived,:structural)
    proofs = Formalization[product_proof(a,b,c;name="Transfer",backend) for backend in variants]
    for arithmetic in (:signed,:kernel,:natural,:natural_kernel,:fused,:residue,:zero_channel)
        push!(proofs,product_proof(a,b,c;name="Transfer",backend=:convolution,
                                  bits=10,block_size=4,arithmetic))
    end
    @test all(p->p.result==Intval2Lean.asbounds.(c),proofs)
    checked = Formalization[Intval2Lean.check_endpoints(p,(a,b,c)) for p in proofs]
    # A change of encoding need not give definitionally equal matrices.
    # Prove equality of each matrix before transporting both result types.
    mktempdir() do d
        file = write_lean(joinpath(d,"Compare.lean"),checked;audit=true)
        open(file,"a") do io
            println(io,"namespace Intval2Lean\nset_option maxHeartbeats 4000000")
            for i in 2:length(checked)
                for (x,y) in ((1,i),(i,1))
                    lhs,rhs = ("Batch$j.Case_Transfer" for j in (x,y))
                    println(io,"theorem transfer$(x)_$y : type_of% $lhs.result := by")
                    for key in ("inputA","inputB","output")
                        println(io,"  have h$key : $lhs.$key = $rhs.$key := by")
                        println(io,"    funext i j; fin_cases i <;> fin_cases j <;> decide +kernel")
                    end
                    println(io,"  rw [hinputA,hinputB,houtput]\n  exact $rhs.result")
                    println(io,"#intval2lean_check transfer$(x)_$y")
                end
            end
            println(io,"end Intval2Lean")
        end
        write(file,"import Mathlib.Tactic.FinCases\n"*read(file,String))
        @test success(`lake env lean -DwarningAsError=true $file`)
    end
    for backend in variants[2:end]
        tight = product_proof(a,b,zeros(Int,2,2);backend)
        @test_throws ProcessFailedException verify(tight)
    end
    function reject(p,substitution)
        src = replace(p.source,substitution;count=1)
        @test src != p.source
        @test_throws ProcessFailedException verify(Formalization(:mul,p.result,src))
    end
    reject(proofs[2],r"(unpack 2 [0-9]+ 0x[0-9a-f]+ )0x[0-9a-f]+"=>s"\g<1>0x0")
    reject(proofs[4],r"\(-0x[0-9a-f]+\)"=>"0x1")
    reject(proofs[6],r"(Bulk.Layout cfg cfg.d := ⟨)[0-9]+"=>s"\g<1>9999")
    reject(proofs[6],r"(Kernel.input 4 [0-9]+ 0x[0-9a-f]+ cfg.a )0x[0-9a-f]+"=>s"\g<1>0xffffffffffffffffffffffff")
    for p in proofs[7:10]
        reject(p,"(z1 .mid)"=>"((z1 .mid)+1)")
    end
    for p in (proofs[10], last(proofs))
        reject(p,r"(hex_payload% [0-9]+ \x22)[0-9a-f]"=>s"\g<1>")
    end
    other = copy(c)
    other[1,1] = (-41,40)
    @test_throws ProcessFailedException verify(proofs[6];expected=(a,b,other))
    @test_throws ProcessFailedException verify(proofs[10];expected=(a,b,other))
    @test_throws ProcessFailedException verify(last(proofs);expected=(a,b,other))
    @test_throws ProofWitnessUnavailable product_proof(a,b,zeros(Int,2,2);backend=:convolution)
    @test_throws ArgumentError product_proof(a,b,c;backend=:convolution,block_size=3)
end

@testset "single-file planner preserves the submitted boxes" begin
    for n in (16,32,64,128)
        a = fill((-1.0,1.0),n,n)
        a[1,1] = (-0.1,1.0)
        b = fill((-1.0,1.0),n,n)
        c = fill((-2n,2n),n,n)
        backend = n==16 ? :packed : :convolution
        @test product_plan(a,b,c).interval_backend == backend
        auto = product_proof(a,b,c;name="Plan")
        forced = n==16 ? product_proof(a,b,c;backend,name="Plan") :
                 product_proof(a,b,c;backend,arithmetic=:residue,name="Plan")
        @test auto.source == forced.source
        @test auto.result == Intval2Lean.asbounds.(c)
        if n==128
            tight = fill((-n,n),n,n)
            @test_throws ProofWitnessUnavailable product_proof(a,b,tight;backend=:convolution)
            @test product_proof(a,b,tight).source == product_proof(a,b,tight;backend=:structural).source
        end
    end
end
