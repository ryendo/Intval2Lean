#!/usr/bin/env julia
using Intval2Lean

const usage = """
Usage: julia --project=. bin/intval2lean.jl <command>
  operations                         List supported operation names
  inspect CLAIM.toml                 Show the operation, checker and certificate size
  emit CLAIM.toml PROOF.lean         Write the named theorem and proof
  check CLAIM.toml [PROOF.lean]      Check the theorem and optionally save it after success
  replay PROOF.lean CLAIM.toml       Require the exact proof of the supplied claim
Use - for CLAIM.toml to read a claim from standard input.
"""
function main(args)
    if isempty(args) || args[1] in ("-h","--help","help")
        print(usage)
        return 0
    end
    cmd=args[1]
    if cmd=="operations" && length(args)==1
        println(join(operations(), " "))
    elseif cmd=="replay" && length(args)==3
        replay(args[2],read_claim(args[3]=="-" ? stdin : args[3]))
    elseif (cmd=="emit" && length(args)==3) || (cmd=="check" && length(args) in (2,3)) ||
           (cmd=="inspect" && length(args)==2)
        proof=args[2]=="-" ? read_claim(stdin) : read_claim(args[2])
        if cmd=="inspect"
            if proof.operation===:minimal_eigen
                r=proof.result
                println("side = ",r.side,"\nthreshold = ",r.threshold,"\nretained = ",r.retained)
            end
            for (k,v) in pairs(proof_info(proof))
                println(k," = ",v)
            end
        elseif cmd=="emit"
            write_lean(args[3],proof)
        else
            verify(proof)
            length(args)==3 && write_lean(args[3],proof)
        end
    else
        print(stderr,usage)
        return 2
    end
    0
end
exit(try
    main(ARGS)
catch e
    showerror(stderr,e)
    println(stderr)
    1
end)
