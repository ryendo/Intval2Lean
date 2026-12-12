# Compare original, isolated certificate files with single-call and warm import replay.
using Intval2Lean, Printf
function session_inputs(fixtures)
    paths = joinpath(fixtures,"operations")
    map(readlines(joinpath(paths,"inputs.tsv"))[2:end]) do line
        group,op,file,input = split(line,'\t')
        src = read(joinpath(paths,file),String)
        head = first(split(src,"namespace Intval2Lean.Generated.Case_";limit=2))
        (;group,op,file,input,head,proof=Intval2Lean.generated(Symbol(op),nothing,src))
    end
end

function time_session(fixtures,out)
    items = session_inputs(fixtures)
    sort!(items;by=x->x.head,alg=Base.Sort.MergeSort)
    open(out,"w") do io
        println(io,"group\toperation\tfile\tinput\tsource_bytes\tworker\tcold_s\tsession_s")
        with_verifier() do session
            old = nothing
            for x in items
                cold = @elapsed verify(x.proof)
                warm = @elapsed verify(session,x.proof)
                tag = old==x.head ? "reused" : "started"
                old = x.head
                @printf(io,"%s\t%s\t%s\t%s\t%d\t%s\t%.4f\t%.4f\n",
                        x.group,x.op,x.file,x.input,sizeof(x.proof.source),tag,cold,warm)
                flush(io)
            end
        end
    end
end

function time_batches(fixtures,out)
    items = session_inputs(fixtures)
    open(out,"w") do io
        println(io,"group\tcertificates\tseconds")
        for group in [unique([x.group for x in items]); "all"]
            proofs = [x.proof for x in items if group=="all" || x.group==group]
            mktempdir() do d
                src = write_lean(joinpath(d,"Batch.lean"),proofs)
                t = @elapsed run(`lake env lean -DwarningAsError=true $src`)
                @printf(io,"%s\t%d\t%.4f\n",group,length(proofs),t)
                flush(io)
            end
        end
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    if length(ARGS)==3 && ARGS[3]=="--batch"
        time_batches(ARGS[1],ARGS[2])
    else
        length(ARGS)==2 || error("usage: session.jl FIXTURE_DIRECTORY OUTPUT_TSV [--batch]")
        time_session(ARGS...)
    end
end
