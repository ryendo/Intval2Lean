"""A scoped Lean worker. Each request starts from the same checked imports and
an empty set of local certificate declarations. Use with_verifier to manage its lifetime."""
mutable struct VerificationSession
    directory::String
    project::String
    lake::String
    imports::String
    worker::Union{Nothing,Base.Process}
    lock::ReentrantLock
    closed::Bool
end

function stop_worker!(s)
    p = s.worker
    isnothing(p) && return
    s.worker = nothing
    # EOF ends the worker even if the previous verification failed.
    close(p.in)
    try
        wait(p)
    finally
        close(p.out)
    end
end

"""Reuse Lean imports for consecutive certificates with the same import header.
The do-block closes its process and temporary files, including after an exception."""
function with_verifier(f; lake="lake",project=dirname(@__DIR__))
    mktempdir() do d
        s = VerificationSession(d,abspath(project),lake,"",nothing,ReentrantLock(),false)
        try
            f(s)
        finally
            lock(s.lock) do
                s.closed = true
                stop_worker!(s)
            end
        end
    end
end

function session_check(s,p)
    lock(s.lock) do
        s.closed && throw(ArgumentError("verification session has closed"))
        path = joinpath(s.directory,"Certificate.lean")
        write_lean(path,p;audit=true)
        source = read(path,String)
        start = findfirst(r"(?m)^namespace (Intval2Lean\.(?:Generated|Batch[0-9]+)\.Case_[A-Za-z][A-Za-z0-9_]*)\s*$",source)
        isnothing(start) && throw(ArgumentError("expected a generated certificate namespace"))
        imports = strip(SubString(source,1,first(start)-1))
        all(l -> isempty(l) || occursin(r"^import [A-Za-z0-9_.]+$",l),split(imports,'\n')) ||
            throw(ArgumentError("invalid certificate import header"))
        if isnothing(s.worker) || imports != s.imports
            stop_worker!(s)
            write(joinpath(s.directory,"Imports.lean"),imports,"\n")
            worker = joinpath(s.directory,"Worker.lean")
            write(worker,imports,"\nimport Intval2Lean.Session\n#intval2lean_session\ndef main := Intval2Lean.Session.run\n")
            cmd = `$(s.lake) env lean -DwarningAsError=true --run $worker $(s.directory)`
            s.worker = open(Cmd(cmd;dir=s.project),"r+")
            s.imports = imports
        end
        w = s.worker
        println(w,"check")
        flush(w)
        response = readline(w)
        response=="accepted" && return require_bound(p)
        response=="rejected" && error("Lean rejected the certificate")
        stop_worker!(s)
        error("Lean verification worker exited without a verdict: $response")
    end
end

verify(s::VerificationSession,p::Formalization;expected=nothing)=session_check(s,isnothing(expected) ? p : check_endpoints(p,expected))

"""Group proofs by imports, respecting both batch and source-size limits.
When Lean rejects a batch isolate an offending original index by bisection."""
function verify(s::VerificationSession,ps::AbstractVector{<:Formalization};batch_size=16,max_bytes=8<<20,merge_imports=false)
    batch_size>0 && max_bytes>0 && !isempty(ps) || throw(ArgumentError("empty request or invalid batch limits"))
    header(i)=first(split(ps[i].source,"namespace Intval2Lean.Generated.";limit=2))
    ids=sort(collect(eachindex(ps));by=header)
    function check(group)
        try
            session_check(s,ps[group])
        catch err
            err isa ErrorException && occursin("Lean rejected",err.msg) || rethrow()
            length(group)==1 && error("Lean rejected certificate at index $(only(group))")
            k=length(group)÷2
            check(group[1:k]); check(group[k+1:end])
            rethrow()
        end
    end
    pending=Int[]; bytes=0
    for i in ids
        b=sizeof(ps[i].source)
        if !isempty(pending) && (length(pending)>=batch_size || bytes+b>max_bytes ||
                (!merge_imports && header(i)!=header(first(pending))))
            check(pending); empty!(pending); bytes=0
        end
        push!(pending,i); bytes+=b
    end
    check(pending)
    true
end
