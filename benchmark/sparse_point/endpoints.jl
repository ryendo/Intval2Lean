# Additional check of every input and output in Lean, including implicit zeros.
# Write precisely the source used by verify(p; expected=(a,a,c)).
include("generate.jl")

function bind_case(work,key)
    a = matrix(joinpath(work,"inputs","$key.mtx"),SOURCES[key])
    c = sparse_product_candidate(a,a)
    p = product_proof(a,a,c;name="Study",backend=:sparse_point)
    baseline = joinpath(work,"study",key)
    @assert p.source == read(joinpath(baseline,"Case.lean"),String)
    # Build the reference lists from independently computed rational values.
    ref = reference(a)
    @assert ref == c
    audit = Intval2Lean.check_endpoints(p,(a,a,ref))
    @assert audit.source == Intval2Lean.check_endpoints(p,(a,a,c)).source
    @assert occursin("theorem endpoints ",audit.source)
    dir = joinpath(work,"study",key*"-endpoints")
    ispath(dir) && error("already exists: $dir")
    mkpath(dir)
    src = write_lean(joinpath(dir,"Case.lean"),audit;audit=true)
    raw = read(src)
    info = Dict("key"=>key,"status"=>"ok","backend"=>"sparse_point+expected",
        "julia"=>string(VERSION),"n"=>size(a,1),"input_sha256"=>SOURCES[key],
        "A"=>digest(a),"B"=>digest(a),"C"=>digest(ref),"source_B"=>length(raw),
        "source_sha256"=>bytes2hex(sha256(raw)),"parent_sha256"=>bytes2hex(sha256(p.source)))
    open(joinpath(dir,"generation.toml"),"w") do io
        TOML.print(io,info;sorted=true)
    end
    println(key," checked against independent rational proposal, ",length(raw)," bytes")
end

if abspath(PROGRAM_FILE) == (@__FILE__)
    length(ARGS) >= 2 || error("expected WORK followed by matrix names")
    for key in ARGS[2:end]
        bind_case(abspath(ARGS[1]),key)
    end
end
