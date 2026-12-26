const VALUE_KEYS=Dict("dense"=>"values","diagonal"=>"values","vector"=>"values","ranges"=>"values",
    "uniform"=>"rows cols value","tiled"=>"tile row_copies col_copies","sparse"=>"rows cols entries",
    "background"=>"rows cols entries default","interval"=>"value","boolean"=>"value","empty"=>"",
    "complex"=>"real imag","symmetric_tridiagonal"=>"diagonal offdiagonal")
function checkkeys(d,path,required,optional,strict)
    d isa AbstractDict || throw(ArgumentError("$path must be a table"))
    for k in required
        haskey(d,k) || throw(ArgumentError("missing $path.$k"))
    end
    for k in setdiff(keys(d),required,optional)
        strict && throw(ArgumentError("unexpected field $path.$k"))
        @warn "ignoring unexpected field $path.$k"
        delete!(d,k)
    end
end
isint(x)=x isa Integer && !(x isa Bool)
function checkvalue(t,path,strict)
    t isa AbstractDict || throw(ArgumentError("$path must be a table"))
    fmt=get(t,"format",nothing)
    haskey(VALUE_KEYS,fmt) || throw(ArgumentError("invalid $path.format"))
    checkkeys(t,path,["format";split(VALUE_KEYS[fmt])],[],strict)
    for k in ("rows","cols","row_copies","col_copies")
        !haskey(t,k) || isint(t[k]) && t[k]>0 || throw(ArgumentError("$path.$k must be a positive integer"))
    end
    for k in ("diagonal","offdiagonal","entries","values")
        !haskey(t,k) || t[k] isa AbstractVector || throw(ArgumentError("$path.$k must be an array"))
    end
    for (i,e) in enumerate(get(t,"entries",[]))
        e isa AbstractVector && length(e)==3 && isint(e[1]) && isint(e[2]) ||
            throw(ArgumentError("$path.entries[$i] must be a coordinate triple"))
    end
    fmt=="dense" && !all(x->x isa AbstractVector,t["values"]) && throw(ArgumentError("$path.values needs rows"))
    fmt=="tiled" && checkvalue(t["tile"],"$path.tile",strict)
end

function validate_claim!(d,strict)
    get(d,"operation",nothing) isa String || throw(ArgumentError("missing or invalid claim.operation"))
    op=Symbol(d["operation"])
    op in operations() || throw(ArgumentError("unknown operation $op"))
    required=["operation","result"]; optional=["name"]
    if op in (:expression,:derivative,:gradient,:jacobian,:root,:integral)
        push!(required,op===:jacobian ? "formulas" : "formula")
        op in (:root,:integral) ? push!(optional,"variable") : push!(required,"domain")
        op===:integral ? (push!(required,"A"); push!(optional,"partitions")) : push!(optional,"depth")
        op===:derivative && push!(optional,"wrt")
        op in (:gradient,:jacobian) && push!(optional,"components")
    else
        push!(required,"A")
        base=get(BOX_ALIASES,op,op)
        if op in (:add,:sub,:mul,:rdiv,:div,:dot,:outer,:matvec,:solve,:cond,:scale,:polynomial) ||
           haskey(SIMPLE_BINARY,op) || base in (:infsup,:midrad,:hull,:intersection,:distance,BOX_RELATIONS...)
            push!(required,"B")
        end
        typ=get(d,"A",nothing)
        if op in LEGACY_MATRIX_OPS && typ isa AbstractDict && !(get(typ,"format",nothing) in ("interval","complex","vector"))
            push!(optional,"backend")
        end
        op===:minimal_eigen && append!(required,["prior","side"])
        op===:eigenindex && (push!(required,"index");append!(optional,["B","method"]))
        op in (:rdiv,:inverse,:solve,:cond) && push!(optional,"certificate")
        op in (:norm,:opnorm,:cond) && push!(optional,"p")
        op===:opnorm && push!(optional,"direction")
        op===:cond && append!(required,["normA","normInv"])
        op===:det && push!(optional,"method")
        op===:pd && push!(required,"margin")
        op===:power && push!(required,"power")
        (haskey(ELEMENTARY,op) || haskey(INVERSE_FUNCS,op)) && push!(optional,"depth")
    end
    checkkeys(d,"claim",required,optional,strict)
    for key in ("name","backend","method","side","variable","wrt","formula")
        !haskey(d,key) || d[key] isa AbstractString || throw(ArgumentError("claim.$key needs a string"))
    end
    for key in ("power","index","depth","partitions")
        !haskey(d,key) || isint(d[key]) || throw(ArgumentError("claim.$key needs an integer"))
    end
    for key in ("A","B","result")
        haskey(d,key) && checkvalue(d[key],key,strict)
    end
    if op===:minimal_eigen
        checkvalue(d["prior"],"prior",strict)
        d["prior"]["format"]=="vector" || throw(ArgumentError("prior must use vector format"))
        d["result"]["format"]=="interval" || throw(ArgumentError("expected a point interval as result"))
        d["A"]["format"] in ("dense","sparse","diagonal","symmetric_tridiagonal") ||
            throw(ArgumentError("expected a real symmetric matrix"))
    end
    if haskey(d,"domain")
        domain=d["domain"]
        checkkeys(domain,"domain",["variables","bounds"],[],strict)
        domain["variables"] isa AbstractVector && all(x->x isa String,domain["variables"]) ||
            throw(ArgumentError("domain.variables needs an array of names"))
        domain["bounds"] isa AbstractVector || throw(ArgumentError("domain.bounds needs an array"))
    end
    if haskey(d,"formulas")
        d["formulas"] isa AbstractVector && all(x->x isa String,d["formulas"]) ||
            throw(ArgumentError("claim.formulas needs an array of strings"))
    end
    if haskey(d,"certificate")
        c=d["certificate"]
        checkkeys(c,"certificate",["preconditioner","center","radius"],[],strict)
        for k in ("preconditioner","center")
            checkvalue(c[k],"certificate.$k",strict)
        end
    end
    get(d,"components",true) isa Bool || throw(ArgumentError("claim.components needs a Boolean"))
    get(d,"p",0) isa Bool && throw(ArgumentError("claim.p cannot be Boolean"))
end
