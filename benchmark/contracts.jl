# Compare the actual theorem types produced by two versions on the same fixtures.
# Each file can still be compiled independently with the current pinned Mathlib.
function emitted_theorems(source)
    scopes, names = String[], String[]
    for line in eachsplit(source,'\n')
        if startswith(line,"namespace ")
            push!(scopes,strip(chopprefix(line,"namespace ")))
        elseif startswith(line,"end ")
            pop!(scopes)==strip(chopprefix(line,"end ")) || error("unmatched generated namespace")
        elseif startswith(line,"theorem ")
            leaf = match(r"^theorem ([A-Za-z][A-Za-z0-9_'.]*)(?=\s|:|\()",line)
            isnothing(leaf) && error("unrecognized theorem declaration: $line")
            push!(names,join([scopes[2:end]; only(leaf.captures)],'.'))
        end
    end
    isempty(scopes) && "result" in names || error("incomplete generated certificate")
    sort(names)
end

function compare_contracts(old,new,out;groups_to_check=nothing)
    mkpath(out)
    inputs(dir) = readlines(joinpath(dir,"operations","inputs.tsv"))[2:end]
    before, after = inputs(old),inputs(new)
    # New operation IDs have no reference type. Compare every pre-existing
    # operation with its original ordered fixtures, including their filenames.
    operation(line) = split(line,'\t')[2]
    original = Set(operation.(before))
    filter!(line -> operation(line) in original, after)
    before==after || error("different fixture lists for existing operations")
    groups = Dict{String,Vector{String}}()
    for line in after
        group,_,file,_ = split(line,'\t')
        push!(get!(Vector{String},groups,group),file)
    end
    for (group,files) in groups
        isnothing(groups_to_check) || group in groups_to_check || continue
        imports = String[]
        body = IOBuffer()
        total = 0
        for (i,file) in enumerate(files)
            refs = String[]
            names = Vector{String}[]
            for (label,dir) in (("Before",old),("After",new))
                src = read(joinpath(dir,"operations",file),String)
                matchcase = match(r"(?m)^namespace (Intval2Lean\.Generated\.Case_[A-Za-z0-9_]+)",src)
                isnothing(matchcase) && error("missing case namespace")
                head = src[1:prevind(src,matchcase.offset)]
                append!(imports,filter(!isempty,split(strip(head),'\n')))
                original = only(matchcase.captures)
                renamed = "Intval2Lean.Contract$(i).$(label)."*last(split(original,'.'))
                print(body,replace(src[matchcase.offset:end],original=>renamed),'\n')
                push!(refs,renamed)
                push!(names,emitted_theorems(src))
            end
            names[1]==filter(!=("differentiable"),names[2]) || names[1]==names[2] || error("different exported theorems in $file")
            a,b = refs
            for key in names[1]
                println(body,"#intval2lean_check $a.$key\n#intval2lean_check $b.$key")
                println(body,"example : type_of% $a.$key := $b.$key\nexample : type_of% $b.$key := $a.$key")
            end
            total += length(names[1])
        end
        source = joinpath(out,group*".lean")
        open(source,"w") do io
            foreach(x->println(io,x),unique(imports))
            write(io,take!(body))
        end
        run(`lake env lean -DwarningAsError=true $source`)
        println("matched ",group," ",length(files)," fixtures, ",total," theorem types in both directions")
    end
end
if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS)==3 || error("usage: contracts.jl REFERENCE_FIXTURES CURRENT_FIXTURES OUTPUT")
    compare_contracts(ARGS...)
end
