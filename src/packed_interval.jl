# Endpoints are read twice. The first pass chooses exact integer grids and digit
# bounds. The second writes one literal per endpoint row, without storing a cube
# of scalar products. The submitted enclosure is never widened.
packed_endpoints(x::Integer) = (x,x)
packed_endpoints(x::Tuple{Integer,Integer}) = x
function packed_endpoints(x)
    b = asbounds(x)
    b.lo, b.hi
end

function packed_grid(A)
    scale, magnitude = big(1), zero(Q)
    for entry in A
        l, h = packed_endpoints(entry)
        l <= h || throw(ArgumentError("unordered interval endpoints"))
        scale = lcm(scale, denominator(l), denominator(h))
        magnitude = max(magnitude, -Q(l), Q(h))
    end
    scale, magnitude
end

function packed_grid(A::AbstractMatrix{T}) where {T<:Union{Integer,Tuple{Integer,Integer}}}
    lmin, hmax = packed_endpoints(first(A))
    for v in A
        l, h = packed_endpoints(v)
        l <= h || throw(ArgumentError("unordered interval endpoints"))
        lmin, hmax = min(lmin,l), max(hmax,h)
    end
    big(1), max(-big(lmin),big(hmax))
end

function scaled_endpoints(A,i,j,scale)
    l,h = packed_endpoints(A[i,j])
    numerator(l)*div(scale,denominator(l)),numerator(h)*div(scale,denominator(h))
end

# The source literal uses narrow unsigned fields, with the cap as an offset.
# Hex concatenation avoids repeatedly shifting an ever-growing accumulator.
function endpoint_row(A, i, scale, cap, digits, score_digits, profile)
    lo, hi = IOBuffer(), IOBuffer()
    slo, shi = IOBuffer(), IOBuffer()
    nlo, nhi = IOBuffer(), IOBuffer()
    for j in reverse(axes(A,2))
        l, h = scaled_endpoints(A,i,j,scale)
        for (v, buf, wide, neg) in ((l,lo,slo,nlo),(h,hi,shi,nhi))
            z = v + cap
            s = string(z; base=16, pad=digits)
            print(buf,s)
            if score_digits > 0
                print(wide,lpad(s,score_digits,'0'))
                profile && print(neg,string(min(z,cap);base=16,pad=score_digits))
            end
        end
    end
    narrow = (String(take!(lo)),String(take!(hi)))
    scores = score_digits == 0 ? nothing : (parse(BigInt,String(take!(slo));base=16),
                                            parse(BigInt,String(take!(shi));base=16))
    negative = profile ? (parse(BigInt,String(take!(nlo));base=16),parse(BigInt,String(take!(nhi));base=16)) : nothing
    narrow, scores, negative
end

struct PackedOutput <: AbstractMatrix{Bounds}
    data::Vector{Tuple{String,String}}
    cols::Int
    digits::Int
    offset::BigInt
    scale::BigInt
end
Base.size(A::PackedOutput) = (length(A.data), A.cols)
function Base.getindex(A::PackedOutput,i::Int,j::Int)
    @boundscheck checkbounds(A,i,j)
    first = (A.cols-j)*A.digits + 1
    segment = first:first+A.digits-1
    l, h = map(s -> parse(BigInt,SubString(s,segment);base=16)-A.offset,A.data[i])
    Bounds(l//A.scale,h//A.scale)
end

function lean_hex(x::Integer)
    s = "0x"*string(abs(x);base=16)
    x < 0 ? "(-"*s*")" : s
end

function emit_endpoint_row(io, name, A, i, scale, cap, digits, wide, ones, ty; profile=false)
    vals, scores, negative = endpoint_row(A,i,scale,cap,digits,wide,profile)
    l,h = vals
    data = "unpack $(size(A,2)) $(4digits) $(lean_hex(cap)) 0x$l 0x$h"
    checked = "by decide +kernel"
    row = "⟨⟨$data, unpack_length ..⟩, $checked⟩"
    if scores !== nothing
        sl, sh = scores
        offset = cap*ones
        row = "⟨$row, ($(lean_hex(sl-offset)), $(lean_hex(sh-offset))), $checked⟩"
    end
    if negative !== nothing
        nl, nh = negative
        row = "⟨$row, ($(lean_hex(nl-cap*ones)), $(lean_hex(nh-cap*ones))), $checked⟩"
    end
    println(io,"private def $name : $ty := $row")
    vals
end

function packed_parameters(A,B,C)
    m,n = size(A)
    p = size(B,2)
    min(m,n,p)>0 || throw(ArgumentError("positive dimensions required"))
    Base.require_one_based_indexing(A,B,C)
    size(B,1)==n && size(C)==(m,p) || throw(DimensionMismatch("matrix product shape"))
    da, ma = packed_grid(A)
    db, mb = packed_grid(B)
    dc, mc = packed_grid(C)
    da *= div(dc,gcd(dc,da*db))  # The product grid must also contain the submitted result.
    a,d,c = numerator(ma*da), numerator(mb*db), numerator(mc*da*db)
    M = max(n*a*d,c,d)
    # A guard bit and enough payload for [-M,M] shifted to [0,2M].
    wide = cld(ndigits(2M;base=2)+1,4)
    w = 4wide-1
    base = big(1) << (w+1)
    ones = div(base^p-1,base-1)
    (;m,n,p,da,db,a,d,c,M,wide,w,ones)
end

packed_digits(cap) = cld(ndigits(2cap;base=2),4)

function emit_config(io, parameters; visibility="private ", literal=lean_hex, checked_ones="by decide +kernel")
    (;n,p,a,d,c,M,w,ones) = parameters
    println(io,"$(visibility)def cfg : Config $n $p := ⟨$w, $(lean_hex(a)), $(lean_hex(d)), $(lean_hex(c)), $(lean_hex(M)), $(literal(ones)),")
    println(io,"  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, $checked_ones⟩")
end

function emit_right(io, B, k, t)
    (;p,db,d,wide,ones) = t
    emit_endpoint_row(io,"r$k",B,k,db,d,packed_digits(d),wide,ones,"RightRow $p cfg.d cfg.base";profile=true)
end

function emit_pair(io,A,C,i,t)
    (;n,p,da,db,a,c,wide,ones) = t
    emit_endpoint_row(io,"a$i",A,i,da,a,packed_digits(a),0,ones,"InputRow $n cfg.a")
    vals = emit_endpoint_row(io,"c$i",C,i,da*db,c,packed_digits(c),wide,ones,"ScoredRow $p cfg.c cfg.base")
    println(io,"private def pair$i : CheckedRow cfg right := ⟨a$i, c$i, by decide +kernel⟩")
    vals
end

function packed_conclusion(io,da,db)
    println(io,"def inputA := leftBoxes rows $da\ndef inputB := rightBoxes right $db\ndef output := outputBoxes rows $da $db")
    println(io,"theorem inputA_valid : Valid inputA := left_valid rows $da\ntheorem inputB_valid : Valid inputB := right_valid right $db")
    println(io,"theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) :=")
    println(io,"  enclosed cfg right rows (by decide +kernel) (by decide +kernel) X Y")
end

const PACKED_HEARTBEATS = 4_000_000

function packed_header(io,name,imports,depth)
    for mod in imports
        println(io,"import ",mod)
    end
    println(io,"\nnamespace Intval2Lean.Generated.Case_$name")
    println(io,"open Intval2Lean.RadixProduct (Rows)\nopen Intval2Lean.PackedInterval")
    println(io,"set_option maxRecDepth ", max(1024, 4depth+256))
    println(io,"set_option maxHeartbeats ",PACKED_HEARTBEATS)
end

function packed_interval_product(A,B,C,name)
    t = packed_parameters(A,B,C)
    (;m,n,p,da,db,c) = t
    io = IOBuffer()
    packed_header(io,name,["Intval2Lean.PackedInterval"],max(m,n,p))
    emit_config(io,t)
    for k in 1:n
        emit_right(io,B,k,t)
    end
    println(io,"private def right : Rows $n (RightRow $p cfg.d cfg.base) := ⟨[",join(("r$k" for k in 1:n),","),"],rfl⟩")
    output_rows = [emit_pair(io,A,C,i,t) for i in 1:m]
    println(io,"private def rows : Rows $m (CheckedRow cfg right) := ⟨[",join(("pair$i" for i in 1:m),","),"],rfl⟩")
    packed_conclusion(io,da,db)
    finish_artifact(io,:mul,PackedOutput(output_rows,p,packed_digits(c),c,da*db),name)
end

"""Lean source modules in dependency order for one dense interval product."""
struct ProductFiles
    directory::String
    modules::Vector{String}
    root::String
    family::Symbol
    payloads::String
end

function payload_hash(directory)
    io=IOBuffer()
    for file in readdir(directory)
        endswith(file,".a7") || endswith(file,".bin") || continue
        println(io,file," ",bytes2hex(open(sha256,joinpath(directory,file))))
    end
    bytes2hex(sha256(take!(io)))
end

function ProductFiles(directory,modules,root,family)
    path=joinpath(directory,"payloads.sha256")
    digest=isfile(path) ? strip(read(path,String)) : payload_hash(directory)
    ProductFiles(directory,modules,root,family,digest)
end

function ProductFiles(directory::AbstractString,modules::Vector{String};family=:product)
    isempty(modules) && throw(ArgumentError("empty generated module index"))
    ProductFiles(directory,modules,last(modules),family)
end

function write_module_index(directory,modules;channel_scale=nothing)
    write(joinpath(directory,"payloads.sha256"),payload_hash(directory),"\n")
    open(joinpath(directory,"modules.txt"),"w") do io
        foreach(mod->println(io,mod),modules)
    end
    open(joinpath(directory,"root-module.txt"),"w") do io
        println(io,last(modules))
        isnothing(channel_scale) ? println(io,"product") : println(io,"channel_bounds\n",channel_scale)
    end
end

const CASE_PREFIX = "Intval2LeanCase_"

function bundle_target(f::ProductFiles;name=nothing,family=f.family)
    mods = f.modules
    !isempty(mods) && allunique(mods) &&
        all(m -> occursin(r"\AIntval2LeanCase_[A-Za-z][A-Za-z0-9_]*\z",m),mods) ||
        throw(ArgumentError("invalid generated module index"))
    index = joinpath(f.directory,"modules.txt")
    isfile(index) && readlines(index) != mods && throw(ArgumentError("the generated module index has changed"))
    present = Set(first(splitext(file)) for file in readdir(f.directory)
                  if startswith(file,CASE_PREFIX) && endswith(file,".lean"))
    Set(mods) == present || throw(ArgumentError("module index does not match the generated Lean files"))
    seen, imported = Set{String}(), Set{String}()
    for mod in mods
        open(joinpath(f.directory,mod*".lean")) do io
            for line in eachline(io)
                isempty(strip(line)) && continue
                startswith(line,"import ") || break
                for dep in split(line)[2:end]
                    startswith(dep,CASE_PREFIX) || continue
                    dep in seen || throw(ArgumentError("missing or out-of-order dependency $dep of $mod"))
                    push!(imported,dep)
                end
            end
        end
        push!(seen,mod)
    end
    root = last(mods)
    root == f.root && setdiff(seen,imported) == Set([root]) && all(m->startswith(m,root),mods) ||
        throw(ArgumentError("the module index must assemble exactly one final case"))
    isnothing(name) || root == CASE_PREFIX*checked_name(name) ||
        throw(ArgumentError("unexpected final case module $root"))
    scale = bundle_channel_scale(f.directory,root)
    actual = isnothing(scale) ? :product : :channel_bounds
    f.family in (:auto,actual) && family in (:auto,actual) ||
        throw(ArgumentError("unexpected theorem family $actual for $root"))
    root,scale
end

function bundle_channel_scale(directory,root)
    meta = joinpath(directory,"root-module.txt")
    if isfile(meta)
        lines = readlines(meta)
        lines == [root,"product"] && return nothing
        length(lines)==3 && lines[1]==root && lines[2]=="channel_bounds" &&
            occursin(r"\A[1-9][0-9]*\z",lines[3]) && return lines[3]
        throw(ArgumentError("invalid final theorem description"))
    end
    # Earlier generators wrote only modules.txt. Their separate margins theorem
    # states its exact grid denominator directly on the public declaration line.
    open(joinpath(directory,root*".lean")) do io
        for line in eachline(io)
            startswith(line,"theorem result (i : Fin ") || continue
            m = match(r"PackedSeparable\.low .*?/\(4\*([1-9][0-9]*)\)",line)
            isnothing(m) || return String(m.captures[1])
        end
        nothing
    end
end

"""Reopen a generated certificate. Use name and family (:product or :channel_bounds)
to require a particular public theorem."""
function ProductFiles(directory::AbstractString;name=nothing,family=:auto)
    dest = abspath(directory)
    files = ProductFiles(dest,readlines(joinpath(dest,"modules.txt"));family)
    root,scale = bundle_target(files;name)
    ProductFiles(dest,files.modules,root,isnothing(scale) ? :product : :channel_bounds)
end

# Keep both the depth of the final list expression and the size of each literal bounded.
function join_row_groups(names)
    length(names)==1 && return only(names)
    k = length(names)÷2
    "(appendRows "*join_row_groups(view(names,1:k))*" "*join_row_groups(view(names,k+1:length(names)))*")"
end

"""Write a row-sharded certificate to a new directory. All rows refer to the same exact right factor."""
function write_packed_product(directory::AbstractString,A::AbstractMatrix,B::AbstractMatrix,C::AbstractMatrix;
                              name="PackedProduct",rows_per_module::Int=32)
    checked_name(name)
    rows_per_module > 0 || throw(ArgumentError("rows_per_module must be positive"))
    t = packed_parameters(A,B,C)
    assemble_packed_product(directory,name,rows_per_module,t,"Intval2Lean.PackedInterval",
        io -> emit_config(io,t;visibility=""),
        (io,k) -> emit_right(io,B,k,t),
        (io,i) -> emit_pair(io,A,C,i,t))
end

function assemble_packed_product(directory,name,rows_per_module,t,config_import,
                                 write_config,write_right,write_pair)
    (;m,n,p,da,db) = t
    dest = abspath(directory)
    ispath(dest) && throw(ArgumentError("output directory already exists: $dest"))
    mkpath(dirname(dest))
    modules = String[]
    mktempdir(dirname(dest)) do tmp
        prefix = "Intval2LeanCase_"*name
        function emit(body, label, imports)
            mod = prefix*label
            open(joinpath(tmp,mod*".lean"),"w") do io
                packed_header(io,name,imports,max(m,n,p))
                body(io)
                println(io,"end Intval2Lean.Generated.Case_$name")
            end
            push!(modules,mod)
            mod
        end
        cfg = emit(write_config,"Config",[config_import])
        function groups(emit_row,count,parent,label,item,ty)
            chunks, refs = String[],String[]
            for (g,ix) in enumerate(Iterators.partition(1:count,rows_per_module))
                ref = label*string(g)
                push!(refs,ref)
                mod = emit(ref,[parent]) do io
                    for i in ix
                        emit_row(io,i)
                    end
                    println(io,"def $ref : Rows $(length(ix)) ($ty) := ⟨[",join((item*string(i) for i in ix),","),"],rfl⟩")
                end
                push!(chunks,mod)
            end
            chunks,join_row_groups(refs)
        end
        rights, rt = groups(write_right,n,cfg,"RightGroup","r","RightRow $p cfg.d cfg.base")
        right = emit("Right",rights) do io
            println(io,"def right : Rows $n (RightRow $p cfg.d cfg.base) := $rt")
        end
        pairs, lt = groups(write_pair,m,right,"RowGroup","pair","CheckedRow cfg right")
        emit("",pairs) do io
            println(io,"private def rows : Rows $m (CheckedRow cfg right) := $lt")
            packed_conclusion(io,da,db)
            println(io,"#intval2lean_check result\n#print axioms result")
        end
        write_module_index(tmp,modules)
        mv(tmp,dest)
    end
    ProductFiles(dest,modules)
end

function verify_checkpoint(f::ProductFiles,root,scale,checkpoint::AbstractString;lake,project,
                           python="python3",native_word::Bool=false,replay::Bool=false,
                           jobs=nothing,memory_mib=nothing,reserve_mib=nothing,cpu_hours=nothing,
                           wall_hours=nothing,disk_gib=nothing,timeout=nothing,stop_after=nothing)
    Sys.islinux() || throw(ArgumentError("checkpointed verification requires Linux"))
    lake_path = Sys.which(lake)
    isnothing(lake_path) && throw(ArgumentError("Lake executable not found: $lake"))
    runner = joinpath(dirname(@__DIR__),"benchmark","check_bundle.py")
    command = String[python,runner,abspath(f.directory),abspath(checkpoint),"--project",abspath(project),
        "--lake",abspath(lake_path),"--root-module",root,"--expect-family",
        isnothing(scale) ? "product" : "channel_bounds","--require-complete"]
    native_word && push!(command,"--native-word")
    replay || push!(command,"--build-only")
    # Unspecified limits use the same defaults as the command-line runner.
    limits = (;jobs,memory_mib,reserve_mib,cpu_hours,wall_hours,disk_gib,timeout,stop_after)
    for (key,value) in pairs(limits)
        isnothing(value) || append!(command,("--"*replace(string(key),'_'=>'-'),string(value)))
    end
    run(Cmd(command))
    true
end

"""Compile every source and check the public theorem and its axioms. On Linux,
pass checkpoint="path" for resumable checks and replay=true to additionally
require independent leanchecker replay of every module."""
function verify(f::ProductFiles; lake="lake",project=dirname(@__DIR__),name=nothing,family=f.family,
                checkpoint=nothing,expected=nothing,options...)
    root,scale = bundle_target(f;name,family)
    if !isnothing(expected)
        isnothing(scale) && isnothing(checkpoint) || throw(ArgumentError("use a direct product replay for endpoint checks"))
    end
    payload_hash(f.directory)==f.payloads || error("certificate payloads have changed")
    isnothing(checkpoint) || return verify_checkpoint(f,root,scale,checkpoint;lake,project,options...)
    isempty(options) || throw(ArgumentError("checkpointed verification options require a checkpoint directory"))
    mktempdir() do compiled
        # Resolve the pinned toolchain once. Put freshly built certificate modules
        # first, including when a previous bundle used the same module names.
        env = Dict{String,String}()
        for line in eachline(IOBuffer(read(Cmd(`$lake env`;dir=project),String)))
            key, value = split(line,'=';limit=2)
            env[key] = value
        end
        delim = Sys.iswindows() ? ";" : ":"
        env["LEAN_PATH"] = compiled*delim*env["LEAN_PATH"]
        lean = env["LEAN"]
        for mod in f.modules
            src = joinpath(f.directory,mod*".lean")
            obj = joinpath(compiled,mod*".olean")
            cmd = `$lean -DwarningAsError=true -DmaxHeartbeats=$PACKED_HEARTBEATS -R $(f.directory) -o $obj $src`
            proc = run(ignorestatus(addenv(Cmd(cmd;dir=project),env)))
            success(proc) || error("Lean rejected certificate module $mod (exit $(proc.exitcode))")
        end
        # Check the public declaration in a fresh importer. A genuine theorem
        # in a coarse submodule, or an unrelated root declaration, cannot pass.
        audit = joinpath(compiled,"VerifyBundle.lean")
        open(audit,"w") do io
            println(io,"import Intval2Lean.Audit\nimport ",root)
            println(io,"namespace Intval2Lean.Generated.Case_",chopprefix(root,CASE_PREFIX))
            if isnothing(scale)
                isnothing(expected) || endpoint_checks(io,expected)
                println(io,"example (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) := result X Y")
            else
                println(io,"example : ∀ i j, (output i j).lo ≤ (PackedSeparable.low (fun t => channel t i j) : ℚ) / (4 * ",scale,
                        ") ∧ (PackedSeparable.high (fun t => channel t i j) : ℚ) / (4 * ",scale,") ≤ (output i j).hi := result")
            end
            println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_",chopprefix(root,CASE_PREFIX))
        end
        cmd = `$lean -DwarningAsError=true -DmaxHeartbeats=$PACKED_HEARTBEATS $audit`
        proc = run(ignorestatus(addenv(Cmd(cmd;dir=project),env)))
        success(proc) || error("Lean rejected the public theorem in $root (exit $(proc.exitcode))")
    end
    true
end
