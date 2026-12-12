# Compare already available integer-channel witnesses against the exact original
# C. No factor matrix or matrix multiplication is required for this stage.
# The lower field is biased by 2^47. Eight spare bits separate adjacent lanes.
const BOUND_BIAS = Int64(1)<<47
const BOUND_STRIDE = 7

function write_bound_word(io,binfile,values,lower)
    p = length(values)
    data = Vector{UInt8}(undef,BOUND_STRIDE*p)
    pos = 0
    for x in Iterators.reverse(values)
        v = widen(x) + (lower ? BOUND_BIAS : 0)
        0 <= v < 2*widen(BOUND_BIAS) || throw(ProofWitnessUnavailable("output comparison requires a wider lane"))
        for shift in (48,40,32,24,16,8,0)
            data[pos+=1] = (v>>shift) & 0xff
        end
    end
    offset = position(io)
    write(io,data)
    "(word_at% \"$binfile\" $offset $(length(data)))"
end

function output_bounds_config(io,bin,binfile,p)
    cap = 3big(BOUND_BIAS)-2
    base = big(1)<<56
    ones = (base^p-1)÷(base-1)
    lit = sidecar_word(bin,binfile,ones)
    mask = sidecar_word(bin,binfile,((big(1)<<48)-1)*ones)
    println(io,"def cfg : Config 0 $p := ⟨55,0,0,$cap,$(4cap),$lit,by decide +kernel,by decide +kernel,")
    println(io,"  by decide +kernel,by decide +kernel,ChannelBounds.checked_ones _ (by decide +kernel) (by decide +kernel)⟩")
    println(io,"def layout : Bulk.Layout cfg cfg.c := ⟨48,$BOUND_BIAS,$mask,",
        "by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩")
end

function output_bound_row(io,bin,binfile,i,channels,out,p)
    for (t,values) in enumerate(channels)
        lit = write_bound_word(bin,binfile,values,true)
        println(io,"private def x$(i)_$t := ChannelBounds.word layout $lit 0 (by decide +kernel) (by decide +kernel)")
    end
    lo,width = Vector{Int64}(undef,p),Vector{Int64}(undef,p)
    for j in 1:p
        l,h = directed_indices(out,i,j)
        delta = widen(h)-l
        -BOUND_BIAS <= l < BOUND_BIAS && 0 <= delta < 2*widen(BOUND_BIAS) ||
            throw(ProofWitnessUnavailable("directed output at ($i,$j) requires a wider lane"))
        lo[j],width[j] = l,delta
    end
    l,w = write_bound_word(bin,binfile,lo,true),write_bound_word(bin,binfile,width,false)
    println(io,"private def out$i := ChannelBounds.word layout $l $w (by decide +kernel) (by decide +kernel)")
    println(io,"private def ch$i : ChannelBounds.ChannelRows cfg")
    for (t,tag) in enumerate(SEPARABLE_TAGS)
        println(io,"  | .$tag => x$(i)_$t")
    end
    println(io,"private def r$i : ChannelBounds.BoundRow cfg := ⟨ch$i,out$i,by decide +kernel,by decide +kernel⟩")
end

"""Write a kernel certificate comparing four stored integer witness matrices
with the exact submitted output C. This intermediate theorem can be checked
independently of the four matrix-product identities. The optional row range
indexes C and the witness files in their original row order."""
function write_channel_bounds(directory,channels,C;name="ChannelMargins",rows_per_module=64,
                              source_rows=1:size(C,1))
    checked_name(name)
    rows_per_module>0 || throw(ArgumentError("rows_per_module must be positive"))
    m,p = size(C)
    source_rows isa AbstractUnitRange{Int} && !isempty(source_rows) &&
        first(source_rows)>=1 && last(source_rows)<=m && p>0 ||
        throw(ArgumentError("expected a nonempty consecutive range of output rows and at least one column"))
    meta = TOML.parsefile(joinpath(channels,"channels.toml"))
    meta["format"]=="intval2lean-integer-channels-v1" &&
        (meta["rows"],meta["columns"])==(m,p) || throw(ArgumentError("incompatible integer witness files"))
    fraction_bits = meta["fraction_bits"]
    fraction_bits isa Int && 0<=fraction_bits || throw(ArgumentError("unsupported input grid precision"))
    d = big(1)<<Base.checked_mul(2,fraction_bits)
    out = DirectedGridMatrix(view(C,source_rows,:),d,true)
    dest = abspath(directory)
    ispath(dest) && throw(ArgumentError("output directory already exists: $dest"))
    mkpath(dirname(dest))
    rootmod = "Intval2LeanCase_"*name
    modules = String[]
    mktempdir(dirname(dest)) do tmp
        function emit(f,tag,refs)
            mod = rootmod*tag
            filename = mod*".bin"
            open(joinpath(tmp,filename),"w") do bin
                open(joinpath(tmp,mod*".lean"),"w") do io
                    packed_header(io,name,refs,p)
                    f(io,bin,filename)
                    println(io,"end Intval2Lean.Generated.Case_$name")
                end
            end
            filesize(joinpath(tmp,filename))==0 && rm(joinpath(tmp,filename))
            push!(modules,mod)
            mod
        end
        cfg = emit("Config",["Intval2Lean.ChannelBounds"]) do io,bin,filename
            output_bounds_config(io,bin,filename,p)
        end
        names,refs = String[],String[]
        with_channel_streams(channels) do streams
            all(io->filesize(io)==8*widen(m)*p,streams) || error("unexpected channel product file size")
            foreach(io->seek(io,8*widen(first(source_rows)-1)*p),streams)
            values = ntuple(_->Vector{Int64}(undef,p),4)
            for (g,ix) in enumerate(Iterators.partition(axes(out,1),rows_per_module))
                group = "group$g"
                push!(names,group)
                mod = emit("Group$g",[cfg]) do io,bin,filename
                    for i in ix
                        for (stream,row) in zip(streams,values)
                            read!(stream,row)
                            ENDIAN_BOM != 0x04030201 && map!(ltoh,row,row)
                        end
                        output_bound_row(io,bin,filename,i,values,out,p)
                    end
                    println(io,"def $group : Rows $(length(ix)) (ChannelBounds.BoundRow cfg) := ⟨[",
                        join(("r$i" for i in ix),","),"],rfl⟩")
                end
                push!(refs,mod)
            end
        end
        gaps = write_grid_parts(tmp,rootmod,name,"C",out,rows_per_module,modules,refs)
        total = length(source_rows)
        emit("",refs) do io,bin,filename
            println(io,"private def rows : Rows $total (ChannelBounds.BoundRow cfg) := ",join_row_groups(names))
            println(io,gaps)
            println(io,"noncomputable def output := DirectedGrid.outset (fun i j => PackedInterval.model ((rows.atFin i).output.atFin j) $d) gapsC")
            println(io,"def channel (t : PackedSeparable.Channel) (i : Fin $total) (j : Fin $p) := ChannelBounds.value (rows.atFin i) t j")
            println(io,"theorem result (i : Fin $total) (j : Fin $p) : (output i j).lo ≤ ",
                "(PackedSeparable.low (fun t => channel t i j) : ℚ)/(4*$d) ∧ ",
                "(PackedSeparable.high (fun t => channel t i j) : ℚ)/(4*$d) ≤ (output i j).hi :=")
            println(io,"  ChannelBounds.original_bounds (by decide +kernel) rows.atFin (by decide +kernel) gapsC i j")
            println(io,"#intval2lean_check result\n#print axioms result")
        end
        write_module_index(tmp,modules;channel_scale=d)
        mv(tmp,dest)
    end
    ProductFiles(dest,modules;family=:channel_bounds)
end
