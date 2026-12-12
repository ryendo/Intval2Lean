# Large numerals are ordinary Lean literals after elaboration. A per-module
# binary sidecar avoids scanning tens of thousands of hexadecimal digits.
function sidecar_word(io,file,x::Integer)
    z = big(x)
    bits = ndigits(z;base=2)
    bits <= 192 && return lean_hex(z)
    # GMP exports the magnitude of either sign. The Lean expression supplies
    # the sign, while word_at% reads the bytes in most-significant-first order.
    raw = Vector{UInt8}(undef,cld(bits,8))
    Base.GMP.MPZ.export!(raw,z;order=1)
    offset = position(io)
    write(io,raw)
    literal = "(word_at% \"$file\" $offset $(length(raw)))"
    z < 0 ? "(-(($literal : ℕ) : ℤ))" : "($literal : ℕ)"
end

function emit_product_module(body,tmp,modules,name,suffix,imports,depth)
    mod = "Intval2LeanCase_"*name*suffix
    side = mod*".bin"
    open(joinpath(tmp,side),"w") do bin
        literal(x) = sidecar_word(bin,side,x)
        open(joinpath(tmp,mod*".lean"),"w") do io
            packed_header(io,name,imports,depth)
            body(io,literal)
            println(io,"end Intval2Lean.Generated.Case_$name")
        end
    end
    filesize(joinpath(tmp,side))==0 && rm(joinpath(tmp,side))
    push!(modules,mod)
    mod
end

function separable_parameters(left,right,out)
    t = bulk_parameters(left,right,out)
    M = max(16*t.n*t.a*t.d,4*t.c,t.d)
    wide = cld(max(ndigits(2M;base=2)+1,t.right.bits+1,t.answer.bits+1),4)
    w = 4wide-1
    base = big(1) << (4wide)
    ones = div(base^t.p-1,base-1)
    merge(t,(;M,wide,w,ones,base))
end

function packed_candidate(row,t)
    bias = t.base >> 1
    buffer = IOBuffer()
    for v in Iterators.reverse(row)
        digit = v+bias
        0<=digit<t.base || throw(ProofWitnessUnavailable("channel coefficient exceeds the packing base"))
        print(buffer,string(digit;base=16,pad=t.wide))
    end
    parse(BigInt,String(take!(buffer));base=16)-bias*t.ones
end

const SEPARABLE_TAGS = ("mid","magDiff","magSum","rad")

function write_separable_coarse(directory,left,right,out,channels;name,rows_per_module,dot_strategy=:literal,block_size=SEPARABLE_BLOCK_SIZE)
    t = separable_parameters(left,right,out)
    (;m,n,p,da,db) = t
    metadata = TOML.parsefile(joinpath(channels,"channels.toml"))
    metadata["format"]=="intval2lean-integer-channels-v1" &&
        (metadata["rows"],metadata["inner"],metadata["columns"],metadata["fraction_bits"])==(m,n,p,left.bits) ||
        throw(ArgumentError("channel metadata does not match the proof inputs"))
    dest = abspath(directory)
    ispath(dest) && throw(ArgumentError("output directory already exists: $dest"))
    mkpath(dirname(dest))
    modules = String[]
    rightlabels = ntuple(ch->["q$(ch)_$k" for k in 1:n],4)
    mktempdir(dirname(dest)) do tmp
        emit(body,suffix,imports) = emit_product_module(body,tmp,modules,name,suffix,imports,max(m,n,p))
        cfg = emit("Config",["Intval2Lean.ChannelBounds","Intval2Lean.CompactDot"]) do io,lit
            bulk_config(io,t;literal=lit,checked_ones="ChannelBounds.checked_ones $p (by decide +kernel) (by decide +kernel)")
            println(io,"theorem limits : PackedSeparable.Limits cfg := ⟨by decide +kernel,by decide +kernel⟩")
        end
        rtype = "RightRow $p cfg.d cfg.base"
        rights = String[]
        rgroups = String[]
        for (g,ks) in enumerate(Iterators.partition(1:n,rows_per_module))
            grp = "RightGroup$g"
            push!(rgroups,grp)
            mod = emit(grp,[cfg]) do io,lit
                for k in ks
                    l,h,nl,nh = bulk_word(io,right,k,db,t.right,t,true;literal=lit)
                    al,ah = l-2nl,h-2nh
                    for (ch,s) in enumerate((l+h,ah-al,h-l,al+ah))
                        println(io,"def ",rightlabels[ch][k]," : ℤ := ",lit(s))
                    end
                end
                println(io,"def $grp : Rows $(length(ks)) ($rtype) := ⟨[",
                        join(("r$k" for k in ks),","),"],rfl⟩")
                for (ch,tag) in enumerate(SEPARABLE_TAGS)
                    println(io,"theorem $(grp)List$ch : $grp.data.map (PackedSeparable.score (PackedSeparable.partner .$tag)) = [",
                            join(view(rightlabels[ch],ks),","),"] := by decide +kernel")
                end
            end
            push!(rights,mod)
        end
        rmod = emit("Right",rights) do io,lit
            println(io,"def right : Rows $n ($rtype) := ",join_row_groups(rgroups))
            rhs_blocks = emit_separable_right_blocks(io,rightlabels,block_size)
            for (ch,tag) in enumerate(SEPARABLE_TAGS)
                println(io,"theorem rightList$ch : right.data.map (PackedSeparable.score (PackedSeparable.partner .$tag)) = $(rhs_blocks[ch]) := by")
                if length(rgroups)==1
                    println(io,"  exact $(only(rgroups))List$ch")
                else
                    println(io,"  simp only [right, appendRows, List.map_append, ",
                        join(("$(g)List$ch" for g in rgroups),","),"]\n  rfl")
                end
            end
        end
        rowmods = String[]
        groups = String[]
        with_channel_streams(channels) do streams
            all(io->filesize(io)==Base.checked_mul(8,Base.checked_mul(m,p)),streams) ||
                throw(ArgumentError("invalid channel file length"))
            buf = Vector{Int64}(undef,p)
            for (g,ix) in enumerate(Iterators.partition(1:m,rows_per_module))
                grp = "RowGroup$g"
                push!(groups,grp)
                mod = emit(grp,[rmod]) do io,lit
                    for i in ix
                        emit_separable_left(io,i,left,t,lit,block_size)
                        bulk_word(io,out,i,da*db,t.answer,t,false;literal=lit)
                        names = ntuple(ch->"v$(i)_$ch",4)
                        for (stream,label) in zip(streams,names)
                            read!(stream,buf)
                            ENDIAN_BOM==0x04030201 || map!(ltoh,buf,buf)
                            println(io,"private def $label : ℤ := ",lit(packed_candidate(buf,t)))
                        end
                        println(io,"private def prod$i : PackedSeparable.Channel → ℤ")
                        for (tag,label) in zip(SEPARABLE_TAGS,names)
                            println(io,"  | .$tag => $label")
                        end
                        emit_separable_dots(io,i,left,t,rightlabels,names,dot_strategy,block_size)
                        println(io,"private def pair$i : PackedSeparable.CheckedRow cfg right := ⟨a$i,c$i,prod$i,dotOK$i,by decide +kernel,by decide +kernel⟩")
                    end
                    println(io,"def $grp : Rows $(length(ix)) (PackedSeparable.CheckedRow cfg right) := ⟨[",
                            join(("pair$i" for i in ix),","),"],rfl⟩")
                end
                push!(rowmods,mod)
            end
        end
        emit("",rowmods) do io,lit
            println(io,"private def rows : Rows $m (PackedSeparable.CheckedRow cfg right) := ",join_row_groups(groups))
            println(io,"def inputA := SeparableProduct.scaledBoxes (PackedSeparable.lhs rows) $da")
            println(io,"def inputB := SeparableProduct.scaledBoxes (PackedSeparable.rhs right) $db")
            println(io,"def output := SeparableProduct.scaledBoxes (PackedSeparable.out rows) ($da*$db)")
            println(io,"theorem inputA_valid : Valid inputA := PackedSeparable.valid_left cfg right rows $da")
            println(io,"theorem inputB_valid : Valid inputB := PackedSeparable.valid_right right $db")
            println(io,"theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val*Y.val) :=")
            println(io,"  PackedSeparable.enclosed cfg limits right rows (by decide +kernel) (by decide +kernel) X Y")
            println(io,"#intval2lean_check result\n#print axioms result")
        end
        mv(tmp,dest)
    end
    ProductFiles(dest,modules)
end

"""Write a certificate for the exact original interval matrices A, B and C.
Four auxiliary integer products are computed on an outward dyadic grid. Use
`dot_strategy=:compact` for smaller files that evaluate short integer dots or
`:literal` to emit balanced arithmetic terms. Both check the same theorem. `block_size` sets the
number of inner indices in each checked block (default 64). Supply
a directory from write_product_channels to reuse numerical witnesses. If the
sufficient bounds fail, use a finer grid or the generic interval product."""
function write_separable_product(directory::AbstractString,A::AbstractMatrix,B::AbstractMatrix,C::AbstractMatrix;
        name="SeparableProduct",bits::Int=14,rows_per_module::Int=32,gap_rows=nothing,channels=nothing,
        dot_strategy=:literal,block_size::Int=SEPARABLE_BLOCK_SIZE)
    block_size > 0 || throw(ArgumentError("block_size must be positive"))
    dot_strategy in (:literal,:compact) || throw(ArgumentError("dot_strategy must be :literal or :compact"))
    function build(ch)
        writer(dest,l,r,o;kwargs...) = write_separable_coarse(dest,l,r,o,ch;dot_strategy,block_size,kwargs...)
        write_directed_grid_product(directory,A,B,C;bits,name,rows_per_module,gap_rows,coarse_builder=writer)
    end
    isnothing(channels) || return build(channels)
    mktempdir() do tmp
        path = joinpath(tmp,"channels")
        write_product_channels(path,A,B,C;bits)
        build(path)
    end
end
