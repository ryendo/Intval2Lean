const SEPARABLE_BLOCK_SIZE = 64

function join_separable_blocks(join_pair, blocks)
    level = 0
    while length(blocks) > 1
        next = empty(blocks)
        for j in 1:2:length(blocks)
            if j == length(blocks)
                push!(next, blocks[j])
            else
                push!(next, join_pair(blocks[j], blocks[j+1], level, j))
            end
        end
        blocks = next
        level += 1
    end
    only(blocks)
end

# Check the validity of each short source block once. Gluing the blocks uses
# an append lemma; neither input validity nor list equality scans a long row.
function emit_separable_left(io, i, left, t, literal, block_size=SEPARABLE_BLOCK_SIZE)
    digits = packed_digits(t.a)
    blocks = String[]
    for (block, ks) in enumerate(Iterators.partition(axes(left,2), block_size))
        label = "aBlock_$(i)_$block"
        push!(blocks, label)
        low, high = IOBuffer(), IOBuffer()
        for k in Iterators.reverse(ks)
            lo, hi = scaled_endpoints(left, i, k, t.da)
            print(low, string(t.a+lo; base=16, pad=digits))
            print(high, string(t.a+hi; base=16, pad=digits))
        end
        l = literal(parse(BigInt, String(take!(low)); base=16))
        h = literal(parse(BigInt, String(take!(high)); base=16))
        len = length(ks)
        println(io, "private def $label : InputRow $len cfg.a := ⟨⟨unpack $len $(4digits) $(lean_hex(t.a)) $l $h, unpack_length ..⟩, by decide +kernel⟩")
    end
    row = join_separable_blocks(blocks) do a, b, level, j
        label = "aJoin_$(i)_$(level)_$j"
        println(io, "private def $label := PackedSeparable.appendInput $a $b")
        label
    end
    println(io, "private def a$i : InputRow $(size(left,2)) cfg.a := $row")
end

function emit_separable_right_blocks(io, rightlabels, block_size=SEPARABLE_BLOCK_SIZE)
    map(eachindex(rightlabels)) do ch
        blocks = String[]
        for (block, ks) in enumerate(Iterators.partition(eachindex(rightlabels[ch]), block_size))
            label = "rhsBlock_$(ch)_$block"
            push!(blocks, label)
            println(io, "def $label : List ℤ := [", join(view(rightlabels[ch],ks),','), "]")
            println(io, "theorem $(label)_length : $label.length = $(length(ks)) := rfl")
        end
        join_separable_blocks(blocks) do l, r, level, j
            label = "rhsJoin_$(ch)_$(level)_$j"
            println(io, "def $label : List ℤ := $l ++ $r")
            label
        end
    end
end

function emit_separable_dots(io, i, left, t, rightlabels, products, strategy=:literal, block_size=SEPARABLE_BLOCK_SIZE)
    channels = ("mid", "magDiff", "magSum", "rad")
    coefficients = if strategy === :literal
        map(axes(left, 2)) do k
            l, h = scaled_endpoints(left, i, k, t.da)
            # The absolute value, width or sum can need an extra bit.
            lo, hi = widen(l), widen(h)
            (lo+hi, abs(hi)-abs(lo), abs(lo)+abs(hi), hi-lo)
        end
    end
    for (ch,channel) in enumerate(channels)
        f = "(PackedSeparable.coeff .$channel)"
        blocks = Tuple{String,String,String}[]
        for (block, ks) in enumerate(Iterators.partition(axes(left,2), block_size))
            row = "aBlock_$(i)_$block"
            rhs = "rhsBlock_$(ch)_$block"
            label = "dotBlock_$(i)_$(ch)_$block"
            push!(blocks, (row,rhs,label))
            print(io, "private noncomputable def $label : LiteralDot.Checked ($row.data.map $f) $rhs := ")
            if strategy === :compact
                println(io, "PackedSeparable.compactBlock $f $row $rhs $(rhs)_length")
            else
                print(io, "PackedSeparable.bindLeft (b := $rhs) (block_dot% [")
                for k in ks
                    k == first(ks) || print(io, ',')
                    print(io, '(', coefficients[k][ch], ',', rightlabels[ch][k], ')')
                end
                println(io, "]) ($row.data.map $f) (by decide +kernel)")
            end
        end
        _, _, proof = join_separable_blocks(blocks) do (a,r,x), (b,s,y), level, j
            row = "aJoin_$(i)_$(level)_$j"
            rhs = "rhsJoin_$(ch)_$(level)_$j"
            label = "dotJoin_$(i)_$(ch)_$(level)_$j"
            println(io, "private noncomputable def $label : LiteralDot.Checked ($row.data.map $f) $rhs := ",
                    "PackedSeparable.joinLeft (b := $r) (d := $s) $f $a $b $x $y")
            (row,rhs,label)
        end
        rhs = "(right.data.map (PackedSeparable.score (PackedSeparable.partner .$channel)))"
        println(io, "private theorem dotChannel_$(i)_$ch : RadixProduct.dot (a$i.data.map $f) $rhs = $(products[ch]) :=")
        println(io, "  $proof.bind rfl rightList$ch (by decide +kernel)")
    end
    println(io, "private theorem dotOK$i (t : PackedSeparable.Channel) :")
    println(io, "    RadixProduct.dot (a$i.data.map (PackedSeparable.coeff t))")
    println(io, "      (right.data.map (PackedSeparable.score (PackedSeparable.partner t))) = prod$i t := by")
    println(io, "  cases t")
    for ch in eachindex(channels)
        println(io, "  · exact dotChannel_$(i)_$ch")
    end
end
