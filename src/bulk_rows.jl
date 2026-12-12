# Positive-width rows can describe the upper endpoint as the lower endpoint
# plus a nonnegative integer. The checker proves validity of every such row
# once from its field widths; separate endpoint literals are unnecessary.
function bulk_layout(magnitude)
    bits = ndigits(2magnitude+1;base=2)
    offset = big(1) << (bits-1)
    cap = 2*((big(1)<<bits)-1)-offset
    (;bits,offset,cap)
end

function bulk_parameters(A,B,C)
    raw = packed_parameters(A,B,C)
    right = bulk_layout(raw.d)
    answer = bulk_layout(raw.c)
    d,c = right.cap,answer.cap
    M = max(raw.n*raw.a*d,d,c)
    bits = max(ndigits(2M;base=2)+1,right.bits+1,answer.bits+1)
    wide = cld(bits,4)
    w = 4wide-1
    base = big(1) << (w+1)
    ones = div(base^raw.p-1,base-1)
    merge(raw,(;right,answer,d,c,M,wide,w,ones))
end

function bulk_config(io,t;literal=lean_hex,checked_ones="by decide +kernel")
    emit_config(io,t;visibility="",literal,checked_ones)
    for (label,lay) in (("d",t.right),("c",t.answer))
        mask = ((big(1)<<lay.bits)-1)*t.ones
        println(io,"def $(label)Layout : Bulk.Layout cfg cfg.$label := ⟨",
            lay.bits,",",lean_hex(lay.offset),",",literal(mask),",")
        println(io,"  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩")
    end
end

# Append one radix digit per column to each required word. Building gigantic
# scores by shifting an accumulator for every single entry is quadratic in the
# width of a row. Hexadecimal fields can be concatenated and parsed once.
function bulk_word(io,row,i,scale,lay,t,profile; literal=lean_hex)
    words = [IOBuffer() for _ in 1:(profile ? 5 : 3)]
    for j in reverse(axes(row,2))
        low,high = scaled_endpoints(row,i,j,scale)
        width = widen(high)-widen(low)
        digits = profile ? (low+lay.offset,width,high+lay.offset,min(low,0)+lay.offset,min(high,0)+lay.offset) :
                           (low+lay.offset,width,high+lay.offset)
        for (out,v) in zip(words,digits)
            print(out,string(v;base=16,pad=t.wide))
        end
    end
    totals = [parse(BigInt,String(take!(out));base=16) for out in words]
    correction = lay.offset*t.ones
    name = profile ? "r$i" : "c$i"
    ty = profile ? "RightRow $(t.p) cfg.d cfg.base" : "ScoredRow $(t.p) cfg.c cfg.base"
    constructor = profile ? "Bulk.right dLayout" : "Bulk.scored cLayout"
    print(io,"private def ",name," : ",ty," := ",constructor," ",literal(totals[1])," ",literal(totals[2]),
        " (",literal(totals[1]-correction),",",literal(totals[3]-correction),")")
    if profile
        print(io," (",literal(totals[4]-correction),",",literal(totals[5]-correction),")")
    end
    println(io," (by decide +kernel) (by decide +kernel) (by decide +kernel)",
            profile ? " (by decide +kernel)" : "")
    profile && return (totals[1]-correction,totals[3]-correction,totals[4]-correction,totals[5]-correction)
    nothing
end

"""Write a signed numerical product certificate using bulk proofs of the
right and output endpoint bounds. Every returned interval is the submitted C."""
function write_bulk_packed_product(directory::AbstractString,A::AbstractMatrix,B::AbstractMatrix,C::AbstractMatrix;
                                  name="PackedProduct",rows_per_module::Int=32)
    checked_name(name)
    rows_per_module > 0 || throw(ArgumentError("rows_per_module must be positive"))
    t = bulk_parameters(A,B,C)
    function pair(io,i)
        emit_endpoint_row(io,"a$i",A,i,t.da,t.a,packed_digits(t.a),0,t.ones,"InputRow $(t.n) cfg.a")
        bulk_word(io,C,i,t.da*t.db,t.answer,t,false)
        println(io,"private def pair$i : CheckedRow cfg right := ⟨a$i,c$i,by decide +kernel⟩")
    end
    assemble_packed_product(directory,name,rows_per_module,t,"Intval2Lean.BulkRows",
        io -> bulk_config(io,t), (io,k) -> bulk_word(io,B,k,t.db,t.right,t,true),pair)
end
