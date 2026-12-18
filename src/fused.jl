# Serialize endpoint pairs only. The kernel derives both right profiles and
# all four products, then discharges two packed comparisons per output row.
function balanced_hex(x)
    token = lean_hex(x)
    length(token) < 130 ? token : "(packed_nat% "*token*")"
end

# Only the unsigned lower and width fields are stored. A mask expansion
# in the Lean term restores the wider arithmetic stride before the check.
function dense_fields(left,i,t,packed)
    if isnothing(packed)
        return convolution_source_words(left,i,t)
    end
    convolution_words(t.n,packed.bits,t.aLayout,big(0),packed.ones) do k
        l,h = directed_indices(left,i,k)
        l,h,(0,0,0,0)
    end
end

function fused_rows(io,lit,left,right,out,channels,t,compact,arithmetic,rows_per_check; compact_rows=false)
    (;m,n,p,w,G,K) = t
    module_name = arithmetic === :zero_channel ? "ZeroChannel" : "Fused"
    mode = arithmetic === :zero_channel ? "" : string(" ",arithmetic === :residue)
    println(io,"noncomputable section")
    println(io,"private def rightWords : List Fused.Pair := [")
    for g in 1:G
        v = convolution_block_words(right,g,t)
        println(io,"  (",lit(v.lo),", ",lit(v.width),")",g == G ? "" : ",")
    end
    println(io,"""
]
private def blocks : Rows $G (RightRow $(p*K) cfg.d blockCfg.base) :=
  Fused.collect (Fused.fits blockCfg) (Fused.right bLayout) rightWords (by decide +kernel)
def bank : ConvolutionEnclosure.Bank $G $K $p cfg.d blockCfg.base := Fused.bank blocks
set_option exponentiation.threshold $(max(256,w*K))
private def testRow := $module_name.check (G:=$G) (k:=$K) (p:=$p) (s:=cfg) (u:=sourceCfg) aLayout cLayout radix bank$mode
private def makeRow := $module_name.restore (G:=$G) (k:=$K) (p:=$p) (s:=cfg) (u:=sourceCfg) aLayout cLayout radix bank$mode (by decide +kernel)""")
    word(z) = isnothing(compact) ? lit(z) : "(spreadOutput "*lit(z)*")"
    packed = compact_rows ? spread_parameters(n,4cld(t.aLayout.bits,4),w) : nothing
    if !isnothing(packed)
        println(io,"namespace InputFields")
        emit_convolution_spread(io,lit,packed;source=true)
        println(io,"end InputFields")
    end
    decodeA = isnothing(packed) ? "(fun x => x)" : "InputFields.spreadOutput"
    decodeC = isnothing(compact) ? "(fun x => x)" : "spreadOutput"
    prefix = compact_rows ? "row_words% $decodeA $decodeC " : ""
    names = String[]
    for (g,indices) in enumerate(Iterators.partition(1:m,min(m,rows_per_check)))
        println(io,"private def entries$g : List Fused.Raw := $(prefix)[")
        for i in indices
            a = dense_fields(left,i,t,packed)
            rows = map(x->view(x,i,:),channels)
            c = isnothing(compact) ? convolution_output_words(out,i,rows,t) :
                convolution_output_words(out,i,rows,t;stride=compact.bits,ones=compact.ones)
            if compact_rows
                println(io,"  ",lean_hex(a.lo),", ",lean_hex(a.width),", ",lean_hex(c.lo),", ",
                    lean_hex(c.width),i == last(indices) ? "" : ",")
            else
                println(io,"  ((",lit(a.lo),", ",lit(a.width),"), (",word(c.lo),", ",
                    word(c.width),"))",i == last(indices) ? "" : ",")
            end
        end
        println(io,"]")
        println(io,"private def rows$g : Rows $(length(indices)) (ConvolutionEnclosure.Row cfg cfg.a bank.blocks) :=",
                " Fused.collect testRow makeRow entries$g (by decide +kernel)")
        push!(names,"rows$g")
    end
    convolution_conclusion(io,t,join_row_groups(names))
    println(io,"end")
end

# Limit live intermediate words in each kernel decision as the row grows.
check_height(n) = n <= 128 ? 32 : n <= 512 ? 16 : 8

function adaptive_product(A,B,C;name="Product",grids=(10,14,18,20,22),
                          block_size::Int=gcd(size(A,2),8),rows_per_check::Int=check_height(size(A,2)))
    block_size > 0 && size(A,2) % block_size == 0 ||
        throw(ArgumentError("block_size must be a positive divisor of the inner dimension"))
    rows_per_check > 0 || throw(ArgumentError("rows_per_check must be positive"))
    for bits in grids
        try
            return inline_convolution(A,B,C;name,bits,block_size,rows_per_check,arithmetic=:residue)
        catch err
            err isa ProofWitnessUnavailable || rethrow()
        end
    end
    product_proof(A,B,C;name,backend=:structural)
end
