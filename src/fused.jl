# Serialize endpoint pairs only. The kernel derives both right profiles and
# all four products, then discharges two packed comparisons per output row.
function balanced_hex(x)
    token = lean_hex(x)
    length(token) < 130 ? token : "(packed_nat% "*token*")"
end

function fused_rows(io,lit,left,right,out,channels,t,compact,arithmetic,rows_per_check)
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
    names = String[]
    for (g,indices) in enumerate(Iterators.partition(1:m,min(m,rows_per_check)))
        println(io,"private def entries$g : List Fused.Raw := [")
        for i in indices
            a = convolution_source_words(left,i,t)
            rows = map(x->view(x,i,:),channels)
            c = isnothing(compact) ? convolution_output_words(out,i,rows,t) :
                convolution_output_words(out,i,rows,t;stride=compact.bits,ones=compact.ones)
            println(io,"  ((",lit(a.lo),", ",lit(a.width),"), (",word(c.lo),", ",
                word(c.width),"))",i == last(indices) ? "" : ",")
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
