# Work in units of the directed grid. Normalize each column by a positive
# multiplier, then take the hull for B and the intersection for C.
function cover_columns(grid,scales,r)
    m,p = size(grid)
    cells = Matrix{Tuple{Int,Int}}(undef,m,r)
    for j in 1:p, i in 1:m
        t = mod1(j,r)
        l,h = directed_indices(grid,i,j)
        -2^60 <= l <= h <= 2^60 || throw(ProofWitnessUnavailable("column cover grid overflow"))
        s = scales[j]
        a,b = grid.inward ? (cld(Int(l),s),fld(Int(h),s)) : (fld(Int(l),s),cld(Int(h),s))
        if j > r
            x,y = cells[i,t]
            a,b = grid.inward ? (max(a,x),min(b,y)) : (min(a,x),max(b,y))
        end
        a <= b || throw(ProofWitnessUnavailable("empty normalized output at row $i, group $t"))
        cells[i,t] = a,b
    end
    cells
end

function cover_offsets(io,key,grid,cells,scales,compact)
    m,p = size(grid)
    r = size(cells,2)
    offsets = Vector{UInt64}(undef,Base.checked_mul(2,length(grid)))
    pos = 1
    for i in 1:m, j in 1:p
        l,h = directed_indices(grid,i,j)
        a,b = cells[i,mod1(j,r)]
        s = widen(scales[j])
        for gap in (l-a*s,b*s-h)
            v = grid.inward ? -gap : gap
            0 <= v <= typemax(UInt64) || throw(ProofWitnessUnavailable("column cover offset overflow"))
            offsets[pos] = v
            pos += 1
        end
    end
    largest = maximum(offsets)
    print(io,"private def offsets$key : DirectedGrid.Gaps $m $p := ")
    if compact && largest <= 3
        bytes = Vector{UInt8}(undef,length(grid))
        for j in eachindex(bytes)
            bytes[j] = 97+4offsets[2j-1]+offsets[2j]
        end
        println(io,"ColumnCover.pairs (ascii_payload% ",length(bytes)," \"",String(bytes),"\") ",grid.scale)
    else
        digits = ndigits(largest;base=16)
        bytes = Vector{UInt8}(undef,Base.checked_mul(digits,length(offsets)))
        for i in eachindex(offsets)
            put_hex!(bytes,1+(i-1)*digits,offsets[i],digits)
        end
        println(io,"DirectedGrid.single ⟨hex_payload% ",length(bytes)," \"",String(bytes),"\", ",
                digits,", ",grid.scale,", CenterRadius.word⟩")
    end
end

function covered_product(left,right,out,name,scales,r,compact,rows_per_check,compact_rows)
    m,n = size(left)
    p = size(right,2)
    b = cover_columns(right,scales,r)
    c = cover_columns(out,scales,r)
    function thin(cells,grid)
        d = grid.scale
        boxes = map(v -> Bounds(v[1]//d,v[2]//d),cells)
        DirectedGridMatrix(boxes,d,grid.inward)
    end
    smallB,smallC = thin(b,right),thin(c,out)
    channels = inline_channels(left,smallB,smallC)
    t = convolution_parameters(left,smallB,smallC,n)
    io = IOBuffer()
    imports = ["Intval2Lean.Fused","Intval2Lean.ColumnCover","Intval2Lean.HexWord"]
    compact_rows && push!(imports,"Intval2Lean.RowWords")
    packed_header(io,name,imports,max(m,n,p))
    println(io,"namespace Coarse\nnamespace Thin")
    convolution_config(io,balanced_hex,t)
    spread = compact_convolution_parameters(t,true)
    isnothing(spread) || emit_convolution_spread(io,balanced_hex,spread)
    fused_rows(io,balanced_hex,left,smallB,smallC,channels,t,spread,:residue,rows_per_check;compact_rows)
    println(io,"end Thin")
    println(io,"private def plan := ColumnCover.cyclic $p $r (by decide +kernel) #[",join(scales .- 1,","),"]")
    cover_offsets(io,"B",right,b,scales,compact)
    cover_offsets(io,"C",out,c,scales,compact)
    println(io,"""
def inputA := Thin.inputA
theorem inputA_valid : Valid inputA := Thin.inputA_valid
def inputB := DirectedGrid.inset (ColumnCover.expand plan Thin.inputB) offsetsB
theorem inputB_valid : Valid inputB := DirectedGrid.inset_valid _ _
def output := DirectedGrid.outset (ColumnCover.expand plan Thin.output) offsetsC
theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) :=
  ColumnCover.enclosed plan offsetsC Thin.inputB_valid Thin.result X Y
end Coarse""")
    emit_grid_gaps(io,"A",left)
    emit_grid_gaps(io,"B",right)
    gaps = emit_grid_gaps(io,"C",out)
    grid_conclusion(io,"Coarse")
    finish_artifact(io,:mul,GridOutput(out,gaps),name)
end

function envelope_product(A,B,C;name="Product",bits::Int=0,scales=ones(Int,size(B,2)),
                          groups::Int=1,compact::Bool=true,fallback::Bool=true,
                          compact_rows::Bool=false,rows_per_check::Int=check_height(size(A,2)))
    left,right,out = directed_inputs(A,B,C,bits,name)
    p = size(B,2)
    1 <= groups <= p || throw(ArgumentError("expected 1 to $p groups"))
    rows_per_check > 0 || throw(ArgumentError("rows_per_check must be positive"))
    scales isa AbstractVector && axes(scales,1)==Base.OneTo(p) &&
        all(x -> x isa Integer && 1<=x<=typemax(Int),scales) ||
        throw(ArgumentError("expected one positive machine integer multiplier per column"))
    try
        covered_product(left,right,out,name,collect(Int,scales),groups,compact,rows_per_check,compact_rows)
    catch e
        fallback && e isa ProofWitnessUnavailable || rethrow()
        adaptive_product(A,B,C;name,grids=(bits,10,14,18,20,22))
    end
end
