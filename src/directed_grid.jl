# Round the mathematical witnesses. The public matrices in the theorem add back
# all removed fractional bits, including when the original bounds are rational.
struct DirectedGridMatrix{M<:AbstractMatrix} <: AbstractMatrix{Bounds}
    original::M
    scale::BigInt
    inward::Bool
    bits::Int
end
DirectedGridMatrix(a,scale,inward) = DirectedGridMatrix(a,scale,inward,ndigits(scale;base=2)-1)
Base.size(a::DirectedGridMatrix) = size(a.original)

function directed_indices(a::DirectedGridMatrix,i::Int,j::Int)
    v = a.original[i,j]
    if float_cell(eltype(a.original)) && a.bits <= 1023
        l,h = float_ends(v)
        isfinite(l) && isfinite(h) && l <= h || throw(ArgumentError("expected finite ordered endpoints"))
        # Multiplication by a positive integral power of two is exact here.
        sl,sh = ldexp(Float64(l),a.bits),ldexp(Float64(h),a.bits)
        if -0x1p62 <= sl && sh <= 0x1p62
            lo = a.inward ? ceil(Int,sl) : floor(Int,sl)
            hi = a.inward ? floor(Int,sh) : ceil(Int,sh)
            lo <= hi || throw(ProofWitnessUnavailable("the proposed output at ($i,$j) contains no grid point at this precision"))
            return lo,hi
        end
    end
    l,h = packed_endpoints(v)
    l <= h || throw(ArgumentError("unordered interval endpoints"))
    scale = a.scale
    zl,zh = numerator(l)*scale, numerator(h)*scale
    lo = a.inward ? cld(zl,denominator(l)) : fld(zl,denominator(l))
    hi = a.inward ? fld(zh,denominator(h)) : cld(zh,denominator(h))
    lo <= hi || throw(ProofWitnessUnavailable("the proposed output at ($i,$j) contains no grid point at this precision"))
    lo,hi
end

function Base.getindex(a::DirectedGridMatrix,i::Int,j::Int)
    @boundscheck checkbounds(a,i,j)
    lo,hi = directed_indices(a,i,j)
    Bounds(lo//a.scale,hi//a.scale)
end

function scaled_endpoints(a::DirectedGridMatrix,i,j,scale)
    lo,hi = directed_indices(a,i,j)
    scale == a.scale && return lo,hi
    q = div(scale,a.scale)  # packed_grid(a) requests a multiple of this dyadic grid.
    lo*q,hi*q
end

function packed_grid(a::DirectedGridMatrix)
    lo,hi = directed_indices(a,1,1)
    for j in axes(a,2), i in axes(a,1)
        l,h = directed_indices(a,i,j)
        lo,hi = min(lo,l),max(hi,h)
    end
    a.scale,max(-big(lo),big(hi))//a.scale
end

struct GridGaps
    payload::String
    digits::Int
    denominator::BigInt
end

# A finite binary64 endpoint is sign * significand * 2^exponent.
@inline function float_grid_parts(x)
    raw = reinterpret(UInt64,Float64(x))
    biased = Int((raw >> 52) & 0x7ff)
    sig = (raw & 0x000fffffffffffff) | (iszero(biased) ? UInt64(0) : UInt64(1)<<52)
    sig,max(1,biased)-1075,!iszero(raw >> 63)
end

function float_gap_exponent(data)
    exponent = 0
    for x in data
        l,h = float_ends(x)
        isfinite(l) && isfinite(h) && l<=h || throw(ArgumentError("expected finite ordered endpoints"))
        for v in (l,h)
            sig,e,_ = float_grid_parts(v)
            iszero(sig) || (exponent=max(exponent,-e-trailing_zeros(sig)))
        end
    end
    exponent
end

function small_float_gaps(a,exponent,ascii)
    bits = max(0,exponent-a.bits)
    bits==0 && return GridGaps("",0,big(1))
    digits = cld(bits,ascii ? 7 : 4)
    mask = typemax(UInt64) >> (64-bits)
    bytes = Vector{UInt8}(undef,Base.checked_mul(2digits,length(a)))
    pos = 1
    for i in axes(a,1), j in axes(a,2)
        l,h = float_ends(a.original[i,j])
        for (value,negate) in ((l,a.inward),(h,!a.inward))
            sig,e,neg = float_grid_parts(value)
            # Only the low bits survive the modulus. A negative shift is exact:
            # the common denominator exponent already accounts for trailing zeros.
            word = sig << (exponent+e)
            gap = (xor(neg,negate) ? -word : word) & mask
            if ascii
                put_ascii!(bytes,pos,gap,digits)
            else
                put_hex!(bytes,pos,gap,digits)
            end
            pos+=digits
        end
    end
    GridGaps(String(bytes),digits,big(1)<<exponent)
end

function grid_gaps(a::DirectedGridMatrix; ascii=false)
    if float_cell(eltype(a.original))
        exponent = float_gap_exponent(a.original)
        exponent-a.bits <= 64 && return small_float_gaps(a,exponent,ascii)
        original_denominator = big(1)<<exponent
    else
        original_denominator,_ = packed_grid(a.original)
    end
    denominator_all = lcm(a.scale,original_denominator)
    unit = div(denominator_all,a.scale)
    unit == 1 && return GridGaps("",0,denominator_all)
    digits = cld(ndigits(unit-1;base=2),ascii ? 7 : 4)
    bytes = Vector{UInt8}(undef,Base.checked_mul(2digits,length(a)))
    small = unit <= (big(1)<<64)
    pos = 1
    for i in axes(a,1), j in axes(a,2)
        l,h = packed_endpoints(a.original[i,j])
        low = numerator(l)*div(denominator_all,denominator(l))
        high = numerator(h)*div(denominator_all,denominator(h))
        # Distances to the nearest endpoint in the chosen direction.
        gl = mod(a.inward ? -low : low,unit)
        gh = mod(a.inward ? high : -high,unit)
        for gap in (gl,gh)
            if ascii
                put_ascii!(bytes,pos,small ? UInt64(gap) : gap,digits)
            elseif digits <= 16
                put_hex!(bytes,pos,UInt64(gap),digits)
            else
                copyto!(bytes,pos,codeunits(string(gap;base=16,pad=digits)),1,digits)
            end
            pos += digits
        end
    end
    GridGaps(String(bytes),digits,denominator_all)
end

struct GridOutput{M<:AbstractMatrix} <: AbstractMatrix{Bounds}
    coarse::M
    gaps::GridGaps
end
Base.size(c::GridOutput) = size(c.coarse)
function Base.getindex(c::GridOutput,i::Int,j::Int)
    @boundscheck checkbounds(c,i,j)
    cell = c.coarse[i,j]
    d = c.gaps.digits
    iszero(d) && return cell
    pos = 1+2d*((i-1)*size(c,2)+j-1)
    function correction(k)
        parse(BigInt,SubString(c.gaps.payload,k,k+d-1);base=16)//c.gaps.denominator
    end
    Bounds(cell.lo-correction(pos),cell.hi+correction(pos+d))
end

function emit_grid_gaps(io,label,a)
    g = grid_gaps(a)
    println(io,"private def gaps",label," : DirectedGrid.Gaps ",size(a,1)," ",size(a,2),
            " := DirectedGrid.single ⟨hex_payload% ",sizeof(g.payload)," \"",g.payload,"\", ",g.digits,", ",g.denominator,", CenterRadius.word⟩")
    g
end

"""Verify the supplied numerical C after outward input and inward output rounding
on auxiliary dyadic grids. The exported theorem reconstructs all original
endpoints exactly. Increase bits when the coarser witnesses do not fit in C."""
function directed_grid_product(A::AbstractMatrix,B::AbstractMatrix,C::AbstractMatrix;
                               bits::Int=16,name="GridProduct")
    left,right,out = directed_inputs(A,B,C,bits,name)
    coarse = packed_interval_product(left,right,out,name)
    header = "namespace Intval2Lean.Generated.Case_$name\n"
    start = findfirst(header,coarse.source)
    stop = findlast("#intval2lean_check result",coarse.source)
    io = IOBuffer()
    println(io,"import Intval2Lean.PackedInterval\nimport Intval2Lean.DirectedGrid\n\n",
            header,"namespace Coarse")
    print(io,SubString(coarse.source,nextind(coarse.source,last(start)),prevind(coarse.source,first(stop))))
    println(io,"end Coarse")
    emit_grid_gaps(io,"A",left)
    emit_grid_gaps(io,"B",right)
    gaps = emit_grid_gaps(io,"C",out)
    grid_conclusion(io,"Coarse")
    finish_artifact(io,:mul,GridOutput(coarse.result,gaps),name)
end

function directed_factors(A,B,bits)
    bits >= 0 || throw(ArgumentError("fractional bits must be nonnegative"))
    product_shape(A,B)
    scale = big(1) << bits
    DirectedGridMatrix(A,scale,false), DirectedGridMatrix(B,scale,false)
end

function directed_inputs(A,B,C,bits,name)
    checked_name(name)
    Base.require_one_based_indexing(C)
    size(C)==(size(A,1),size(B,2)) || throw(DimensionMismatch("matrix product shape"))
    left,right = directed_factors(A,B,bits)
    left,right,DirectedGridMatrix(C,left.scale*right.scale,true)
end

function grid_conclusion(io,coarse;qualifier="")
    for key in ("A","B")
        println(io,qualifier,"def input$key := DirectedGrid.inset $coarse.input$key gaps$key")
        println(io,"theorem input$(key)_valid : Valid input$key := DirectedGrid.inset_valid $coarse.input$key gaps$key")
    end
    println(io,qualifier,"def output := DirectedGrid.outset $coarse.output gapsC")
    println(io,"theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) :=")
    println(io,"  DirectedGrid.enclosed gapsC $coarse.inputA_valid $coarse.inputB_valid $coarse.result X Y")
end

function write_grid_parts(directory,rootmod,name,label,a,height,modules,refs)
    parts = String[]
    for (group,ix) in enumerate(Iterators.partition(axes(a,1),height))
        tile = DirectedGridMatrix(view(a.original,ix,:),a.scale,a.inward)
        g = grid_gaps(tile;ascii=true)
        if isempty(g.payload)
            push!(parts,"⟨\"\",0,1,CenterRadius.word7⟩")
            continue
        end
        tag = label*"Gaps"*string(group)
        file = tag*".a7"
        mod = rootmod*tag
        write(joinpath(directory,file),g.payload)
        open(joinpath(directory,mod*".lean"),"w") do io
            println(io,"import Intval2Lean.HexData\nnamespace Intval2Lean.Generated.Case_",name)
            println(io,"def ",tag," : String := ascii_payload% ",sizeof(g.payload)," (include_str \"",file,"\")")
            println(io,"end Intval2Lean.Generated.Case_",name)
        end
        push!(modules,mod)
        push!(refs,mod)
        push!(parts,"⟨$tag,$(g.digits),$(g.denominator),CenterRadius.word7⟩")
    end
    m,n = size(a)
    "private noncomputable def gaps$label := DirectedGrid.grouped $m $n $height #["*join(parts,",")*"]"
end

"""Write a row-grouped proof for the original A, B and supplied C.
The coarse builder receives the outward input boxes and inward output boxes.
Exact endpoint corrections are streamed to separate kernel-checked literals."""
function write_directed_grid_product(directory::AbstractString,A::AbstractMatrix,B::AbstractMatrix,C::AbstractMatrix;
        bits::Int=16,name="GridProduct",rows_per_module::Int=32,gap_rows::Union{Nothing,Int}=nothing,
        coarse_builder=write_packed_product)
    left,right,out = directed_inputs(A,B,C,bits,name)
    rows_per_module>0 || throw(ArgumentError("rows_per_module must be positive"))
    height = isnothing(gap_rows) ? max(1,div(128*1024^2,20*max(size(A,2),size(B,2)))) : gap_rows
    height>0 || throw(ArgumentError("gap_rows must be positive"))
    dest = abspath(directory)
    ispath(dest) && throw(ArgumentError("output directory already exists: $dest"))
    mkpath(dirname(dest))
    mktempdir(dirname(dest)) do tmp
        bundle = joinpath(tmp,"bundle")
        inner = name*"Core"
        coarse = coarse_builder(bundle,left,right,out;name=inner,rows_per_module)
        rootmod = "Intval2LeanCase_"*name
        modules = copy(coarse.modules)
        imports = [last(modules)]
        refs = [write_grid_parts(bundle,rootmod,name,key,matrix,height,modules,imports)
                for (key,matrix) in (("A",left),("B",right),("C",out))]
        open(joinpath(bundle,rootmod*".lean"),"w") do io
            println(io,"import Intval2Lean.DirectedGrid")
            foreach(mod -> println(io,"import ",mod),imports)
            println(io,"namespace Intval2Lean.Generated.Case_",name)
            println(io,"set_option maxHeartbeats ",PACKED_HEARTBEATS)
            foreach(ref -> println(io,ref),refs)
            grid_conclusion(io,"Intval2Lean.Generated.Case_"*inner;qualifier="noncomputable ")
            println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_",name)
        end
        push!(modules,rootmod)
        write_module_index(bundle,modules)
        mv(bundle,dest)
        ProductFiles(dest,modules)
    end
end
