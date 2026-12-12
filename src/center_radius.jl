# The serialized endpoints are also the backing store for the Julia result.
# Indexing it computes one rational dot product and never consults the caller's matrices.
struct CenterData <: AbstractMatrix{Bounds}
    shape::Tuple{Int,Int}
    digits::Int
    payload::String
    offset::BigInt
    denominator::BigInt
    ieee::Bool
    ascii::Bool
end

Base.size(d::CenterData) = d.shape
function Base.getindex(d::CenterData,i::Int,j::Int)
    @boundscheck checkbounds(d,i,j)
    start = 1 + 2*((i-1)*size(d,2)+j-1)*d.digits
    function endpoint(pos)
        field = SubString(d.payload,pos,pos+d.digits-1)
        if d.ascii
            T = d.ieee ? UInt64 : BigInt
            value = foldl((acc,b) -> (acc << 7)+b,codeunits(field);init=zero(T))
        else
            value = parse(d.ieee ? UInt64 : BigInt,field;base=16)
        end
        d.ieee && return Q(reinterpret(Float64,value))
        (value-d.offset)//d.denominator
    end
    Bounds(endpoint(start),endpoint(start+d.digits))
end

# This path widens binary16/32 values to binary64 exactly. Other endpoint types
# use the exact rational grid. Hexadecimal avoids Julia/Lean decimal conversions.
const SmallFloat = Union{Float16,Float32,Float64}
float_cell(::Type) = false
float_cell(::Type{<:SmallFloat}) = true
float_cell(::Type{<:Tuple{SmallFloat,SmallFloat}}) = true
float_cell(::Type{<:Union{Interval{T},BareInterval{T}}}) where {T<:SmallFloat} = true
float_ends(x::SmallFloat) = (x,x)
float_ends(x::Tuple) = x
float_ends(x::Union{Interval,BareInterval}) = (inf(x),sup(x))

const HEX_DIGITS = codeunits("0123456789abcdef")
function put_hex!(bytes, pos, word::UInt64, digits)
    for k in pos+digits-1:-1:pos
        @inbounds bytes[k] = HEX_DIGITS[1+Int(word & 0xf)]
        word >>= 4
    end
end

function put_ascii!(bytes,pos,word,digits)
    for k in pos+digits-1:-1:pos
        @inbounds bytes[k] = UInt8(word & 0x7f)
        word >>= 7
    end
end

function center_data(A; ascii=false)
    Base.require_one_based_indexing(A)
    m,n = size(A)
    if float_cell(eltype(A))
        digits = ascii ? 10 : 16
        encode! = ascii ? put_ascii! : put_hex!
        bytes = Vector{UInt8}(undef,Base.checked_mul(2digits,length(A)))
        pos = 1
        for i in 1:m, j in 1:n
            l,h = float_ends(A[i,j])
            isfinite(l) && isfinite(h) && l <= h || throw(ArgumentError("expected finite ordered endpoints"))
            encode!(bytes,pos,reinterpret(UInt64,Float64(l)),digits)
            encode!(bytes,pos+digits,reinterpret(UInt64,Float64(h)),digits)
            pos += 2digits
        end
        return CenterData((m,n),digits,String(bytes),0,1,true,ascii)
    end
    scale, mag = packed_grid(A)
    offset = numerator(mag*scale)
    digits = ascii ? cld(ndigits(2offset;base=2),7) : packed_digits(offset)
    bytes = Vector{UInt8}(undef,Base.checked_mul(2digits,length(A)))
    pos = 1
    for i in 1:m, j in 1:n
        l,h = packed_endpoints(A[i,j])
        for v in (l,h)
            z = numerator(v)*div(scale,denominator(v)) + offset
            if ascii
                put_ascii!(bytes,pos,z,digits)
            else
                copyto!(bytes,pos,codeunits(string(z;base=16,pad=digits)),1,digits)
            end
            pos += digits
        end
    end
    CenterData((m,n),digits,String(bytes),offset,scale,false,ascii)
end

struct Quantization
    block::Tuple{Int,Int}
    exponents::Matrix{Int}
end

function floor_log2(q::Q)
    e = ndigits(numerator(q);base=2)-ndigits(denominator(q);base=2)
    q < Q(2)^e ? e-1 : e
end

struct SuppliedCenters
    values::CenterData
end

function center_strategy(A, centers::AbstractMatrix, bits, block)
    size(centers)==size(A) || throw(DimensionMismatch("one center per input entry"))
    if !(eltype(centers)<:Endpoint)
        all(centers) do c
            l,h = packed_endpoints(c)
            l==h
        end || throw(ArgumentError("supplied centers must be points"))
    end
    SuppliedCenters(center_data(centers))
end

function center_choices(centers)
    centers isa Symbol && return centers,centers
    centers isa Tuple && length(centers)==2 || throw(ArgumentError("supply a strategy or two center matrices"))
    centers
end

function center_strategy(A, centers, bits, block)
    centers in (:midpoint,:zero) && return centers
    centers === :quantized || throw(ArgumentError("choose :midpoint, :zero or :quantized"))
    bits >= 2 || throw(ArgumentError("quantization needs at least two bits"))
    h,w = isnothing(block) ? size(A) : block
    min(h,w)>0 || throw(ArgumentError("block dimensions must be positive"))
    exponents = zeros(Int,cld(size(A,1),h),cld(size(A,2),w))
    for ix in CartesianIndices(exponents)
        r,c = Tuple(ix)
        mag = zero(Q)
        for i in 1+(r-1)*h:min(r*h,size(A,1)), j in 1+(c-1)*w:min(c*w,size(A,2))
            l,u = packed_endpoints(A[i,j])
            mag = max(mag,abs((Q(l)+u)/2))
        end
        if !iszero(mag)
            largest = (big(1) << (bits-1))-1
            limit = mag/largest
            e = floor_log2(limit)
            exponents[ix] = Q(2)^e < limit ? e+1 : e
        end
    end
    Quantization((h,w),exponents)
end

center_at(v, strategy::Symbol, i, j) = strategy === :midpoint ? (v.lo+v.hi)/2 : zero(Q)
center_at(v, g::SuppliedCenters, i, j) = g.values[i,j].lo
function center_at(v, g::Quantization, i, j)
    e = g.exponents[cld(i,g.block[1]),cld(j,g.block[2])]
    step = Q(2)^e
    step * floor(BigInt,(v.lo+v.hi)/(2step)+1//2)
end

struct CenterProduct{S,T} <: AbstractMatrix{Bounds}
    a::CenterData
    b::CenterData
    left::S
    right::T
end
Base.size(p::CenterProduct) = (size(p.a,1),size(p.b,2))
function Base.getindex(p::CenterProduct,i::Int,j::Int)
    @boundscheck checkbounds(p,i,j)
    center, radius = zero(Q), zero(Q)
    for k in axes(p.a,2)
        x,y = p.a[i,k],p.b[k,j]
        c,d = center_at(x,p.left,i,k), center_at(y,p.right,k,j)
        u,v = max(c-x.lo,x.hi-c), max(d-y.lo,y.hi-d)
        center += c*d
        radius += abs(c)*v + u*abs(d) + u*v
    end
    Bounds(center-radius,center+radius)
end

center_decode(d) = d.ieee ? "binary64" : "(grid $(d.offset) $(d.denominator))"

literal_check(d) = d.ascii ? "ascii_payload%" : "hex_payload%"
word_reader(d) = d.ascii ? "word7" : "word"

function emit_center_input(io,label,d,strategy,payload)
    m,n = size(d)
    println(io,"private def data$label : Data $m $n := ⟨",literal_check(d)," ",sizeof(d.payload),
            " ",payload,", ",d.digits,", ",center_decode(d),", ",word_reader(d),"⟩")
    println(io,"def input$label := data$label.boxes")
    println(io,"theorem input$(label)_valid : Valid input$label := data$label.valid")
    emit_cover(io,label,strategy)
end

function emit_cover(io,label,strategy; qualifier="")
    expr = if strategy === :midpoint
        "midpoint input$label"
    elseif strategy === :zero
        "around input$label 0"
    elseif strategy isa SuppliedCenters
        d = strategy.values
        m,n = size(d)
        println(io,"private def centers$label : Data $m $n := ⟨hex_payload% ",sizeof(d.payload),
                " \"",d.payload,"\", ",d.digits,", ",center_decode(d),", word⟩")
        "around input$label (fun i j => (centers$label.boxes i j).lo)"
    else
        h,w = strategy.block
        vals = strategy.exponents
        offset = max(0,-minimum(vals))
        digits = max(1,ndigits(maximum(vals)+offset;base=16))
        encoded = join(string(vals[i,j]+offset;base=16,pad=digits) for i in axes(vals,1) for j in axes(vals,2))
        "quantized input$label ⟨$h,$w,$(size(vals,2)),$digits,$offset,\"$encoded\"⟩"
    end
    println(io,qualifier,"def cover$label := ",expr)
end

function synthesize_center_product(A,B,centers,bits,block;ascii=false)
    min(size(A)...,size(B)...)>0 || throw(ArgumentError("matrix dimensions must be positive"))
    size(A,2)==size(B,1) || throw(DimensionMismatch("matrix product inner dimension"))
    a,b = center_data(A;ascii),center_data(B;ascii)
    left,right = center_choices(centers)
    CenterProduct(a,b,center_strategy(A,left,bits,block),center_strategy(B,right,bits,block))
end

function emit_center_product(io,p,name,payload,result)
    println(io,"import Intval2Lean.CenterRadius\n\nnamespace Intval2Lean.Generated.Case_",name)
    println(io,"open Intval2Lean.CenterRadius")
    emit_center_input(io,"A",p.a,p.left,payload("A",p.a))
    emit_center_input(io,"B",p.b,p.right,payload("B",p.b))
    emit_center_conclusion(io,result)
end

function emit_center_conclusion(io,result;qualifier="")
    if isnothing(result)
        println(io,qualifier,"def output := productBox coverA coverB")
        term = "enclosed coverA coverB X Y"
    else
        boxesdef(io,"output",result)
        term = "enclosed_in coverA coverB output (by decide +kernel) X Y"
    end
    println(io,"theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) :=\n  ",term)
end

"""Prove a structured interval product. Index p.result[i,j] to evaluate a single entry.
With result=C, check the structured enclosure fits inside the exact submitted bounds."""
function center_radius_product(A::AbstractMatrix,B::AbstractMatrix; name="CenterProduct",
                               centers=:midpoint,bits::Int=8,block::Union{Nothing,Tuple{Int,Int}}=nothing,result=nothing)
    checked_name(name)
    p = synthesize_center_product(A,B,centers,bits,block)
    c = isnothing(result) ? nothing : boxmatrix(result,size(p))
    io = IOBuffer()
    emit_center_product(io,p,name,(_,d)->"\""*d.payload*"\"",c)
    finish_artifact(io,:mul,isnothing(c) ? p : c,name)
end

# Each part is compiled with the small literal reader. The final theorem imports
# the literals from .olean files and does not re-elaborate the endpoint payloads.
function write_center_groups(tmp,mod,name,A,B,height,centers,bits,block)
    modules = String[]
    inputs = IOBuffer()
    left,right = center_choices(centers)
    for (label,factor,choice) in (("A",A,left),("B",B,right))
        m,n = size(factor)
        parts = String[]
        for (g,ix) in enumerate(Iterators.partition(1:m,height))
            d = center_data(view(factor,ix,:);ascii=true)
            ref = label*string(g)
            file = ref*".a7"
            part = mod*ref
            write(joinpath(tmp,file),d.payload)
            open(joinpath(tmp,part*".lean"),"w") do io
                println(io,"import Intval2Lean.HexData\nnamespace Intval2Lean.Generated.Case_",name)
                println(io,"def ",ref," : String := ascii_payload% ",sizeof(d.payload)," (include_str \"",file,"\")")
                println(io,"end Intval2Lean.Generated.Case_",name)
            end
            push!(modules,part)
            push!(parts,"⟨$ref,$(d.digits),$(center_decode(d)),word7⟩")
        end
        println(inputs,"private noncomputable def parts$label : Array (Data $height $n) := #[",join(parts,","),"]")
        println(inputs,"noncomputable def input$label := grouped $m $n $height parts$label")
        println(inputs,"theorem input$(label)_valid : Valid input$label := grouped_valid $m $n $height parts$label")
        emit_cover(inputs,label,center_strategy(factor,choice,bits,block);qualifier="noncomputable ")
    end
    open(joinpath(tmp,mod*".lean"),"w") do io
        println(io,"import Intval2Lean.CenterRadius")
        foreach(part -> println(io,"import ",part),modules)
        println(io,"namespace Intval2Lean.Generated.Case_",name,"\nopen Intval2Lean.CenterRadius")
        write(io,take!(inputs))
        emit_center_conclusion(io,nothing;qualifier="noncomputable ")
        println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_",name)
    end
    push!(modules,mod)
end

"""Write the structured theorem and its exact endpoint payloads to a new directory.
Lean embeds the sidecars as kernel string literals. Large inputs are encoded row
group by row group. Use rows_per_module to set a specific group height."""
function write_center_radius_product(directory::AbstractString,A::AbstractMatrix,B::AbstractMatrix;
        name="CenterProduct",centers=:midpoint,bits::Int=8,block::Union{Nothing,Tuple{Int,Int}}=nothing,
        rows_per_module::Union{Nothing,Int}=nothing)
    checked_name(name)
    min(size(A)...,size(B)...)>0 || throw(ArgumentError("matrix dimensions must be positive"))
    size(A,2)==size(B,1) || throw(DimensionMismatch("matrix product inner dimension"))
    Base.require_one_based_indexing(A,B)
    dest = abspath(directory)
    ispath(dest) && throw(ArgumentError("output directory already exists: $dest"))
    mkpath(dirname(dest))
    mod = "Intval2LeanCase_"*name
    height = rows_per_module
    if isnothing(height) && length(A)+length(B)>2*1024^2
        height = max(1,div(128*1024^2,20*max(size(A,2),size(B,2))))
    end
    isnothing(height) || height>0 || throw(ArgumentError("rows_per_module must be positive"))
    modules = mktempdir(dirname(dest)) do tmp
        if isnothing(height)
            p = synthesize_center_product(A,B,centers,bits,block;ascii=true)
            open(joinpath(tmp,mod*".lean"),"w") do io
                function sidecar(label,d)
                    file = label*".a7"
                    write(joinpath(tmp,file),d.payload)
                    "(include_str \"$file\")"
                end
                emit_center_product(io,p,name,sidecar,nothing)
                println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_",name)
            end
            mods = [mod]
        else
            mods = write_center_groups(tmp,mod,name,A,B,height,centers,bits,block)
        end
        write_module_index(tmp,mods)
        mv(tmp,dest)
        mods
    end
    ProductFiles(dest,modules)
end
