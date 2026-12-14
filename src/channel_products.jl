using LinearAlgebra: mul!

# File order agrees with the four matrix products in SeparableProduct.productBox.
const SEPARABLE_CHANNELS = ((:mid_mid,:mid,:mid), (:diff_diff,:diff,:diff),
                            (:mag_rad,:mag,:rad), (:rad_mag,:rad,:mag))
const CHANNEL_INTEGER_LIMIT = Int64(1)<<53

channel_value(::Val{:mid}, l, h) = l+h
channel_value(::Val{:diff},l, h) = abs(h)-abs(l)
channel_value(::Val{:mag}, l, h) = abs(l)+abs(h)
channel_value(::Val{:rad}, l, h) = h-l

function fill_channel!(dest,a,firstrow,kind)
    peak = Int64(0)
    for j in axes(dest,2), i in axes(dest,1)
        lo,hi = directed_indices(a,firstrow+i-1,j)
        -CHANNEL_INTEGER_LIMIT < lo <= hi < CHANNEL_INTEGER_LIMIT ||
            throw(ProofWitnessUnavailable("input coefficients exceed the binary64 integer bound"))
        v = channel_value(kind,Int64(lo),Int64(hi))
        abs(v) < CHANNEL_INTEGER_LIMIT ||
            throw(ProofWitnessUnavailable("transformed coefficient exceeds the binary64 integer bound"))
        @inbounds dest[i,j] = Float64(v)
        peak = max(peak,abs(v))
    end
    peak
end

function write_channel(path,left,right,leftkind,rightkind,height,rhs,lhs,answer,words)
    m,n = size(left)
    p = size(right,2)
    peakB = fill_channel!(rhs,right,1,Val(rightkind))
    peakA = Int64(0)
    open(path,"w") do io
        for first in 1:height:m
            h = min(height,m-first+1)
            x = view(lhs,1:h,:)
            z = view(answer,1:h,:)
            tileA = fill_channel!(x,left,first,Val(leftkind))
            bound = big(n)*tileA*peakB
            bound < CHANNEL_INTEGER_LIMIT ||
                throw(ProofWitnessUnavailable("ordinary dot products can exceed the binary64 exact integer range"))
            max_result = Int64(bound)
            peakA = max(peakA,tileA)
            mul!(z,x,rhs)
            # One contiguous little-endian vector per output row.
            for i in 1:h
                @inbounds for j in 1:p
                    value = Int64(z[i,j])
                    -max_result <= value <= max_result || error("numerical candidate exceeds its dot-product bound")
                    words[j] = htol(value)
                end
                write(io,words)
            end
        end
    end
    (;max_abs_A=peakA,max_abs_B=peakB,absolute_sum_bound=Int64(big(n)*peakA*peakB))
end

function with_channel_streams(f,directory)
    streams = IOStream[]
    try
        for (label,_,_) in SEPARABLE_CHANNELS
            push!(streams,open(joinpath(directory,string(label)*".i64le"),"r"))
        end
        f(streams)
    finally
        foreach(close,streams)
    end
end

"""Visit each untrusted four-channel product row in order. Buffers passed to f
are reused on the next row. All entries are signed Int64 in host byte order."""
function foreach_channel_row(f,directory,m,p)
    bytes = Base.checked_mul(Base.checked_mul(m,p),sizeof(Int64))
    with_channel_streams(directory) do streams
        all(io->filesize(io)==bytes,streams) || error("unexpected channel product file length")
        rows = ntuple(_->Vector{Int64}(undef,p),4)
        for i in 1:m
            for (stream,row) in zip(streams,rows)
                read!(stream,row)
                if ENDIAN_BOM != 0x04030201
                    map!(ltoh,row,row)
                end
            end
            f(i,rows)
        end
    end
end

function check_channel_enclosures(directory,out)
    # Widen before arithmetic so independently supplied files cannot overflow.
    failures = 0
    first_failure = nothing
    min_lower, min_upper = nothing,nothing
    m,p = size(out)
    failed_columns=zeros(Int,p)
    foreach_channel_row(directory,m,p) do i,rows
        mid,diff,mag_rad,rad_mag = rows
        for j in 1:p
            lo,hi = directed_indices(out,i,j)
            center = @inbounds widen(mid[j])+diff[j]
            radius = @inbounds widen(mag_rad[j])+rad_mag[j]
            lower = center-radius - 4*widen(lo)
            upper = 4*widen(hi) - (center+radius)
            min_lower = isnothing(min_lower) ? lower : min(min_lower,lower)
            min_upper = isnothing(min_upper) ? upper : min(min_upper,upper)
            if lower < 0 || upper < 0
                failures += 1
                failed_columns[j]+=1
                isnothing(first_failure) && (first_failure=(i,j))
            end
        end
    end
    (;failures,failed_columns,first_failure,min_lower,min_upper,checked=m*p)
end

# Write a complete set atomically, whether C was supplied or is being proposed.
function build_channels(f,directory,left,right,panel_rows)
    panel_rows>0 || throw(ArgumentError("panel_rows must be positive"))
    bits=left.bits
    m,n = size(left)
    p = size(right,2)
    height = min(m,panel_rows)
    dest = abspath(directory)
    ispath(dest) && throw(ArgumentError("output directory already exists: $dest"))
    mkpath(dirname(dest))
    mktempdir(dirname(dest)) do tmp
        info = Dict{String,Any}("format"=>"intval2lean-integer-channels-v1",
            "rows"=>m,"inner"=>n,"columns"=>p,"fraction_bits"=>bits,"panel_rows"=>height,
            "ordering"=>"row-major, little-endian signed int64","files"=>Dict{String,Any}())
        # Reuse the one full Float64 right operand for all four BLAS passes.
        rhs = Matrix{Float64}(undef,n,p)
        lhs = Matrix{Float64}(undef,height,n)
        answer = Matrix{Float64}(undef,height,p)
        words = Vector{Int64}(undef,p)
        for (label,leftkind,rightkind) in SEPARABLE_CHANNELS
            file = string(label)*".i64le"
            t = @elapsed stats=write_channel(joinpath(tmp,file),left,right,leftkind,rightkind,
                                             height,rhs,lhs,answer,words)
            info["files"][file] = Dict("seconds"=>t,"bytes"=>filesize(joinpath(tmp,file)),
                "max_abs_left"=>stats.max_abs_A,"max_abs_right"=>stats.max_abs_B,
                "absolute_sum_bound"=>stats.absolute_sum_bound)
            @info "wrote candidate integer product" file seconds=t
        end
        result=f(tmp,info)
        open(joinpath(tmp,"channels.toml"),"w") do io
            TOML.print(io,info;sorted=true)
        end
        mv(tmp,dest)
        result
    end
end

"""Precompute the four ordinary signed integer product witnesses. Numerical BLAS
outputs are candidates. Lean independently checks integer product identities
and the relation to the exact submitted interval data. Files are row-major,
little-endian Int64. The manifest records the denominator of both margins."""
function write_product_channels(directory,A,B,C;bits::Int=14,panel_rows::Int=128)
    left,right,out = directed_inputs(A,B,C,bits,"Channels")
    build_channels(directory,left,right,panel_rows) do tmp,info
        t = @elapsed checks = check_channel_enclosures(tmp,out)
        info["numeric_comparison_s"]=t
        info["checked_entries"]=checks.checked
        info["failed_entries"]=checks.failures
        info["failures_by_column"]=checks.failed_columns
        isnothing(checks.first_failure) || (info["first_failure"]=collect(checks.first_failure))
        info["min_lower_margin_numerator"]=string(checks.min_lower)
        info["min_upper_margin_numerator"]=string(checks.min_upper)
        info["margin_denominator"]=string(4*out.scale)
        info
    end
end

"""
    C = write_product_channels(directory,A,B; bits=14, panel_rows=128)

Compute four Float64 BLAS products on integer grids and propose endpoint pairs
from those same witnesses. Pass `C` and `channels=directory` to the directory
form of `product_proof` with the same precision. Only Lean verifies the result.
The four-argument form checks an existing C and returns a manifest instead.
"""
function write_product_channels(directory,A::AbstractMatrix,B::AbstractMatrix;
                                bits::Int=14,panel_rows::Int=128)
    0 <= bits <= 537 || throw(ArgumentError("the output grid must fit in binary64"))
    left,right=directed_factors(A,B,bits)
    m,p=size(A,1),size(B,2)
    build_channels(directory,left,right,panel_rows) do tmp,info
        C=Matrix{Tuple{Float64,Float64}}(undef,m,p)
        unit=ldexp(1.0,-2bits)
        # Each input word from write_channel has magnitude below 2^53. The
        # four-word sums fit Int64, and their rounded quarters fit binary64.
        elapsed=@elapsed foreach_channel_row(tmp,m,p) do i,rows
            mid,diff,mag_rad,rad_mag=rows
            for j in 1:p
                center=mid[j]+diff[j]
                radius=mag_rad[j]+rad_mag[j]
                lo,hi=fld(center-radius,4),cld(center+radius,4)
                lo<=hi || throw(ProofWitnessUnavailable("unordered output at ($i,$j)"))
                C[i,j]=(lo*unit,hi*unit)
            end
        end
        info["output_generation_s"]=elapsed
        C
    end
end
