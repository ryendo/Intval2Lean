# An Ozaki-style splitting for real, finite binary64 sparse point matrices.
# This proposes boxes only. No floating-point result is an axiom in Lean.

# Return an exact common denominator 2^d and the bit length of the largest
# scaled magnitude. Subnormal numbers use the same integer decomposition.
function sp_dyadic_scale(A)
    d, top = 0, typemin(Int)
    for j in axes(A,2)
        last = 0
        for k in nzrange(A,j)
            i = rowvals(A)[k]
            last < i <= size(A,1) || throw(ArgumentError("noncanonical sparse column $j"))
            last = i
            x = nonzeros(A)[k]
            isfinite(x) || throw(ArgumentError("expected finite binary64 inputs"))
            iszero(x) && continue
            sig, e, _ = float_grid_parts(x)
            d = max(d,-e-trailing_zeros(sig))
            top = max(top,e+64-leading_zeros(sig))
        end
    end
    d, max(1,d+top)
end

# Use the narrowest common width that preserves both minimum slice counts.
# Decreasing the last retained bit shrinks the error of the low-low omission.
function sp_width(k,ma,mb)
    guard = k <= 1 ? 0 : ndigits(k-1; base=2)
    limit = (53-guard) ÷ 2
    limit > 0 || throw(ProofWitnessUnavailable("too many terms for exact binary64 channels"))
    max(cld(ma,cld(ma,limit)),cld(mb,cld(mb,limit))), guard
end

# Split integer magnitudes into w-bit slices. Zero slices consume no arithmetic.
# Only the significand and the offset within one slice enter the UInt128.
function sp_split(A,d,w)
    offsets = Int[1]
    limbs = Tuple{Int,Float64}[]
    low = Float64[]
    mask = (UInt128(1)<<w)-1
    for x in nonzeros(A)
        sig,e,neg = float_grid_parts(x)
        tail = 0.0
        if !iszero(sig)
            tz = trailing_zeros(sig)
            order,shift = divrem(e+d+tz,w)
            u = UInt128(sig>>tz)<<shift
            while !iszero(u)
                a = Float64(UInt64(u & mask))
                neg && (a = -a)
                iszero(order) && (tail = a)
                iszero(a) || push!(limbs,(order,a))
                order += 1
                u >>= w
            end
        end
        push!(offsets,length(limbs)+1)
        push!(low,tail)
    end
    (;offsets,limbs,low)
end

# The two adjacent binary64 bounds on z / 2^d. First round the *integer*
# magnitude down to the normal or subnormal grid. The remaining conversion
# and exponent adjustment are exact, avoiding a second rounding at underflow.
function sp_outward(z,d)
    iszero(z) && return (0.0,0.0)
    a = abs(z)
    shift = max(0,ndigits(a; base=2)-53,d-1074)
    lo = ldexp(Float64(UInt64(a>>shift)),shift-d)
    hi = trailing_zeros(a) >= shift ? lo : nextfloat(lo)
    z < 0 ? (-hi,-lo) : (lo,hi)
end

# Both roundings are fixed exactly when the open gap between two adjacent
# binary64 numbers contains the whole error interval. At a bin boundary
# or an exact binary64 value, recompute the deferred channel.
function sp_inside_bin(z::T,err::T,d) where {T<:Integer}
    a = abs(z)
    a > err || return false
    shift = max(0,ndigits(a; base=2)-53,d-1074)
    T === Int128 && shift >= 127 && return true  # a + err < 2^126 here
    unit = one(T) << shift
    r = a & (unit-1)
    err < r && r < unit-err
end

function sp_reconstruct(::Type{T},acc,i,na,nb,w) where {T<:Integer}
    z = zero(T)
    for v in 0:nb-1, u in 0:na-1
        s = acc[1+u+na*v,i]
        iszero(s) || (z += T(Int64(s)) << (w*(u+v)))
    end
    z
end

function sp_split_product(::Type{T},A,B,d,w,na,nb,a,b,skip_low) where {T<:Integer}
    m,p = size(A,1),size(B,2)
    # One accumulator per active row and slice pair, reused across columns.
    big(m)*na*nb <= 2^23 || throw(ProofWitnessUnavailable("sparse slice workspace exceeds 64 MiB"))
    sums = zeros(Float64,na*nb,m)
    seen = zeros(Int,m)
    hits = zeros(Int,m)
    pending = falses(m)
    partial = Vector{T}(undef,skip_low ? m : 0)
    touched = Int[]
    colptr, indices, values = Int[1], Int[], Bounds[]
    maxpair = ((one(T)<<w)-1)^2
    for j in 1:p
        empty!(touched)
        for h in nzrange(B,j)
            k = rowvals(B)[h]
            for g in nzrange(A,k)
                i = rowvals(A)[g]
                if seen[i] != j
                    push!(touched,i)
                    seen[i] = j
                    hits[i] = 0
                    fill!(view(sums,:,i),0.0)
                end
                for y in b.offsets[h]:b.offsets[h+1]-1, x in a.offsets[g]:a.offsets[g+1]-1
                    u,ax = a.limbs[x]
                    v,by = b.limbs[y]
                    if skip_low && iszero(u+v)
                        hits[i] += 1
                    else
                        sums[1+u+na*v,i] += ax*by
                    end
                end
            end
        end
        sort!(touched)
        # A missing low-low product has magnitude at most (2^w-1)^2.
        # Only omit it when *both* directed roundings are fixed on the
        # resulting interval. Revisit ambiguous cells in this column only.
        if skip_low
            retry = false
            for i in touched
                iszero(hits[i]) && continue
                partial[i] = sp_reconstruct(T,sums,i,na,nb,w)
                if !sp_inside_bin(partial[i],hits[i]*maxpair,d)
                    pending[i] = true
                    retry = true
                end
            end
            if retry
                for h in nzrange(B,j)
                    iszero(b.low[h]) && continue
                    for g in nzrange(A,rowvals(B)[h])
                        i = rowvals(A)[g]
                        pending[i] && !iszero(a.low[g]) && (sums[1,i] += a.low[g]*b.low[h])
                    end
                end
            end
        end
        for i in touched
            if iszero(hits[i])
                z = sp_reconstruct(T,sums,i,na,nb,w)
            else
                z = pending[i] ? partial[i] + T(Int64(sums[1,i])) : partial[i]
                pending[i] = false
            end
            iszero(z) && continue
            l,u = sp_outward(z,d)
            isfinite(l) && isfinite(u) || throw(ProofWitnessUnavailable("no finite binary64 product enclosure at ($i,$j)"))
            push!(indices,i)
            push!(values,Bounds(l,u))
        end
        push!(colptr,length(values)+1)
    end
    SparseMatrixCSC(m,p,colptr,indices,values)
end

"""
    sparse_product_candidate(A, B; skip_low=false)

Propose tight outward binary64 endpoints for the exact product of two finite
binary64 CSC point matrices. Use exact floating-point slice products and
integer recombination. With `skip_low=true` defer the low-low channel when
an error bound fixes both roundings. Verify the proposal with
`verify(product_proof(A,B,C; backend=:sparse_point))`.
"""
function sparse_product_candidate(A::SparseMatrixCSC{Float64},B::SparseMatrixCSC{Float64};
                                  skip_low::Bool=false)
    m,n,p = product_shape(A,B)
    da,ma = sp_dyadic_scale(A)
    db,mb = A === B ? (da,ma) : sp_dyadic_scale(B)
    counts = zeros(Int,m)
    for i in rowvals(A)
        counts[i] += 1
    end
    k = max(1,min(maximum(counts),maximum(j -> length(nzrange(B,j)),1:p)))
    w,guard = sp_width(k,ma,mb)
    # Every partial sum of a fixed slice pair is an integer of magnitude
    # at most k*(2^w-1)^2 < 2^53, irrespective of cancellation or ordering.
    a = sp_split(A,da,w)
    b = A === B ? a : sp_split(B,db,w)
    # Allow room for an extra low-low error bound even for tiny inputs.
    T = max(ma+mb,2*w)+guard <= 125 ? Int128 : BigInt
    sp_split_product(T,A,B,da+db,w,cld(ma,w),cld(mb,w),a,b,skip_low)
end
