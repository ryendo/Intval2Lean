# A rotation of the k coefficients of each right-hand block makes its central
# convolution digit the requested scalar product. Each word is written once.
function convolution_parameters(left::DirectedGridMatrix,right::DirectedGridMatrix,
                                out::DirectedGridMatrix,K::Int)
    m,n=size(left)
    p=size(right,2)
    min(m,n,p)>0 && K>0 && n%K==0 ||
        throw(ArgumentError("expected positive dimensions and a block length dividing the inner dimension"))
    size(right,1)==n && size(out)==(m,p) || throw(DimensionMismatch("matrix product shape"))
    Base.require_one_based_indexing(left,right,out)
    !left.inward && !right.inward && out.inward ||
        throw(ArgumentError("expected outward factor grids and an inward output grid"))
    out.scale==left.scale*right.scale || throw(ArgumentError("incompatible grids for a product"))
    function layout(grid)
        scale,mag=packed_grid(grid)
        bulk_layout(numerator(scale*mag))
    end
    aLayout,bLayout,cLayout=layout(left),layout(right),layout(out)
    a,d,c=aLayout.cap,bLayout.cap,cLayout.cap
    H=big(n)*(2a)*(2d)
    M=max(4H,4c)
    # Input word layouts and the central convolution use radix q. The output
    # comparison uses q^K, with its top bit reserved as a guard.
    need=max(ndigits(2H;base=2),ndigits(2max(a,d);base=2)+1,
             aLayout.bits,bLayout.bits,cld(cLayout.bits,K),cld(ndigits(2M;base=2)+1,K))
    w=Base.checked_mul(4,cld(need,4))
    q=big(1)<<w
    function ones(count,stride)
        numerator=(big(1)<<Base.checked_mul(count,stride))-1
        div(numerator,(big(1)<<stride)-1)
    end
    elemsB=Base.checked_mul(p,K)
    outStride=Base.checked_mul(w,K)
    onesA=ones(n,w)
    onesB=ones(elemsB,w)
    smallOnes=ones(K,w)
    longOnes=ones(Base.checked_add(K-1,elemsB),w)
    onesOut=ones(p,outStride)
    mask=(q-1)*onesOut
    (;m,n,p,G=n÷K,K,w,q,H,M,a,d,c,aLayout,bLayout,cLayout,da=left.scale,db=right.scale,
      onesA,onesB,smallOnes,longOnes,onesOut,mask)
end

# The accumulator and GMP both use little-endian bytes. The low digit for
# position k starts at k*stride, including a possible four-bit displacement.
@inline function convolution_digit!(buf,pos,nibble,v)
    if nibble
        @inbounds buf[pos] |= UInt8(v & 15)<<4
        v >>= 4
        pos += 1
    end
    while !iszero(v)
        @inbounds buf[pos] |= UInt8(v & 255)
        v >>= 8
        pos += 1
    end
end

convolution_narrow(x::BigInt) = x <= typemax(Int128)÷4 ? Int128(x) : x

function convolution_words(readentry,L,stride,layout,bias,ones)
    stride>0 && stride%4==0 && stride>=layout.bits && stride>=ndigits(2bias;base=2) ||
        throw(ArgumentError("convolution digit stride is too small or not nibble-aligned"))
    bytes=cld(Base.checked_mul(L,stride),8)
    fields=ntuple(_->zeros(UInt8,bytes),6)
    off=convolution_narrow(layout.offset)
    correction=convolution_narrow(bias)
    lowLimit=convolution_narrow((big(1)<<layout.bits)-1)
    # If upper bounds fit the producer's machine integers, no BigInt object
    # is allocated in the inner loop. The arbitrary-precision path is exact.
    for k in 1:L
        l,h,z=readentry(k)
        lower=widen(l)+off
        width=widen(h)-l
        0<=lower<=lowLimit && 0<=width<=lowLimit ||
            throw(ProofWitnessUnavailable("endpoint exceeds its convolution layout at position $k"))
        place=(k-1)*stride
        pos=(place>>3)+1
        nibble=!iszero(place&4)
        convolution_digit!(fields[1],pos,nibble,lower)
        convolution_digit!(fields[2],pos,nibble,width)
        for t in 1:4
            -correction<=z[t]<=correction ||
                throw(ProofWitnessUnavailable("channel exceeds its convolution bound at position $k"))
            convolution_digit!(fields[t+2],pos,nibble,z[t]+correction)
        end
    end
    values=map(fields) do field
        result=BigInt(0)
        Base.GMP.MPZ.import!(result,length(field),-1,1,0,0,field)
        result
    end
    b=bias*ones
    (;lo=values[1],width=values[2],scores=ntuple(t->values[t+2]-b,4))
end

@inline function convolution_entry(a,i,j)
    l,h=directed_indices(a,i,j)
    x,y=widen(l),widen(h)
    l,h,(x+y,abs(y)-abs(x),abs(x)+abs(y),y-x)
end

"""Pack one complete outward factor row with the first inner coordinate in
the least significant field. Scores follow mid, magnitude difference,
magnitude sum and radius order and may be negative."""
function convolution_source_words(left::DirectedGridMatrix,i::Int,t)
    checkbounds(left,i,1)
    size(left,2)==t.n && left.scale==t.da || throw(DimensionMismatch("left convolution row"))
    convolution_words(t.n,t.w,t.aLayout,2t.a,t.onesA) do k
        convolution_entry(left,i,k)
    end
end

"""Pack a K-row block of the right factor in column order, reversing the K
inner indices within each column."""
function convolution_block_words(right::DirectedGridMatrix,g::Int,t)
    1<=g<=t.G || throw(BoundsError(right,g))
    size(right)==(t.n,t.p) && right.scale==t.db || throw(DimensionMismatch("right convolution block"))
    convolution_words(t.p*t.K,t.w,t.bLayout,2t.d,t.onesB) do idx
        col,within=divrem(idx-1,t.K)
        convolution_entry(right,g*t.K-within,col+1)
    end
end

"""Pack one inward output row and the four signed integer witness rows. Their
scores use radix q^K, in the same tag order as the four input vectors."""
function convolution_output_words(out::DirectedGridMatrix,i::Int,channelRows,t; stride=t.K*t.w, ones=t.onesOut)
    checkbounds(out,i,1)
    size(out,2)==t.p && out.scale==t.da*t.db || throw(DimensionMismatch("output convolution row"))
    length(channelRows)==4 && all(r->length(r)==t.p,channelRows) ||
        throw(DimensionMismatch("expected four channel rows with one entry per column"))
    convolution_words(t.p,stride,t.cLayout,t.H,ones) do j
        l,h=directed_indices(out,i,j)
        l,h,ntuple(k->channelRows[k][j],4)
    end
end

# A stage keeps h contiguous source digits and moves the next h digits into
# their final half-block. The intersection mask removes every unwanted copy.
function compact_convolution_parameters(t,enabled)
    enabled || return nothing
    bits=4*cld(max(t.w,t.cLayout.bits),4)
    stride=t.w*t.K
    spread_parameters(t.p,bits,stride)
end

function spread_parameters(len,bits,stride)
    (len<=1 || stride<2bits) && return nothing
    count=nextpow(2,len)
    numerator=(big(1)<<Base.checked_mul(stride,count))-1
    steps=Tuple{Int,BigInt}[]
    h=count÷2
    while h>0
        runmask=(big(1)<<(h*bits))-1
        period=(big(1)<<(h*stride))-1
        push!(steps,((stride-bits)*h,runmask*div(numerator,period)))
        h÷=2
    end
    ones=((big(1)<<Base.checked_mul(bits,len))-1)÷((big(1)<<bits)-1)
    (;bits,ones,steps)
end

# The masks are shared by every row. The ordinary Lean arithmetic expression
# remains part of each proof. Numbers in the source and .olean stay compact.
function emit_convolution_spread(io,lit,compact;source=false)
    println(io,"def compactWidth : ℕ := ",compact.bits)
    println(io,"def spreadSteps : List (ℕ × ℕ) := [")
    for (i,(shift,mask)) in enumerate(compact.steps)
        println(io,"  (",shift,", ",lit(mask),")",i==length(compact.steps) ? "" : ",")
    end
    println(io,"]")
    println(io,"def spreadOutput (x : ℕ) : ℕ := spreadSteps.foldl (fun y s => (y ||| (y <<< s.1)) &&& s.2) x")
    source && return
    println(io,"def signedOutput (x : ℕ) : ℤ := (spreadOutput x : ℤ) - (radix.H : ℤ)*cfg.ones")
end
