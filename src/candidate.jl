# Only the proposal uses the rounded values. The checker sees A and B themselves.
function product_shape(A,B)
    Base.require_one_based_indexing(A,B)
    m,n=size(A)
    p=size(B,2)
    size(B,1)==n || throw(DimensionMismatch("product inner dimensions differ"))
    min(m,n,p)>0 || throw(ArgumentError("positive dimensions required"))
    m,n,p
end

function float_factor(A)
    center=Matrix{Float64}(undef,size(A))
    radius=similar(center)
    for j in axes(A,2), i in axes(A,1)
        x=A[i,j]
        if float_cell(eltype(A))
            l,h=float_ends(x)
            isfinite(l) && isfinite(h) && l<=h || throw(ArgumentError("invalid input interval"))
        else
            b=asbounds(x)
            l,h=b.lo,b.hi
        end
        lo,hi=Float64(l),Float64(h)
        mid=lo/2+hi/2
        rad=max(mid-lo,hi-mid)
        isfinite(mid) && isfinite(rad) ||
            throw(ProofWitnessUnavailable("input outside the Float64 candidate range"))
        center[i,j]=mid
        radius[i,j]=rad
    end
    center,radius
end

"""
    product_candidate(A,B)

Propose a dense matrix of Float64 endpoint pairs using three ordinary matrix
products. Padding is heuristic, including for point inputs. Check the proposal
against the original inputs with `verify(product_proof(A,B,C))` before using it
as a bound. For a reusable four-product certificate see `write_product_channels`.
"""
function product_candidate(A::AbstractMatrix,B::AbstractMatrix)
    m,n,p=product_shape(A,B)
    x,r=float_factor(A)
    y,s=float_factor(B)
    z=x*y
    u=abs.(x)
    w=u*s
    s .= abs.(y) .+ s
    mul!(w,r,s,1.0,1.0)
    # A scale for cancellation in the central product, without another GEMM.
    u .+= r
    left=maximum(u;dims=2)
    right=maximum(s;dims=1)
    pad=4eps(Float64)*n*(n+2)
    C=Matrix{Tuple{Float64,Float64}}(undef,m,p)
    for j in 1:p, i in 1:m
        d=w[i,j]+pad*left[i]*right[j]
        lo,hi=prevfloat(z[i,j]-d),nextfloat(z[i,j]+d)
        isfinite(lo) && isfinite(hi) && lo<=hi ||
            throw(ProofWitnessUnavailable("no finite Float64 candidate at ($i,$j)"))
        C[i,j]=(lo,hi)
    end
    C
end
