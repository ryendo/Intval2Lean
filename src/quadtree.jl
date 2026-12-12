"""A constant matrix of independent interval entries, stored in constant space."""
struct UniformMatrix <: AbstractMatrix{Bounds}
    rows::Int
    cols::Int
    entry::Bounds
    function UniformMatrix(m::Integer,n::Integer,x)
        m>0 && n>0 || throw(ArgumentError("matrix dimensions must be positive"))
        new(Int(m),Int(n),asbounds(x))
    end
end
Base.size(a::UniformMatrix) = (a.rows,a.cols)
Base.getindex(a::UniformMatrix,i::Int,j::Int) = (@boundscheck checkbounds(a,i,j); a.entry)

"""A dense periodic pattern of interval bounds; different occurrences vary independently."""
struct TiledMatrix <: AbstractMatrix{Bounds}
    tile::Matrix{Bounds}
    rows::Int
    cols::Int
    function TiledMatrix(tile::AbstractMatrix,row_copies::Integer,col_copies::Integer)
        !isempty(tile) && row_copies>0 && col_copies>0 || throw(ArgumentError("expected a nonempty tile and positive repetitions"))
        new(boxmatrix(tile),Base.checked_mul(size(tile,1),Int(row_copies)),Base.checked_mul(size(tile,2),Int(col_copies)))
    end
end
Base.size(a::TiledMatrix)=(a.rows,a.cols)
function Base.getindex(a::TiledMatrix,i::Int,j::Int)
    @boundscheck checkbounds(a,i,j)
    a.tile[mod1(i,size(a.tile,1)),mod1(j,size(a.tile,2))]
end

# For matching small periods, certify a single tile and count its inner copies.
function tiled_product_proof(A::TiledMatrix, B::TiledMatrix, C::TiledMatrix, name)
    m, n = size(A.tile)
    p = size(B.tile,2)
    size(A,2) == size(B,1) && size(C) == (size(A,1),size(B,2)) ||
        throw(DimensionMismatch("incompatible matrix product shapes"))
    size(B.tile,1) == n && size(C.tile) == (m,p) || return nothing
    big(m)*n*p <= 256 || return nothing
    rows, inner, cols = size(A,1)÷m, size(A,2)÷n, size(B,2)÷p
    io = IOBuffer()
    println(io,"import Intval2Lean.TiledProduct\n\nnamespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.TiledProduct")
    boxesdef(io,"tileA",A.tile)
    boxesdef(io,"tileB",B.tile)
    boxesdef(io,"tileC",C.tile)
    termsdef(io,"termBounds",terms(A.tile,B.tile))
    println(io,"def inputA := repeatBoxes $rows $inner tileA\ndef inputB := repeatBoxes $inner $cols tileB")
    println(io,"def output := repeatBoxes $rows $cols tileC")
    println(io,"theorem inputA_valid : Valid inputA := valid (by decide +kernel : Valid tileA)")
    println(io,"theorem inputB_valid : Valid inputB := valid (by decide +kernel : Valid tileB)")
    println(io,"theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) :=")
    println(io,"  enclosed (c:=tileC) termBounds (by decide +kernel) X Y")
    finish_artifact(io,:mul,TiledMatrix(C.tile,rows,cols),name)
end

struct QuadNode
    m::Int
    n::Int
    value::Union{Nothing,Bounds}
    children::NTuple{4,Int}
end
const ZBOX = Bounds(0,0)
mutable struct QuadBuilder
    nodes::Vector{QuadNode}
    leaves::Dict{Tuple{Int,Int,Bounds},Int}
    branches::Dict{Tuple{Int,Int,NTuple{4,Int}},Int}
    proofs::Vector{String}
    memo::Dict{Tuple,Tuple{Int,String}}
    expanded::Set{Int}
end
QuadBuilder() = QuadBuilder(QuadNode[],Dict(),Dict(),String[],Dict(),Set())
function leaf!(b,m,n,x)
    get!(b.leaves,(m,n,x)) do
        push!(b.nodes,QuadNode(m,n,x,(0,0,0,0)))
        length(b.nodes)
    end
end
function branch!(b,m,n,ch)
    v = b.nodes[ch[1]].value
    if v !== nothing && all(k -> b.nodes[k].value == v,ch)
        return leaf!(b,m,n,v)
    end
    get!(b.branches,(m,n,ch)) do
        push!(b.nodes,QuadNode(m,n,nothing,ch))
        length(b.nodes)
    end
end
function quadrants(m,n)
    u,w = m÷2,n÷2
    ((u,w),(u,n-w),(m-u,w),(m-u,n-w))
end
function splitnode!(b,id)
    t = b.nodes[id]
    t.value === nothing && return t.children
    push!(b.expanded,id)
    map(s -> leaf!(b,s...,t.value),quadrants(t.m,t.n))
end
function dense_node!(b,A,i,j,m,n)
    (m==0 || n==0) && return leaf!(b,m,n,ZBOX)
    m==n==1 && return leaf!(b,1,1,asbounds(A[i,j]))
    hs = quadrants(m,n)
    rows,cols = hs[1]
    starts = ((i,j),(i,j+cols),(i+rows,j),(i+rows,j+cols))
    branch!(b,m,n,ntuple(k -> dense_node!(b,A,starts[k]...,hs[k]...),4))
end
const Entry = Tuple{Int,Int,Bounds}
function sparse_node!(b,entries,m,n,background=ZBOX)
    isempty(entries) && return leaf!(b,m,n,background)
    m==n==1 && return leaf!(b,1,1,only(entries)[3])
    u,w=m÷2,n÷2
    groups=ntuple(_ -> Entry[],4)
    for (i,j,x) in entries
        down,right=i>u,j>w
        push!(groups[1+2*down+right],(down ? i-u : i,right ? j-w : j,x))
    end
    sizes=quadrants(m,n)
    branch!(b,m,n,ntuple(k -> sparse_node!(b,groups[k],sizes[k]...,background),4))
end
model!(b,A::UniformMatrix) = leaf!(b,size(A)...,A.entry)
function model!(b,A::SparseMatrixCSC)
    entries=Entry[]
    for j in axes(A,2)
        prev=0
        for k in nzrange(A,j)
            i=rowvals(A)[k]
            prev<i<=size(A,1) || throw(ArgumentError("expected canonical CSC row indices"))
            prev=i
            x=asbounds(nonzeros(A)[k])
            x==ZBOX || push!(entries,(i,j,x))
        end
    end
    sparse_node!(b,entries,size(A)...)
end
struct BackgroundMatrix <: AbstractMatrix{Bounds}
    rows::Int
    cols::Int
    background::Bounds
    overrides::Dict{Tuple{Int,Int},Bounds}
end
Base.size(a::BackgroundMatrix) = (a.rows,a.cols)
function Base.getindex(a::BackgroundMatrix,i::Int,j::Int)
    @boundscheck checkbounds(a,i,j)
    get(a.overrides,(i,j),a.background)
end

"""A dense interval matrix with an explicit default and sparse replacements, including zero replacements."""
function background_bounds(m::Integer,n::Integer,background,entries)
    m>0 && n>0 || throw(ArgumentError("matrix dimensions must be positive"))
    overrides=Dict{Tuple{Int,Int},Bounds}()
    for (i,j,x) in entries
        i isa Integer && j isa Integer && 1<=i<=m && 1<=j<=n || throw(ArgumentError("entry outside matrix dimensions"))
        haskey(overrides,(i,j)) && throw(ArgumentError("duplicate coordinate ($i,$j)"))
        overrides[i,j]=asbounds(x)
    end
    BackgroundMatrix(m,n,asbounds(background),overrides)
end
function model!(b,A::BackgroundMatrix)
    entries=Entry[(i,j,x) for ((i,j),x) in A.overrides if x!=A.background]
    sparse_node!(b,entries,size(A)...,A.background)
end
function model!(b,A::TiledMatrix)
    h,w=size(A.tile)
    cache=Dict{NTuple{4,Int},Int}()
    function tile!(i,j,m,n)
        get!(cache,(i,j,m,n)) do
            (m==0 || n==0) && return leaf!(b,m,n,ZBOX)
            m==n==1 && return leaf!(b,m,n,A.tile[i+1,j+1])
            shapes=quadrants(m,n)
            u,z=shapes[1]
            starts=((i,j),(i,(j+z)%w),((i+u)%h,j),((i+u)%h,(j+z)%w))
            branch!(b,m,n,ntuple(k->tile!(starts[k]...,shapes[k]...),4))
        end
    end
    tile!(0,0,size(A)...)
end
function model!(b,A::Diagonal)
    # Both diagonal quadrants use contiguous slices of the supplied diagonal.
    # The off-diagonal quadrants are exact zero at every level.
    function build(first,n)
        n==0 && return leaf!(b,0,0,ZBOX)
        n==1 && return leaf!(b,1,1,asbounds(A.diag[first]))
        k = n÷2
        upper = build(first,k)
        lower = build(first+k,n-k)
        branch!(b,n,n,(upper,leaf!(b,k,n-k,ZBOX),leaf!(b,n-k,k,ZBOX),lower))
    end
    build(1,length(A.diag))
end
model!(b,A::AbstractMatrix) = dense_node!(b,A,1,1,size(A)...)

"""Read-only view of the exact output intervals serialized into a block proof."""
struct QuadMatrix <: AbstractMatrix{Bounds}
    nodes::Vector{QuadNode}
    root::Int
end
Base.size(a::QuadMatrix) = (a.nodes[a.root].m,a.nodes[a.root].n)
function Base.getindex(a::QuadMatrix,i::Int,j::Int)
    @boundscheck checkbounds(a,i,j)
    t=a.nodes[a.root]
    while t.value === nothing
        u,w=t.m÷2,t.n÷2
        down,right=i>u,j>w
        t=a.nodes[t.children[1+2*down+right]]
        down && (i-=u)
        right && (j-=w)
    end
    t.value
end

function model!(b,A::QuadMatrix)
    cache=Dict{Int,Int}()
    function copy_node(id)
        get!(cache,id) do
            a=A.nodes[id]
            a.value===nothing ? branch!(b,a.m,a.n,map(copy_node,a.children)) :
                                leaf!(b,a.m,a.n,a.value)
        end
    end
    copy_node(A.root)
end

function proof!(b,ty,body)
    id="h"*string(length(b.proofs)+1)
    push!(b.proofs,"private theorem $id : $ty :=\n  $body")
    id
end
node(id)="b"*string(id)
function glue(b,ids,expr)
    labels=unique(["glue$i" for i in ids if b.nodes[i].value !== nothing])
    isempty(labels) ? expr : "by\n    rw ["*join(("← "*l for l in labels),", ")*"]\n    exact $expr"
end
function entryproof!(b,op,x,y,target=0)
    get!(b.memo,(:entry,op,x,y,target)) do
        a,c=b.nodes[x],b.nodes[y]
        m,n=a.m,a.n
        u,v=a.value,c.value
        s=target
        if m==0 || n==0
            s==0 && (s=leaf!(b,m,n,ZBOX))
            body=m==0 ? "fun i => Fin.elim0 i" : "fun _ j => Fin.elim0 j"
        elseif op===:add && (u==ZBOX || v==ZBOX) && (s==0 || s==(u==ZBOX ? y : x))
            s=u==ZBOX ? y : x
            body=u==ZBOX ? "entry_zero_left $(node(y))" : "entry_zero_right $(node(x))"
        elseif u!==nothing && v!==nothing && (s==0 || b.nodes[s].value!==nothing)
            if s==0
                s=leaf!(b,m,n,op===:sub ? Bounds(u.lo-v.hi,u.hi-v.lo) : Bounds(u.lo+v.lo,u.hi+v.hi))
            end
            body="entry_$op $(lit(u)) $(lit(v)) $(lit(b.nodes[s].value)) (by decide +kernel)"
        else
            xc,yc=splitnode!(b,x),splitnode!(b,y)
            sc=s==0 ? (0,0,0,0) : splitnode!(b,s)
            hp=ntuple(k -> entryproof!(b,op,xc[k],yc[k],sc[k]),4)
            s==0 && (s=branch!(b,m,n,map(first,hp)))
            b.nodes[s].value!==nothing && splitnode!(b,s)
            body=glue(b,(x,y,s),"entry_join "*join(last.(hp)," "))
        end
        sign=op===:add ? "+" : "-"
        s,proof!(b,"EntryCert (·$sign·) $(node(x)) $(node(y)) $(node(s))",body)
    end
end

function productproof!(b,x,y)
    get!(b.memo,(:product,x,y)) do
        a,c=b.nodes[x],b.nodes[y]
        m,n,k=a.m,a.n,c.n
        u,v=a.value,c.value
        if u==ZBOX || v==ZBOX
            s=leaf!(b,m,k,ZBOX)
            body=u==ZBOX ? "mul_zero_left $(node(y))" : "mul_zero_right $(node(x))"
        elseif u!==nothing && v!==nothing
            term=termwitness(u,v)
            ans=Bounds(n*term.lo,n*term.hi)
            s=leaf!(b,m,k,ans)
            body="mul_fill $(lit(u)) $(lit(v)) $(lit(term)) $(lit(ans)) (by decide +kernel) (by decide +kernel)"
        else
            left,right=splitnode!(b,x),splitnode!(b,y)
            hp=ntuple(4) do q
                i,j=div(q-1,2),mod(q-1,2)
                s1,p1=productproof!(b,left[2*i+1],right[j+1])
                s2,p2=productproof!(b,left[2*i+2],right[j+3])
                sq,pa=entryproof!(b,:add,s1,s2)
                sq,"(madd $p1 $p2 $pa)"
            end
            s=branch!(b,m,k,map(first,hp))
            b.nodes[s].value!==nothing && splitnode!(b,s)
            body=glue(b,(x,y,s),"product_join "*join(last.(hp)," "))
        end
        s,proof!(b,"Prod $(node(x)) $(node(y)) $(node(s))",body)
    end
end
function inclusion!(b,x,s)
    get!(b.memo,(:incl,x,s)) do
        a,t=b.nodes[x],b.nodes[s]
        if a.m==0 || a.n==0
            body=a.m==0 ? "fun _ _ i => Fin.elim0 i" : "fun _ _ _ j => Fin.elim0 j"
        elseif x==s
            body="fun _ h => h"
        elseif a.value!==nothing && t.value!==nothing
            body="include_fill $(lit(a.value)) $(lit(t.value)) (by decide +kernel)"
        else
            xc,sc=splitnode!(b,x),splitnode!(b,s)
            hp=ntuple(k -> last(inclusion!(b,xc[k],sc[k])),4)
            body=glue(b,(x,s),"incl_join "*join(hp," "))
        end
        s,proof!(b,"Included $(node(x)) $(node(s))",body)
    end
end

function quad_preamble(io,b,name,mod="Quad"; extra="")
    println(io,"import Intval2Lean.$mod\n\nnamespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.Quad\n")
    for (i,t) in enumerate(b.nodes)
        value=t.value===nothing ? "join "*join(node.(t.children)," ") : "fill "*lit(t.value)
        println(io,"private def b$i : Boxes $(t.m) $(t.n) := $value")
    end
    for i in sort!(collect(b.expanded))
        t=b.nodes[i]
        ch=splitnode!(b,i)
        println(io,"private theorem glue$i : join ",join(node.(ch)," ")," = b$i := join_fill ",lit(t.value))
    end
    print(io,extra)
    foreach(s -> println(io,s),b.proofs)
end
function quad_formalize(op,A,B,S,name)
    b=QuadBuilder()
    x,y,s=model!(b,A),model!(b,B),model!(b,S)
    if op===:mul
        w,h=productproof!(b,x,y)
        body="$h _ _ A.property B.property"
        if w != s
            _,inc=inclusion!(b,w,s)
            body="$inc _ ($body)"
        end
        sign="*"
    else
        _,h=entryproof!(b,op,x,y,s)
        body="fun i j => $h i j _ _ (A.property i j) (B.property i j)"
        sign=op===:add ? "+" : "-"
    end
    io=IOBuffer()
    va,vb=last(validproof!(b,x)),last(validproof!(b,y))
    quad_preamble(io,b,name)
    println(io,"def inputA := b$x\ndef inputB := b$y\ndef output := b$s")
    println(io,"theorem inputA_valid : Valid inputA := $va\ntheorem inputB_valid : Valid inputB := $vb")
    println(io,"theorem result (A : Family inputA) (B : Family inputB) : Encloses output (A.val $sign B.val) :=\n  $body")
    println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_$name")
    generated(op,QuadMatrix(b.nodes,s),String(take!(io)))
end
