const SparseLayout = Union{SparseMatrixCSC,Diagonal,UniformMatrix,BackgroundMatrix}
background(a::Union{Diagonal,SparseMatrixCSC})=ZBOX
background(a::UniformMatrix)=a.entry
background(a::BackgroundMatrix)=a.background

function deviations(a::SparseLayout)
    m=size(a,1)
    d=Dict{Int,Bounds}()
    function add(i,j,x)
        b=asbounds(x)
        b==background(a) || (d[(j-1)*m+i-1]=b)
    end
    if a isa SparseMatrixCSC
        for j in axes(a,2)
            prev=0
            for k in nzrange(a,j)
                i=rowvals(a)[k]
                prev<i<=m || throw(ArgumentError("expected canonical CSC row indices"))
                prev=i
                add(i,j,nonzeros(a)[k])
            end
        end
    elseif a isa Diagonal
        foreach(i -> add(i,i,a.diag[i]),eachindex(a.diag))
    elseif a isa BackgroundMatrix
        foreach(kv -> add(first(kv)...,last(kv)),a.overrides)
    end
    d
end

struct PaletteResult <: AbstractMatrix{Bounds}
    dims::Tuple{Int,Int}
    values::Vector{Bounds}
    positions::Vector{Int}
    ids::Vector{Int}
    dense::Bool
end
Base.size(r::PaletteResult)=r.dims
function Base.getindex(r::PaletteResult,i::Int,j::Int)
    @boundscheck checkbounds(r,i,j)
    key=(j-1)*r.dims[1]+i-1
    r.dense && return r.values[r.ids[key+1]]
    k=searchsortedfirst(r.positions,key)
    r.values[k<=length(r.positions) && r.positions[k]==key ? r.ids[k] : 1]
end

function palette_formalize(op,A,B,S,name)
    size(A)==size(B)==size(S) && all(>(0),size(A)) || throw(DimensionMismatch("palette matrices must have the same positive shape"))
    m,n=size(A)
    cells=Base.checked_mul(m,n)
    arrays=(A,B,S)
    types=NTuple{3,Bounds}[]
    classes=Dict{NTuple{3,Bounds},Int}()
    function rule(t)
        get!(classes,t) do
            push!(types,t)
            length(types)
        end
    end
    positions,ids=Int[],Int[]
    dense=!all(a -> a isa SparseLayout,arrays)
    if dense
        for j in 1:n,i in 1:m
            push!(ids,rule(map(a->asbounds(a[i,j]),arrays)))
        end
    else
        ds=map(deviations,arrays)
        bg=map(background,arrays)
        keys_sorted=sort!(collect(union((keys(d) for d in ds)...)))
        at(k)=map((d,v)->get(d,k,v),ds,bg)
        rule(length(keys_sorted)==cells ? at(first(keys_sorted)) : bg)
        for k in keys_sorted
            id=rule(at(k))
            id==1 && continue
            push!(positions,k);push!(ids,id)
        end
    end
    sign=op===:add ? "+" : "-"
    io=IOBuffer()
    println(io,"import Intval2Lean.Palette\n\nnamespace Intval2Lean.Generated.Case_$name\nopen Palette")
    for (id,(a,b,s)) in enumerate(types)
        println(io,"private def r$id : Rule (·$sign·) := $(op)Rule $(lit(a)) $(lit(b)) $(lit(s)) (by decide +kernel)")
    end
    if length(types)==1
        println(io,"def choose (_ : Fin $m) (_ : Fin $n) := r1")
    else
        tw=ndigits(length(types)-1;base=16)
        println(io,"private def table := #[",join(("r$i" for i in eachindex(types)),", "),"]")
        println(io,"private def tags : String := \"",join(string(id-1;base=16,pad=tw) for id in ids),"\"")
        key="(j.val*$m+i.val)"
        if dense
            expr="labelAt tags $tw $key"
        else
            kw=ndigits(cells-1;base=16)
            println(io,"private def keys : String := \"",join(string(k;base=16,pad=kw) for k in positions),"\"")
            expr="findTag keys tags $kw $tw $key $(ndigits(length(ids);base=2)+1) 0 $(length(ids))"
        end
        println(io,"def choose (i : Fin $m) (j : Fin $n) := (table[$expr]?).getD r1")
    end
    println(io,"def inputA := lhs choose\ndef inputB := rhs choose\ndef output := answer choose")
    println(io,"theorem inputA_valid : Valid (lhs choose) := @validLeft $m $n (·$sign·) choose")
    println(io,"theorem inputB_valid : Valid (rhs choose) := @validRight $m $n (·$sign·) choose")
    println(io,"theorem result (A : Family (lhs choose)) (B : Family (rhs choose)) :")
    println(io,"    Encloses (answer choose) (A.val $sign B.val) := @Palette.enclosed_$op $m $n choose A B")
    println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_$name")
    generated(op,PaletteResult((m,n),last.(types),positions,ids,dense),String(take!(io)))
end
