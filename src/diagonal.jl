struct VectorNode
    n::Int
    value::Union{Bounds,Nothing}
    children::Tuple{Int,Int}
end
mutable struct VectorModel
    nodes::Vector{VectorNode}
    ids::Dict{Tuple,Int}
    expanded::Set{Int}
end
VectorModel()=VectorModel(VectorNode[],Dict(),Set())
function vnode!(v,n,value,children=(0,0))
    get!(v.ids,(n,value,children)) do
        push!(v.nodes,VectorNode(n,value,children))
        length(v.nodes)
    end
end
function vector!(v,values,first,n)
    n==0 && return vnode!(v,0,ZBOX)
    n==1 && return vnode!(v,1,asbounds(values[first]))
    k=n÷2
    a=vector!(v,values,first,k)
    b=vector!(v,values,first+k,n-k)
    x,y=v.nodes[a].value,v.nodes[b].value
    x!==nothing && x==y ? vnode!(v,n,x) : vnode!(v,n,nothing,(a,b))
end
function vsplit!(v,id)
    t=v.nodes[id]
    t.value===nothing && return t.children
    push!(v.expanded,id)
    k=t.n÷2
    (vnode!(v,k,t.value),vnode!(v,t.n-k,t.value))
end
function vsource(v)
    io=IOBuffer()
    for (id,t) in enumerate(v.nodes)
        expr=t.value===nothing ? "vjoin v$(t.children[1]) v$(t.children[2])" : "vfill $(lit(t.value))"
        println(io,"private def v$id : Fin $(t.n) → Box := $expr")
        if t.value===nothing
            a,b=t.children
            println(io,"private theorem reg$id : Regular v$id := regular_join reg$a reg$b")
            println(io,"private theorem vv$id : VectorValid v$id := valid_vjoin vv$a vv$b")
        elseif t.n==0
            println(io,"private theorem vv$id : VectorValid v$id := fun j => Fin.elim0 j")
            println(io,"private theorem reg$id : Regular v$id := fun j => Fin.elim0 j")
        else
            println(io,"private theorem vv$id : VectorValid v$id := fun _ => (by decide +kernel : $(rat(t.value.lo)) ≤ ($(rat(t.value.hi)) : ℚ))")
            println(io,"private theorem reg$id : Regular v$id := fun _ => (by decide +kernel : Away $(lit(t.value)))")
        end
    end
    for id in sort!(collect(v.expanded))
        a,b=vsplit!(v,id)
        println(io,"private theorem vglue$id : vjoin v$a v$b = v$id := vjoin_fill $(lit(v.nodes[id].value))")
    end
    String(take!(io))
end
function divproof!(b,v,x,y,s)
    get!(b.memo,(:div,x,y,s)) do
        a,t=b.nodes[x],b.nodes[s]
        d=v.nodes[y]
        if a.m==0 || a.n==0
            body=a.m==0 ? "fun i => Fin.elim0 i" : "fun _ j => Fin.elim0 j"
        elseif a.value==ZBOX && t.value==ZBOX
            body="div_zero v$y"
        elseif a.value!==nothing && t.value!==nothing && d.value!==nothing
            body="div_fill $(lit(a.value)) $(lit(d.value)) $(lit(t.value)) (by decide +kernel) (by decide +kernel)"
        else
            aa,ss=splitnode!(b,x),splitnode!(b,s)
            left,right=vsplit!(v,y)
            hp=ntuple(k -> last(divproof!(b,v,aa[k],isodd(k) ? left : right,ss[k])),4)
            labels=unique(["← glue$i" for i in (x,s) if b.nodes[i].value!==nothing])
            d.value===nothing || push!(labels,"← vglue$y")
            term="div_join "*join(hp," ")
            body=isempty(labels) ? term : "by\n    rw ["*join(labels,", ")*"]\n    exact $term"
        end
        s,proof!(b,"DivEntry $(node(x)) v$y $(node(s))",body)
    end
end
function diagonal_division(A,values,S,name;identity_numerator=false)
    m,n=size(A)
    length(values)==n && m>0 && n>0 && size(S)==(m,n) || throw(DimensionMismatch("diagonal division shapes"))
    b,v=QuadBuilder(),VectorModel()
    x,s=model!(b,A),model!(b,S)
    y=vector!(v,values,1,n)
    _,h=divproof!(b,v,x,y,s)
    io=IOBuffer()
    _,va=validproof!(b,x)
    if identity_numerator
        ident,hident=identityproof!(b,n)
        _,iinc=inclusion!(b,ident,x)
    end
    quad_preamble(io,b,name,"Diagonal"; extra=vsource(v))
    println(io,"def inputA := b$x\ndef divisor := v$y\ndef inputB := diagBoxes divisor\ndef output := b$s")
    println(io,"theorem inputA_valid : Valid inputA := $va\ntheorem inputB_valid : Valid inputB := valid_diagonal vv$y")
    identity_numerator && println(io,"theorem identity_mem : Encloses inputA 1 := $iinc _ $hident")
    println(io,"theorem result (A : Family inputA) (B : Family inputB) :")
    println(io,"    B.val.det ≠ 0 ∧ Encloses output (A.val * B.val⁻¹) := diagonal_div reg$y $h A B")
    println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_$name")
    generated(:rdiv,QuadMatrix(b.nodes,s),String(take!(io)))
end
