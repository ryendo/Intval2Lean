# Sparse input and factor columns are indexed in the original coordinates.
# Pivots may be permuted freely: the checker bounds the index by the number of
# negative squares and does not assume invertibility, even at a singular shift.
function sparse_pencil_input(M,n)
    rows=[Dict{Int,Bounds}() for i in 1:n]
    put(i,j,v)=begin x=asbounds(v); iszero(x) || (rows[i][j]=x) end
    if isnothing(M)
        foreach(i->put(i,i,1),1:n)
        return rows
    end
    size(M)==(n,n) || throw(DimensionMismatch("pencil shape"))
    if M isa Diagonal || M isa LinearAlgebra.SymTridiagonal
        diag=M isa Diagonal ? M.diag : M.dv
        foreach(i->put(i,i,diag[i]),1:n)
        if M isa LinearAlgebra.SymTridiagonal
            for i in 1:n-1
                put(i,i+1,M.ev[i]); put(i+1,i,M.ev[i])
            end
        end
    elseif M isa SparseMatrixCSC
        for j in 1:n,k in nzrange(M,j)
            put(rowvals(M)[k],j,nonzeros(M)[k])
        end
    else
        for j in 1:n,i in 1:n
            put(i,j,M[i,j])
        end
    end
    rows
end
function sparse_intersection(P,i,j)
    a=get(P[i],j,ZBOX); b=get(P[j],i,ZBOX)
    Bounds(max(a.lo,b.lo),min(a.hi,b.hi))
end
function shifted_center(P,M,t,upper)
    S=[Dict{Int,Q}() for _ in P]
    for i in eachindex(P)
        diag=zero(Q)
        for j in union(keys(P[i]),keys(M[i]),(i,))
            a=sparse_intersection(P,i,j)
            b=termwitness(point(t),sparse_intersection(M,i,j))
            x=upper ? subbox(b,a) : subbox(a,b)
            if i==j
                diag+=x.lo
            else
                diag-=(x.hi-x.lo)/2
                mid=midpoint(x)
                iszero(mid) || (S[i][j]=mid)
            end
        end
        S[i][i]=diag
    end
    S
end

# On a tridiagonal input each nonzero pivot implements the Sturm recurrence
# d[i+1] -= edge[i]^2/d[i]. An unreduced zero pivot consumes a 2x2 block
# with one positive and one negative square. An isolated zero contributes none.
function sparse_ldl!(S)
    n=length(S)
    cols=[Dict{Int,Q}() for _ in S]
    piv=Q[]
    pair_count=0
    function emit(d,v)
        push!(piv,d)
        for (j,x) in v
            iszero(x) || (cols[j][length(piv)]=x)
        end
    end
    for i in 1:n
        isempty(S[i]) && continue
        a=S[i][i]; delete!(S[i],i)
        if iszero(a) && isempty(S[i])
            emit(a,Dict{Int,Q}())
            continue
        end
        if !iszero(a)
            x=Dict(j=>v/a for (j,v) in S[i])
            for (j,u) in x
                delete!(S[j],i)
                for (k,v) in S[i]
                    z=get(S[j],k,zero(Q))-u*v
                    iszero(z) && j!=k ? delete!(S[j],k) : (S[j][k]=z)
                end
            end
            x[i]=1
            emit(a,x)
        else
            pair_count+=1
            l=minimum(keys(S[i])); b=S[i][l]; c=S[l][l]
            rest=sort!(collect(setdiff(union(keys(S[i]),keys(S[l])),(i,l))))
            x=Dict{Int,Q}(i=>1); y=Dict{Int,Q}(l=>1)
            for j in rest
                y[j]=get(S[i],j,zero(Q))/b
                x[j]=(get(S[l],j,zero(Q))-c*y[j])/b
            end
            for j in rest
                delete!(S[j],i); delete!(S[j],l)
                for k in rest
                    z=get(S[j],k,zero(Q))-x[j]*get(S[i],k,zero(Q))-y[j]*get(S[l],k,zero(Q))
                    iszero(z) && j!=k ? delete!(S[j],k) : (S[j][k]=z)
                end
            end
            for sign in (1,-1)
                emit(sign*b/2,Dict(j=>get(x,j,zero(Q))+(c/(2b)+sign)*get(y,j,zero(Q)) for j in union(keys(x),keys(y))))
            end
            empty!(S[l])
        end
    end
    length(piv)==n || error("incomplete pivot sequence")
    (;cols,piv,pair_count,negative=count(<(0),piv))
end

function sparse_branch(row,render,zero)
    foldr(sort!(collect(keys(row)));init=zero) do k,acc
        "if j.val == $(k-1) then $(render(row[k])) else $acc"
    end
end
function indexed_array(io,label,ty,values,default)
    println(io,"private def $label : Fin $(length(values)) → $ty := fun i => ((#[",join(values,", "),"] : Array ($ty))[i.val]?).getD ($default)")
end
function sparse_input_def(io,label,rows)
    n=length(rows)
    branches=[isempty(row) ? "fun _ => ⟨0,0⟩" : "fun j => "*sparse_branch(row,lit,"⟨0,0⟩") for row in rows]
    indexed_array(io,label*"Rows","Fin $n → Box",branches,"fun _ => ⟨0,0⟩")
    println(io,"def $label : Boxes $n $n := $(label)Rows")
    println(io,"theorem $(label)_inhabited : Nonempty (SymmetricFamily $label) := inhabited_family $label (by decide +kernel)")
end
function sparse_factor_def(io,tag,w)
    n=length(w.piv)
    supports=[isempty(v) ? "∅" : "{"*join(sort!(collect(keys(v))).-1,",")*"}" for v in w.cols]
    indexed_array(io,tag*"Support","Finset (Fin $n)",supports,"∅")
    indexed_array(io,tag*"Values","Fin $n → ℚ",[isempty(row) ? "fun _ => 0" : "fun j => "*sparse_branch(row,rat,"0") for row in w.cols],"fun _ => 0")
    indexed_array(io,tag*"Pivots","ℚ",rat.(w.piv),"0")
    println(io,"private def $tag : SparseFactor $n := ⟨$(tag)Support,$(tag)Values,$(tag)Pivots⟩")
end

function sparse_indexed(A,indices,brackets,mass,name;single=false,cluster=nothing)
    checked_name(name)
    n=size(A,1)
    n>0 && size(A,2)==n || throw(DimensionMismatch("nonempty square pencil required"))
    length(indices)==length(brackets)>0 || throw(DimensionMismatch("one bracket per rank"))
    all(k->isint(k) && 1<=k<=n,indices) || throw(ArgumentError("invalid rank"))
    P=sparse_pencil_input(A,n); M=sparse_pencil_input(mass,n)
    io=IOBuffer()
    println(io,"import Intval2Lean.SparseInertia\n\nnamespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.Indexed")
    println(io,"set_option maxHeartbeats 8000000\nset_option maxRecDepth 8192")
    sparse_input_def(io,"inputA",P)
    if isnothing(mass)
        println(io,"def inputB : Boxes $n $n := fun i j => if i=j then ⟨1,1⟩ else ⟨0,0⟩")
        println(io,"private def mass : SymmetricFamily inputB := identityFamily $n")
    else
        sparse_input_def(io,"inputB",M)
        id=sparse_pencil_input(nothing,n)
        w=sparse_ldl!(shifted_center(M,id,zero(Q),false))
        all(>(0),w.piv) || throw(ProofWitnessUnavailable("mass lower bound not positive definite"))
        q=minimum(w.piv)/2
        for attempt in 1:128
            w=sparse_ldl!(shifted_center(M,id,q,false))
            w.negative==0 && break
            q/=2
        end
        w.negative==0 || throw(ProofWitnessUnavailable("could not certify a mass margin"))
        sparse_factor_def(io,"massFactor",w)
        println(io,"private theorem mass_pos (B : SymmetricFamily inputB) : B.val.PosDef := SparseFactor.positive (intersectFamily B) massFactor $(rat(q)) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
    end
    shifts=Dict{Tuple{Q,Bool},Tuple{String,Int}}()
    function count_arg(t,upper,budget)
        tag,countneg=get!(shifts,(t,upper)) do
            tag="Shift$(length(shifts)+1)"
            w=sparse_ldl!(shifted_center(P,M,t,upper))
            sparse_factor_def(io,tag,w)
            factor="(($(rat(t)):ℚ):ℝ)"
            sym="(B.property.2.smul (IsSelfAdjoint.all $factor))"
            expr=upper ? "$factor • B.val - A.val" : "A.val - $factor • B.val"
            herm=upper ? "$sym.sub A.property.2" : "A.property.2.sub $sym"
            println(io,"private theorem count$tag (A : SymmetricFamily inputA) (B : SymmetricFamily inputB) : negIndex ($expr) ≤ $(w.negative) :=")
            println(io,"  SparseFactor.count (Intval2Lean.Indexed.shift_mem (intersectFamily A) (intersectFamily B) $(rat(t)) $upper) ($herm) $tag $(w.negative) (by decide +kernel) (by decide +kernel)")
            tag,w.negative
        end
        countneg<=budget || throw(ProofWitnessUnavailable("shift $t exceeds the index budget $budget"))
        return "((count$tag A $(isnothing(mass) ? "mass" : "B")).trans (by decide +kernel : $countneg ≤ $budget))"
    end
    statements=String[]; proofs=String[]
    for (idx,(k,s)) in enumerate(zip(indices,brackets))
        output=single ? "output" : "output$idx"
        def(io,output,"Box",lit(s))
        args=String[]
        for (t,upper,budget) in ((s.lo,false,k-1),(s.hi,true,n-k))
            push!(args,count_arg(t,upper,budget))
        end
        rank="(⟨$(k-1),by decide⟩ : Fin $n)"
        mat=isnothing(mass) ? "1" : "B.val"; pos=isnothing(mass) ? "Matrix.PosDef.one" : "(mass_pos B)"
        push!(statements,"RankedEigenvalue A.val $mat $rank $output")
        push!(proofs,"ranked_of_inertia A.property.2 $pos $rank $output "*join(args," "))
    end
    if !isnothing(cluster)
        a,b,l,h=cluster
        s=first(brackets)
        mat=isnothing(mass) ? "1" : "B.val"; pos=isnothing(mass) ? "Matrix.PosDef.one" : "(mass_pos B)"
        below=a==1 ? "(Or.inl rfl)" : "(Or.inr ⟨by decide +kernel,$(count_arg(l,true,n-a+1))⟩)"
        above=b==n ? "(Or.inl rfl)" : "(Or.inr ⟨by decide +kernel,$(count_arg(h,false,b))⟩)"
        args="$(count_arg(s.lo,false,a-1)) $(count_arg(s.hi,true,n-b))"
        push!(statements,"IntervalCount A.val $mat output1 $(b+1-a)")
        push!(proofs,"count_interval A.property.2 $pos ⟨$(a-1),by decide⟩ ⟨$(b-1),by decide⟩ output1 $(rat(l)) $(rat(h)) $args $below $above")
    end
    binder=isnothing(mass) ? "" : "(B : SymmetricFamily inputB)"
    if !isnothing(mass)
        pushfirst!(statements,"B.val.PosDef"); pushfirst!(proofs,"mass_pos B")
    end
    body=length(proofs)==1 ? only(proofs) : "⟨"*join(proofs,",\n    ")*"⟩"
    println(io,"theorem result (A : SymmetricFamily inputA) $binder : ",join(statements," ∧\n    ")," :=\n  ",body)
    finish_artifact(io,:eigenindex,single ? only(brackets) : brackets,name)
end

"""Certify several one-based ranks with shared mass and endpoint count proofs."""
function indexed_eigen_proof(A::AbstractMatrix,ks::AbstractVector{<:Integer},result::AbstractVector;
        mass=nothing,name="IndexedFamily",method=:auto)
    method in (:auto,:sparse,:sturm) || throw(ArgumentError("use :auto, :sparse or :sturm for rank batches"))
    sparse_indexed(A,ks,asbounds.(result),mass,name)
end

"""Certify that precisely the consecutive one-based ranks in ranks lie in the
closed interval. Outside neighbors need strict separating thresholds."""
function multiplicity_proof(A::AbstractMatrix,ranks::AbstractUnitRange{<:Integer},result;
        mass=nothing,below=nothing,above=nothing,name="Multiplicity")
    n=size(A,1); a,b=first(ranks),last(ranks); s=asbounds(result)
    1<=a<=b<=n || throw(ArgumentError("invalid rank range"))
    function gap(x,t,upper,budget)
        if !isnothing(x)
            (upper ? x<t : t<x) || throw(ArgumentError("separation must be strict"))
            return Q(x)
        end
        P=sparse_pencil_input(A,n); M=sparse_pencil_input(mass,n)
        δ=one(Q)
        for _ in 1:64
            q=upper ? t-δ : t+δ
            sparse_ldl!(shifted_center(P,M,q,upper)).negative<=budget && return q
            δ/=2
        end
        throw(ProofWitnessUnavailable("no strict spectral gap certified"))
    end
    l=a==1 ? zero(Q) : gap(below,s.lo,true,n-a+1)
    h=b==n ? zero(Q) : gap(above,s.hi,false,b)
    sparse_indexed(A,collect(ranks),fill(s,length(ranks)),mass,name;cluster=(a,b,l,h))
end

# Exact zero-pivot chain. The even coordinates form a zero restriction on both
# shifts, including reducible paths and independent symmetric interval edges.
function path_middle(A,k,s,name)
    n=length(A.dv)
    t=asbounds(first(A.dv)).lo
    n==2k-1 && s.lo==s.hi==t && all(x->asbounds(x)==point(t),A.dv) || return nothing
    edges=[asbounds.(A.ev[1:n-1]);ZBOX]
    io=IOBuffer()
    println(io,"import Intval2Lean.AlternatingPath\n\nnamespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.Indexed")
    indexed_array(io,"edges","Box",lit.(edges),"⟨0,0⟩")
    println(io,"def inputA := Indexed.path $(rat(t)) edges")
    println(io,"theorem inputA_inhabited : Nonempty (SymmetricFamily inputA) := path_inhabited $(rat(t)) edges (by decide +kernel)")
    def(io,"output","Box",lit(s))
    idx="(⟨$(k-1),by decide⟩ : Fin $n)"
    println(io,"theorem result (A : SymmetricFamily inputA) : RankedEigenvalue A.val 1 $idx output :=")
    println(io,"  path_middle $(rat(t)) edges $idx (by decide +kernel) (by decide +kernel) A")
    finish_artifact(io,:eigenindex,s,name)
end
