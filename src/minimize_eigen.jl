# The planner is untrusted. Lean checks the selected mask, rules out every
# smaller budget for the chosen test and proves the spectral bound.
function first_target(lower,upper)
    isnothing(lower) != isnothing(upper) || throw(ArgumentError("supply exactly one of lower or upper"))
    point_value=isnothing(lower) ? upper : lower
    point_value isa Bool && throw(ArgumentError("expected a numeric threshold"))
    q=asbounds(point_value)
    q.lo==q.hi || throw(ArgumentError("the eigenvalue threshold must be a point"))
    (!isnothing(upper),q.lo)
end

const SymmetricEdges = Vector{Dict{Int,Bounds}}
const FirstEdges = Union{Vector{Q},SymmetricEdges}

function first_input(A::AbstractMatrix)
    Base.require_one_based_indexing(A)
    n=size(A,1)
    n>0 && size(A,2)==n || throw(DimensionMismatch("expected a nonempty square matrix"))
    rows=sparse_pencil_input(A,n)
    diag=[pop!(row,i,ZBOX) for (i,row) in enumerate(rows)]
    chain=true
    for i in 1:n, (j,x) in rows[i]
        x==get(rows[j],i,ZBOX) || throw(ArgumentError("asymmetric boxes at ($i,$j) and ($j,$i)"))
        chain &= abs(i-j)==1 && x.lo==x.hi
    end
    chain || return diag,rows
    diag,[get(rows[i],i+1,ZBOX).lo for i in 1:n]
end

# nothing is the bottom element of the extended pivot order. A zero pivot on
# a disconnected lower block can be skipped. On the upper side it suffices.
function first_step(upper,a,e,x)
    (isnothing(x) || x<0 || (iszero(x) && (upper || !iszero(e)))) && return nothing
    iszero(x) ? a : a-e^2/x
end
function first_prefer(upper,x,y)
    isnothing(x) && return upper && !isnothing(y)
    isnothing(y) && return !upper
    upper ? x<y : x>y
end

# Grow the budget geometrically, so a small optimum needs only a thin table.
function first_support(original,prior,edges::Vector{Q},upper,q)
    n=length(edges)
    endpoint(d)=upper ? d.hi : d.lo
    cap=0
    while true
        take=falses(n,cap+1)
        tail=Union{Nothing,Q}[one(Q) for _ in 0:cap]
        row=similar(tail)
        for i in n:-1:1
            free=endpoint(prior[i])-q
            pin=endpoint(original[i])-q
            for k in 0:cap
                row[k+1]=first_step(upper,free,edges[i],tail[k+1])
                k==0 && continue
                fixed=first_step(upper,pin,edges[i],tail[k])
                if first_prefer(upper,fixed,row[k+1])
                    row[k+1]=fixed
                    take[i,k+1]=true
                end
            end
            tail,row=row,tail
        end
        pos=findfirst(x->upper ? (isnothing(x) || x<=0) : (!isnothing(x) && x>=0),tail)
        if !isnothing(pos)
            keep=Int[]
            for i in 1:n
                if take[i,pos]
                    push!(keep,i)
                    pos-=1
                end
            end
            return keep
        end
        cap==n && throw(ProofWitnessUnavailable("the original family fails the requested first-eigenvalue bound"))
        cap=min(n,max(1,2cap))
    end
end

# For a general matrix, enumerate just the endpoints that can change the
# shifted minorant. Use combinations, so there is no machine-word mask limit.
function first_support(original,prior,edges::SymmetricEdges,upper,q)
    n=length(edges)
    wide=copy.(edges)
    for i in 1:n
        wide[i][i]=prior[i]
    end
    base=shifted_center(wide,sparse_pencil_input(nothing,n),q,upper)
    gain=upper ? [prior[i].hi-original[i].hi for i in 1:n] :
                 [original[i].lo-prior[i].lo for i in 1:n]
    active=findall(!iszero,gain)
    function passes(keep)
        S=copy.(base)
        for i in keep
            S[i][i]+=gain[i]
        end
        sparse_ldl!(S).negative <= (upper ? n-1 : 0)
    end
    keep=Int[]
    passes(keep) && return keep
    # Every refinement adds a nonnegative diagonal. If the fully refined
    # minorant fails, none of its relaxations can pass.
    passes(active) || throw(ProofWitnessUnavailable("the symmetric minorant cannot certify this bound"))
    m=length(active)
    for k in 1:m-1
        pos=collect(1:k)
        while true
            keep=active[pos]
            passes(keep) && return keep
            j=findlast(i->pos[i]<m-k+i,1:k)
            isnothing(j) && break
            pos[j]+=1
            for i in j+1:k
                pos[i]=pos[i-1]+1
            end
        end
    end
    active
end

function first_plan(A,prior,upper,q)
    d,e=first_input(A)
    length(d)==length(prior) || throw(DimensionMismatch("one prior box per diagonal required"))
    all(i->prior[i].lo<=d[i].lo<=d[i].hi<=prior[i].hi,eachindex(d)) ||
        throw(ArgumentError("diagonal outside its prior"))
    keep=first_support(d,prior,e,upper,q)
    cover=copy(prior)
    for i in keep
        cover[i]=upper ? Bounds(prior[i].lo,d[i].hi) : Bounds(d[i].lo,prior[i].hi)
    end
    (;d,e,keep,cover)
end

function first_factor(plan,upper,q)
    n=length(plan.e)
    sign=upper ? -1 : 1
    S=[Dict(i=>sign*((upper ? d.hi : d.lo)-q)) for (i,d) in enumerate(plan.cover)]
    for i in 1:n-1
        iszero(plan.e[i]) && continue
        S[i][i+1]=S[i+1][i]=sign*plan.e[i]
    end
    w=sparse_ldl!(S)
    w.negative<=(upper ? n-1 : 0) || throw(ProofWitnessUnavailable("invalid inertia budget"))
    w
end

function first_header(io,name,upper,q,general)
    mod=general ? "SymmetricMinimum" : "MinimizeEigen"
    println(io,"import Intval2Lean.$mod\n\nnamespace Intval2Lean.Generated.Case_$name")
    println(io,"open Intval2Lean.Indexed Intval2Lean.Indexed.Minimize")
    println(io,"set_option maxHeartbeats 8000000\nset_option maxRecDepth 8192")
    println(io,"def upper : Bool := $upper\ndef threshold : ℚ := $(rat(q))")
end

function first_edges(io,label,edges::SymmetricEdges)
    n=length(edges)
    rows=map(enumerate(edges)) do (i,row)
        above=filter(kv->first(kv)>i,row)
        isempty(above) ? "fun _ => ⟨0,0⟩" : "fun j => "*sparse_branch(above,lit,"⟨0,0⟩")
    end
    indexed_array(io,label*"Rows","Fin $n → Box",rows,"fun _ => ⟨0,0⟩")
    println(io,"private def $label := mirror $(label)Rows")
end
first_edges(io,label,edges::Vector{Q})=indexed_array(io,label,"ℚ",rat.(edges),"0")

function first_emit(io,i,plan,upper,q,cache,key)
    n=length(plan.d)
    general=plan.e isa SymmetricEdges
    problem=general ? "SymmetricProblem" : "Problem"
    indexed_array(io,"d$i","Box",lit.(plan.d),"⟨0,0⟩")
    first_edges(io,"e$i",plan.e)
    println(io,"def problem$i : $problem $n := ⟨prior,d$i,e$i,upper,threshold⟩")
    keep=isempty(plan.keep) ? "∅" : "{"*join(plan.keep.-1,",")*"}"
    println(io,"def keep$i : Finset (Fin $n) := $keep")
    println(io,"def cover$i := problem$i.cover keep$i")
    # Hashing determines the list to search. Each hit is compared exactly and
    # Lean checks its applicability to the independently emitted problem.
    data=(plan.cover,plan.e)
    lookup=key===hash ? hash(data) : key(deepcopy(data))
    bucket=get!(cache,lookup) do
        Tuple{Int,Vector{Bounds},FirstEdges}[]
    end
    ty="problem$i.Certified keep$i $(length(plan.keep))"
    j=findfirst(t->typeof(t[3])===typeof(plan.e) && t[2]==plan.cover && t[3]==plan.e,bucket)
    if isnothing(j)
        push!(bucket,(i,plan.cover,plan.e))
        if general
            println(io,"theorem certificate$i : $ty := by\n  apply SymmetricProblem.bind <;> decide +kernel")
            return ty
        end
        w=first_factor(plan,upper,q)
        if iszero(w.pair_count)
            println(io,"theorem certificate$i : $ty := by\n  apply Problem.checkChain <;> decide +kernel")
            return ty
        end
        # A coupled zero pivot needs a two-coordinate step.
        sparse_factor_def(io,"factor$i",w)
        println(io,"private theorem uniform$i (A : SymmetricFamily (band cover$i e$i)) : FirstBound A.val upper threshold :=")
        println(io,"  certify upper threshold (by decide +kernel) factor$i (by decide +kernel) (by decide +kernel) A")
        witness="uniform$i"
    else
        source=first(bucket[j])
        if general
            println(io,"theorem certificate$i : $ty := by")
            println(io,"  refine SymmetricProblem.bind _ _ _ ?_ ?_ ?_ ?_ ?_ ?_")
            println(io,"    (reuseFull (a := cover$source) (b := cover$i) (by decide +kernel) certificate$source.pass)")
            println(io,"  all_goals decide +kernel")
            return ty
        end
        witness="(transfer (P := fun M => FirstBound M upper threshold) (e := e$i) (d := cover$i) (cover := cover$source) certificate$source.uniform (by decide +kernel))"
    end
    println(io,"theorem certificate$i : $ty :=")
    println(io,"  problem$i.bind keep$i $(length(plan.keep)) (by decide +kernel) (by decide +kernel)")
    println(io,"    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) $witness")
    ty
end

function first_proof(matrices,prior,lower,upper,name,key,single)
    checked_name(name)
    isempty(matrices) && throw(ArgumentError("empty eigenvalue batch"))
    prior isa AbstractVector || throw(ArgumentError("prior must be a vector"))
    Base.require_one_based_indexing(prior)
    wide=Bounds[asbounds(d) for d in prior]
    up,q=first_target(lower,upper)
    io=IOBuffer()
    plans=map(A->first_plan(A,wide,up,q),matrices)
    first_header(io,name,up,q,any(p->p.e isa SymmetricEdges,plans))
    indexed_array(io,"prior","Box",lit.(wide),"⟨0,0⟩")
    cache=Dict{Any,Vector{Tuple{Int,Vector{Bounds},FirstEdges}}}()
    types=String[]
    results=map(enumerate(plans)) do (i,plan)
        push!(types,first_emit(io,i,plan,up,q,cache,key))
        (;side=up ? :upper : :lower,threshold=q,retained=plan.keep,cover=plan.cover)
    end
    proof=length(types)==1 ? "certificate1" : "⟨"*join(("certificate$i" for i in eachindex(types)),", ")*"⟩"
    println(io,"theorem result : ",join(types," ∧\n  ")," :=\n  ",proof)
    finish_artifact(io,:minimal_eigen,single ? only(results) : results,name)
end

"""
    minimal_eigen_proof(A; prior, lower=nothing, upper=nothing, name="MinimalEigen")
    minimal_eigen_proof(matrices; prior, lower=nothing, upper=nothing, name="MinimalEigen", key=hash)

Prove one bound on the smallest eigenvalue of every symmetric member of A.
Use a real symmetric matrix with matching off-diagonal boxes and one prior
interval per diagonal. The result records the minimum number of one-sided
diagonal endpoints for the selected test, their one-based indices and the
wider certified family. Exact tridiagonal edges use a Sturm dynamic program.
Other inputs use a sufficient inertia test and potentially exponential search.
A batch shares checks for identical covers and edges.
Call verify or write_lean to check the result. See also eigen_cover_proof.
"""
function minimal_eigen_proof(A::AbstractMatrix;prior,lower=nothing,upper=nothing,name="MinimalEigen")
    first_proof((A,),prior,lower,upper,name,hash,true)
end
function minimal_eigen_proof(matrices::AbstractVector{<:AbstractMatrix};prior,lower=nothing,
        upper=nothing,name="MinimalEigen",key=hash)
    first_proof(matrices,prior,lower,upper,name,key,false)
end

"""Export only the universal bound on the selected family, omitting the original
diagonal and the cost proof. Use minimal_eigen_proof for the original claim."""
function eigen_cover_proof(A::AbstractMatrix;prior::AbstractVector,lower=nothing,
        upper=nothing,name="EigenCover")
    checked_name(name)
    Base.require_one_based_indexing(prior)
    up,q=first_target(lower,upper)
    plan=first_plan(A,Bounds[asbounds(d) for d in prior],up,q)
    io=IOBuffer()
    general=plan.e isa SymmetricEdges
    first_header(io,name,up,q,general)
    indexed_array(io,"diagCover","Box",lit.(plan.cover),"⟨0,0⟩")
    first_edges(io,"edges",plan.e)
    shape=general ? "full" : "band"
    println(io,"def inputA := $shape diagCover edges")
    println(io,"theorem inhabited : Nonempty (SymmetricFamily inputA) := inhabited_family inputA (by decide +kernel)")
    if general
        println(io,"theorem result (A : SymmetricFamily inputA) : FirstBound A.val upper threshold :=")
        println(io,"  fullBound (by decide +kernel) (by decide +kernel) A")
    else
        w=first_factor(plan,up,q)
        if iszero(w.pair_count)
            println(io,"private def factor := chainFactor diagCover edges upper threshold")
        else
            sparse_factor_def(io,"factor",w)
        end
        println(io,"theorem result (A : SymmetricFamily inputA) : FirstBound A.val upper threshold :=")
        println(io,"  certify upper threshold (by decide +kernel) factor (by decide +kernel) (by decide +kernel) A")
    end
    finish_artifact(io,:eigen_cover,(;side=up ? :upper : :lower,threshold=q,cover=plan.cover),name)
end
