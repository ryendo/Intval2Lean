# Exact symmetric elimination. W stores the column changes of basis and
# W' * center * W = Diagonal(d). A zero diagonal can hide a hyperbolic pair.
function signed_factor(P)
    S=lower_symmetric_center(P)
    n=size(S,1)
    W=Matrix{Q}(LinearAlgebra.I,n,n)
    d=zeros(Q,n)
    for k in 1:n
        pivot=k
        for j in k+1:n
            abs(S[j,j])>abs(S[pivot,pivot]) && (pivot=j)
        end
        if iszero(S[pivot,pivot])
            pair=findfirst(!iszero,view(S,k:n,k:n))
            isnothing(pair) && break
            pivot,j=Tuple(pair) .+ (k-1)
            W[:,pivot] .+= W[:,j]
            S[:,pivot] .+= S[:,j]
            S[pivot,:] .+= S[j,:]
        end
        if k!=pivot
            W[:,[k,pivot]]=W[:,[pivot,k]]
            S[:,[k,pivot]]=S[:,[pivot,k]]
            S[[k,pivot],:]=S[[pivot,k],:]
        end
        d[k]=S[k,k]
        for j in k+1:n
            ratio=S[k,j]/d[k]
            iszero(ratio) && continue
            W[:,j] .-= ratio .* view(W,:,k)
            for i in k+1:n
                S[i,j]-=ratio*S[i,k]
            end
        end
    end
    (;T=inv(W),R=W,d)
end

function symmetric_input(A,n)
    size(A)==(n,n) || throw(DimensionMismatch("expected a square matrix of order $n"))
    P=if A isa LinearAlgebra.SymTridiagonal
        [i==j ? asbounds(A.dv[i]) : abs(i-j)==1 ? asbounds(A.ev[min(i,j)]) : ZBOX for i in 1:n,j in 1:n]
    elseif A isa Diagonal
        [i==j ? asbounds(A.diag[i]) : ZBOX for i in 1:n,j in 1:n]
    else
        boxmatrix(A,(n,n))
    end
    for j in 1:n,i in 1:j-1
        max(P[i,j].lo,P[j,i].lo)<=min(P[i,j].hi,P[j,i].hi) ||
            throw(ArgumentError("the input family admits no symmetric matrix"))
    end
    P
end

function emit_signed_factor(io,tag,w)
    println(io,"namespace $tag")
    ratsdef(io,"factor",w.T); ratsdef(io,"rightInverse",w.R)
    def(io,"pivots","Fin $(length(w.d)) → ℚ",vec(rat.(w.d)))
    println(io,"end $tag")
    "$tag.factor $tag.rightInverse $tag.pivots"
end

function write_symmetric_input(io,label,P)
    boxesdef(io,label,P)
    println(io,"theorem $(label)_inhabited : Nonempty (SymmetricFamily $label) := inhabited_family $label (by decide +kernel)")
end

# Recognize exact symmetric band storage without allocating a dense n by n array.
# Different boxes at mirrored indices retain their original dense-family semantics.
indexed_layout(A)=A
function indexed_layout(A::SparseMatrixCSC)
    n,m=size(A)
    n==m || return A
    a=fill(ZBOX,n)
    u=fill(ZBOX,max(0,n-1))
    l=copy(u)
    for j in 1:n,k in nzrange(A,j)
        i=rowvals(A)[k]
        x=asbounds(nonzeros(A)[k])
        iszero(x) && continue
        if i==j
            a[i]=x
        elseif j==i+1
            u[i]=x
        elseif i==j+1
            l[j]=x
        else
            return A
        end
    end
    l==u || return A
    all(iszero,u) ? Diagonal(a) : LinearAlgebra.SymTridiagonal(a,u)
end

"""Certify the one-based kth smallest eigenvalue, counting multiplicity. Supply a closed
bracket, a symmetric interval matrix and optionally a positive definite symmetric mass
matrix. The certificate proves positive definiteness and both endpoint counts."""
function indexed_eigen_proof(A::AbstractMatrix,k::Integer,result;mass=nothing,method=:auto,name="indexedEigenvalue")
    checked_name(name)
    n=size(A,1)
    n>0 && n==size(A,2) || throw(DimensionMismatch("expected a nonempty square matrix"))
    1<=k<=n || throw(ArgumentError("eigenvalue index must be in 1:$n"))
    s=asbounds(result)
    method in (:auto,:counts,:ldl,:sparse,:sturm) || throw(ArgumentError("expected :auto, :counts, :ldl, :sparse or :sturm"))
    if method!==:ldl
        A=indexed_layout(A)
        mass=indexed_layout(mass)
    end
    if method in (:auto,:sturm) && A isa LinearAlgebra.SymTridiagonal && isnothing(mass) && n>8
        p=path_middle(A,k,s,name)
        isnothing(p) || return p
    end
    if method in (:sparse,:sturm)
        return sparse_indexed(A,[k],[s],mass,name;single=true)
    end
    if method!==:ldl && A isa Diagonal && (isnothing(mass) || mass isa Diagonal)
        return diagonal_indexed(A,k,s,mass,name)
    end
    if method!==:ldl && A isa LinearAlgebra.SymTridiagonal && (isnothing(mass) || mass isa Diagonal)
        try
            return diagonal_indexed(Diagonal(A.dv),k,s,mass,name;edges=view(A.ev,1:n-1))
        catch err
            (err isa ProofWitnessUnavailable && method===:auto) || rethrow()
            n>8 && return sparse_indexed(A,[k],[s],mass,name;single=true)
        end
    end
    method===:counts && throw(ArgumentError("structured counts require diagonal or symmetric tridiagonal A and diagonal mass"))
    if method===:auto && (A isa SparseMatrixCSC || mass isa SparseMatrixCSC ||
                                  A isa LinearAlgebra.SymTridiagonal || mass isa LinearAlgebra.SymTridiagonal)
        (n>8 || A isa SparseMatrixCSC || mass isa SparseMatrixCSC || mass isa LinearAlgebra.SymTridiagonal) &&
            return sparse_indexed(A,[k],[s],mass,name;single=true)
    end
    P=symmetric_input(A,n)
    Qmass=isnothing(mass) ? asbounds.(Matrix{Int}(LinearAlgebra.I,n,n)) : symmetric_input(mass,n)
    if P!=tighten(P) || Qmass!=tighten(Qmass)
        return sparse_indexed(A,[k],[s],mass,name;single=true)
    end
    io=IOBuffer()
    println(io,"import Intval2Lean.IndexedCertificate\n\nnamespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.Indexed")
    write_symmetric_input(io,"inputA",P)
    if isnothing(mass)
        println(io,"def inputB : Boxes $n $n := fun i j => if i=j then ⟨1,1⟩ else ⟨0,0⟩")
        println(io,"private def mass : SymmetricFamily inputB := identityFamily $n")
    else
        write_symmetric_input(io,"inputB",Qmass)
        w=signed_factor(Qmass)
        all(>(0),w.d) || throw(ProofWitnessUnavailable("unable to certify a positive definite mass matrix"))
        args=emit_signed_factor(io,"Mass",w)
        println(io,"private theorem mass_pos (B : SymmetricFamily inputB) : B.val.PosDef := positive_mass B $args (by decide +kernel) (by decide +kernel) (by decide +kernel)")
    end
    def(io,"output","Box",lit(s))
    for (tag,t,upper,budget,expr) in (("Lower",s.lo,false,k-1,"A.val - (output.lo:ℝ) • B.val"),
                                     ("Upper",s.hi,true,n-k,"(output.hi:ℝ) • B.val - A.val"))
        scaled=map(b->termwitness(point(t),b),Qmass)
        H=upper ? subbox.(scaled,P) : subbox.(P,scaled)
        w=signed_factor(H)
        count(<(0),w.d)<=budget ||
            throw(ProofWitnessUnavailable("$tag endpoint cannot certify index $k with this enclosure"))
        args=emit_signed_factor(io,tag,w)
        side=upper ? "hi" : "lo"
        sym=upper ? "(B.property.2.smul (IsSelfAdjoint.all (output.hi:ℝ))).sub A.property.2" :
                    "A.property.2.sub (B.property.2.smul (IsSelfAdjoint.all (output.lo:ℝ)))"
        println(io,"private theorem count$tag (A : SymmetricFamily inputA) (B : SymmetricFamily inputB) : negIndex ($expr) ≤ $budget :=")
        println(io,"  count_le (Intval2Lean.Indexed.shift_mem A B output.$side $upper) ($sym) $args $budget (by decide +kernel) (by decide +kernel) (by decide +kernel)")
    end
    idx="(⟨$(k-1),by decide⟩ : Fin $n)"
    if isnothing(mass)
        println(io,"theorem result (A : SymmetricFamily inputA) : RankedEigenvalue A.val 1 $idx output :=")
        println(io,"  ranked_of_inertia A.property.2 Matrix.PosDef.one $idx output (countLower A mass) (countUpper A mass)")
    else
        println(io,"theorem result (A : SymmetricFamily inputA) (B : SymmetricFamily inputB) : B.val.PosDef ∧ RankedEigenvalue A.val B.val $idx output :=")
        println(io,"  ⟨mass_pos B,ranked_of_inertia A.property.2 (mass_pos B) $idx output (countLower A B) (countUpper A B)⟩")
    end
    if all(x->x.lo==x.hi,P) && all(x->x.lo==x.hi,Qmass)
        a="(checkedMember inputA (by decide +kernel))"
        if isnothing(mass)
            println(io,"theorem concrete_result : RankedEigenvalue (representative inputA) 1 $idx output := result $a")
        else
            b="(checkedMember inputB (by decide +kernel))"
            println(io,"theorem concrete_result : (representative inputB).PosDef ∧ RankedEigenvalue (representative inputA) (representative inputB) $idx output := result $a $b")
        end
        println(io,"#intval2lean_check concrete_result")
    end
    finish_artifact(io,:eigenindex,s,name)
end
