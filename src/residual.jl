"""Evidence for a large right quotient: a right preconditioner, a center, and an entrywise error radius."""
struct ResidualCertificate{R<:AbstractMatrix,X<:AbstractMatrix}
    preconditioner::R
    center::X
    radius::Union{Q,Vector{Q}}
    function ResidualCertificate(R::AbstractMatrix,X::AbstractMatrix,r::Union{Endpoint,AbstractVector})
        if r isa AbstractVector
            length(r)==size(X,1) || throw(DimensionMismatch("one radius per row"))
            all(t->isfinite(t) && t>=0,r) || throw(ArgumentError("invalid row radii"))
            return new{typeof(R),typeof(X)}(R,X,Q.(collect(r)))
        end
        isfinite(r) && r>=0 || throw(ArgumentError("expected a finite nonnegative residual radius"))
        new{typeof(R),typeof(X)}(R,X,Q(r))
    end
end

function validproof!(b,x)
    get!(b.memo,(:valid,x)) do
        a=b.nodes[x]
        body = if a.value===nothing
            "join_valid "*join([last(validproof!(b,k)) for k in a.children]," ")
        elseif a.value.lo == a.value.hi
            "fun _ _ => le_rfl"
        else
            "fun _ _ => (by decide +kernel : $(rat(a.value.lo)) ≤ ($(rat(a.value.hi)) : ℚ))"
        end
        x,proof!(b,"Valid b$x",body)
    end
end
function identityproof!(b,n)
    get!(b.memo,(:one,n)) do
        if n==1
            x=leaf!(b,1,1,Bounds(1,1))
            body="fun i j => by have eq : i = j := Subsingleton.elim _ _; simp [b$x, fill, Box.Holds, Matrix.one_apply, eq]"
        else
            k=n÷2
            a,ha=identityproof!(b,k)
            d,hd=identityproof!(b,n-k)
            x=branch!(b,n,n,(a,leaf!(b,k,n-k,ZBOX),leaf!(b,n-k,k,ZBOX),d))
            body="one_join $ha $hd"
        end
        x,proof!(b,"Encloses b$x (1 : Reals $n $n)",body)
    end
end
function colproof!(b,x,cache)
    get!(cache,x) do
        a=b.nodes[x]
        if a.value===nothing
            cs=[colproof!(b,k,cache) for k in a.children]
            t=max(cs[1][1]+cs[3][1],cs[2][1]+cs[4][1])
            body="col_join "*join(last.(cs)," ")*" (by decide +kernel)"
        else
            w=magnitude(a.value)
            t=a.m*w
            body="col_fill $(lit(a.value)) $(rat(w)) $(rat(t)) (by decide +kernel) (by decide +kernel)"
        end
        t,proof!(b,"ColCap b$x $(rat(t))",body)
    end
end
# Fold over unique submatrices; repeated real entries remain independent.
function leafvalues(b,x)
    seen=Set{Int}()
    vals=Bounds[]
    function visit(i)
        i in seen && return
        push!(seen,i)
        t=b.nodes[i]
        (t.m==0 || t.n==0) && return
        t.value===nothing ? foreach(visit,t.children) : push!(vals,t.value)
    end
    visit(x)
    vals
end
function center!(b,x)
    get!(b.memo,(:center,x)) do
        a=b.nodes[x]
        id=a.value===nothing ? branch!(b,a.m,a.n,map(k->center!(b,k),a.children)) :
                               leaf!(b,a.m,a.n,point(midpoint(a.value)))
        id,""
    end[1]
end
function residual_formalize(A,B,S,name,cert;identity_numerator=false)
    m,n=size(A)
    size(B)==(n,n) && size(S)==(m,n) && min(m,n)>0 || throw(DimensionMismatch("right division shapes"))
    b=QuadBuilder()
    a,d,s=model!(b,A),model!(b,B),model!(b,S)
    if isnothing(cert)
        D=QuadMatrix(b.nodes,d)
        rp=if n<=32
            M=[midpoint(D[i,j]) for i in 1:n,j in 1:n]
            R=try
                inv(M)
            catch err
                err isa SingularException || rethrow()
                throw(ProofWitnessUnavailable("singular midpoint matrix; supply a ResidualCertificate"))
            end
            model!(b,R)
        else
            weights=map(1:n) do i
                center=midpoint(D[i,i])
                iszero(center) && throw(ProofWitnessUnavailable("zero diagonal midpoint; supply a ResidualCertificate"))
                inv(center)
            end
            model!(b,Diagonal(weights))
        end
        xp=center!(b,s)
        radius=minimum(x->(x.hi-x.lo)/2,leafvalues(b,s))
    else
        size(cert.preconditioner)==(n,n) && size(cert.center)==(m,n) || throw(DimensionMismatch("residual witness shapes"))
        rp,xp=model!(b,cert.preconditioner),model!(b,cert.center)
        for id in (rp,xp)
            all(x->x.lo==x.hi,leafvalues(b,id)) || throw(ArgumentError("preconditioner and center must be point matrices"))
        end
        radius=cert.radius
    end
    vr,vx=last(validproof!(b,rp)),last(validproof!(b,xp))
    va,vb=last(validproof!(b,a)),last(validproof!(b,d))
    id,hi=identityproof!(b,n)
    c,hc=productproof!(b,d,rp)
    defect,hdef=entryproof!(b,:sub,id,c)
    q,hcap=colproof!(b,defect,Dict{Int,Tuple{Q,String}}())
    q<1 || throw(ProofWitnessUnavailable("the certified column norm of I-BR is $q; a bound below one is required"))
    ar,har=productproof!(b,a,rp)
    xc,hxc=productproof!(b,xp,c)
    e,he=entryproof!(b,:sub,ar,xc)
    err=maximum(magnitude,leafvalues(b,e))
    if isnothing(cert) && err>radius*(1-q)
        out=QuadMatrix(b.nodes,s)
        radius=[minimum((out[i,j].hi-out[i,j].lo)/2 for j in 1:n) for i in 1:m]
    end
    if radius isa AbstractVector
        rowboxes=model!(b,[Bounds(-r,r) for r in radius,j in 1:n])
        _,hout=entryproof!(b,:add,xp,rowboxes,s)
    else
        errorbox=leaf!(b,m,n,Bounds(-err,err))
        _,herr=inclusion!(b,e,errorbox)
        _,hout=entryproof!(b,:add,xp,leaf!(b,m,n,Bounds(-radius,radius)),s)
    end
    io=IOBuffer()
    if identity_numerator
        ident,hident=identityproof!(b,n)
        _,iinc=inclusion!(b,ident,a)
    end
    quad_preamble(io,b,name,"Residual")
    println(io,"def inputA := b$a\ndef inputB := b$d\ndef output := b$s")
    println(io,"theorem inputA_valid : Valid inputA := $va\ntheorem inputB_valid : Valid inputB := $vb")
    identity_numerator && println(io,"theorem identity_mem : Encloses inputA 1 := $iinc _ $hident")
    println(io,"theorem result (A : Family inputA) (B : Family inputB) : B.val.det ≠ 0 ∧ Encloses output (A.val * B.val⁻¹) := by")
    println(io,"  let R := lowerMatrix b$rp\n  let X := lowerMatrix b$xp")
    println(io,"  have hr : Encloses b$rp R := lower_mem $vr\n  have hx : Encloses b$xp X := lower_mem $vx")
    println(io,"  have hc := $hc _ _ B.property hr\n  have ha := $har _ _ A.property hr\n  have hxc := $hxc _ _ hx hc")
    println(io,"  have hz : Encloses b$defect (1-B.val*R) := fun i j => $hdef i j _ _ ($hi i j) (hc i j)")
    println(io,"  have he : Encloses b$e (A.val*R-X*(B.val*R)) := fun i j => $he i j _ _ (ha i j) (hxc i j)")
    if radius isa AbstractVector
        println(io,"  exact finish_rows (q:=$(rat(q))) (radius:=b$rowboxes) A B R X hx $(vec(rat.(radius))) hz $hcap he $hout (by decide +kernel)")
    else
        println(io,"  exact finish_residual (err:=$(lit(Bounds(-err,err)))) (radius:=$(lit(Bounds(-radius,radius)))) (q:=$(rat(q))) (r:=$(rat(radius))) (e:=$(rat(err))) A B R X hx hz $hcap ($herr _ he) $hout (by decide +kernel)")
    end
    println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_$name")
    generated(:rdiv,QuadMatrix(b.nodes,s),String(take!(io)))
end
