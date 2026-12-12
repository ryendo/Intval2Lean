"""Certify multiplication by one scalar shared across every matrix entry."""
function scale_proof(A::AbstractMatrix,factor,result::AbstractMatrix;name="scale")
    c=asbounds(factor)
    p=map_proof(:hadamard,UniformMatrix(size(A)...,c),A;result,name)
    io=wrapped(p,name); println(io,"def factor : Box := $(lit(c))\ndef inputA := Evidence.inputB\ndef output := Evidence.output")
    println(io,"theorem result (t : ℝ) (ht : factor.Holds t) (A : Family inputA) : Encloses output (t • A.val) := by")
    println(io,"  exact Evidence.result ⟨fun _ _ => t,fun _ _ => ht⟩ A")
    finish_artifact(io,:scale,p.result,name)
end

function nested_evidence(io,p,name,localname)
    body=split(p.source,"namespace Intval2Lean.Generated.Case_$name\n";limit=2)[2]
    stop=findlast("#intval2lean_check result",body)
    println(io,"namespace $localname\n",SubString(body,1,first(stop)-1),"end $localname")
end

"""Certify cond(A,p) = opnorm(A,p)*opnorm(inv(A),p) and regularity.
Supply the external inverse enclosure and the two intermediate norm bounds."""
function condition_proof(A::AbstractMatrix,invbox::AbstractMatrix,result;normA,normInv,p=2,certificate=nothing,name="condition")
    checked_name(name)
    n=size(A,1); size(A)==size(invbox)==(n,n) && n>0 || throw(DimensionMismatch("condition number requires square matrices"))
    b=QuadBuilder(); raw=QuadMatrix(b.nodes,model!(b,A))
    # Both norm theorems use exactly the same block definitions as the inverse proof.
    reg=inverse_proof(raw,invbox;name,certificate)
    lhs=opnorm_proof(raw,normA;p,name); rhs=opnorm_proof(reg.result,normInv;p,name)
    s=asbounds(result); a=asbounds(normA); v=asbounds(normInv)
    io=IOBuffer()
    imports=unique(vcat((split(strip(first(split(t.source,"namespace ";limit=2))),'\n') for t in (reg,lhs,rhs))...))
    foreach(l->println(io,l),imports); println(io,"\nnamespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.Quad")
    nested_evidence(io,reg,name,"Regularity"); nested_evidence(io,lhs,name,"Original"); nested_evidence(io,rhs,name,"Inverse")
    notation=p==1 ? "‖A.val.transpose‖ * ‖(A.val⁻¹).transpose‖" : "‖A.val‖ * ‖A.val⁻¹‖"
    scope=p==2 ? "L2Operator" : "Operator"
    println(io,"open scoped Matrix.Norms.$scope")
    println(io,"def inputA := Original.inputA\ndef output : Box := $(lit(s))")
    println(io,"theorem result (A : Family inputA) : A.val.det ≠ 0 ∧ output.Holds ($notation) := by")
    println(io,"  obtain ⟨hd,hinv⟩ := Regularity.result A")
    println(io,"  exact ⟨hd, Box.holds_mul (a:=$(lit(a))) (b:=$(lit(v))) (Original.result A) (Inverse.result ⟨_,hinv⟩) (by decide +kernel)⟩")
    finish_artifact(io,:cond,s,name)
end

function scale_proof(v::AbstractVector,factor,result::AbstractVector;kw...)
    p=scale_proof(column(v),factor,column(result);kw...)
    generated(:scale,Base.vec(p.result),p.source)
end
