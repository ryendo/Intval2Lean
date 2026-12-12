function diagonal_extrema(b,root)
    diag,off=Bounds[],Bounds[]
    visited=Set{Tuple{Int,Bool}}()
    function visit(id,on)
        (id,on) in visited && return
        push!(visited,(id,on))
        t=b.nodes[id]
        min(t.m,t.n)==0 && return
        if t.value!==nothing
            on && push!(diag,t.value)
            (!on || t.n>1) && push!(off,t.value)
        else
            for (j,k) in enumerate(t.children)
                visit(k,on && j in (1,4))
            end
        end
    end
    visit(root,true)
    hull(v)=isempty(v) ? ZBOX : Bounds(minimum(x->x.lo,v),maximum(x->x.hi,v))
    hull(diag),hull(off)
end
function patternproof!(b,n,d,o)
    get!(b.memo,(:pattern,n,d,o)) do
        if n==1
            x=leaf!(b,1,1,d)
            body="pattern_one $(lit(d)) $(lit(o))"
        elseif d==o
            x=leaf!(b,n,n,d)
            body="by funext i j; simp [b$x,pattern,fill]"
        else
            k=n÷2
            a,ha=patternproof!(b,k,d,o)
            c,hc=patternproof!(b,n-k,d,o)
            x=branch!(b,n,n,(a,leaf!(b,k,n-k,o),leaf!(b,n-k,k,o),c))
            body="pattern_join $(lit(d)) $(lit(o)) $ha $hc"
        end
        x,proof!(b,"b$x = pattern $n $(lit(d)) $(lit(o))",body)
    end
end
function global_spectrum(A,s,name;rows=nothing)
    n=size(A,1)
    n>0 && n==size(A,2) || throw(DimensionMismatch("expected a nonempty square matrix"))
    b=QuadBuilder()
    x=model!(b,A)
    d,o=diagonal_extrema(b,x)
    y,hy=patternproof!(b,n,d,o)
    _,h=inclusion!(b,x,y)
    _,va=validproof!(b,x)
    io=IOBuffer()
    if s isa ComplexBox
        quad_preamble(io,b,name,"ComplexSpectrum")
        println(io,"def inputA := b$x\ndef output : Rectangle := ",lit(s))
        println(io,"theorem inputA_valid : Valid inputA := $va")
        println(io,"theorem result (A : Family inputA) (z : ℂ) (hz : Module.End.HasEigenvalue (A.val.map Complex.ofReal).toLin' z) : output.Holds z := by")
        println(io,"  have cover : Included inputA (pattern $n $(lit(d)) $(lit(o))) := $hy ▸ $h")
        println(io,"  exact global_complex (w:=$(rat(magnitude(o)))) cover (by decide +kernel) A z hz")
        return finish_artifact(io,:eigen,s,name)
    end
    quad_preamble(io,b,name,"GlobalSpectrum")
    println(io,"def inputA := b$x\ndef output : Box := ",lit(s))
    println(io,"theorem inputA_valid : Valid inputA := $va")
    decl=isnothing(rows) ? "theorem result" : "private theorem global_range"
    println(io,"$decl (A : Family inputA) (t : ℝ) (ht : Module.End.HasEigenvalue A.val.toLin' t) : output.Holds t := by")
    println(io,"  have cover : Included inputA (pattern $n $(lit(d)) $(lit(o))) := $hy ▸ $h")
    println(io,"  exact global_spectrum (w:=$(rat(magnitude(o)))) cover (by decide +kernel) A t ht")
    if !isnothing(rows)
        println(io,"def ranges (_ : Fin $n) := output")
        println(io,"theorem result (A : Family inputA) (t : ℝ) (ht : Module.End.HasEigenvalue A.val.toLin' t) :")
        println(io,"    ∃ i, (ranges i).Holds t := ⟨0, global_range A t ht⟩")
    end
    println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_$name")
    generated(:eigen,isnothing(rows) ? s : rows,String(take!(io)))
end
