# Render only typed data. Arithmetic, proof strategies and unchecked external
# callbacks cannot be injected through an input expression.
function rat(q::Rational)
    n, d = numerator(q), denominator(q)
    d == 1 ? (n < 0 ? "($n)" : "$n") : "($n / $d)"
end
lit(x::Rational) = rat(x)
lit(x::Bounds) = "⟨$(rat(x.lo)), $(rat(x.hi))⟩"
vec(xs) = "![" * join(xs, ", ") * "]"
matrixlit(M) = vec(vec(lit(M[i,j]) for j in axes(M,2)) for i in axes(M,1))
def(io, name, ty, value) = println(io, "def ", name, " : ", ty, " :=\n  ", value)
boxesdef(io, name, M) = def(io, name, "Boxes $(size(M,1)) $(size(M,2))", matrixlit(M))
ratsdef(io, name, M) = def(io, name, "Rats $(size(M,1)) $(size(M,2))", matrixlit(M))
function termsdef(io, name, T)
    m, p, n = size(T)
    dot(i,j) = vec(lit(T[i,j,k]) for k in 1:n)
    # Lean's compiler can exceed its recursion limit on a single large
    # literal (including the 12×12 dense regression). Keep small files
    # unchanged and give larger rows or individual dots their own definitions.
    function part(label, type, value, count)
        count <= 256 && return value
        print(io, "private ")
        def(io, label, type, value)
        label
    end
    function row(i)
        cells = vec(part("$(name)Dot$(i)_$j", "Fin $n → Box", dot(i,j), p*n) for j in 1:p)
        part("$(name)Row$i", "Fin $p → Fin $n → Box", cells, length(T))
    end
    def(io, name, "Terms $m $n $p", vec(row(i) for i in 1:m))
end

function emit_operation(io, op, a, b, s, cert)
    if op in (:add,:sub,:mul)
        if op === :mul
            t = isnothing(cert) ? terms(a,b) : checked_terms(cert,size(a,1),size(b,2),size(a,2))
            termsdef(io, "termBounds", t)
            lemma, sign = "enclosed_mul termBounds", "*"
        else
            lemma, sign = op === :add ? ("enclosed_add","+") : ("enclosed_sub","-")
        end
        boxesdef(io, "output", s)
        println(io, """
        theorem result (A : Family inputA) (B : Family inputB) :
            Encloses output (A.val $sign B.val) :=
          $lemma (by decide +kernel) A B""")
        return
    elseif op === :rdiv
        c = isnothing(cert) ? division_witness(a,b,s) : supplied_division(cert,size(a)...)
        ratsdef(io, "precond", c.R)
        ratsdef(io, "center", c.X)
        ratsdef(io, "majorant", c.w)
        def(io, "margin", "ℚ", rat(c.d))
        def(io, "radius", "Fin $(size(a,1)) → ℚ", vec(rat.(c.r)))
        for (name, boxes, terms) in (("preB",c.C,c.ct), ("preA",c.ar,c.at), ("centerB",c.xc,c.xt))
            boxesdef(io, name, boxes)
            termsdef(io, name*"Terms", terms)
        end
        boxesdef(io, "residual", c.e)
        boxesdef(io, "output", s)
        println(io, """
        theorem result (A : Family inputA) (B : Family inputB) :
            B.val.det ≠ 0 ∧ Encloses output (A.val * B.val⁻¹) := by
          let R := pointFamily precond
          let X := pointFamily center
          have hC : Encloses preB (B.val * R.val) :=
            enclosed_mul preBTerms (by decide +kernel) B R
          have hA : Encloses preA (A.val * R.val) :=
            enclosed_mul preATerms (by decide +kernel) A R
          have hX : Encloses centerB (X.val * (B.val * R.val)) :=
            enclosed_mul centerBTerms (by decide +kernel) X ⟨_, hC⟩
          have hE : Encloses residual (A.val * R.val - X.val * (B.val * R.val)) :=
            enclosed_sub (P := preA) (Q := centerB) (by decide +kernel) ⟨_, hA⟩ ⟨_, hX⟩
          exact enclosed_right_div A B R.val center hC hE majorant radius margin
            (by decide +kernel) (by decide +kernel)""")
        return
    elseif op === :eigen
        w = isnothing(cert) ? magnitude.(a) : exact_rationals(cert,size(a))
        ratsdef(io, "majorant", w)
        def(io, "ranges", "Fin $(length(s)) → Box", vec(lit.(s)))
        println(io, """
        theorem result (A : Family inputA) (t : ℝ) (h : Module.End.HasEigenvalue A.val.toLin' t) :
            ∃ i, (ranges i).Holds t :=
          real_eigen_enclosed majorant (by decide +kernel) A h""")
        return
    else
        l,h = s
        ts = (l.lo,l.hi,h.lo,h.hi)
        if isnothing(cert)
            ws = map(t -> detwitness(a,t), ts)
        else
            length(cert) == 4 && all(w -> length(w) == 5, cert) ||
                throw(DimensionMismatch("expected four five-interval determinant witnesses"))
            ws = [asbounds.(w) for w in cert]
        end
        def(io, "lowerRoot", "Box", lit(l))
        def(io, "upperRoot", "Box", lit(h))
        for (j,w) in enumerate(ws)
            def(io, "w$j", "DetWitness", "⟨" * join(lit.(w), ", ") * "⟩")
        end
        println(io, """
        theorem result (A : Family inputA) : TwoEigenvalues A.val lowerRoot upperRoot :=
          isolated_pair A w1 w2 w3 w4 (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)""")
        return
    end
end
