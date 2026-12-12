# Translate Julia syntax as inert data. No macro expansion, eval, user callbacks, or Lean snippets.
function expression_ast(term,vars,domains)
    term isa Bool && throw(ArgumentError("Boolean expression literal"))
    term isa Endpoint && return "(.const $(rat(Q(term))))"
    if term isa Symbol
        i=findfirst(==(term),vars)
        !isnothing(i) && return "(.var $(i-1))"
        term in (:pi,:π) && return "(.namedConst .pi)"
        throw(ArgumentError("undeclared variable $term"))
    end
    term isa Expr && term.head===:call || throw(ArgumentError("expected an arithmetic expression"))
    op,args=first(term.args),term.args[2:end]
    if op===:// && length(args)==2 && all(x->x isa Integer,args)
        return expression_ast(big(args[1])//big(args[2]),vars,domains)
    end
    if op===:^ && length(args)==2 && args[2] isa Integer
        t=expression_ast(args[1],vars,domains)
        n=big(args[2])
        n<0 && push!(domains,(:nonzero,t))
        e="(.pow $t $(abs(n)))"
        return n<0 ? "(.inv $e)" : e
    end
    t=[expression_ast(x,vars,domains) for x in args]
    if op in (:+,:*) && length(t)>=2
        constructor=op===:+ ? "add" : "mul"
        return foldl((a,b)->"(.$constructor $a $b)",t)
    elseif op===:- && length(t) in (1,2)
        return length(t)==1 ? "(.neg $(only(t)))" : "(.sub $(t[1]) $(t[2]))"
    elseif op===:/ && length(t)==2
        push!(domains,(:nonzero,t[2]))
        return "(.div $(t[1]) $(t[2]))"
    end
    length(t)==1 || throw(ArgumentError("unsupported function or arity: $op"))
    a=only(t)
    if op===:sqrt
        push!(domains,(:nonnegative,a))
    elseif op===:log
        push!(domains,(:positive,a))
    elseif op===:atanh
        push!(domains,(:unitOpen,a))
    elseif op===:inv
        push!(domains,(:nonzero,a))
    elseif op===:tan
        push!(domains,(:nonzero,"(.cos $a)"))
        return "(.div (.sin $a) (.cos $a))"
    elseif op===:sinc
        return "(.sinc (.mul (.namedConst .pi) $a))"
    end
    constructor=op in (:sqrt,:inv,:abs) ? string(op) : haskey(ELEMENTARY,op) ? ELEMENTARY[op][1] :
        throw(ArgumentError("unsupported expression function $op"))
    "(.$constructor $a)"
end

function expression_header(io,name,mod,expr,inputs,depth)
    checked_name(name); depth isa Integer && depth>=0 || throw(ArgumentError("Taylor depth must be nonnegative"))
    println(io,"import Intval2Lean.$mod\n\nnamespace Intval2Lean.Generated.Case_$name\nopen LeanCert.Core LeanCert.Engine Intval2Lean.Functions")
    expression_env(io,inputs)
    expression_formula(io,"formula",expr,inputs,depth)
end

function expression_env(io,inputs)
    entries = map(values(inputs)) do x
        b = asbounds(x)
        valid = b.lo == b.hi ? "le_rfl" : "by decide +kernel"
        "⟨$(rat(b.lo)), $(rat(b.hi)), $valid⟩"
    end
    println(io,"def inputs : IntervalEnv := fun i => ((#[",join(entries,", "),"] : Array IntervalRat)[i]?).getD ⟨0,0,le_rfl⟩")
end

function expression_formula(io,label,expr,inputs,depth)
    domains = Tuple{Symbol,String}[]
    ast = expression_ast(expr,collect(keys(inputs)),domains)
    println(io,"def $label : LeanCert.Core.Expr := $ast")
    for (i,(kind,arg)) in enumerate(unique(domains))
        println(io,"private theorem $(label)Domain$i : domainOK .$kind $arg inputs $depth := by decide +kernel")
    end
end

"""Certify the range of a quoted Julia expression over a named tuple of input boxes."""
function expression_proof(expr,inputs::NamedTuple,result;name="expression",depth=12)
    io=IOBuffer(); expression_header(io,name,"Functions",expr,inputs,depth)
    s=asbounds(result)
    println(io,"def output : Box := $(lit(s))\ntheorem result (x : Nat → ℝ) (hx : envMem x inputs) : output.Holds (Expr.eval x formula) :=")
    println(io,"  eval_mem (depth:=$depth) (by decide +kernel) hx")
    finish_artifact(io,:expression,s,name)
end

"""Certify differentiability and an enclosure of a coordinate derivative throughout a box."""
function derivative_proof(expr,inputs::NamedTuple,result;wrt=first(keys(inputs)),name="derivative",depth=12)
    pos=findfirst(==(wrt),keys(inputs))
    isnothing(pos) && throw(ArgumentError("unknown derivative coordinate $wrt"))
    io=IOBuffer(); expression_header(io,name,"Calculus",expr,inputs,depth); s=asbounds(result)
    println(io,"def output : Box := $(lit(s))\ntheorem result (x : Nat → ℝ) (hx : envMem x inputs) :")
    println(io,"    HasDerivAt (Expr.evalAlong formula x $(pos-1)) (deriv (Expr.evalAlong formula x $(pos-1)) (x $(pos-1))) (x $(pos-1)) ∧")
    println(io,"    output.Holds (deriv (Expr.evalAlong formula x $(pos-1)) (x $(pos-1))) := partial_mem (depth:=$depth) (by decide +kernel) hx")
    finish_artifact(io,:derivative,s,name)
end

"""Certify all entries of a Jacobian. Rows correspond to expressions and columns to NamedTuple order."""
jacobian_proof(exprs::AbstractVector,inputs::NamedTuple,result::AbstractMatrix;name="jacobian",depth=12,components=true) =
    partials_proof(exprs,inputs,result,name,depth,false,components)

function partials_proof(exprs,inputs,result,name,depth,gradient,components)
    size(result)==(length(exprs),length(inputs)) && !isempty(result) || throw(DimensionMismatch("Jacobian shape must match expressions and variables"))
    checked_name(name)
    depth isa Integer && depth>=0 || throw(ArgumentError("Taylor depth must be nonnegative"))
    m,n=size(result)
    io=IOBuffer()
    println(io,"import Intval2Lean.Calculus\nimport Mathlib.Tactic.FinCases\n\nnamespace Intval2Lean.Generated.Case_$name\nopen LeanCert.Core LeanCert.Engine Intval2Lean.Functions")
    expression_env(io,inputs)
    vars=collect(keys(inputs))
    domains=Tuple{Symbol,String}[]
    asts=[expression_ast(e,vars,domains) for e in exprs]
    # The cache belongs to this domain, variable order and Taylor depth only.
    counts=Dict{String,Int}()
    function visit(e)
        e isa Expr || return
        text=expression_ast(e,vars,Tuple{Symbol,String}[])
        counts[text]=get(counts,text,0)+1
        foreach(visit,e.args[2:end])
    end
    foreach(visit,exprs)
    refs=Pair{String,String}[]
    share(text)=foldr((r,s)->replace(s,r),refs;init=text)
    for text in sort!(collect(keys(counts));by=t->(length(t),t))
        counts[text]>1 || continue
        label="shared$(length(refs)+1)"
        println(io,"private def $label : LeanCert.Core.Expr := ",share(text))
        push!(refs,text=>label)
    end
    for (i,ast) in enumerate(asts)
        println(io,"def formula$i : LeanCert.Core.Expr := ",share(ast))
    end
    for (i,(kind,arg)) in enumerate(unique(domains))
        println(io,"private theorem domain$i : domainOK .$kind $(share(arg)) inputs $depth := by decide +kernel")
    end
    println(io,"def formulas : Fin $m → LeanCert.Core.Expr := ",vec(["formula$i" for i in 1:m]))
    boxes=boxmatrix(result)
    if gradient
        def(io,"output","Fin $n → Box",vec(lit.(Base.vec(boxes))))
        binders="(j : Fin $n)"; expr="formula1"; box="output j"; indices="j"
    else
        boxesdef(io,"output",boxes)
        binders="(i : Fin $m) (j : Fin $n)"; expr="(formulas i)"; box="output i j"; indices="i j"
    end
    signatures=[(asts[i],Tuple(boxes[i,:])) for i in 1:m]
    if allunique(signatures)
        println(io,"private theorem checked : ∀ $binders, derivativeCovered $expr inputs j.val $depth ($box) = true := by decide +kernel")
    else
        firsts=[findfirst(==(sig),signatures) for sig in signatures]
        for i in unique(firsts)
            println(io,"private theorem row$i : ∀ j : Fin $n, derivativeCovered formula$i inputs j.val $depth (output $(i-1) j) = true := by decide +kernel")
        end
        println(io,"private theorem checked : ∀ $binders, derivativeCovered $expr inputs j.val $depth ($box) = true := by")
        println(io,"  intro i\n  fin_cases i")
        foreach(k->println(io,"  · exact row$k"),firsts)
    end
    println(io,"theorem differentiable (x : Nat → ℝ) (hx : envMem x inputs) $binders :")
    println(io,"    HasDerivAt (Expr.evalAlong $expr x j.val) (deriv (Expr.evalAlong $expr x j.val) (x j.val)) (x j.val) := (partial_mem (checked $indices) hx).1")
    println(io,"theorem result (x : Nat → ℝ) (hx : envMem x inputs) $binders :")
    println(io,"    ($box).Holds (deriv (Expr.evalAlong $expr x j.val) (x j.val)) := (partial_mem (checked $indices) hx).2")
    ns="_root_.Intval2Lean.Generated.Case_$name"
    # Preserve the component API, including differentiability, from older generated modules.
    for j in (components ? (1:n) : (1:0)),i in 1:m
        k=(j-1)*m+i
        at=gradient ? "$(j-1)" : "$(i-1) $(j-1)"
        println(io,"abbrev D$k.inputs := $ns.inputs\nabbrev D$k.formula := $ns.formula$i\nabbrev D$k.output := $ns.output $at")
        println(io,"theorem D$k.result (x : Nat → ℝ) (hx : envMem x inputs) :")
        println(io,"    HasDerivAt (Expr.evalAlong formula$i x $(j-1)) (deriv (Expr.evalAlong formula$i x $(j-1)) (x $(j-1))) (x $(j-1)) ∧")
        println(io,"    D$k.output.Holds (deriv (Expr.evalAlong formula$i x $(j-1)) (x $(j-1))) := partial_mem (checked $at) hx")
    end
    finish_artifact(io,gradient ? :gradient : :jacobian,gradient ? Base.vec(boxes) : boxes,name)
end
function gradient_proof(expr,inputs::NamedTuple,result::AbstractVector;name="gradient",depth=12,components=true)
    partials_proof([expr],inputs,reshape(result,1,:),name,depth,true,components)
end

"""Certify a polynomial by Horner's rule. Coefficients are ordered constant term first
and may themselves be intervals varying independently over the input box."""
function polynomial_proof(coefficients::AbstractVector,domain,result;name="polynomial")
    isempty(coefficients) && throw(ArgumentError("expected at least one polynomial coefficient"))
    checked_name(name); a=asbounds(domain); s=asbounds(result); c=asbounds.(collect(coefficients))
    io=IOBuffer()
    println(io,"import Intval2Lean.Elementary\nimport Mathlib.Algebra.Polynomial.Eval.Defs\n\nnamespace Intval2Lean.Generated.Case_$name")
    println(io,"def domain : Box := $(lit(a))\ndef coefficients : Fin $(length(c)) → Box := ",vec(lit.(c)))
    form="Polynomial.C (c $(length(c)-1))"
    for j in length(c)-1:-1:1
        form="Polynomial.C (c $(j-1)) + Polynomial.X * ($form)"
    end
    println(io,"noncomputable def polynomial (c : Fin $(length(c)) → ℝ) : Polynomial ℝ := $form")
    inputhyp=length(c)==1 ? "_hx" : "hx"
    println(io,"def output : Box := $(lit(s))\ntheorem result (x : ℝ) ($inputhyp : domain.Holds x) (c : Fin $(length(c)) → ℝ) (hc : ∀ i, (coefficients i).Holds (c i)) :")
    println(io,"    output.Holds ((polynomial c).eval x) := by")
    println(io,length(c)==1 ? "  rw [polynomial,Polynomial.eval_C]" : "  simp only [polynomial,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]")
    cur=c[end]; prev="(hc $(length(c)-1))"
    for j in length(c)-1:-1:1
        term=termwitness(a,cur); next=Bounds(c[j].lo+term.lo,c[j].hi+term.hi)
        println(io,"  have t$j := Box.holds_mul (a:=domain) (b:=$(lit(cur))) (s:=$(lit(term))) hx $prev (by decide +kernel)")
        println(io,"  have h$j := Box.holds_add (s:=$(lit(next))) (hc $(j-1)) t$j (by decide +kernel)")
        cur=next;prev="h$j"
    end
    println(io,"  exact Box.narrow $prev (by decide +kernel)")
    finish_artifact(io,:polynomial,s,name)
end

"""Prove existence and uniqueness of a zero in an externally supplied univariate bracket."""
function root_proof(expr,bracket;variable=:x,name="root",depth=12)
    a=asbounds(bracket); io=IOBuffer()
    expression_header(io,name,"Univariate",expr,NamedTuple{(variable,)}((a,)),depth)
    println(io,"def bracket : IntervalRat := ⟨$(rat(a.lo)), $(rat(a.hi)), by decide +kernel⟩")
    println(io,"theorem result : ∃! x, x ∈ bracket ∧ Expr.eval (fun _ => x) formula = 0 :=")
    println(io,"  root_checked formula bracket $depth (by decide +kernel) (by decide +kernel) (by decide +kernel)")
    finish_artifact(io,:root,a,name)
end
"""Certify a supplied definite-integral interval on a real segment using a fixed partition count."""
function integral_proof(expr,domain,result;variable=:x,name="integral",partitions::Integer=16)
    partitions>0 || throw(ArgumentError("expected a positive partition count"))
    a=asbounds(domain); s=asbounds(result); io=IOBuffer()
    expression_header(io,name,"Univariate",expr,NamedTuple{(variable,)}((a,)),12)
    println(io,"def domain : IntervalRat := ⟨$(rat(a.lo)), $(rat(a.hi)), by decide +kernel⟩\ndef output : Box := $(lit(s))")
    println(io,"theorem result : output.Holds (∫ x in (domain.lo:ℝ)..(domain.hi:ℝ), Expr.eval (fun _ => x) formula) :=")
    println(io,"  integral_checked formula domain $partitions output (by decide +kernel) (by decide +kernel) (by decide +kernel)")
    finish_artifact(io,:integral,s,name)
end
