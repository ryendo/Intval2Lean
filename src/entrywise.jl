# The registry contains only fixed Lean syntax. User inputs are typed numeric data.
const SIMPLE_UNARY = Dict(:neg=>("(-·)","negative"), :abs=>("abs","absolute"),
    :square=>("(fun x : ℝ => x^2)","square"), :sqrt=>("Real.sqrt","root"),
    :reciprocal=>("(·⁻¹)","reciprocal"))
const ELEMENTARY = Dict(:exp=>("exp","exp"), :log=>("log","log"), :sin=>("sin","sin"),
    :cos=>("cos","cos"), :sinh=>("sinh","sinh"), :cosh=>("cosh","cosh"),
    :tan=>("tan","tan"), :tanh=>("tanh","tanh"), :atan=>("atan","arctan"), :asinh=>("arsinh","arsinh"),
    :atanh=>("atanh","atanh"), :sinc=>("sinc","sinc"), :erf=>("erf","erf"))
const INVERSE_FUNCS=Dict(:asin=>"arcsin",:acos=>"arccos",:acosh=>"arcosh")
function inverse_trig_step(op,a,s,h,depth)
    op in (:asin,:acos) && !(a.lo>=-1 && a.hi<=1) && throw(DomainError(a,"input outside [-1,1]"))
    op===:acosh && a.lo<1 && throw(DomainError(a,"acosh requires x ≥ 1"))
    f=op===:asin ? "sin" : op===:acos ? "cos" : "cosh"
    lower,upper=op===:asin ? (-big(π)/2,big(π)/2) : op===:acos ? (0,big(π)) : (0,Inf)
    number="(by intval2lean_angle)"
    side(q,v,upper)="Functions."*(upper ? "point_le" : "le_point")*" .$f $(rat(q)) $(rat(v)) $depth (by decide +kernel)"
    function witness(q,v,lower_side)
        trivial=lower_side ? q<=lower : q>=upper
        trivial && return "(Or.inl $number)"
        range=op===:acosh ? number : "(by constructor <;> intval2lean_angle)"
        term="⟨$range, $(side(q,v,xor(lower_side,op===:acos)))⟩"
        op===:acosh && !lower_side ? term : "(Or.inr $term)"
    end
    l=witness(s.lo,op===:acos ? a.hi : a.lo,true)
    u=witness(s.hi,op===:acos ? a.lo : a.hi,false)
    "Functions.$(op)_bounds (a:=$(lit(a))) (s:=$(lit(s))) $h (by decide +kernel) $l $u"
end
const SIMPLE_BINARY = Dict(:add=>("(·+·)","holds_add"), :sub=>("(·-·)","holds_sub"),
    :hadamard=>("(·*·)","holds_mul"), :divide=>("(·/·)","divide"),
    :min=>("min","minimum"), :max=>("max","maximum"))
checked_name(s) = occursin(r"\A[A-Za-z][A-Za-z0-9_]*\z", s) ? s : throw(ArgumentError("invalid theorem namespace"))
function scalar_domain(op,a)
    ok = op===:sqrt ? a.lo>=0 : op===:log ? a.lo>0 : op===:atanh ? -1<a.lo && a.hi<1 :
         op in (:reciprocal,:divide) ? !(a.lo<=0<=a.hi) : true
    ok || throw(DomainError(a,"the entire input interval must lie in the domain of $op"))
end
function unary_function(op,p)
    op in (:atanh,:erf) && return "LeanCert.Core.Real."*string(op)
    haskey(INVERSE_FUNCS,op) && return "Real."*INVERSE_FUNCS[op]
    op===:sinc && return "(fun x : ℝ => Real.sinc (Real.pi*x))"
    haskey(SIMPLE_UNARY,op) && return SIMPLE_UNARY[op][1]
    haskey(ELEMENTARY,op) && return "Real."*ELEMENTARY[op][2]
    if op===:power && p isa Integer
        return p>=0 ? "(fun x : ℝ => x^$p)" : "(fun x : ℝ => x^($p : ℤ))"
    end
    throw(ArgumentError("unsupported unary operation or exponent: $op, $p"))
end
function unary_step(op,a,s,h,p,depth;aname=lit(a),sname=lit(s))
    haskey(INVERSE_FUNCS,op) && return inverse_trig_step(op,a,s,h,depth)
    if op in (:sin,:cos) && s.lo <= -1 && s.hi >= 1
        return "Functions.$(op)_unit (s:=$sname) $h (by decide +kernel)"
    end
    op===:sinc && iszero(a) && return "Functions.sinc_zero (s:=$sname) $h (by decide +kernel)"
    scalar_domain(op,a)
    pars="(a:=$aname) (s:=$sname)"
    if op===:power && p<0
        scalar_domain(:reciprocal,a)
        n=abs(big(p))
        q=Bounds(extrema((a.lo^n,a.hi^n))...)
        pos=unary_step(:power,a,q,h,n,depth;aname)
        return "Box.negativePower (s:=$sname) $n ($pos) (by decide +kernel)"
    elseif op===:power
        lemma=iseven(p) ? "evenPower" : "oddPower"
        return "Box.$lemma $pars $p (by decide +kernel) $h (by decide +kernel)"
    elseif haskey(SIMPLE_UNARY,op)
        return "Box.$(SIMPLE_UNARY[op][2]) $pars $h (by decide +kernel)"
    end
    op in (:tan,:tanh) && return "Functions.forward_box .$op $aname $sname $depth (by decide +kernel) (by decide +kernel) $h"
    expr=op===:sinc ? ".sinc (.mul (.namedConst .pi) (.var 0))" : ".$(ELEMENTARY[op][1]) (.var 0)"
    "Functions.unary (e:=$expr) $pars (depth:=$depth) (by decide +kernel) (by decide +kernel) $h"
end
function binary_step(op,a,b,s,h,g;aname=lit(a),bname=lit(b),sname=lit(s))
    op===:divide && scalar_domain(:divide,b)
    "Box.$(SIMPLE_BINARY[op][2]) (a:=$aname) (b:=$bname) (s:=$sname) $h $g (by decide +kernel)"
end
function prepared_image(op,a)
    lo=max(0,a.lo,-a.hi); hi=magnitude(a)
    op===:abs && return Bounds(lo,hi)
    op===:square && return Bounds(lo^2,hi^2)
    op===:neg && return Bounds(-a.hi,-a.lo)
    error("no internal witness for $op")
end
function mapblocks!(b,op,x,s=0;p=nothing,depth=12)
    get!(b.memo,(:map,op,x,s,p,depth)) do
        a=b.nodes[x]
        if min(a.m,a.n)==0
            s==0 && (s=leaf!(b,a.m,a.n,ZBOX))
            body=a.m==0 ? "fun i => Fin.elim0 i" : "fun _ j => Fin.elim0 j"
        elseif a.value!==nothing && (s==0 || b.nodes[s].value!==nothing)
            s==0 && (s=leaf!(b,a.m,a.n,prepared_image(op,a.value)))
            body="fun _ _ _ hx => "*unary_step(op,a.value,b.nodes[s].value,"hx",p,depth)
        else
            xs=splitnode!(b,x)
            ss=s==0 ? (0,0,0,0) : splitnode!(b,s)
            children=map((i,j)->mapblocks!(b,op,i,j;p,depth),xs,ss)
            s==0 && (s=branch!(b,a.m,a.n,first.(children)))
            b.nodes[s].value===nothing || splitnode!(b,s)
            body=glue(b,(x,s),"map_join "*join(last.(children)," "))
        end
        s,proof!(b,"MapCert $(unary_function(op,p)) b$x b$s",body)
    end
end
function zipblocks!(b,op,x,y,s)
    get!(b.memo,(:zip,op,x,y,s)) do
        a,c,t=b.nodes[x],b.nodes[y],b.nodes[s]
        if min(a.m,a.n)==0
            body=a.m==0 ? "fun i => Fin.elim0 i" : "fun _ j => Fin.elim0 j"
        elseif all(v->v.value!==nothing,(a,c,t))
            body="fun _ _ _ _ hx hy => "*binary_step(op,a.value,c.value,t.value,"hx","hy")
        else
            parts=map((i,j,k)->last(zipblocks!(b,op,i,j,k)),splitnode!(b,x),splitnode!(b,y),splitnode!(b,s))
            body=glue(b,(x,y,s),"entry_join "*join(parts," "))
        end
        s,proof!(b,"EntryCert $(SIMPLE_BINARY[op][1]) b$x b$y b$s",body)
    end
end
function box_header(io,op,name)
    mod=(haskey(INVERSE_FUNCS,op) || op in (:tan,:tanh,:sinc)) ? "Trig" : haskey(ELEMENTARY,op) ? "Functions" : "Scalar"
    println(io,"import Intval2Lean.$mod\n\nnamespace Intval2Lean.Generated.Case_$name")
end
function finish_artifact(io,op,result,name)
    println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_$name")
    generated(op,result,String(take!(io)))
end
"""Certify a scalar function on one or two finite intervals. Negative integer powers require an interval excluding zero."""
function scalar_proof(op::Symbol,x,more...;result,name=string(op),power=nothing,depth::Integer=12)
    checked_name(name); depth>=0 || throw(ArgumentError("negative Taylor depth"))
    op=op===:mul ? :hadamard : op===:div ? :divide : op
    a,s=asbounds(x),asbounds(result)
    io=IOBuffer()
    box_header(io,op,name)
    println(io,"def inputA : Box := $(lit(a))\ndef output : Box := $(lit(s))")
    if haskey(SIMPLE_BINARY,op)
        length(more)==1 || throw(ArgumentError("expected two input intervals"))
        b=asbounds(only(more))
        println(io,"def inputB : Box := $(lit(b))")
        f=SIMPLE_BINARY[op][1]
        println(io,"theorem result (x y : ℝ) (hx : inputA.Holds x) (hy : inputB.Holds y) : output.Holds ($f x y) :=")
        println(io,"  ",binary_step(op,a,b,s,"hx","hy";aname="inputA",bname="inputB",sname="output"))
    else
        isempty(more) || throw(ArgumentError("expected one input interval"))
        f=unary_function(op,power)
        println(io,"theorem result (x : ℝ) (hx : inputA.Holds x) : output.Holds ($f x) :=")
        println(io,"  ",unary_step(op,a,s,"hx",power,depth;aname="inputA",sname="output"))
    end
    finish_artifact(io,op,s,name)
end

"""Certify a pointwise operation on all real entries of a matrix or vector."""
function map_proof(op::Symbol,A::AbstractMatrix,others::AbstractMatrix...;result,name=string(op),power=nothing,depth::Integer=12)
    checked_name(name); depth>=0 || throw(ArgumentError("negative Taylor depth"))
    op=op===:mul ? :hadamard : op===:div ? :divide : op
    binary=haskey(SIMPLE_BINARY,op)
    length(others)==Int(binary) || throw(ArgumentError("incorrect number of input matrices"))
    result isa AbstractMatrix && all(M->size(M)==size(A),(others...,result)) && !isempty(A) ||
        throw(DimensionMismatch("expected matching nonempty entrywise shapes"))
    b=QuadBuilder()
    x,s=model!(b,A),model!(b,result)
    va=last(validproof!(b,x))
    if binary
        y=model!(b,only(others)); vb=last(validproof!(b,y))
        h=last(zipblocks!(b,op,x,y,s))
        f=SIMPLE_BINARY[op][1]
    else
        f=unary_function(op,power)
        h=last(mapblocks!(b,op,x,s;p=power,depth))
    end
    io=IOBuffer()
    quad_preamble(io,b,name,(haskey(INVERSE_FUNCS,op) || op in (:tan,:tanh,:sinc)) ? "Trig" : haskey(ELEMENTARY,op) ? "Functions" : "Elementary")
    println(io,"def inputA := b$x\ndef output := b$s\ntheorem inputA_valid : Valid inputA := $va")
    if binary
        println(io,"def inputB := b$y\ntheorem inputB_valid : Valid inputB := $vb")
        println(io,"theorem result (A : Family inputA) (B : Family inputB) : Encloses output (fun i j => $f (A.val i j) (B.val i j)) :=")
        println(io,"  fun i j => $h i j _ _ (A.property i j) (B.property i j)")
    else
        println(io,"theorem result (A : Family inputA) : Encloses output (A.val.map $f) :=")
        println(io,"  fun i j => $h i j _ (A.property i j)")
    end
    finish_artifact(io,op,QuadMatrix(b.nodes,s),name)
end
