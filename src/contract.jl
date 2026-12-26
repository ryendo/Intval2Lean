"""A generated certificate owns its result. Access to result returns a detached snapshot.
Handwritten source has no claim binding and cannot be used as proof of a Julia value."""
struct Formalization{T}
    operation::Symbol
    result::T
    source::String
    canonical::Union{Nothing,String}
    function Formalization(op::Symbol, result::T, source::AbstractString) where T
        new{T}(op,deepcopy(result),String(source),nothing)
    end
    function Formalization(::Val{:generated},op::Symbol,result::T,source::String,canonical::String) where T
        new{T}(op,deepcopy(result),source,canonical)
    end
end
generated(op,result,source)=Formalization(Val(:generated),op,result,source,source)
Base.getproperty(p::Formalization,key::Symbol)=key===:result ? deepcopy(getfield(p,:result)) : getfield(p,key)
Base.propertynames(::Formalization,private=false)=private ? (:operation,:result,:source,:canonical) : (:operation,:result,:source)

"""Attach Lean client assertions after the generated theorem, keeping its original claim."""
function with_checks(p::Formalization,checks::AbstractString;outside=false)
    isnothing(p.canonical) && throw(ArgumentError("expected a generated proof"))
    s=outside ? p.source*"\n"*checks : replace(p.source,"#intval2lean_check result"=>checks*"\n#intval2lean_check result";count=1)
    Formalization(Val(:generated),p.operation,getfield(p,:result),s,p.canonical)
end

# Re-elaborate the original telescope against the final declaration. The declaration
# and all data preceding it are fixed by the generator, never taken from a replay file.
function audited_source(p::Formalization)
    ref=p.canonical
    if isnothing(ref)
        # Raw source never establishes a binding. Preserve diagnostics for negative
        # kernel fixtures while rejecting empty sources before starting Lean.
        occursin(r"(?m)^theorem result ",p.source) || require_bound(p)
        return p.source
    end
    ns=match(r"(?m)^namespace (Intval2Lean\.Generated\.Case_[A-Za-z][A-Za-z_0-9]*)\s*$",ref)
    isnothing(ns) && throw(ArgumentError("missing generated namespace"))
    decl=findlast("theorem result ",ref)
    isnothing(decl) && throw(ArgumentError("missing result declaration"))
    m=match(r"(?ms)^theorem result\s*((?:\([^:\n]+:\s*.*?\)\s*)*?)\s*:\s*(.*?)\s:=",SubString(ref,first(decl)))
    isnothing(m) && throw(ArgumentError("missing final theorem"))
    args,prop=strip.(m.captures)
    ty=isempty(args) ? prop : "∀ $args, $prop"
    marker="#intval2lean_check result"
    occursin(marker,p.source) || throw(ArgumentError("missing result marker"))
    start=first(findlast(marker,p.source))
    p.source[1:prevind(p.source,start)]*replace(SubString(p.source,start),marker=>"set_option linter.unusedVariables false in\nexample : $ty := @result\n$marker\n#intval2lean_check $(ns[1]).result";count=1)
end
function require_bound(p::Formalization)
    isnothing(p.canonical) && throw(ArgumentError("unbound source; regenerate the claim or supply a canonical proof"))
    true
end
require_bound(ps::AbstractVector)=all(require_bound,ps)
function replay(path,expected::Formalization;kw...)
    require_bound(expected)
    read(path,String)==expected.canonical || throw(ArgumentError("proof differs from the regenerated claim"))
    verify(expected;kw...)
end

# Independent endpoint audit for imported or compressed product representations.
# Do not trust a file digest as evidence of the mathematical statement.
function endpoint_checks(io,expected)
    expected isa Tuple && length(expected)==3 && all(x->x isa AbstractMatrix,expected) ||
        throw(ArgumentError("expected=(A,B,C) requires three matrices"))
    Base.require_one_based_indexing(expected...)
    for (label,M) in zip(("inputA","inputB","output"),expected)
        m,n=size(M)
        println(io,"example : $label = ($label : Boxes $m $n) := rfl")
        for i in axes(M,1)
            values=vec(lit(asbounds(M[i,j])) for j in axes(M,2))
            println(io,"example : ∀ j : Fin $n, $label $(i-1) j = ($values : Fin $n → Box) j := by decide +kernel")
        end
    end
end
function check_endpoints(p::Formalization,expected)
    p.operation===:mul || throw(ArgumentError("expected a matrix product"))
    compact=sp_endpoint_proof(p,expected)
    isnothing(compact) || return compact
    io=IOBuffer()
    endpoint_checks(io,expected)
    with_checks(p,String(take!(io)))
end
