"""
    graph_least_squares_proof(edges, observations, x; trial, flow, result, name="graph")

Enclose the excess weighted sum of squares at x over its infimum on real
potentials. Each (i,j,w) uses one-based vertices and observes x[i]-x[j].
Supply a comparison potential and a circulation in the given edge order.
The vertex array includes any grounded vertex.
"""
function graph_least_squares_proof(edges::AbstractVector, observations::AbstractVector,
        x::AbstractVector; trial::AbstractVector, flow::AbstractVector, result, name="graph")
    checked_name(name)
    Base.require_one_based_indexing(edges, observations, x, trial, flow)
    n,m = length(x),length(edges)
    n > 0 && m > 0 || throw(ArgumentError("empty graph"))
    length(trial)==n && length(flow)==length(observations)==m ||
        throw(DimensionMismatch("inconsistent vertex or edge counts"))
    number(a) = a isa Endpoint && isfinite(a) ? rat(Q(a)) : throw(ArgumentError("expected a finite scalar"))
    rows = map(edges, observations) do edge, z
        edge isa Tuple && length(edge)==3 || throw(ArgumentError("expected (src,dst,weight)"))
        i,j,w = edge
        all(k -> k isa Integer && 1<=k<=n, (i,j)) || throw(ArgumentError("vertex outside 1:n"))
        w isa Endpoint && w>0 || throw(ArgumentError("positive weight required"))
        "⟨$(Int(i)-1), $(Int(j)-1), $(number(w)), $(number(z))⟩"
    end
    box = asbounds(result)
    io = IOBuffer()
    println(io, "import Intval2Lean.Structured.LeastSquares\nimport Intval2Lean.Audit")
    println(io, "namespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.Structured.Graph")
    println(io, "set_option maxRecDepth 16384\nset_option maxHeartbeats 0")
    def(io,"edges","Fin $m → Edge $n",vec(rows))
    def(io,"point","Fin $n → ℚ",vec(number.(x)))
    def(io,"trial","Fin $n → ℚ",vec(number.(trial)))
    def(io,"flow","Fin $m → ℚ",vec(number.(flow)))
    def(io,"lower","ℚ",rat(box.lo))
    def(io,"upper","ℚ",rat(box.hi))
    gap = "loss edges (fun i => point i) - sInf (Set.range (loss edges))"
    println(io, "theorem result : (lower : ℝ) ≤ $gap ∧ $gap ≤ (upper : ℝ) :=")
    println(io, "  excess edges point trial flow lower upper (by decide +kernel) (by decide +kernel)")
    println(io, "    (by decide +kernel) (by decide +kernel)")
    finish_artifact(io,:graph_least_squares,box,name)
end

"""Read rational witness fields only. The caller supplies the graph, observations and point."""
function graph_witness(path::AbstractString)
    doc = TOML.parsefile(path)
    function fraction(s)
        s isa String && occursin(r"\A-?[0-9]+(/[1-9][0-9]*)?\z",s) ||
            throw(ArgumentError("expected an integer or rational string"))
        parts = split(s,'/')
        parse(BigInt,parts[1]) // (length(parts)==1 ? big(1) : parse(BigInt,parts[2]))
    end
    Set(keys(doc))==Set(["trial","flow","lower","upper"]) ||
        throw(ArgumentError("unexpected graph witness fields"))
    (trial=fraction.(doc["trial"]),flow=fraction.(doc["flow"]),
     result=Bounds(fraction(doc["lower"]),fraction(doc["upper"])))
end
