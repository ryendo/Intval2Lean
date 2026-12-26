# Independent coordinate lists for verify(...; expected=(A,A,C)).
# Deliberately avoid the generator's bit extraction, grouping and packing.
function sp_reference(M,d,point)
    n = size(M,1)
    low = [String[] for _ in 1:n]
    high = [String[] for _ in 1:n]
    for j in axes(M,2)
        prev = 0
        for k in nzrange(M,j)
            i = rowvals(M)[k]
            prev < i <= n || throw(ArgumentError("noncanonical expected sparse column $j"))
            prev = i
            v = asbounds(nonzeros(M)[k])
            point && v.lo != v.hi && return nothing
            a = v.lo*d
            b = v.hi*d
            isinteger(a) && isinteger(b) || return nothing
            iszero(a) || push!(low[i],"($(j-1),$(numerator(a)))")
            point || iszero(b) || push!(high[i],"($(j-1),$(numerator(b)))")
        end
    end
    low,high
end

function sp_endpoint_proof(p,expected)
    src = p.canonical
    isnothing(src) && return nothing
    (startswith(src,"import Intval2Lean.SparsePoint\n") ||
     startswith(src,"import Intval2Lean.SparseSplit\n")) || return nothing
    occursin("\ntheorem endpoints :",p.source) && return nothing
    expected isa Tuple && length(expected)==3 || return nothing
    a,b,c = expected
    a === b && a isa SparseMatrixCSC && c isa SparseMatrixCSC || return nothing
    occursin("\ntheorem input_eq : inputA = inputB",src) || return nothing
    scale = match(r"(?m)^def inputA := model \(left rows\) (\d+)$",src)
    isnothing(scale) && return nothing
    d = parse(BigInt,scale[1])
    parts = collect(eachmatch(r"(?m)^private noncomputable def part(\d+) : Rows (\d+) \(Row (\d+)\)",src))
    isempty(parts) && return nothing
    n = parse(Int,first(parts)[3])
    size(a) == size(c) == (n,n) || return nothing
    x = sp_reference(a,d,true)
    y = sp_reference(c,d*d,false)
    (isnothing(x) || isnothing(y)) && return nothing
    io = IOBuffer()
    pos = 0
    for (q,part) in enumerate(parts)
        count = parse(Int,part[2])
        parse(Int,part[1]) == q && pos+count <= n || return nothing
        println(io,"private noncomputable def ref$q : Rows $count SparseAudit.Expected := ⟨[")
        for i in pos+1:pos+count
            line(v) = "sparse_line% [" * join(v[i],",") * "]"
            println(io,"  ⟨",line(x[1]),",",line(y[1]),",",line(y[2]),"⟩",i==pos+count ? "" : ",")
        end
        println(io,"],rfl⟩")
        println(io,"private theorem match$q : SparseAudit.agree cfg part$q ref$q = true := by decide +kernel")
        pos += count
    end
    pos == n || return nothing
    function combine(l,h)
        l==h && return "ref$l","match$l"
        mid = l+(h-l)÷2
        u,hu = combine(l,mid)
        v,hv = combine(mid+1,h)
        "(PackedInterval.appendRows $u $v)", "(SparseAudit.agree_append cfg $hu $hv)"
    end
    refs,checks = combine(1,length(parts))
    println(io,"private noncomputable def refs : Rows $n SparseAudit.Expected := $refs")
    println(io,"theorem endpoints : inputA = SparseAudit.factor refs $d ∧ inputB = SparseAudit.factor refs $d ∧")
    println(io,"    output = SparseAudit.result refs $d $d := by")
    println(io,"  have h := SparseAudit.bind cfg (rows:=rows) (ref:=refs) $d $d $checks")
    println(io,"  exact ⟨h.1, input_eq.symm.trans h.1, h.2⟩")
    println(io,"#intval2lean_check endpoints\n#print axioms endpoints")
    q = with_checks(p,String(take!(io)))
    Formalization(Val(:generated),p.operation,getfield(p,:result),
                  "import Intval2Lean.SparseAudit\n"*q.source,src)
end
