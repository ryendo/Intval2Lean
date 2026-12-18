# A small exact prototype for arbitrary signs, including sharp endpoints.
# Use the previous column as parent. An empty edit list is allowed.
using SHA, TOML, Intval2Lean

function extrema(a,b)
    x,y = a
    u,v = b
    t = (x*u,x*v,y*u,y*v)
    minimum(t),maximum(t)
end

function update(A,B)
    m,n = size(A)
    p = size(B,2)
    edits = [j==1 ? collect(1:n) : [k for k=1:n if B[k,j]!=B[k,j-1]] for j=1:p]
    totals = Matrix{Tuple{Int,Int}}(undef,m,p)
    for j=1:p, i=1:m
        v = j==1 ? (0,0) : totals[i,j-1]
        for k in edits[j]
            v = v .+ extrema(A[i,k],B[k,j])
            j==1 || (v = v .- extrema(A[i,k],B[k,j-1]))
        end
        totals[i,j] = v
    end
    totals,edits
end

function generate(n,delta)
    A = [(-mod(i+2k,4)-1,mod(i+k,3)+1) for i=1:n,k=1:n]
    B = [k<j ? (-2,1) : (1,3) for k=1:n,j=1:n]
    C,edits = update(A,B)
    vecstr(items) = "!["*join(items,",")*"]"
    mat(x) = vecstr(vecstr("⟨$l,$h⟩" for (l,h) in row) for row in eachrow(x))
    prefix = """
    import Intval2Lean.ColumnDelta

    namespace Intval2Lean.Generated.Case_Study
    set_option maxHeartbeats 0
    set_option maxRecDepth 8000
    def A : Boxes $n $n := $(mat(A))
    def B : Boxes $n $n := $(mat(B))
    def C : Boxes $n $n := $(mat(C))
    theorem va : Valid A := by decide +kernel
    theorem vb : Valid B := by decide +kernel
    """
    claim = "theorem result (X : Family A) (Y : Family B) : Encloses C (X.val * Y.val) := by"
    if isnothing(delta)
        q = product_proof(A,B,C;name="Study",backend=:adaptive,grids=(0,))
        q.result == Intval2Lean.asbounds.(C) || error("different C")
        return q.source,bytes2hex(sha256(prefix*claim))
    end
    proof = if delta
        changes = vecstr(j==1 ? "∅" : "{"*join(edits[j].-1,",")*"}" for j=1:n)
        parent = vecstr(max(0,j-2) for j=1:n)
        """
        def plan : ColumnDelta.Plan $n $n := ⟨$parent, Fin.val, $changes⟩
        theorem hf : ColumnDelta.Covers plan B := by decide +kernel
        $claim
          apply (ColumnDelta.certificate_iff va vb hf).mpr _ X Y
          refine ⟨fun i j => (C i j).lo,fun i j => (C i j).hi,?_,?_,?_⟩
          · decide +kernel
          · decide +kernel
          · exact fun _ _ => ⟨le_rfl,le_rfl⟩
        """
    else
        """
        $claim
          apply (Alphabet.exact_iff va vb).mpr _ X Y
          decide +kernel
        """
    end
    src = prefix*proof*"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_Study\n"
    src,bytes2hex(sha256(prefix*claim))
end

for arg in ARGS[3:end], delta in (ARGS[2]=="old" ? (nothing,) : (false,true))
    n = parse(Int,arg)
    mode = isnothing(delta) ? "adaptive" : delta ? "delta" : "direct"
    dir = joinpath(ARGS[1],"study","$mode-$n")
    mkpath(dir)
    src,binding = generate(n,delta)
    times = [@elapsed generate(n,delta) for _ in 1:3]
    write(joinpath(dir,"Case.lean"),src)
    open(io->TOML.print(io,Dict("status"=>"ok","claim"=>binding,"generation_s"=>times)),
         joinpath(dir,"generation.toml"),"w")
end
