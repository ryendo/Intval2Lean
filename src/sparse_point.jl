# An exact product of two point matrices and a submitted interval enclosure.
# Use only nonzeros for CSC, including for the denominator and magnitude scans.
sp_values(A::SparseMatrixCSC) = nonzeros(A)
sp_values(A) = A
function sp_entries(f, A::SparseMatrixCSC)
    for j in axes(A,2)
        lastrow = 0
        for k in nzrange(A,j)
            i = rowvals(A)[k]
            lastrow < i <= size(A,1) || throw(ArgumentError("noncanonical sparse column $j"))
            lastrow = i
            f(Int(i), j, nonzeros(A)[k])
        end
    end
end
function sp_entries(f, A)
    for j in axes(A,2), i in axes(A,1)
        v = asbounds(A[i,j])
        iszero(v) || f(i,j,v)
    end
end

sp_integer(x, d) = numerator(x) * div(d,denominator(x))
sp_scaled(v, d) = sp_integer(asbounds(v).lo, d)
function sp_scaled(x::Float64, d)
    sig,e,neg = float_grid_parts(x)
    z = (sig*d) << e  # d is a multiple of the reduced denominator
    neg ? -z : z
end

sp_denominator(A) = point_denominator(sp_values(A))
sp_denominator(A::SparseMatrixCSC{Float64}) = big(1) << first(sp_dyadic_scale(A))


# Each coefficient multiplies the sum of the selected packed rows just once.
function sp_terms(A, da)
    rows = [Dict{BigInt,Vector{Int}}() for _ in axes(A,1)]
    masses = zeros(BigInt, size(A,1))
    sp_entries(A) do i,k,v
        a = sp_scaled(v, da)
        if !iszero(a)
            push!(get!(Vector{Int}, rows[i], a), k-1)
            masses[i] += abs(a)
        end
    end
    rows, maximum(masses)
end

# Leave regular exact stencils and interval factors with the existing planner.
# The packed words still have p digits; avoid automatically expanding huge grids.
function sp_auto(A,B,C)
    A isa SparseMatrixCSC && B isa SparseMatrixCSC && C isa Union{SparseMatrixCSC,Matrix} || return false
    m,n = size(A)
    p = size(B,2)
    16 <= max(m,n,p) <= 4096 && big(p)*(n + 2*big(m)) <= 3*1024^2 || return false
    any(x -> (b=asbounds(x); b.lo != b.hi), sp_values(C))
end

function sp_literal(row)
    join(("$a:" * join(row[a], ",") for a in sort!(collect(keys(row)))), " ")
end

function sp_product(A,B,C,name,backend)
    m,n = size(A)
    p = size(B,2)
    size(B,1)==n && size(C)==(m,p) || throw(DimensionMismatch("matrix product shape"))
    Base.require_one_based_indexing(A,B,C)
    da = sp_denominator(A)
    db = A === B ? da : sp_denominator(B)
    (isnothing(da) || isnothing(db)) && return nothing
    dc = big(1)
    for x in sp_values(C)
        v = asbounds(x)
        dc = lcm(dc,denominator(v.lo),denominator(v.hi))
        backend === :auto && ndigits(dc; base=2) > 8192 && return nothing
    end
    da *= div(dc, gcd(dc, da*db))
    dc = da*db
    rows, mass = sp_terms(A,da)
    mc = big(0)
    lo = [IOBuffer() for _ in 1:m]
    hi = [IOBuffer() for _ in 1:m]
    function field!(io,j,x)
        iszero(x) && return
        position(io) > 0 && print(io,' ')
        print(io,j-1,':',x)
    end
    sp_entries(C) do i,j,x
        v = asbounds(x)
        l,u = sp_integer(v.lo,dc),sp_integer(v.hi,dc)
        mc = max(mc,-l,u)
        field!(lo[i],j,l)
        field!(hi[i],j,u)
    end
    pairs = backend === :sparse_pairs
    split = backend === :sparse_split
    if pairs
        right_terms, mb = A === B && da == db ? (rows,mass) : sp_terms(B,db)
    else
        mb = maximum(x -> abs(sp_scaled(x,db)), sp_values(B); init=big(0))
    end
    r = ndigits(mb; base=2)
    # For the split test, each rounded coefficient has magnitude at most
    # 2^w times the original nonzero magnitude. Reserve room for both bounds.
    if split
        ma = maximum(row -> maximum(abs,keys(row); init=big(0)),rows)
        kmax = maximum(row -> sum(length,values(row); init=0),rows)
        w = min(r,first(sp_width(kmax,ndigits(ma; base=2),r)))
        bound = mass * ((big(1)<<r) + (big(1)<<w) + (big(1)<<(2w)))
    else
        bound = mass << r
    end
    t = max(r, ndigits(max(bound,mc); base=2))
    step = t+2
    if backend === :auto && big(step)*p*(n + 2*big(m)) > 2^29
        return nothing
    end
    # Keep a right leaf below about 64 KiB unless one row already exceeds it.
    # The last, shorter leaf has exactly the number of rows remaining.
    height = pairs ? 1 : clamp(div(2^19,Base.checked_mul(step,p)),1,n)
    if !pairs
        right = [IOBuffer() for _ in 1:n]
        sp_entries(B) do k,j,x
            field!(right[k],mod(k-1,height)*p+j,sp_scaled(x,db))
        end
    end
    io = IOBuffer()
    library = split ? "SparseSplit" : "SparsePoint"
    println(io, "import Intval2Lean.$library\n\nnamespace Intval2Lean.Generated.Case_$name")
    println(io, "open Intval2Lean.RadixProduct (Rows model valid)\nopen Intval2Lean.SparsePoint")
    println(io, "set_option Elab.async false\nset_option maxRecDepth 4096\nset_option maxHeartbeats 4000000\nnoncomputable section")
    println(io, "private noncomputable def cfg : Layout $p := ⟨$r, $t, geometric $step $p, by decide +kernel, by decide +kernel⟩")
    function leaf(a)
        if pairs
            return "(sparse_terms% $p \"" * sp_literal(right_terms[a]) * "\")"
        end
        slice = (a-1)*height+1:min(n,a*height)
        fields = join((String(take!(right[k])) for k in slice if position(right[k]) > 0), " ")
        "(sparse_word% $(length(slice)*p) $step $r \"$fields\")"
    end
    # Use the exclusive upper bound of the left subtree as the split.
    function bank!(a,b)
        if a==b
            print(io,"(.word ",leaf(a),")")
        else
            local mid = a + (b-a)÷2
            print(io,"(.branch $mid ")
            bank!(a,mid)
            print(io,"\n")
            bank!(mid+1,b)
            print(io,")")
        end
    end
    tree_type = pairs ? "(SparsePoint.Terms $p)" : "ℕ"
    pick = pairs ? "bank.row" : "(Bank.block cfg $height bank)"
    dot = pairs ? "Pairs.dot" : "SparsePoint.dot"
    test = split ? "(SparseSplit.Packed.checkRow cfg $w $pick)" : "(check cfg ($dot cfg $pick))"
    print(io, "private noncomputable def bank : Bank $tree_type := ")
    bank!(1,cld(n,height))
    println(io)
    # This extra theorem identifies the two different representations in Lean.
    square = A === B && da == db
    equal = pairs ? "(Pairs.sameAt bank)" : "(sameAt cfg $height bank)"
    equality = pairs ? "Pairs.equal_inputs" : "equal_inputs cfg"
    # Bound each reduction by both row count and the total packed width.
    block = clamp(div(2^21, step*p), 1, 128)
    parts = collect(Iterators.partition(1:m, block))
    for (q,part) in enumerate(parts)
        println(io, "private noncomputable def part$q : Rows $(length(part)) (Row $n) := ⟨[")
        for i in part
            terms = sp_literal(rows[i])
            println(io, "  sparse_row% $n $p $t \"", terms, "\" \"", String(take!(lo[i])), "\" \"",
                String(take!(hi[i])), i==last(part) ? "\"" : "\",")
        end
        println(io, "], rfl⟩")
        println(io, "private theorem ok$q : part$q.data.all $test = true := by decide +kernel")
        if square
            println(io, "private theorem same$q : sameRows $equal $(first(part)-1) part$q.data = true := by decide +kernel")
        end
    end
    function combine(l,h)
        l==h && return "part$l","ok$l","same$l"
        local mid = l+(h-l)÷2
        u,hu,su = combine(l,mid)
        v,hv,sv = combine(mid+1,h)
        same = square ? "(sameRows_append $equal $(first(parts[l])-1) $su $sv)" : ""
        "(PackedInterval.appendRows $u $v)", "(check_append $test $hu $hv)", same
    end
    all_rows, all_ok, all_same = combine(1,length(parts))
    println(io, "private noncomputable def rows : Rows $m (Row $n) := $all_rows")
    println(io, "private theorem rows_ok : rows.data.all $test = true := $all_ok")
    println(io, "def inputA := model (left rows) $da")
    rhs = pairs ? "Pairs.rhs" : "rhs cfg"
    access = pairs ? "bank.row (n:=$n)" : "Bank.block (n:=$n) cfg $height bank"
    println(io, "def inputB := model ($rhs ($access)) $db")
    println(io, "def output := boxes cfg rows $da $db")
    println(io, "theorem inputA_valid : Valid inputA := valid _ _")
    println(io, "theorem inputB_valid : Valid inputB := valid _ _")
    println(io, "theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) :=")
    enclose = pairs ? "Pairs.enclosed cfg bank" : "enclosed cfg $pick"
    split && (enclose = "SparseSplit.Packed.enclosed cfg $w $pick")
    bounds = pairs || split ? " (by decide +kernel)" : ""
    println(io, "  $enclose rows $da $db (by decide +kernel) (by decide +kernel)$bounds rows_ok X Y")
    if square
        println(io, """
theorem input_eq : inputA = inputB := $equality $all_same
theorem square (X : Family inputA) : Encloses output (X.val * X.val) := by
  have h := @result
  rw [← input_eq] at h
  exact h X X
#intval2lean_check square
#print axioms square""")
    end
    println(io, "end")
    finish_artifact(io,:mul,eltype(C) === Bounds ? C : map(asbounds,C),name)
end
