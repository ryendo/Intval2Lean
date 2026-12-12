function sparse_rows(A::SparseMatrixCSC)
    rows=[Tuple{Int,Bounds}[] for _ in axes(A,1)]
    for j in axes(A,2)
        lastrow=0
        for k in nzrange(A,j)
            i=rowvals(A)[k]
            lastrow<i<=size(A,1) || throw(ArgumentError("expected canonical CSC row indices"))
            lastrow=i
            x=asbounds(nonzeros(A)[k])
            x==ZBOX || push!(rows[i],(j,x))
        end
    end
    rows
end
sparse_rows(A::Diagonal) = [[(i,asbounds(x))] for (i,x) in enumerate(A.diag)]

function emit_selector(io,ids,ty,table,selector)
    if length(table)==1
        println(io,"def $selector (_ : Fin $(length(ids))) : $ty := ",only(table))
    else
        # A small run tree avoids embedding long strings of identical tags.
        starts=[1; findall(i -> ids[i]!=ids[i-1],2:length(ids)) .+ 1]
        if length(starts) <= 32 && 8*length(starts)<length(ids)
            function choose(l,r)
                l==r && return table[ids[starts[l]]]
                k=(l+r+1)÷2
                "(if i.val < $(starts[k]-1) then $(choose(l,k-1)) else $(choose(k,r)))"
            end
            println(io,"def $selector (i : Fin $(length(ids))) : $ty := ",choose(1,length(starts)))
            return
        end
        # Packed tags use column-independent row offsets. A full-width row
        # expansion or a proof of an integer comparison for each row is unnecessary.
        width=ndigits(length(table)-1;base=16)
        tags=join(string(id-1;base=16,pad=width) for id in ids)
        println(io,"private def tags : String := \"",tags,"\"")
        println(io,"private def table : Array $ty := #[",join(table,", "),"]")
        println(io,"def $selector (i : Fin $(length(ids))) : $ty := (table[labelAt tags $width i.val]?).getD ",first(table))
    end
end

function sparse_eigen(A,answer,name)
    n=size(A,1)
    n>0 && size(A,2)==n || throw(DimensionMismatch("eigenvalue input must be nonempty and square"))
    answer isa Union{AbstractVector,Tuple} && length(answer)==n || throw(DimensionMismatch("expected one interval per row"))
    intervals=asbounds.(collect(answer))
    specs = map(enumerate(sparse_rows(A))) do (i,entries)
        diag=ZBOX
        off=Tuple{Int,Bounds}[]
        for (j,x) in entries
            if i==j
                diag=x
            else
                push!(off,(j-i,x))
            end
        end
        # Sorting by coefficient makes sharing independent of storage order.
        sort!(off;by=t -> (t[2].lo,t[2].hi,t[1]))
        (diag,Tuple(off),intervals[i])
    end
    numeric(row)=(row[1],Tuple(t[2] for t in row[2]),row[3])
    reloc=length(Set(specs)) > max(8,2*length(Set(numeric.(specs))))
    table,ids=String[],Int[]
    seen=Dict{Tuple,Int}()
    io=IOBuffer()
    println(io,"import Intval2Lean.SparseSpectrum\n\nnamespace Intval2Lean.Generated.Case_$name\nopen SparseSpectrum")
    for spec in specs
        diag,off,out=spec
        id=get!(seen,reloc ? numeric(spec) : spec) do
            id=length(table)+1
            literals=["⟨$(reloc ? 0 : k), $(lit(v)), $(rat(magnitude(v)))⟩" for (k,v) in off]
            println(io,"private def data$id : Row := ⟨",lit(diag),", [",join(literals,", "),"], ",lit(out),"⟩")
            println(io,"private def row$id : CheckedRow := ⟨data$id, by decide +kernel⟩")
            push!(table,"row$id")
            id
        end
        push!(ids,id)
    end
    emit_selector(io,ids,"CheckedRow",table,reloc ? "template" : "rows")
    if reloc
        w=ndigits(n-1;base=16)
        cols=IOBuffer()
        starts=Int[]
        pos=0
        for (i,(_,off,_)) in enumerate(specs)
            push!(starts,pos)
            for (delta,_) in off
                print(cols,string(i-1+delta;base=16,pad=w))
            end
            pos+=length(off)
        end
        println(io,"private def columns : String := \"",String(take!(cols)),"\"")
        degree=length(first(specs)[2])
        if all(row -> length(row[2])==degree,specs)
            start="i.val * $degree"
        else
            pw=ndigits(pos;base=16)
            println(io,"private def starts : String := \"",join(string(k;base=16,pad=pw) for k in starts),"\"")
            start="labelAt starts $pw i.val"
        end
        println(io,"def rows (i : Fin $n) : CheckedRow := relocate (template i)")
        println(io,"  (fun k => (labelAt columns $w ($start + k) : ℤ) - (i.val : ℤ))")
    end
    println(io,"def inputA := model rows\ndef ranges (i : Fin $n) := (rows i).output")
    println(io,"theorem inputA_valid : Valid inputA := valid rows")
    println(io,"theorem result (A : Family inputA) (x : ℝ) (hx : Module.End.HasEigenvalue A.val.toLin' x) :")
    println(io,"    ∃ i, (rows i).output.Holds x := @enclosed $n rows A x hx")
    println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_$name")
    generated(:eigen,intervals,String(take!(io)))
end
