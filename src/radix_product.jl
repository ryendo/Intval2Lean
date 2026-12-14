# Scale exact point data to integers. A bounded common denominator keeps the
# automatic path useful even when the exterior library uses unrelated rationals.
function point_denominator(A)
    d=big(1)
    for x in A
        is_box_scalar(x) || return nothing
        v=asbounds(x)
        v.lo==v.hi || return nothing
        d=lcm(d,denominator(v.lo))
        ndigits(d;base=2)>4096 && return nothing
    end
    d
end

function scaled_points(A,d)
    M=Matrix{BigInt}(undef,size(A))
    for i in eachindex(M,A)
        v=asbounds(A[i])
        v.lo==v.hi && iszero(rem(d,denominator(v.lo))) || return nothing
        M[i]=numerator(v.lo)*div(d,denominator(v.lo))
    end
    M
end

int_array(v)="#["*join(v,",")*"]"
function int_matrix(io,name,M)
    println(io,"private def $name : Integers $(size(M,1)) $(size(M,2)) := matrix #[")
    for i in axes(M,1)
        println(io,"  ",int_array(view(M,i,:)),i==size(M,1) ? "]" : ",")
    end
end

rowlit(v)="["*join(v,",")*"]"
packed_score(v,base)=foldr((digit,acc)->digit+base*acc,v;init=big(0))

# Each literal row has bounded digits. Right and answer rows also carry a
# Horner value. Row-pair checks consume the list of right-hand Horner values.
function radix_rows(io,X,Y,Z,base,a,d,c)
    m,n=size(X); p=size(Y,2)
    checked="by decide +kernel"
    right=Dict{Vector{BigInt},String}()
    names=String[]
    for k in axes(Y,1)
        digits=collect(view(Y,k,:))
        label=get!(right,digits) do
            key="bRow$(length(right)+1)"
            score=packed_score(digits,base)
            println(io,"private def $key : Packed $p $d $base := ⟨⟨⟨$(rowlit(digits)),rfl⟩,$checked⟩,$score,$checked⟩")
            key
        end
        push!(names,label)
    end
    println(io,"private def right : Rows $n (Packed $p $d $base) := ⟨$(rowlit(names)),rfl⟩")
    empty!(names)
    pairs=Dict{Tuple{Vector{BigInt},Vector{BigInt}},String}()
    for i in axes(X,1)
        lhs,ans=collect(view(X,i,:)),collect(view(Z,i,:))
        label=get!(pairs,(lhs,ans)) do
            key="pair$(length(pairs)+1)"
            score=packed_score(ans,base)
            println(io,"private def $key : ProductRow $n $a $c $base right := ⟨")
            println(io,"  ⟨⟨$(rowlit(lhs)),rfl⟩,$checked⟩,")
            println(io,"  ⟨⟨⟨$(rowlit(ans)),rfl⟩,$checked⟩,$score,$checked⟩,$checked⟩")
            key
        end
        push!(names,label)
    end
    println(io,"private def pairs : Rows $m (ProductRow $n $a $c $base right) := ⟨$(rowlit(names)),rfl⟩")
    println(io,"private def lhs := leftMatrix pairs\nprivate def rhs := rightMatrix right\nprivate def answer := answerMatrix pairs")
end

function radix_product(A,B,S,name)
    m,n=size(A); k,p=size(B)
    n==k && size(S)==(m,p) || throw(DimensionMismatch("matrix product shape"))
    da,db=point_denominator(A),point_denominator(B)
    (isnothing(da) || isnothing(db)) && return nothing
    X,Y=scaled_points(A,da),scaled_points(B,db)
    Z=scaled_points(S,da*db)
    isnothing(Z) && return nothing
    a,d,c=maximum(abs,X),maximum(abs,Y),maximum(abs,Z)
    # Every signed digit of A*B-C has magnitude strictly less than this base.
    base=max(big(2),1+n*a*d+c)
    large=max(length(X),length(Y),length(Z))>=1024
    mod=large ? "RadixRows" : "RadixProduct"
    io=IOBuffer()
    println(io,"import Intval2Lean.$mod\n\nnamespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.RadixProduct")
    if large
        radix_rows(io,X,Y,Z,base,a,d,c)
    else
        scores=[packed_score(view(Y,i,:),base) for i in 1:n]
        int_matrix(io,"lhs",X); int_matrix(io,"rhs",Y); int_matrix(io,"answer",Z)
        println(io,"private def scores : Fin $n → ℤ := atRow ",int_array(scores))
    end
    println(io,"def inputA := model lhs $da\ndef inputB := model rhs $db\ndef output := model answer $(da*db)")
    println(io,"theorem inputA_valid : Valid inputA := valid _ _\ntheorem inputB_valid : Valid inputB := valid _ _")
    if large
        println(io,"private theorem product_eq : lhs*rhs = answer := exact_rows right pairs (by decide +kernel)")
    else
        println(io,"private theorem product_eq : lhs*rhs = answer := exact_mul lhs rhs answer scores $base $a $d $c")
        println(io,"  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
    end
    println(io,"theorem result (A : Family inputA) (B : Family inputB) : Encloses output (A.val * B.val) := enclosed $da $db product_eq A B")
    finish_artifact(io,:mul,boxmatrix(S),name)
end
