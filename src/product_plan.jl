dense_layout(M)=M isa StridedMatrix
dense_layout(M::Union{PermutedDimsArray,LinearAlgebra.Transpose,LinearAlgebra.Adjoint,SubArray}) =
    all(ax->first(ax)==1,axes(M)) && dense_layout(parent(M))
crosses(x)=begin l,h=packed_endpoints(x); l<0<h end
"""Count candidate corrections by inner index without enumerating the product cube."""
function correction_work(A,B)
    m,n=size(A); p=size(B,2)
    n==size(B,1) || throw(DimensionMismatch("inner dimension"))
    by_index=[count(crosses,view(A,:,k))*count(crosses,view(B,k,:)) for k in 1:n]
    (;by_index,candidates=sum(big,by_index;init=big(0)),terms=big(m)*n*p)
end

function panel_ranges(widths,limit)
    limit>0 || throw(ArgumentError("positive panel sizes required"))
    threshold=minimum(widths)+128
    # Limit fragmentation when nearly every row uses a wide grid.
    mask=widths .> threshold
    count(mask)*3>length(mask) && fill!(mask,false)
    starts=[1;findall(diff(Int.(mask)).!=0).+1;length(mask)+1]
    length(starts)>34 && (starts=[1,length(mask)+1])
    [i:min(i+min(limit,length(mask))-1,b-1) for (a,b) in zip(starts,starts[2:end]) for i in a:limit:b-1]
end

"""Inspect denominator outliers and compute contiguous row and column partitions."""
function product_plan(A,B,C;row_block=size(A,1),column_block=size(B,2))
    Base.require_one_based_indexing(A,B,C)
    m,n=size(A); p=size(B,2)
    min(m,n,p)>0 && size(B,1)==n && size(C)==(m,p) || throw(DimensionMismatch("product shape"))
    r=zeros(Int,m); c=zeros(Int,p)
    mixed=false
    dyadic=true
    for (id,M) in enumerate((A,B,C))
        eltype(M)<:Union{Integer,Tuple{Integer,Integer}} && begin
            id<3 && !mixed && (mixed=any(x->first(packed_endpoints(x))<0,M))
            continue
        end
        for j in axes(M,2),i in axes(M,1)
            l,h=packed_endpoints(M[i,j])
            mixed |= id<3 && l<0
            dyadic &= ispow2(denominator(l)) && ispow2(denominator(h))
            w=max(ndigits(denominator(l);base=2),ndigits(denominator(h);base=2))
            id!=2 && (r[i]=max(r[i],w))
            id!=1 && (c[j]=max(c[j],w))
        end
    end
    rows=panel_ranges(r,row_block); columns=panel_ranges(c,column_block)
    terms=big(m)*n*p
    # Single-module interval fallback only. Keep the measured regime narrow.
    # A panel split or an exact point-product certificate takes precedence.
    max_denominator_bits = max(maximum(r),maximum(c))
    measured = dyadic && mixed && m == n == p && n in (32,64,128) && 48 <= max_denominator_bits <= 80
    interval_backend = !measured ? :packed : n==128 ? :convolution : :structural
    (;rows,columns,split=length(rows)*length(columns)>1,packed=terms>=512 || (mixed && terms>=96),
      terms,max_denominator_bits,interval_backend)
end

function corrected_product(A,B,C,name)
    a=boxmatrix(A); b=boxmatrix(B); m,n=size(a); p=size(b,2)
    size(b,1)==n || throw(DimensionMismatch("inner dimension"))
    c=boxmatrix(C,(m,p))
    # Upper corners equal fourUpper minus the saving. Compute the exact bound
    # first and retain only enough of the largest nonnegative savings.
    function subset(i,j,lower)
        base=zero(Q); items=Tuple{Q,Int}[]
        for k in 1:n
            x=a[i,k]; y=b[k,j]
            l,h=lower ? (-x.hi,-x.lo) : (x.lo,x.hi)
            δ=l<0<h && y.lo<0<y.hi ? min(h*y.hi,l*y.lo) : zero(Q)
            base+=max(l*y.lo,l*y.hi,h*y.lo,h*y.hi)+δ
            δ>0 && push!(items,(δ,k-1))
        end
        target=lower ? -c[i,j].lo : c[i,j].hi
        ids=Int[]
        for (δ,k) in sort!(items;rev=true)
            base<=target && break
            push!(ids,k); base-=δ
        end
        isempty(ids) ? "∅" : "{"*join(ids,",")*"}"
    end
    io=IOBuffer()
    println(io,"import Intval2Lean.SparseCorrection\n\nnamespace Intval2Lean.Generated.Case_$name")
    println(io,"set_option maxHeartbeats $PACKED_HEARTBEATS")
    for (key,M) in (("inputA",a),("inputB",b),("output",c))
        boxesdef(io,key,M)
        key=="output" || println(io,"theorem $(key)_valid : Valid $key := by decide +kernel")
    end
    for (key,lower) in (("lower",true),("upper",false))
        def(io,key,"Fin $m → Fin $p → Finset (Fin $n)",vec(vec(subset(i,j,lower) for j in 1:p) for i in 1:m))
    end
    println(io,"theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) :=")
    println(io,"  SparseCorrection.enclosed_subset inputA inputB output inputA_valid inputB_valid lower upper (by decide +kernel) (by decide +kernel) X Y")
    finish_artifact(io,:mul,c,name)
end

function panel_join(io,labels,vertical,serial)
    length(labels)==1 && return only(labels)
    h=length(labels)÷2
    l=panel_join(io,labels[1:h],vertical,serial)
    r=panel_join(io,labels[h+1:end],vertical,serial)
    label="Join$(serial[]+=1)"
    joiner,axis,shared,other=vertical ? ("vertical","rows","inputB","inputA") : ("horizontal","cols","inputA","inputB")
    println(io,"namespace $label")
    println(io,"noncomputable def $shared := $l.$shared\nnoncomputable def $other := Panels.$axis $l.$other $r.$other")
    println(io,"noncomputable def output := Panels.$axis $l.output $r.output")
    println(io,"theorem $(shared)_valid : Valid $shared := $l.$(shared)_valid")
    println(io,"theorem $(other)_valid : Valid $other := Panels.$(axis)_valid $l.$(other)_valid $r.$(other)_valid")
    println(io,"set_option linter.unreachableTactic false in\nset_option linter.unusedTactic false in\ntheorem combine (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) := by")
    println(io,"  have eq : $l.$shared = $r.$shared := by first | rfl | exact Panels.same (by decide +kernel)")
    println(io,"  exact Panels.$joiner $l.combine (by rw [eq]; exact $r.combine) X Y\nend $label")
    label
end

function panel_root(io,labels)
    serial=Ref(0)
    root=panel_join(io,[panel_join(io,row,false,serial) for row in labels],true,serial)
    for key in ("inputA","inputB","output")
        println(io,"noncomputable def $key := $root.$key")
        key=="output" || println(io,"theorem $(key)_valid : Valid $key := $root.$(key)_valid")
    end
    println(io,"theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) := $root.combine X Y")
end

function panel_product(A,B,C,name;plan=product_plan(A,B,C))
    io=IOBuffer()
    println(io,"import Intval2Lean.Panels\nimport Intval2Lean.PackedInterval\n\nnamespace Intval2Lean.Generated.Case_$name")
    println(io,"set_option maxHeartbeats $PACKED_HEARTBEATS")
    labels=[String[] for _ in plan.rows]
    for (i,rr) in enumerate(plan.rows),(j,cc) in enumerate(plan.columns)
        label="Panel$(i)_$j"
        push!(labels[i],label)
        t=packed_interval_product(view(A,rr,:),view(B,:,cc),view(C,rr,cc),label)
        body=split(split(t.source,"namespace Intval2Lean.Generated.Case_$label";limit=2)[2],"#intval2lean_check result";limit=2)[1]
        println(io,"namespace $label",replace(body,"theorem result "=>"theorem combine "),"end $label")
    end
    panel_root(io,labels)
    finish_artifact(io,:mul,boxmatrix(C),name)
end

function write_corrected_product(dir,A,B,C;name="CorrectedProduct")
    checked_name(name)
    ispath(dir) && throw(ArgumentError("output directory already exists"))
    proof=corrected_product(A,B,C,name)
    mods=[CASE_PREFIX*name]
    mkpath(dir)
    write_lean(joinpath(dir,only(mods)*".lean"),proof)
    write_module_index(dir,mods)
    ProductFiles(dir,mods)
end

function move_panel!(dest,f,tag)
    for file in readdir(f.directory)
        endswith(file,".bin") && mv(joinpath(f.directory,file),joinpath(dest,file))
        endswith(file,".a7") && mv(joinpath(f.directory,file),joinpath(dest,tag*file))
    end
    for mod in f.modules
        path=joinpath(f.directory,mod*".lean")
        if occursin("Gaps",mod)
            source=replace(read(path,String),r"(include_str \")([A-Za-z0-9_]+\.a7\")"=>SubstitutionString("\\1"*tag*"\\2"))
            write(joinpath(dest,mod*".lean"),source)
        else
            mv(path,joinpath(dest,mod*".lean"))
        end
    end
end

"""Produce independently checkable row/column rectangles, preserving the full inner dimension."""
function write_panel_product(directory,A,B,C;name="PanelProduct",row_block=size(A,1),
        column_block=min(256,size(B,2)),backend=:auto,plan=nothing,reuse=nothing,kw...)
    checked_name(name)
    isnothing(get(kw,:channels,nothing)) || throw(ArgumentError("a full channel witness cannot be split"))
    dest=abspath(directory)
    ispath(dest) && throw(ArgumentError("output directory already exists"))
    isnothing(plan) && (plan=product_plan(A,B,C;row_block,column_block))
    mkpath(dirname(dest))
    mods=String[]
    mktempdir(dirname(dest)) do tmp
        out=mkdir(joinpath(tmp,"bundle"))
        labels=[String[] for _ in plan.rows]
        parts=Dict{String,Any}[]
        for (i,rr) in enumerate(plan.rows),(j,cc) in enumerate(plan.columns)
            label="Panel$(i)_$j"
            tag=name*label
            push!(labels[i],label)
            a,b,c=view(A,rr,:),view(B,:,cc),view(C,rr,cc)
            dir=joinpath(tmp,tag)
            f=if isnothing(reuse)
                product_proof(a,b,c;directory=dir,name=tag,backend,partition=false,kw...)
            elseif any(view(reuse[3],cc))
                exact_panel(dir,a,b,c,tag,get(kw,:rows_per_module,16))
            else
                channels=slice_channels(joinpath(tmp,tag*"_channels"),reuse[1],reuse[2],cc)
                write_convolution_product(dir,a,b,c;name=tag,compact_output=true,kw...,channels)
            end
            src=read(joinpath(dir,first(f.modules)*".lean"),String)
            strategy=occursin("Convolution",src) ? "convolution" : occursin("SparseCorrection",src) ? "corrected" : "packed"
            push!(parts,Dict("rows"=>[first(rr),last(rr)],"columns"=>[first(cc),last(cc)],
                             "root"=>f.root,"backend"=>strategy,"bytes"=>sum(filesize,readdir(dir;join=true))))
            move_panel!(out,f,tag)
            append!(mods,f.modules)
        end
        root=CASE_PREFIX*name
        open(joinpath(out,root*".lean"),"w") do io
            println(io,"import Intval2Lean.Panels")
            for part in parts
                println(io,"import ",part["root"])
            end
            println(io,"namespace Intval2Lean.Generated.Case_$name\nset_option maxHeartbeats $PACKED_HEARTBEATS")
            for label in Iterators.flatten(labels)
                ns="_root_.Intval2Lean.Generated.Case_"*name*label
                println(io,"namespace $label")
                for key in ("inputA","inputB","output")
                    println(io,"noncomputable def $key := $ns.$key")
                    key=="output" || println(io,"theorem $(key)_valid : Valid $key := $ns.$(key)_valid")
                end
                println(io,"theorem combine (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) := $ns.result X Y\nend $label")
            end
            panel_root(io,labels)
            println(io,"#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_$name")
        end
        push!(mods,root)
        write_module_index(out,mods)
        open(io->TOML.print(io,Dict("panels"=>parts)),joinpath(out,"panels.toml"),"w")
        mv(out,dest)
    end
    ProductFiles(dest,mods)
end

# Preserve the already computed channels in successful column runs. Copying the
# selected row-major words leaves the BLAS and Lean checks on identical integers.
function slice_channels(dest,source,info,cc)
    mkdir(dest)
    m,p=info["rows"],info["columns"]
    for (key,_,_) in SEPARABLE_CHANNELS
        file=string(key)*".i64le"
        open(joinpath(source,file)) do input
            open(joinpath(dest,file),"w") do output
                buf=Vector{UInt8}(undef,8length(cc))
                for i in 0:m-1
                    seek(input,8*(i*p+first(cc)-1))
                    write(output,read!(input,buf))
                end
            end
        end
    end
    data=Dict(k=>info[k] for k in ("format","rows","inner","fraction_bits"))
    data["columns"]=length(cc)
    open(io->TOML.print(io,data),joinpath(dest,"channels.toml"),"w")
    dest
end

function failed_panels(directory,A,B,C,path,info;kw...)
    failed=info["failures_by_column"].>0
    cuts=[1;findall(diff(Int.(failed)).!=0).+1;length(failed)+1]
    # Bound file count for alternating pass/fail columns. Never reuse a
    # witness on a run containing an unsuccessful column.
    columns=length(cuts)>66 ? collect(Iterators.partition(1:length(failed),cld(length(failed),64))) :
        [a:b-1 for (a,b) in zip(cuts,cuts[2:end])]
    plan=(rows=[1:size(A,1)],columns=columns)
    write_panel_product(directory,A,B,C;plan,reuse=(path,info,failed),kw...)
end

function exact_panel(directory,A,B,C,name,rows_per_module)
    if big(size(A,1))*size(A,2)*size(B,2)<=512 && correction_work(A,B).candidates>0
        return write_corrected_product(directory,A,B,C;name)
    end
    write_packed_product(directory,A,B,C;name,rows_per_module)
end
