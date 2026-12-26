"""Create a canonical CSC matrix of closed intervals from one-based (row, column, value) triples."""
function sparse_bounds(m::Integer,n::Integer,entries)
    m>0 && n>0 || throw(ArgumentError("matrix dimensions must be positive"))
    ii,jj,values=Int[],Int[],Bounds[]
    seen=Set{Tuple{Int,Int}}()
    for (i,j,v) in entries
        i isa Integer && j isa Integer && 1<=i<=m && 1<=j<=n || throw(ArgumentError("entry outside matrix dimensions"))
        (i,j) in seen && throw(ArgumentError("duplicate coordinate ($i,$j)"))
        push!(seen,(i,j))
        x=asbounds(v)
        if !iszero(x)
            push!(ii,i); push!(jj,j); push!(values,x)
        end
    end
    sparse(ii,jj,values,Int(m),Int(n))
end

"""Construct a proof of a supplied entrywise sum enclosure."""
sum_proof(a,b,result;kw...)=formalize(:add,a,b;result,kw...)
"""Construct a proof of a supplied entrywise difference enclosure."""
difference_proof(a,b,result;kw...)=formalize(:sub,a,b;result,kw...)
"""
    product_proof(A,B; name="Product", directory=nothing, ...)

For binary64 CSC point factors, passing `backend=:sparse_point`,
`:sparse_pairs` or `:sparse_split` without a directory uses `sparse_product_candidate`.
For other numerical proposals in memory, use
`product_candidate(A,B)`. With a fresh output directory, reuse the four
integer-grid BLAS products for the proposal and the convolution proof.
Use the three-argument form to check a specific C. Call `verify` on the result.
"""
function product_proof(A::AbstractMatrix,B::AbstractMatrix;name="Product",directory=nothing,kw...)
    checked_name(name)
    if isnothing(directory)
        use_sparse = get(kw,:backend,:auto) in (:sparse_point,:sparse_pairs,:sparse_split) &&
            A isa SparseMatrixCSC{Float64} && B isa SparseMatrixCSC{Float64}
        C = use_sparse ? sparse_product_candidate(A,B) : product_candidate(A,B)
        return product_proof(A,B,C;name,kw...)
    end
    proposed_bundle(directory,A,B;name,kw...)
end

function proposed_bundle(directory,A,B;name,bits::Int=14,panel_rows::Int=128,
                         rows_per_module::Int=16,right_blocks_per_module::Int=rows_per_module,
                         block_size::Int=gcd(size(A,2),4),compact_output::Bool=true)
    dest=abspath(directory)
    ispath(dest) && throw(ArgumentError("output directory already exists: $dest"))
    mkpath(dirname(dest))
    mktempdir(dirname(dest)) do tmp
        channels=joinpath(tmp,"channels")
        C=write_product_channels(channels,A,B;bits,panel_rows)
        write_convolution_product(dest,A,B,C;name,bits,channels,rows_per_module,
            right_blocks_per_module,block_size,compact_output)
    end
end

"""Prove the supplied product enclosure. With a directory, :auto tries a dense
convolution certificate and falls back to exact interval products if its
sufficient bound fails. Supplying channels fixes the convolution witnesses.
Without a directory, return one formalization. For point factors and a
possibly interval-valued result, :sparse_point packs right rows and
:sparse_pairs visits only pairs of nonzeros. The experimental :sparse_split
uses a sufficient bound on the low bits. A tight C can require :sparse_point.
Force :packed, :kernel,
:biased, :hybrid, :derived or :structural for exact integer grids. Use
:convolution with bits, block_size and arithmetic to require a single-file
block proof. For this backend, :residue computes natural channel residues,
:fused uses signed words, and :zero_channel proves when a product vanishes.
These three accept rows_per_check and balanced. Use backend=:adaptive for
grid retries with an exact fallback. The single-file backend :envelope
uses groups cyclic prototype columns and positive integer scales. Its
defaults are groups=1, unit scales, bits=0 and fallback=true. Set
fallback=false to report an ineligible cover. Every path retains C."""
function product_proof(a,b,result;directory=nothing,backend=:auto,row_block=nothing,column_block=nothing,
                       partition=true,kw...)
    explicit=!isnothing(row_block) || !isnothing(column_block)
    if explicit || backend===:panels || (!isnothing(directory) && partition && backend===:auto &&
            size(b,2)>256 && isnothing(get(kw,:channels,nothing)))
        rows=something(row_block,size(a,1)); cols=something(column_block,min(256,size(b,2)))
        if isnothing(directory)
            backend in (:auto,:panels,:packed) && all(==(:name),keys(kw)) ||
                throw(ArgumentError("single-file panels use the packed backend"))
            name=checked_name(get(kw,:name,"PanelProduct"))
            return panel_product(a,b,result,name;plan=product_plan(a,b,result;row_block=rows,column_block=cols))
        end
        return write_panel_product(directory,a,b,result;row_block=rows,column_block=cols,
            backend=backend===:panels ? :auto : backend,kw...)
    end
    isnothing(directory) && backend === :envelope && return envelope_product(a,b,result;kw...)
    isnothing(directory) && backend === :adaptive && return adaptive_product(a,b,result;kw...)
    isnothing(directory) && backend === :convolution && return inline_convolution(a,b,result;kw...)
    isnothing(directory) && return formalize(:mul,a,b;result,backend,kw...)
    if backend === :auto
        function on_failure(path,info)
            if any(iszero,info["failures_by_column"])
                return failed_panels(directory,a,b,result,path,info;name="ConvolutionProduct",kw...)
            end
            exact_panel(directory,a,b,result,get(kw,:name,"ConvolutionProduct"),get(kw,:rows_per_module,16))
        end
        try
            return write_convolution_product(directory,a,b,result;compact_output=true,on_failure,kw...)
        catch err
            err isa ProofWitnessUnavailable && isnothing(get(kw,:channels,nothing)) || rethrow()
        end
        if partition && size(b,2)>1
            return write_panel_product(directory,a,b,result;column_block=cld(size(b,2),2),kw...)
        end
        return exact_panel(directory,a,b,result,get(kw,:name,"ConvolutionProduct"),get(kw,:rows_per_module,16))
    end
    backend === :corrected && return write_corrected_product(directory,a,b,result;name=get(kw,:name,"CorrectedProduct"))
    backend === :convolution && return write_convolution_product(directory,a,b,result;kw...)
    backend === :packed && return write_packed_product(directory,a,b,result;kw...)
    backend === :directed_grid && return write_directed_grid_product(directory,a,b,result;kw...)
    throw(ArgumentError("directory output supports :auto, :panels, :corrected, :convolution, :packed or :directed_grid"))
end
"""Construct a proof of regularity and a supplied right quotient enclosure."""
quotient_proof(a,b,result;kw...)=formalize(:rdiv,a,b;result,kw...)
"""Construct a proof of a supplied real spectral enclosure or a pair of isolated roots."""
function eigen_proof(a,result;isolate=false,index=nothing,kw...)
    isnothing(index) && return formalize(isolate ? :eigpair : :eigen,a;result,kw...)
    isolate && throw(ArgumentError("choose either a numbered eigenvalue or pair isolation"))
    indexed_eigen_proof(a,index,result;kw...)
end

"""Size and representation of an artifact, available before kernel replay."""
function proof_info(p::Formalization)
    header=first(split(p.source,'\n';limit=2))
    (operation=p.operation, result_size=getfield(p,:result) isa AbstractArray ? size(getfield(p,:result)) : (), checker=split(header,'.')[end],
     source_bytes=sizeof(p.source), named_subproofs=count("private theorem ",p.source))
end

function literal_endpoint(x)
    isint(x) && return Q(x)
    x isa AbstractString || throw(ArgumentError("use an integer, quoted rational, or quoted f64 bit pattern"))
    if startswith(x,"f64:")
        occursin(r"\Af64:[0-9a-fA-F]{16}\z",x) ||
            throw(ArgumentError("expected 16 hexadecimal digits after f64:"))
        value=reinterpret(Float64,parse(UInt64,x[5:end];base=16))
        isfinite(value) || throw(ArgumentError("expected a finite binary64 endpoint"))
        return Q(value)
    end
    t=split(x,'/';keepempty=true)
    1<=length(t)<=2 && all(s->occursin(r"\A[+-]?[0-9]+\z",s),t) ||
        throw(ArgumentError("invalid rational literal $x"))
    denominator=length(t)==2 ? parse(BigInt,t[2]) : big(1)
    denominator>0 || throw(ArgumentError("denominator must be positive"))
    parse(BigInt,t[1])//denominator
end
function literal_box(x)
    if x isa AbstractVector
        length(x)==2 || throw(ArgumentError("expected two endpoints"))
        return Bounds(literal_endpoint(x[1]),literal_endpoint(x[2]))
    end
    t=literal_endpoint(x)
    Bounds(t,t)
end

function read_matrix(table)
    format=table["format"]
    if format=="uniform"
        UniformMatrix(table["rows"],table["cols"],literal_box(table["value"]))
    elseif format=="tiled"
        TiledMatrix(read_matrix(table["tile"]),table["row_copies"],table["col_copies"])
    elseif format=="sparse"
        sparse_bounds(table["rows"],table["cols"],((e[1],e[2],literal_box(e[3])) for e in table["entries"]))
    elseif format=="background"
        background_bounds(table["rows"],table["cols"],literal_box(table["default"]),
                          ((e[1],e[2],literal_box(e[3])) for e in table["entries"]))
    elseif format=="symmetric_tridiagonal"
        diagonal=literal_box.(table["diagonal"])
        edges=literal_box.(table["offdiagonal"])
        length(edges)+1==length(diagonal) || throw(DimensionMismatch("expected n-1 off-diagonal entries"))
        LinearAlgebra.SymTridiagonal(diagonal,edges)
    elseif format=="diagonal"
        Diagonal(literal_box.(table["values"]))
    elseif format=="dense"
        rows=table["values"]
        !isempty(rows) && !isempty(first(rows)) && all(r->length(r)==length(first(rows)),rows) ||
            throw(ArgumentError("dense rows must be rectangular and nonempty"))
        [literal_box(rows[i][j]) for i in eachindex(rows), j in eachindex(first(rows))]
    else
        throw(ArgumentError("unsupported matrix format $format"))
    end
end

function read_value(t)
    fmt=t["format"]
    if fmt=="interval"
        return literal_box(t["value"])
    elseif fmt in ("vector","ranges")
        return literal_box.(t["values"])
    elseif fmt=="complex"
        return ComplexBox(literal_box(t["real"]),literal_box(t["imag"]))
    elseif fmt=="boolean"
        t["value"] isa Bool || throw(ArgumentError("expected a Boolean value"))
        return t["value"]
    elseif fmt=="empty"
        return nothing
    end
    read_matrix(t)
end

function read_domain(d)
    vars=Tuple(Symbol.(d["variables"]))
    vals=literal_box.(d["bounds"])
    length(unique(vars))==length(vars)==length(vals) && !isempty(vars) ||
        throw(ArgumentError("supply one box per distinct variable"))
    NamedTuple{vars}(Tuple(vals))
end

"""Read a data-only TOML claim from a file or stream. Endpoints support integers,
quoted rationals, and exact binary64 bit patterns such as `"f64:3fb999999999999a"`."""
read_claim(path::AbstractString;strict=true)=formalize_claim(TOML.parsefile(path);strict)
read_claim(io::IO;strict=true)=formalize_claim(TOML.parse(io);strict)

include("schema.jl")
function formalize_claim(d;strict=true)
    validate_claim!(d,strict)

    op=Symbol(d["operation"]); op in operations() || throw(ArgumentError("unknown operation $op"))
    result=read_value(d["result"])
    opts=Dict{Symbol,Any}(:name=>get(d,"name",string(op)))
    for k in ("depth","power","partitions","index")
        haskey(d,k) && (opts[Symbol(k)]=d[k])
    end
    for k in ("backend","wrt","variable","method")
        haskey(d,k) && (opts[Symbol(k)]=Symbol(d[k]))
    end
    haskey(d,"components") && (opts[:components]=d["components"])
    if haskey(d,"p")
        opts[:p]=d["p"]=="Inf" ? Inf : d["p"]=="fro" ? :fro : d["p"]
    end
    for k in ("normA","normInv")
        haskey(d,k) && (opts[Symbol(k)]=literal_box(d[k]))
    end
    haskey(d,"margin") && (opts[:margin]=literal_endpoint(d["margin"]))
    haskey(d,"direction") && (opts[:vector]=literal_endpoint.(d["direction"]))
    if haskey(d,"certificate")
        c=d["certificate"]
        op in (:rdiv,:solve,:inverse,:cond) || throw(ArgumentError("unexpected residual certificate"))
        opts[:certificate]=ResidualCertificate(read_matrix(c["preconditioner"]),read_matrix(c["center"]),(c["radius"] isa AbstractVector ? literal_endpoint.(c["radius"]) : literal_endpoint(c["radius"])))
    end
    if op in (:expression,:derivative,:gradient,:jacobian)
        expr=op===:jacobian ? Meta.parse.(d["formulas"]) : Meta.parse(d["formula"])
        return formalize(op,expr,read_domain(d["domain"]);result,opts...)
    elseif op===:root
        return formalize(op,Meta.parse(d["formula"]);result,opts...)
    elseif op===:integral
        return formalize(op,Meta.parse(d["formula"]),read_value(d["A"]);result,opts...)
    end
    args=[read_value(d[key]) for key in ("A","B") if haskey(d,key)]
    formalize(op,args...;result,opts...)
end
