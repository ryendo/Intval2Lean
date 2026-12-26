module Intval2Lean

import LinearAlgebra
using LinearAlgebra: SingularException, Diagonal, svd
using SparseArrays: SparseMatrixCSC, nzrange, rowvals, nonzeros, sparse
using TOML
using SHA: sha256

export product_candidate, sparse_product_candidate
export write_packed_product, write_bulk_packed_product, ProductFiles
export directed_grid_product, write_directed_grid_product, write_product_channels, write_separable_product
export write_convolution_product, write_panel_product, write_corrected_product
export center_radius_product, write_center_radius_product
export with_verifier, VerificationSession
export sum_proof, difference_proof, product_proof, quotient_proof, eigen_proof, proof_info, read_claim, sparse_bounds, background_bounds
export Formalization, formalize, write_lean, verify, Bounds, ProofWitnessUnavailable, UniformMatrix, TiledMatrix, ResidualCertificate

export indexed_eigen_proof, multiplicity_proof
export pd_proof, psd_proof, condition_proof, scale_proof, operations, inverse_proof, solve_proof, transpose_proof, dot_proof, matvec_proof, outer_proof
export ComplexBox, complex_proof
export integral_proof, root_proof, expression_proof, polynomial_proof, derivative_proof, gradient_proof, jacobian_proof
export determinant_proof, box_proof
export scalar_proof, map_proof, reduction_proof, norm_proof, opnorm_proof

const Q = Rational{BigInt}
const Endpoint = Union{Integer,Rational,AbstractFloat}

"""Literal closed interval. Floating endpoints retain their exact stored binary value."""
struct Bounds
    lo::Q
    hi::Q
    function Bounds(lo::Endpoint, hi::Endpoint)
        isfinite(lo) && isfinite(hi) && lo <= hi || throw(ArgumentError("invalid finite interval"))
        new(Q(lo), Q(hi))
    end
end

Base.:(==)(a::Bounds,b::Bounds) = a.lo == b.lo && a.hi == b.hi
Base.hash(a::Bounds,h::UInt) = hash(a.hi,hash(a.lo,h))
Base.zero(::Type{Bounds}) = Bounds(0,0)
Base.iszero(a::Bounds) = iszero(a.lo) && iszero(a.hi)
# Extensions that accept new scalar boxes also opt in to scalar dispatch.
is_box_scalar(x) = x isa Union{Endpoint,Tuple{Endpoint,Endpoint},Bounds}
asbounds(x::Bounds) = x
asbounds(x::Tuple{Endpoint,Endpoint}) = Bounds(x...)
asbounds(x::Endpoint) = Bounds(x,x)
asbounds(x) = throw(ArgumentError("expected an interval, (lo,hi) pair or exact point"))

struct ProofWitnessUnavailable <: Exception
    reason::String
end
Base.showerror(io::IO, e::ProofWitnessUnavailable) = print(io, e.reason)

export with_checks, replay, product_plan, correction_work
include("contract.jl")
include("witnesses.jl")
include("emit.jl")
include("quadtree.jl")
include("radix_product.jl")
include("packed_interval.jl")
include("bulk_rows.jl")
include("sparse_point.jl")
include("sparse_audit.jl")
include("center_radius.jl")
include("candidate.jl")
include("directed_grid.jl")
include("sparse_candidate.jl")
include("channel_products.jl")
include("channel_bounds.jl")
include("separable_dots.jl")
include("separable_product.jl")
include("convolution_words.jl")
include("convolution_natural.jl")
include("convolution_product.jl")
include("fused.jl")
include("column_cover.jl")
include("spectral_rows.jl")
include("diagonal.jl")
include("residual.jl")
include("interface.jl")
include("palette.jl")
include("global_spectrum.jl")
include("entrywise.jl")
include("reductions.jl")
include("geometry.jl")
include("positivity.jl")
include("indexed_eigen.jl")
include("sparse_inertia.jl")
include("indexed_diagonal.jl")
include("band_norm.jl")
include("operator_norm.jl")
include("transforms.jl")
include("determinant.jl")
include("expressions.jl")
include("complex.jl")
include("derived.jl")
include("dispatch.jl")
include("session.jl")
include("product_plan.jl")

function boxmatrix(x, dims=nothing)
    x isa AbstractMatrix && !isempty(x) || throw(ArgumentError("expected a nonempty matrix"))
    isnothing(dims) || size(x) == dims || throw(DimensionMismatch("expected matrix of size $dims"))
    map(asbounds, Matrix(x))
end

"""Formalize the supplied result verbatim. No output bound or spectral bracket is selected here."""
function matrix_formalize(op::Symbol, input::AbstractMatrix, others::AbstractMatrix...;
                   result, certificate=nothing, name=string(op), backend=:auto)
    op in (:add,:sub,:mul,:rdiv,:eigen,:eigpair) || throw(ArgumentError("unknown operation $op"))
    unary = op in (:eigen,:eigpair)
    length(others) == (unary ? 0 : 1) || throw(ArgumentError("incorrect number of input matrices"))
    all(M -> min(size(M)...)>0,(input,others...)) || throw(ArgumentError("matrix dimensions must be positive"))
    !unary && !(result isa AbstractMatrix) && throw(ArgumentError("expected an output matrix"))
    unary && size(input,1)!=size(input,2) && throw(DimensionMismatch("expected a square matrix"))
    op===:eigpair && size(input)!=(2,2) && throw(DimensionMismatch("eigpair requires a 2×2 matrix"))
    certificate isa ResidualCertificate && (op!==:rdiv || backend===:dense) &&
        throw(ArgumentError("a ResidualCertificate requires structured right division"))
    occursin(r"\A[A-Za-z][A-Za-z0-9_]*\z", name) || throw(ArgumentError("invalid theorem namespace"))
    backend in (:auto,:dense,:sparse_point,:sparse_pairs,:sparse_split,:quad,:palette,:radix,:packed,:kernel,:biased,:hybrid,:derived,:structural,:center_radius,:directed_grid,:corrected,:panels) || throw(ArgumentError("unknown backend $backend"))
    if backend in (:sparse_point,:sparse_pairs,:sparse_split) || (op === :mul && backend === :auto && isnothing(certificate) &&
            sp_auto(input,only(others),result))
        op === :mul && isnothing(certificate) || throw(ArgumentError("$backend requires a product without a term witness"))
        proof = sp_product(input,only(others),result,name,backend)
        !isnothing(proof) && return proof
        backend !== :auto && throw(ProofWitnessUnavailable("$backend requires point inputs on a bounded rational grid"))
    end
    if op === :mul && backend === :auto && isnothing(certificate) &&
            all(M -> M isa TiledMatrix, (input,only(others),result))
        proof = tiled_product_proof(input,only(others),result,name)
        isnothing(proof) || return proof
    end
    if backend in (:panels,:corrected)
        op===:mul && isnothing(certificate) || throw(ArgumentError("expected an unwitnessed matrix product"))
        return backend===:corrected ? corrected_product(input,only(others),result,name) : panel_product(input,only(others),result,name)
    end
    if op===:mul && backend===:auto && isnothing(certificate) && all(dense_layout,(input,only(others),result))
        plan=product_plan(input,only(others),result)
        plan.split && return panel_product(input,only(others),result,name;plan)
    end
    if backend===:radix || (op===:mul && backend===:auto && isnothing(certificate) &&
            all(dense_layout,(input,only(others),result)) && big(size(input,1))*size(input,2)*size(result,2)>=256)
        op===:mul && isnothing(certificate) || throw(ArgumentError("the radix backend accepts point products without an explicit term witness"))
        proof=radix_product(input,only(others),result,name)
        !isnothing(proof) && return proof
        backend===:radix && throw(ProofWitnessUnavailable("radix verification requires finite point inputs and output on the product denominator grid"))
    end
    if backend === :center_radius
        op === :mul && isnothing(certificate) || throw(ArgumentError("center-radius verification requires a product without a term witness"))
        return center_radius_product(input,only(others);name,result)
    end
    if backend === :directed_grid
        op === :mul && isnothing(certificate) || throw(ArgumentError("directed grid verification requires a matrix product without a term witness"))
        return directed_grid_product(input,only(others),result;name)
    end
    if backend in (:kernel,:biased,:hybrid,:derived,:structural)
        op === :mul && isnothing(certificate) || throw(ArgumentError("expected an unwitnessed matrix product"))
        return kernel_product(input,only(others),result,name,backend)
    end
    if backend === :packed
        op === :mul && isnothing(certificate) || throw(ArgumentError("packed verification requires a matrix product without a term witness"))
        return packed_interval_product(input,only(others),result,name)
    end
    if op === :mul && backend === :auto && isnothing(certificate) &&
            all(dense_layout,(input,only(others),result)) && plan.packed
        if plan.interval_backend === :convolution
            try
                return inline_convolution(input,only(others),result;name,block_size=8,bits=14,arithmetic=:residue)
            catch err
                err isa ProofWitnessUnavailable || rethrow()
            end
        end
        if plan.interval_backend !== :packed
            return kernel_product(input,only(others),result,name,:structural)
        end
        return packed_interval_product(input,only(others),result,name)
    end
    if op===:eigen && (is_box_scalar(result) || result isa ComplexBox)
        isnothing(certificate) && backend in (:auto,:quad) || throw(ArgumentError("global spectral bounds use the block checker"))
        return global_spectrum(input,result isa ComplexBox ? result : asbounds(result),name)
    end
    if op===:eigen && input isa UniformMatrix && backend!==:dense && isnothing(certificate)
        n=size(input,1)
        result isa Union{AbstractVector,Tuple} && length(result)==n || throw(DimensionMismatch("expected one interval per row"))
        intervals=asbounds.(collect(result))
        if all(==(first(intervals)),intervals)
            return global_spectrum(input,first(intervals),name;rows=intervals)
        end
    end
    if backend===:palette || (backend===:auto && op in (:add,:sub) && all(a -> a isa SparseLayout,(input,only(others),result)))
        op in (:add,:sub) && isnothing(certificate) || throw(ArgumentError("the palette accepts addition/subtraction without a witness"))
        result isa AbstractMatrix || throw(ArgumentError("expected an output matrix"))
        return palette_formalize(op,input,only(others),result,name)
    end
    if backend!==:dense && isnothing(certificate)
        if op===:eigen && input isa Union{SparseMatrixCSC,Diagonal}
            return sparse_eigen(input,result,name)
        elseif op===:rdiv && only(others) isa Diagonal
            return diagonal_division(input,only(others).diag,result,name)
        end
    end
    if op===:rdiv && (certificate isa ResidualCertificate || (backend!==:dense && isnothing(certificate) &&
            (backend===:quad || size(input,2)>=32 || only(others) isa SparseMatrixCSC)))
        result isa AbstractMatrix || throw(ArgumentError("expected a quotient matrix"))
        return residual_formalize(input,only(others),result,name,certificate)
    end
    if !unary && op !== :rdiv && (backend===:quad || (backend===:auto && isnothing(certificate) &&
            (any(x -> x isa Union{SparseMatrixCSC,Diagonal,UniformMatrix,BackgroundMatrix,TiledMatrix,QuadMatrix},(input,only(others),result)) ||
             max(size(input)...,size(only(others))...) >= 32)))
        isnothing(certificate) || throw(ArgumentError("explicit term witnesses require backend=:dense"))
        b=only(others)
        result isa AbstractMatrix || throw(ArgumentError("expected an output matrix"))
        all(a -> all(>(0),size(a)),(input,b,result)) || throw(ArgumentError("expected positive dimensions"))
        (op===:mul ? size(input,2)==size(b,1) && size(result)==(size(input,1),size(b,2)) :
                   size(input)==size(b)==size(result)) || throw(DimensionMismatch("incompatible matrix shapes"))
        return quad_formalize(op,input,b,result,name)
    end
    backend===:quad && throw(ArgumentError("unsupported operation for the quad backend"))
    a = boxmatrix(input)
    b = unary ? nothing : boxmatrix(only(others))
    m,n = size(a)
    if unary
        m == n || throw(DimensionMismatch("eigenvalue input must be square"))
        op === :eigpair && n != 2 && throw(DimensionMismatch("eigpair requires a 2×2 matrix"))
        (result isa AbstractVector || result isa Tuple) && length(result) == n ||
            throw(DimensionMismatch("expected $n output intervals"))
        s = asbounds.(collect(result))
    else
        if op in (:add,:sub)
            isnothing(certificate) || throw(ArgumentError("addition/subtraction use no witness"))
            size(b) == size(a) || throw(DimensionMismatch("addition/subtraction input shapes"))
        elseif op === :rdiv
            size(b) == (n,n) || throw(DimensionMismatch("right divisor must be square"))
        else
            size(b,1) == n || throw(DimensionMismatch("matrix product inner dimension"))
        end
        s = boxmatrix(result, op === :mul ? (m,size(b,2)) : (m,n))
    end
    io = IOBuffer()
    mod = op === :eigpair ? "Spectrum" : op === :eigen ? "Range" : op === :rdiv ? "Division" : "Matrix"
    nonnegative = op === :mul && backend === :auto && isnothing(certificate) &&
        m*n*size(b,2) >= 64 && all(x -> x.lo >= 0, a) && all(x -> x.lo >= 0, b)
    nonnegative && (mod = "NonnegativeProduct")
    println(io, "import Intval2Lean.", mod, "\n\nnamespace Intval2Lean.Generated.Case_", name)
    println(io, "set_option autoImplicit false\n")
    boxesdef(io, "inputA", a)
    println(io, "theorem inputA_valid : Valid inputA := by decide +kernel")
    if !unary
        boxesdef(io, "inputB", b)
        println(io, "theorem inputB_valid : Valid inputB := by decide +kernel")
    end
    if nonnegative
        boxesdef(io,"output",s)
        println(io,"theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) :=")
        println(io,"  NonnegativeProduct.enclosed (by decide +kernel) (by decide +kernel) (by decide +kernel) X Y")
    else
        emit_operation(io, op, a, b, s, certificate)
    end
    println(io, "#intval2lean_check result\n#print axioms result\nend Intval2Lean.Generated.Case_", name)
    generated(op, s, String(take!(io)))
end

"""Write a module containing the input, original result, witness and proof."""
write_lean(path::AbstractString, f::Formalization; audit=false) = (write(path,audit ? audited_source(f) : f.source); path)

"""Bundle proofs for one Lean invocation. Each entry has its own namespace."""
function write_lean(path::AbstractString, proofs::AbstractVector{<:Formalization};audit=false)
    isempty(proofs) && throw(ArgumentError("expected at least one formalization"))
    modules = map(proofs) do p
        src=audit ? audited_source(p) : p.source
        start=findfirst("namespace Intval2Lean.Generated.Case_",src)
        isnothing(start) && throw(ArgumentError("missing case namespace"))
        prefix=src[1:prevind(src,first(start))]
        (split(strip(prefix),'\n'),SubString(src,first(start)))
    end
    open(path,"w") do io
        for header in unique(vcat(first.(modules)...))
            println(io,header)
        end
        for (i,(_,body)) in enumerate(modules)
            print(io,replace(body, "Intval2Lean.Generated.Case_" => "Intval2Lean.Batch$i.Case_"))
        end
    end
    path
end

"""Return true after the kernel checks a single proof or a batch in the pinned project."""
function verify(proofs::Union{Formalization,AbstractVector{<:Formalization}};
                lake="lake", project=dirname(@__DIR__),expected=nothing)
    if !isnothing(expected)
        proofs isa Formalization || throw(ArgumentError("use one product for an endpoint audit"))
        proofs=check_endpoints(proofs,expected)
    end
    mktempdir() do dir
        src = write_lean(joinpath(dir, "Certificate.lean"), proofs;audit=true)
        run(Cmd(`$lake env lean -DwarningAsError=true $src`; dir=project))
    end
    require_bound(proofs)
end

end
