const BOX_ALIASES=Dict(:width=>:diam,:diameter=>:diam,:midpoint=>:mid,:radius=>:rad,
                       :magnitude=>:mag,:mignitude=>:mig,:intersect=>:intersection)
const BOX_OPS=(:bisect,:infsup,:midrad,:hull,:intersection,:distance,BOX_RELATIONS...,keys(BOX_MEASURES)...)
const LEGACY_MATRIX_OPS=(:add,:sub,:mul,:rdiv,:eigen,:eigpair)

"""List operation IDs accepted by formalize and the data-only CLI."""
function operations()
    sort!(unique!(Symbol[LEGACY_MATRIX_OPS...,BOX_OPS...,keys(BOX_ALIASES)...,REDUCTIONS...,
        keys(INVERSE_FUNCS)...,keys(ELEMENTARY)...,keys(SIMPLE_UNARY)...,keys(SIMPLE_BINARY)...,:eigenindex,:minimal_eigen,:norm,:opnorm,:pd,:psd,:conj,:div,:abs2,:power,:det,:solve,:inverse,
        :transpose,:dot,:outer,:matvec,:polynomial,:expression,:derivative,:jacobian,:gradient,:integral,:root,:scale,:cond]))
end

function map_proof(op::Symbol,a::AbstractVector,others::AbstractVector...;result,kw...)
    result isa AbstractVector || throw(DimensionMismatch("expected a vector result"))
    p=map_proof(op,column(a),column.(others)...;result=column(result),kw...)
    generated(op,Base.vec(p.result),p.source)
end
function formalize(op::Symbol,args...;result,kw...)
    isempty(args) && throw(ArgumentError("missing operand for $op"))
    a=first(args)
    if a isa Union{Complex,ComplexBox} || any(x->x isa Union{Complex,ComplexBox},args)
        return complex_proof(op,args...;result,kw...)
    elseif op===:minimal_eigen
        return minimal_operation(only(args);result,kw...)
    elseif op===:eigenindex
        return indexed_operation(args...;result,kw...)
    elseif a isa AbstractMatrix && op in LEGACY_MATRIX_OPS
        return matrix_formalize(op,args...;result,kw...)
    elseif op in (:psd,:pd)
        result===true || throw(ArgumentError("positivity requires a positive assertion"))
        handler=op===:psd ? psd_proof : pd_proof
        return handler(only(args);kw...)
    elseif op===:opnorm2
        return spectral_norm_proof(only(args),result;kw...)
    elseif op===:norm || op===:opnorm
        f=op===:norm ? norm_proof : opnorm_proof
        return f(only(args),result;kw...)
    elseif op in REDUCTIONS
        return reduction_proof(op,a isa AbstractVector ? column(only(args)) : only(args),result;kw...)
    elseif op===:det
        return determinant_proof(only(args),result;kw...)
    elseif op in BOX_OPS || haskey(BOX_ALIASES,op)
        return box_proof(get(BOX_ALIASES,op,op),args...;result,kw...)
    elseif op===:polynomial
        return polynomial_proof(args...,result;kw...)
    elseif op===:root
        return root_proof(only(args),result;kw...)
    elseif op===:integral
        return integral_proof(args...,result;kw...)
    elseif op in (:expression,:derivative,:gradient,:jacobian)
        handler=(;expression=expression_proof,derivative=derivative_proof,gradient=gradient_proof,jacobian=jacobian_proof)[op]
        return handler(args...,result;kw...)
    elseif op in (:dot,:matvec,:outer,:inverse,:solve,:transpose,:scale,:cond)
        handler=(;dot=dot_proof,matvec=matvec_proof,outer=outer_proof,inverse=inverse_proof,
                  solve=solve_proof,transpose=transpose_proof,scale=scale_proof,cond=condition_proof)[op]
        return handler(args...,result;kw...)
    elseif a isa AbstractArray
        return map_proof(op,args...;result,kw...)
    end
    scalar_proof(op===:mul ? :hadamard : op===:div ? :divide : op,args...;result,kw...)
end

function minimal_operation(A;prior,side,result,name="MinimalEigen")
    side in (:lower,:upper) || throw(ArgumentError("side must be :lower or :upper"))
    side===:lower ? minimal_eigen_proof(A;prior,lower=result,name) :
        minimal_eigen_proof(A;prior,upper=result,name)
end

indexed_operation(A;index,result,kw...)=indexed_eigen_proof(A,index,result;kw...)
indexed_operation(A,B;index,result,kw...)=indexed_eigen_proof(A,index,result;mass=B,kw...)
