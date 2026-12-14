include("../dense_product.jl")
include("../explicit_dense.jl")
const IA_BLAS = Base.get_extension(IntervalArithmetic,:IntervalArithmeticLinearAlgebraExt).OpenBLASConsistentFPCSR_jll

function sample(dir,n,reps)
    mkdir(dir)
    rng = Xoshiro(0x1a7021)
    a,b = factor(n,rng,"medium"),factor(n,rng,"medium")
    save_endpoints(joinpath(dir,"A"),a)
    save_endpoints(joinpath(dir,"B"),b)
    A,B = interval.(inf.(a),sup.(a)),interval.(inf.(b),sup.(b))
    if n <= 8
        save_endpoints(joinpath(dir,"dot"),[natural(a,b,i,j) for i=1:n,j=1:n])
    end
    C = A*B
    times = Float64[]
    for _ in 1:reps
        push!(times,@elapsed C = A*B)
    end
    save_endpoints(joinpath(dir,"ia"),C)
    writedlm_path = joinpath(dir,"ia.times")
    open(io -> foreach(x -> println(io,x), times),writedlm_path,"w")
end

# Read exactly the bytes supplied by each implementation.
function load_boxes(dir,key,n)
    bytes = read(joinpath(dir,key))
    length(bytes)==16n^2 || error("wrong endpoint count")
    pairs = reshape(reinterpret(Float64,ltoh.(reinterpret(UInt64,bytes))),2,n,n)
    map(CartesianIndices((n,n))) do idx
        l,h = pairs[1,idx],pairs[2,idx]
        isfinite(l) && l<=h && isfinite(h) || error("invalid box")
        bareinterval(l,h)
    end
end

function emit(dir,n)
    a,b = load_boxes(dir,"A",n),load_boxes(dir,"B",n)
    for key in ("dot","ia","kv")
        isfile(joinpath(dir,key)) || continue
        (key=="dot" || n==8 || (key=="ia" && n in (64,128))) || continue
        c = load_boxes(dir,key,n)
        for method in (key=="dot" ? (:dense,:packed) : (:packed,))
            name = uppercasefirst(key)*uppercasefirst(string(method))
            p = product_proof(a,b,c;name,backend=method)
            write_lean(joinpath(dir,name*".lean"),p)
        end
    end
end

function main(action,root,reps,orders...)
    if action=="sample"
        ccall((:openblas_set_num_threads64_,IA_BLAS.libopenblas),Cvoid,(Cint,),1)
        @assert ccall((:openblas_get_num_threads64_,IA_BLAS.libopenblas),Cint,()) == 1
        @assert BLAS.get_num_threads() == Threads.nthreads() == 1
        open(joinpath(root,"julia.toml"),"w") do io
            TOML.print(io,Dict("julia"=>string(VERSION),"ia"=>string(pkgversion(IntervalArithmetic)),
                "ia_mode"=>string(IntervalArithmetic.default_matmul()),
                "ia_blas"=>string(pkgversion(IA_BLAS)),
                "ia_blas_threads"=>ccall((:openblas_get_num_threads64_,IA_BLAS.libopenblas),Cint,()),
                "blas"=>string(BLAS.get_config()),"blas_threads"=>BLAS.get_num_threads(),
                "julia_threads"=>Threads.nthreads(),"seed"=>"0x1a7021","regime"=>"medium"))
        end
        for order in orders
            sample(joinpath(root,order),parse(Int,order),parse(Int,reps))
        end
    elseif action=="emit"
        for order in orders
            emit(joinpath(root,order),parse(Int,order))
        end
    else
        error("expected sample or emit")
    end
end
main(ARGS...)
