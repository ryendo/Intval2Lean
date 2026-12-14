include("blocks.jl")
using Intval2Lean, IntervalArithmetic, LinearAlgebra, TOML
BLAS.set_num_threads(1)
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
function generate(data,out,backend,n,key)
    d=joinpath(data,string(n))
    a,b,c=[load_boxes(d,k,n) for k in ("A","B",key)]
    occursin(r"^[efg][0-9]+$",String(backend)) && return blocks(a,b,c,out,backend)
    path=joinpath(out,"Case.lean")
    inline = match(r"^inline([0-9]+)$",String(backend))
    make() = isnothing(inline) ? product_proof(a,b,c;backend,name="Study") :
        product_proof(a,b,c;backend=:convolution,name="Study",block_size=parse(Int,inline[1]))
    p=make()
    times=Float64[]
    for _ in 1:3
        push!(times,@elapsed p=make())
    end
    @assert p.result==Intval2Lean.asbounds.(c)
    write_lean(path,p)
    open(joinpath(out,"generation.toml"),"w") do io
        TOML.print(io,Dict("samples"=>times))
    end
end
for spec in ARGS[3:end]
    backend,order,key=split(spec,"-")
    out=joinpath(ARGS[2],spec)
    mkdir(out)
    generate(ARGS[1],out,Symbol(backend),parse(Int,order),key)
end
