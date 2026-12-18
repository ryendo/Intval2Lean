# The input file is column-major, with two little-endian binary64 endpoints per cell.
using Intval2Lean, TOML, LinearAlgebra
BLAS.set_num_threads(1)
function load_matrix(dir, label, n)
    data = read(joinpath(dir,label))
    length(data) == 16n^2 || error("wrong number of endpoints")
    pairs = reshape(reinterpret(Float64,ltoh.(reinterpret(UInt64,data))),2,n,n)
    map(CartesianIndices((n,n))) do i
        l,h = pairs[1,i],pairs[2,i]
        isfinite(l) && l <= h && isfinite(h) || error("invalid interval")
        (l,h)
    end
end

function generate(root,spec)
    method,size,key = split(spec,"-")
    n = parse(Int,size)
    dir = key == "ia" ? joinpath(root,"data",size) : joinpath(root,"data",size,key)
    dest = joinpath(root,"study",spec)
    mkdir(dest)
    a,b,c = [load_matrix(dir,x,n) for x in ("A","B",key)]
    name = "Study"
    function produce()
        method == "dense" && return product_proof(a,b,c;name,backend=:dense)
        method == "adaptive" && return product_proof(a,b,c;name,backend=:adaptive)
        method in ("old","new") && return product_proof(a,b,c;name)
        method == "direct" && return product_proof(a,b,c;name,backend=:convolution)
        m = match(r"^(signed|residue|balanced|balancedSigned|zero)k(\d+)b(\d+)r(\d+)$",method)
        isnothing(m) && error("unknown method")
        k,bits,rows = parse.(Int,m.captures[2:end])
        product_proof(a,b,c;name,backend=:convolution,block_size=k,bits,rows_per_check=rows,
            balanced=startswith(method,"balanced") || m[1]=="zero",
            arithmetic=m[1]=="zero" ? :zero_channel : m[1] in ("signed","balancedSigned") ? :fused : :residue)
    end
    rec = Dict{String,Any}()
    try
        produce()
        times,save,allocated = Float64[],Float64[],Int[]
        for trial in 1:3
            GC.gc()
            timed = @timed produce()
            push!(times,timed.time)
            push!(allocated,timed.bytes)
            src = timed.value.source
            path = joinpath(dest,"Case.lean")
            trial==1 || read(path,String)==src || error("unstable source")
            push!(save,@elapsed write(path,src))
        end
        rec["generation_s"] = times
        rec["allocated_B"] = allocated
        rec["save_s"] = save
        rec["status"] = "ok"
    catch e
        e isa ProofWitnessUnavailable || rethrow()
        rec["status"] = "ineligible"
        rec["reason"] = sprint(showerror,e)
    end
    rec["producer_peak_KiB"] = Sys.maxrss() ÷ 1024
    open(io->TOML.print(io,rec),joinpath(dest,"generation.toml"),"w")
    println(spec," ",rec["status"])
    flush(stdout)
end
if abspath(PROGRAM_FILE)==@__FILE__
    for spec in ARGS[2:end]
        generate(ARGS[1],spec)
    end
end
