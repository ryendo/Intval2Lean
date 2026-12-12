# Compare the same claim across backends. No universal time threshold is
# assumed. Use --verify to include cold kernel times in each measurement.
include("dense_product.jl")
using TOML

function quality(dir;check=false)
    ispath(dir) && error("choose a fresh output directory")
    mkdir(dir)
    rng=Xoshiro(0x1a7021)
    stats=Dict{String,Any}[]
    for n in (5,12)
        a=factor(n,rng,"medium"); b=factor(n,rng,"medium")
        c=[natural(a,b,i,j) for i in 1:n,j in 1:n]
        for (label,lhs,backend) in (("auto",a,:auto),("view",PermutedDimsArray(permutedims(a),(2,1)),:auto),
                                    ("packed",a,:packed),("dense",a,:dense))
            p=product_proof(lhs,b,c;backend)
            p.result==Intval2Lean.asbounds.(c) || error("changed endpoints")
            write_lean(joinpath(dir,"N$(n)$label.lean"),p)
            elapsed=check ? (@elapsed verify(p)) : -1.0
            push!(stats,Dict("case"=>"$n/$label","bytes"=>sizeof(p.source),"verify_s"=>elapsed))
        end
        stats[end-3]["bytes"]==stats[end-2]["bytes"]==stats[end-1]["bytes"]<stats[end]["bytes"] ||
            error("automatic selection regressed for order $n")
    end
    # Paired reconstruction comparison, with the very same integer witness.
    a=[(i-k,i-k+1) for i in 1:4,k in 1:8]
    b=[(k+j,k+j+2) for k in 1:8,j in 1:64]
    c=fill((-10000,10000),4,64)
    channels=joinpath(dir,"channels")
    write_product_channels(channels,a,b,c;bits=4)
    for compact_output in (false,true)
        dest=joinpath(dir,compact_output ? "compact" : "direct")
        f=write_convolution_product(dest,a,b,c;bits=4,compact_output,channels)
        bytes(k)=sum((filesize(file) for file in readdir(dest;join=true) if occursin(k,basename(file)));init=0)
        elapsed=check ? (@elapsed verify(f)) : -1.0
        push!(stats,Dict("case"=>basename(dest),"bytes"=>bytes(""),"row_bytes"=>bytes(r"RowGroup.*bin$"),
                         "right_bytes"=>bytes(r"RightGroup.*bin$"),"verify_s"=>elapsed))
    end
    stats[end]["row_bytes"]<stats[end-1]["row_bytes"] || error("row compression regression")
    open(io->TOML.print(io,Dict("measurements"=>stats);sorted=true),joinpath(dir,"measurements.toml"),"w")
    println("Saved measurements in ",dir)
end
if abspath(PROGRAM_FILE)==@__FILE__
    quality(first(ARGS);check="--verify" in ARGS)
end
