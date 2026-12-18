# Concrete integer endpoints stored exactly as binary64. Each column has
# independent inward perturbations. Each output has its own outward margins.
using Intval2Lean, LinearAlgebra, TOML, SHA
BLAS.set_num_threads(1)
function noise(i,j,tag)
    t = UInt64(i)*0x9e3779b97f4a7c15 + UInt64(j)*0xbf58476d1ce4e5b9 + UInt64(tag)
    t = (t ⊻ (t >> 30))*0xbf58476d1ce4e5b9
    t = (t ⊻ (t >> 27))*0x94d049bb133111eb
    Int((t ⊻ (t >> 31)) & 0xffff)
end
flip(l,h,b) = b ? (-h,-l) : (l,h)
factor(j) = 1 + (j-1)%3
prototype(k) = flip(1.0,4.0,isodd(noise(k,1,0)))
function fixture(n)
    A = [begin
        x = noise(i,k,1)
        l = 1.0 + x%4
        flip(l,l+((x>>2)%3),isodd(x>>4))
    end for i=1:n, k=1:n]
    B = [begin
        l,h = prototype(k)
        z = j==1 ? 0 : noise(k,j,2)
        (factor(j)*l+z%2, factor(j)*h-(z>>1)%2)
    end for k=1:n,j=1:n]
    T = map(1:n) do i
        lo = hi = 0.0
        for k in 1:n
            a,b = A[i,k]
            c,d = prototype(k)
            lo += min(a*c,a*d,b*c,b*d)
            hi += max(a*c,a*d,b*c,b*d)
        end
        lo,hi
    end
    C = [begin
        l,h = T[i]
        z = j==1 ? 0 : noise(i,j,3)
        (factor(j)*l-z%4, factor(j)*h+(z>>2)%4)
    end for i=1:n,j=1:n]
    A,B,C
end

function generate(root,spec)
    method,size = split(spec,"-")
    n = parse(Int,size)
    dir = joinpath(root,"data",size)
    dest = joinpath(root,"study",spec)
    mkpath(dest)
    mkpath(dir)
    a,b,c = fixture(n)
    hashes = Dict{String,String}()
    for (key,x) in zip(["A","B","C"],(a,b,c))
        path = joinpath(dir,key)
        bytes = collect(reinterpret(UInt8,vec(x)))
        if !isfile(path)
            tmp = tempname(dir)
            write(tmp,bytes)
            mv(tmp,path)
        end
        hashes[key] = bytes2hex(sha256(bytes))
        open(sha256,path) == sha256(bytes) || error("different inputs")
    end
    scales = factor.(1:n)
    function produce()
        if startswith(method,"k")
            return product_proof(a,b,c;name="Study",backend=:convolution,arithmetic=:residue,
                                 bits=0,block_size=parse(Int,method[2:end]))
        end
        method=="row8" && return product_proof(a,b,c;name="Study",backend=:convolution,
            arithmetic=:residue,bits=0,block_size=8,compact_rows=true,rows_per_check=64)
        method in ("thin","zip","hex") || error("unknown method")
        product_proof(a,b,c;name="Study",backend=:envelope,bits=0,scales,
                      fallback=false,compact=(method!="hex"),compact_rows=(method=="zip"),
                      rows_per_check=method=="zip" ? 64 : Intval2Lean.check_height(n))
    end
    rec = Dict{String,Any}("inputs"=>hashes)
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
