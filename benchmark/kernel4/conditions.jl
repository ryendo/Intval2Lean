# Eight independent submissions. A fallback must prove exactly the same data.
include("generate.jl")
using Test

function trials(root)
    dest = joinpath(root,"conditions")
    mkpath(dest)
    n = 8
    a,b,c = fixture(n)
    s = factor.(1:n)
    p = first.(a)
    q = [prototype(k)[1]*s[j] for k=1:n,j=1:n]
    unrelated = [Float64(noise(k,j,8)%9-4) for k=1:n,j=1:n]
    cross = fill((-1.0,1.0),n,n)
    # Exact independent interval dot products for the main mixed-sign inputs.
    tight = map(CartesianIndices((n,n))) do ij
        i,j = Tuple(ij)
        lo = hi = 0.0
        for k in 1:n
            t = [x*y for x in a[i,k], y in b[k,j]]
            lo += minimum(t)
            hi += maximum(t)
        end
        lo,hi
    end
    data = [
        ("mixed",a,b,c,s,1),
        ("unit",a,b,c,ones(Int,n),1),
        ("sharp",a,b,tight,s,1),
        ("wide",a,b,fill((-1024.0,1024.0),n,n),ones(Int,n),1),
        ("point",p,q,p*q,s,1),
        ("generic",p,unrelated,p*unrelated,s,1),
        ("groups",p,hcat(q[:,1:2:end],-q[:,2:2:end])[:,[1,5,2,6,3,7,4,8]],
         (p*q).*reshape([isodd(j) ? 1 : -1 for j=1:n],1,n),s,2),
        ("crossing",cross,cross,fill((-8.0,8.0),n,n),s,1)]
    for (key,x,y,z,scales,groups) in data
        d = joinpath(dest,key)
        mkpath(d)
        f = product_proof(x,y,z;name="Study",backend=:envelope,scales,groups)
        mode = occursin("ColumnCover.enclosed",f.source) ? "cover" :
            occursin("Fused.check",f.source) ? "convolution" : "structural"
        @test f.result == Intval2Lean.asbounds.(z)
        # The independent explicit Lean endpoint assertions are kept out of the timings.
        write_lean(joinpath(d,"Case.lean"),Intval2Lean.check_endpoints(f,(x,y,z)))
        open(io -> TOML.print(io,Dict("mode"=>mode,"groups"=>groups,"status"=>"ok")),
             joinpath(d,"generation.toml"),"w")
        println(key," ",mode)
    end
end
trials(ARGS[1])
