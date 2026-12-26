# Julia 1.10.14. Run from the repository root with
# julia --project=. benchmark/sparse_point/generate.jl WORK west0067 [west0156 west0479]
using Intval2Lean, LinearAlgebra, SparseArrays, SHA, TOML
BLAS.set_num_threads(1)

const SOURCES = Dict(
    "west0067" => "26e848564e3a0024ade49caba8c293c8b93ac81a34a2dba99e8b0b9f7bdd96d7",
    "west0156" => "1564bc16baeaee4410079a4edc0866dab1f395d40bdff87956943237fa349e73",
    "west0479" => "a45b04df5fc8b27c6e87dba0fae80f734267d4c44deb5313578f5893a6a6122b",
)
function matrix(path,expected)
    bytes2hex(sha256(read(path))) == expected || error("unexpected input $path")
    lines = readlines(path)
    @assert first(lines) == "%%MatrixMarket matrix coordinate real general"
    filter!(s -> !startswith(s,"%") && !isempty(strip(s)),lines)
    m,n,count = parse.(Int,split(popfirst!(lines)))
    @assert m == n && length(lines) == count
    ii,jj,vv = Int[],Int[],Float64[]
    for line in lines
        i,j,v = split(line)
        push!(ii,parse(Int,i))
        push!(jj,parse(Int,j))
        push!(vv,parse(Float64,v))
    end
    dropzeros!(sparse(ii,jj,vv,m,n))
end

# Match the original proposal from the matrix-product benchmark.
function reference(a)
    r = Rational{BigInt}.(a)*Rational{BigInt}.(a)
    dropzeros!(r)
    map(x -> Bounds(Float64(x,RoundDown),Float64(x,RoundUp)), r)
end

function digest(a)
    io = IOBuffer()
    print(io,size(a))
    ii,jj,vv = findnz(a)
    write(io,ii,jj)
    for x in vv
        l,h = x isa Bounds ? (Float64(x.lo),Float64(x.hi)) : (x,x)
        write(io,l,h)
    end
    bytes2hex(sha256(take!(io)))
end

function samples(f,n)
    f()
    GC.gc()
    [(@elapsed f()) for _ in 1:n]
end

function generate(work,key)
    a = matrix(joinpath(work,"inputs","$key.mtx"),SOURCES[key])
    c = sparse_product_candidate(a,a)
    @assert c == reference(a) == sparse_product_candidate(a,a;skip_low=true)
    da,dc = digest(a),digest(c)
    if key == "west0067"
        @assert da == "5979804201b89fb113c6e32a0a3b6e917e17623c574b161132a5d61a4247b8c8"
        @assert dc == "6ed8cc15ac8e1fa5b58cd8ee593bd056af4c79138236f7ad5c8025f755745dd3"
    end
    meta = Dict{String,Any}(
        "status"=>"ok", "key"=>key, "julia"=>string(VERSION), "n"=>size(a,1),
        "nnz_A"=>nnz(a), "support_C"=>nnz(c), "A"=>da, "B"=>da, "C"=>dc,
        "input_sha256"=>SOURCES[key],
        "reference_s"=>samples(()->reference(a),5),
        "proposal_s"=>samples(()->sparse_product_candidate(a,a),5),
        "deferred_s"=>samples(()->sparse_product_candidate(a,a;skip_low=true),5),
    )
    for (backend,suffix) in [(:auto,""), (:sparse_pairs,"-pairs"), (:sparse_split,"-split")]
        folder = joinpath(work,"study",key*suffix)
        ispath(folder) && error("already exists: $folder")
        mkpath(folder)
        produce() = product_proof(a,a,c;name="Study",backend)
        p = produce()
        @assert p.result == c && occursin("theorem square ",p.source)
        block = match(r"Bank.block cfg (\d+) bank",p.source)
        depth = isnothing(block) ? 1 : parse(Int,block[1])
        @assert count("(.word ",p.source) == cld(size(a,1),depth)
        @assert count("sparse_row% ",p.source) == size(a,1)
        if backend === :auto
            @assert proof_info(p).checker == "SparsePoint"
            @assert p.source == product_proof(a,a;name="Study",backend=:sparse_point).source
        end
        info = merge(meta, Dict("backend"=>String(backend), "generation_s"=>samples(produce,3),
                               "source_B"=>sizeof(p.source), "source_sha256"=>bytes2hex(sha256(p.source))))
        write_lean(joinpath(folder,"Case.lean"),p)
        write_lean(joinpath(folder,"Audited.lean"),p;audit=true)
        open(joinpath(folder,"generation.toml"),"w") do io
            TOML.print(io,info;sorted=true)
        end
        println(key, " ",backend," ",proof_info(p))
    end
end

if abspath(PROGRAM_FILE) == (@__FILE__)
    length(ARGS) >= 2 || error("expected WORK followed by matrix names")
    for key in ARGS[2:end]
        generate(abspath(ARGS[1]),key)
    end
end
