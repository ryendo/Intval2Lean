# Generate and verify the representative certificates in the README.
include("scaling.jl")

function nonnegative_product(n)
    lowerA = [mod(3i+7j+i*j,11) for i in 1:n,j in 1:n]
    lowerB = [mod(5i+2j+i*j,13) for i in 1:n,j in 1:n]
    upperA,upperB = lowerA .+ 2, lowerB .+ 3
    A,B = tuple.(lowerA,upperA), tuple.(lowerB,upperB)
    C = tuple.(lowerA*lowerB,upperA*upperB)
    () -> product_proof(A,B,C; name="NonnegativeDense")
end

function scope_cases()
    diagonal = Diagonal(fill(2, 16_384))
    inv_diagonal = Diagonal(fill(1//2, 16_384))
    domain = (x=(1,2), y=(3,4), z=(-1,1), t=(0,1))
    formulas = [:(x*y), :(x+z), :(y*t), :(z-t)]
    jacobian = [(3,4) (1,2) 0 0; 1 0 1 0; 0 (0,1) 0 (3,4); 0 0 1 -1]
    return [
        "geometry" => () -> box_proof(:intersection,(-2,3),(1,4); result=(1,3)),
        "scalar" => () -> scalar_proof(:sin,(-10,10); result=(-1,1)),
        "entrywise" => () -> map_proof(:square,UniformMatrix(50_000,50_000,(-2,4));
                                       result=UniformMatrix(50_000,50_000,(0,16))),
        "square" => () -> read_claim(joinpath(@__DIR__,"..","examples","square-product.toml")),
        "nonnegative" => nonnegative_product(6),
        "random8" => random_product(8),
        "uniform" => dense_product(50_000),
        "tiled" => tiled_product(32_768),
        "frobenius" => fixtures["frobenius"](50_000),
        "determinant" => fixtures["det"](32_768),
        "inverse" => () -> inverse_proof(diagonal,inv_diagonal),
        "quotient" => interval_quotient(16_384),
        "diagonal-pd" => () -> pd_proof(Diagonal(fill((2,3),50_000)); margin=1),
        "definite" => () -> pd_proof([4 1 0; 1 4 1; 0 1 4]; margin=1),
        "spectrum" => irregular_eigen(50_000),
        "indexed" => indexed_tridiagonal(50_000),
        "jacobian" => () -> jacobian_proof(formulas,domain,jacobian),
        "integral" => () -> integral_proof(:(x^2),(0,1),(1//4,2//5); partitions=16),
    ]
end

function emit_scope(dir, cases, trials)
    mkpath(dir)
    generation = Dict{String,Vector{Float64}}()
    for (label, make) in cases
        reference = make()
        write_lean(joinpath(dir,label*".lean"),reference)
        samples = Float64[]
        for _ in 1:trials
            elapsed = @elapsed proof = make()
            proof.source == reference.source || error("non-reproducible certificate: $label")
            push!(samples,elapsed)
        end
        generation[label] = samples
    end
    generation
end

function replay_scope(dir; trials=3, selected=String[])
    trials > 0 && isodd(trials) || throw(ArgumentError("supply a positive odd number of trials"))
    cases = scope_cases()
    unknown = setdiff(selected, first.(cases))
    isempty(unknown) || throw(ArgumentError("unknown benchmark cases: $unknown"))
    isempty(selected) || filter!(entry -> first(entry) in selected, cases)
    generation = emit_scope(dir,cases,trials)
    times = Dict(label => Float64[] for (label,_) in cases)
    project = dirname(@__DIR__)
    for trial in 1:trials
        for (label,_) in (isodd(trial) ? cases : reverse(cases))
            path = abspath(joinpath(dir,label*".lean"))
            elapsed = @elapsed run(Cmd(`lake env lean -DwarningAsError=true $path`; dir=project))
            push!(times[label],elapsed)
        end
    end
    println("case\tsource_bytes\tjulia_median_s\tlean_median_s\tlean_trials_s")
    middle = (trials+1)÷2
    for (label,_) in cases
        t = times[label]
        @printf("%s\t%d\t%.6f\t%.3f\t%s\n", label, filesize(joinpath(dir,label*".lean")),
                sort(generation[label])[middle], sort(t)[middle], join((@sprintf("%.3f",v) for v in t),","))
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    isempty(ARGS) && error("Usage: julia --project=benchmark benchmark/scope.jl OUTPUT_DIRECTORY [ODD_TRIAL_COUNT [CASE ...]]")
    replay_scope(ARGS[1]; trials=length(ARGS)>=2 ? parse(Int,ARGS[2]) : 3, selected=ARGS[3:end])
end
