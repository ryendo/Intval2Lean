# Run with a new output directory. An optional second directory supplies the
# original operations/inputs.tsv and .lean files for bidirectional type checks.
include("features.jl")
include("contracts.jl")
function regression(dir;reference=nothing)
    ispath(dir) && error("choose a fresh directory")
    groups=feature_inputs(dir;audit=true)
    for key in sort!(collect(keys(groups)))
        verify(groups[key])
    end
    isnothing(reference) || compare_contracts(reference,dir,joinpath(dir,"contracts"))
end
if abspath(PROGRAM_FILE)==@__FILE__
    regression(first(ARGS);reference=length(ARGS)==2 ? ARGS[2] : nothing)
end
