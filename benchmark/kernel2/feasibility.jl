# Check representability before selecting a block length. A failing grid is
# ineligible for *every* block length and every arithmetic mode.
include("generate.jl")
open(joinpath(ARGS[2],"grids.tsv"),"w") do io
    println(io,"n\tbits\tfailed\tentries")
    for n in (8,16,32,64,128)
        a,b,c=[load_boxes(joinpath(ARGS[1],string(n)),k,n) for k in ("A","B","ia")]
        for bits in (n==8 ? (14,20,23) : (14,20))
            mktempdir() do tmp
                meta=write_product_channels(joinpath(tmp,"channels"),a,b,c;bits)
                println(io,join((n,bits,meta["failed_entries"],meta["checked_entries"]),'\t'))
            end
        end
    end
end
