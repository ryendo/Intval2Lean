# Use exactly one Lean process as in the signed study. Preserve declared module
# order, namespace boundaries, local binary literals and both result audits.
function single_module(bundle)
    imports = String[]
    body = IOBuffer()
    for mod in bundle.modules
        for line in eachline(joinpath(bundle.directory,mod*".lean"))
            if startswith(line,"import ")
                startswith(line,"import Intval2LeanCase_") || push!(imports,line)
            else
                println(body,line)
            end
        end
    end
    join(unique(imports),"\n")*"\n"*String(take!(body))
end

function blocks(a,b,c,out,backend)
    tag = match(r"^([efg])(\d+)$",String(backend))
    block_size = parse(Int,tag[2])
    arithmetic = Dict("e"=>:signed,"f"=>:kernel,"g"=>:natural_kernel)[tag[1]]
    n = size(a,1)
    bits = n==8 ? 23 : n==16 ? 20 : 14
    left,right,answer = Intval2Lean.directed_inputs(a,b,c,bits,"Study")
    t = Intval2Lean.convolution_parameters(left,right,answer,block_size)
    function make(dir)
        bundle = write_convolution_product(joinpath(dir,"bundle"),a,b,c;
            bits,name="Study",block_size,arithmetic,rows_per_module=n,compact_output=true)
        single_module(bundle)
    end
    function save(dir,src)
        write(joinpath(out,"Case.lean"),src)
        for f in readdir(joinpath(dir,"bundle"))
            endswith(f,".bin") || endswith(f,".a7") || continue
            cp(joinpath(dir,"bundle",f),joinpath(out,f))
        end
    end
    mktempdir(make)
    times = Float64[]
    for i in 1:3
        mktempdir() do dir
            push!(times,@elapsed src=make(dir))
            i==3 && save(dir,src)
        end
    end
    open(joinpath(out,"generation.toml"),"w") do io
        TOML.print(io,Dict("samples"=>times,"block"=>block_size,"grid"=>bits,
                           "digit"=>t.w,"rhs_bits"=>n*block_size*t.w))
    end
end
