# Split the common convolution producer into exact grid selection, text
# emission and snapshot construction. Refuse drift from the measured sources.
include("generate.jl")
using SHA
const I = Intval2Lean

function phases(root, n, fused)
    name = "Study"
    tag = fused ? "new-$n-ia" : "direct-$n-ia"
    d = joinpath(root,"data",string(n))
    a,b,c = [load_matrix(d,k,n) for k in ("A","B","ia")]
    path = joinpath(root,"study",tag,"Case.lean")
    expected = read(path,String)
    samples = Dict{String,Any}[]
    for trial in 0:3
        GC.gc()
        start = time_ns()
        x,y,z = I.directed_inputs(a,b,c,14,name)
        ch = I.inline_channels(x,y,z)
        t = I.convolution_parameters(x,y,z,8)
        compact = I.compact_convolution_parameters(t,true)
        prepared = time_ns()
        io = IOBuffer()
        imports = fused ? ["Intval2Lean.Fused","Intval2Lean.DirectedGrid","Intval2Lean.HexWord"] :
                          ["Intval2Lean.ConvolutionKernel","Intval2Lean.DirectedGrid"]
        lit = fused ? I.balanced_hex : I.lean_hex
        I.packed_header(io,name,imports,n)
        println(io,"namespace Coarse")
        I.convolution_config(io,lit,t)
        I.emit_convolution_spread(io,lit,compact)
        if fused
            I.fused_rows(io,lit,x,y,z,ch,t,compact,:residue,I.check_height(n))
        else
            for g in 1:t.G
                I.convolution_right(io,lit,y,t,g,nothing,nothing)
            end
            I.convolution_bank(io,t,"bank",1:t.G)
            println(io,"set_option exponentiation.threshold ",max(256,t.w*t.K))
            for i in 1:n
                I.convolution_pair(io,lit,x,z,map(v->view(v,i,:),ch),t,i,:kernel,compact)
            end
            I.convolution_conclusion(io,t,"⟨["*join(("row$i" for i in 1:n),",")*"],rfl⟩")
        end
        println(io,"end Coarse")
        emitted = time_ns()
        I.emit_grid_gaps(io,"A",x)
        I.emit_grid_gaps(io,"B",y)
        gaps = I.emit_grid_gaps(io,"C",z)
        I.grid_conclusion(io,"Coarse")
        corrected = time_ns()
        proof = I.finish_artifact(io,:mul,I.GridOutput(z,gaps),name)
        done = time_ns()
        proof.source==expected || error("different proof in phase measurement")
        trial==0 && continue
        push!(samples,Dict("grid_channels_s"=>(prepared-start)*1e-9,
            "pack_text_s"=>(emitted-prepared)*1e-9,"gaps_text_s"=>(corrected-emitted)*1e-9,
            "snapshot_s"=>(done-corrected)*1e-9,"peak_KiB"=>Int(Sys.maxrss()÷1024)))
    end
    open(io->TOML.print(io,Dict("samples"=>samples,"source"=>bytes2hex(open(sha256,path)))),
        joinpath(root,"study",tag,"phases.toml"),"w")
    println(tag)
    flush(stdout)
end

phases(ARGS[1],128,false)
for n in (32,64,128,256,512,1024)
    phases(ARGS[1],n,true)
end
