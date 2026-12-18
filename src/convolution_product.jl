# The base of an output digit is Q^K. The K adjacent inner coefficients
# reside in one word. Right-hand blocks are shared by every output row.
function convolution_config(io,lit,t)
    (;m,n,p,G,K,w,H,M,a,d,c,q) = t
    function emit_cfg(label,inner,len,stride,ac,bc,cc,margin,ones)
        println(io,"def $label : Config $inner $len := ⟨",stride-1,", $ac, $bc, $cc, $margin, ",lit(ones),",")
        println(io,"  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,")
        println(io,"  ChannelBounds.checked_ones $len (by decide +kernel) (by decide +kernel)⟩")
    end
    emit_cfg("sourceCfg",0,n,w,0,0,a,a,t.onesA)
    emit_cfg("blockCfg",0,p*K,w,0,0,d,d,t.onesB)
    emit_cfg("cfg",n,p,w*K,a,d,c,M,t.onesOut)
    for (label,cfg,lay,ones) in (("aLayout","sourceCfg",t.aLayout,t.onesA),
                                 ("bLayout","blockCfg",t.bLayout,t.onesB),
                                 ("cLayout","cfg",t.cLayout,t.onesOut))
        mask = ((big(1)<<lay.bits)-1)*ones
        println(io,"def $label : Bulk.Layout $cfg $cfg.c := ⟨",lay.bits,",",lay.offset,",",lit(mask),",")
        println(io,"  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩")
    end
    println(io,"theorem limits : PackedSeparable.Limits cfg := ⟨by decide +kernel, by decide +kernel⟩")
    println(io,"def radix : ConvolutionCertificate.Constants $G $K $p $w cfg.a cfg.d := ⟨",
        2a,",",2d,",",H,",",lit(t.mask),",",lit(t.onesA),",",lit(t.smallOnes),",",lit(t.onesOut),",",lit(t.longOnes),",")
    println(io,"  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,")
    println(io,"  ConvolutionBlock.repeat_checked (by decide +kernel) (by decide +kernel),")
    for (index,len) in enumerate((n,K,p,kron_length(t)))
        print(io,"  ConvolutionCertificate.repunit $len (by decide +kernel) (by decide +kernel)")
        println(io,index==4 ? "" : ",")
    end
    println(io,"⟩")
end

kron_length(t) = t.K+t.p*t.K-1

function convolution_right(io,lit,B,t,g,modulus,group_sums)
    v = convolution_block_words(B,g,t)
    println(io,"private def r$g : RightRow $(t.p*t.K) cfg.d blockCfg.base := Bulk.right bLayout ",
        lit(v.lo)," ",lit(v.width)," _ _ (by decide +kernel) (by decide +kernel) rfl rfl")
    for (ch,index) in enumerate((1,2,4,3))
        value = v.scores[index]
        if isnothing(modulus)
            println(io,"private def q$(ch)_$g : ℤ := ",lit(value))
        else
            group_sums[ch] += value
            natural_right_word(io,lit,"$(ch)_$g",value,modulus)
        end
    end
end

function convolution_bank(io,t,group,indices)
    println(io,"def $group : ConvolutionEnclosure.Bank $(length(indices)) $(t.K) $(t.p) cfg.d blockCfg.base where")
    println(io,"  blocks := ⟨[",join(("r$g" for g in indices),","),"],rfl⟩")
    println(io,"  words")
    for (ch,tag) in enumerate(SEPARABLE_TAGS)
        println(io,"    | .$tag => ⟨[",join(("q$(ch)_$g" for g in indices),","),"],rfl⟩")
    end
    println(io,"  correct := by intro t; cases t <;> decide +kernel")
end

function join_convolution_banks(groups; constructor="ConvolutionEnclosure.Bank.append",suffix="")
    length(groups)==1 && return only(groups)*suffix
    half = length(groups)÷2
    left = join_convolution_banks(view(groups,1:half);constructor,suffix)
    right = join_convolution_banks(view(groups,half+1:length(groups));constructor,suffix)
    "($constructor $left $right)"
end

function convolution_pair(io,lit,A,C,channelRows,t,i,arithmetic,compact)
    x = convolution_source_words(A,i,t)
    out = isnothing(compact) ? convolution_output_words(C,i,channelRows,t) :
        convolution_output_words(C,i,channelRows,t;stride=compact.bits,ones=compact.ones)
    output_word(z) = isnothing(compact) ? lit(z) : "(spreadOutput "*lit(z)*")"
    output_score(z) = isnothing(compact) ? lit(z) : "(signedOutput "*lit(z+t.H*compact.ones)*")"
    println(io,"private def a$i : RightRow $(t.n) cfg.a sourceCfg.base := Bulk.right aLayout ",
        lit(x.lo)," ",lit(x.width)," _ _ (by decide +kernel) (by decide +kernel) rfl rfl")
    println(io,"private def c$i : ScoredRow $(t.p) cfg.c cfg.base := Bulk.scored cLayout ",
        output_word(out.lo)," ",output_word(out.width)," _ (by decide +kernel) (by decide +kernel) rfl")
    println(io,"private def src$i : PackedSeparable.Channel → ℕ")
    for (s,tag) in zip(x.scores,SEPARABLE_TAGS)
        print(io,"  | .$tag => "); println(io,lit(s+2*t.a*t.onesA))
    end
    println(io,"private def z$i : PackedSeparable.Channel → ℤ")
    for (s,tag) in zip(out.scores,SEPARABLE_TAGS)
        println(io,"  | .$tag => ",output_score(s))
    end
    println(io,"private def row$i : ConvolutionEnclosure.Row cfg cfg.a bank.blocks := ⟨a$i,c$i,z$i,by")
    println(io,"  intro t; cases t")
    checker = if arithmetic === :kernel
        "ConvolutionKernel.identifySigned radix bank"
    elseif arithmetic === :natural_kernel
        "ConvolutionKernel.identifyNatural radix bank natBank"
    elseif arithmetic === :natural
        "ConvolutionNatural.identified radix bank natBank"
    else
        "ConvolutionCertificate.identified radix bank"
    end
    for tag in SEPARABLE_TAGS
        println(io,"  · exact $checker .$tag a$i (src$i .$tag) (z$i .$tag) ",
                   "(by decide +kernel) (by decide +kernel)")
    end
    println(io,"  ,by decide +kernel, by decide +kernel⟩")
end

function convolution_conclusion(io,t,rows)
    (;m,p,G,K,da,db) = t
    println(io,"private def rows : Rows $m (ConvolutionEnclosure.Row cfg cfg.a bank.blocks) := ",rows)
    println(io,"def inputA := SeparableProduct.scaledBoxes (ConvolutionEnclosure.lhs (m:=$m) (G:=$G) (k:=$K) (p:=$p) (s:=cfg) (a:=cfg.a) (b:=bank.blocks) rows) $da")
    println(io,"def inputB := SeparableProduct.scaledBoxes (ConvolutionEnclosure.rhs bank.blocks) $db")
    println(io,"def output := SeparableProduct.scaledBoxes (ConvolutionEnclosure.out (m:=$m) (G:=$G) (k:=$K) (p:=$p) (s:=cfg) (a:=cfg.a) (b:=bank.blocks) rows) ($da*$db)")
    println(io,"theorem inputA_valid : Valid inputA := ConvolutionEnclosure.valid_left (m:=$m) (G:=$G) (k:=$K) (p:=$p) (base:=blockCfg.base) cfg bank.blocks rows $da")
    println(io,"theorem inputB_valid : Valid inputB := ConvolutionEnclosure.valid_right (G:=$G) (k:=$K) (p:=$p) (base:=blockCfg.base) bank.blocks $db")
    println(io,"theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) :=")
    println(io,"  ConvolutionEnclosure.enclosed (m:=$m) (G:=$G) (k:=$K) (p:=$p) (base:=blockCfg.base) (da:=$da) (db:=$db) cfg limits bank.blocks rows (by decide +kernel) (by decide +kernel) X Y")
end

function write_convolution_coarse(directory,A,B,C,ch;name,rows_per_module,block_size,arithmetic,right_blocks_per_module=rows_per_module,compact_output=false)
    t = convolution_parameters(A,B,C,block_size)
    compact = compact_convolution_parameters(t,compact_output)
    (;m,n,p,G,K) = t
    meta = TOML.parsefile(joinpath(ch,"channels.toml"))
    meta["format"]=="intval2lean-integer-channels-v1" &&
        (meta["rows"],meta["inner"],meta["columns"],meta["fraction_bits"])==(m,n,p,A.bits) ||
        throw(ArgumentError("channel directory does not match the convolution dimensions and grid"))
    dest = abspath(directory)
    ispath(dest) && throw(ArgumentError("output directory already exists: $dest"))
    mkpath(dirname(dest))
    mods = String[]
    mktempdir(dirname(dest)) do tmp
        emit(f,label,imports) = emit_product_module(f,tmp,mods,name,label,imports,max(m,n,p))
        use_natural = arithmetic in (:natural,:natural_kernel)
        modulus = use_natural ? t.q^(p*K) : nothing
        bank_sums = zeros(BigInt,4)
        library = use_natural ? "Intval2Lean.ConvolutionNatural" : "Intval2Lean.ConvolutionCertificate"
        arithmetic in (:kernel,:natural_kernel) && (library = "Intval2Lean.ConvolutionKernel")
        cfg = emit("Constants",[library]) do io,lit
            convolution_config(io,lit,t)
            isnothing(compact) || emit_convolution_spread(io,lit,compact)
            use_natural && println(io,"def natModulus : ℕ := ((2:ℕ)^$(t.w))^$(p*K)")
        end
        rightmods,rightgroups = String[],String[]
        for (g,ids) in enumerate(Iterators.partition(1:G,right_blocks_per_module))
            label = "RightGroup$g"
            push!(rightgroups,label)
            mod = emit(label,[cfg]) do io,lit
                group_sums = zeros(BigInt,4)
                foreach(i->convolution_right(io,lit,B,t,i,modulus,group_sums),ids)
                convolution_bank(io,t,label,ids)
                if use_natural
                    natural_group(io,lit,label,ids,group_sums)
                    bank_sums .+= group_sums
                end
            end
            push!(rightmods,mod)
        end
        right = emit("Right",rightmods) do io,lit
            println(io,"def bank : ConvolutionEnclosure.Bank $G $K $p cfg.d blockCfg.base := ",
                join_convolution_banks(rightgroups))
            use_natural && natural_bank(io,lit,rightgroups,bank_sums,modulus,t)
        end
        rowmods,rowgroups = String[],String[]
        with_channel_streams(ch) do streams
            all(io->filesize(io)==Base.checked_mul(8,Base.checked_mul(m,p)),streams) ||
                throw(ArgumentError("unexpected channel file length"))
            rows = ntuple(_->Vector{Int64}(undef,p),4)
            for (g,ids) in enumerate(Iterators.partition(1:m,rows_per_module))
                label = "RowGroup$g"
                push!(rowgroups,label)
                mod = emit(label,[right]) do io,lit
                    println(io,"set_option exponentiation.threshold ",max(256,t.w*K))
                    for i in ids
                        for (stream,buf) in zip(streams,rows)
                            read!(stream,buf)
                            ENDIAN_BOM==0x04030201 || map!(ltoh,buf,buf)
                        end
                        convolution_pair(io,lit,A,C,rows,t,i,arithmetic,compact)
                    end
                    println(io,"def $label : Rows $(length(ids)) (ConvolutionEnclosure.Row cfg cfg.a bank.blocks) := ⟨[",
                        join(("row$i" for i in ids),","),"],rfl⟩")
                end
                push!(rowmods,mod)
            end
        end
        emit("",rowmods) do io,lit
            convolution_conclusion(io,t,join_row_groups(rowgroups))
            println(io,"#intval2lean_check result\n#print axioms result")
        end
        mv(tmp,dest)
    end
    ProductFiles(dest,mods)
end

"""Check signed integer products by selecting the middle coefficients of packed
convolutions, then restore the original Julia matrix endpoints. The inner
dimension must be divisible by block_size. With compact_output=true the kernel
expands output fields using shared shifts and masks when their stride admits compression.
The default chooses a divisor
of four; block_size=1 works for any positive inner dimension. Set
`arithmetic=:natural` to share modular corrections between rows.
Use :kernel or :natural_kernel to select the equivalent list recursors and
kernel integer comparisons for signed or natural words, respectively."""
function write_convolution_product(directory::AbstractString,A::AbstractMatrix,B::AbstractMatrix,C::AbstractMatrix;
        name="ConvolutionProduct",bits::Int=14,rows_per_module::Int=16,block_size::Int=gcd(size(A,2),4),
        right_blocks_per_module::Int=rows_per_module,gap_rows=nothing,channels=nothing,arithmetic::Symbol=:signed,compact_output::Bool=false,on_failure=nothing)
    arithmetic in (:natural,:signed,:kernel,:natural_kernel) || throw(ArgumentError("unknown convolution arithmetic $arithmetic"))
    right_blocks_per_module > 0 || throw(ArgumentError("right_blocks_per_module must be positive"))
    block_size > 0 && size(A,2)%block_size == 0 ||
        throw(ArgumentError("block_size must be a positive divisor of the inner dimension"))
    rows_per_module > 0 && (isnothing(gap_rows) || gap_rows > 0) ||
        throw(ArgumentError("row group heights must be positive"))
    ispath(directory) && throw(ArgumentError("output directory already exists: $directory"))
    function build(path)
        writer(dest,x,y,z;kwargs...) = write_convolution_coarse(dest,x,y,z,path;kwargs...,block_size,arithmetic,right_blocks_per_module,compact_output)
        write_directed_grid_product(directory,A,B,C;bits,name,rows_per_module,gap_rows,coarse_builder=writer)
    end
    !isnothing(channels) && return build(channels)
    mktempdir() do tmp
        path = joinpath(tmp,"channels")
        info = write_product_channels(path,A,B,C;bits)
        if !isnothing(on_failure) && !iszero(info["failed_entries"])
            return on_failure(path,info)
        end
        iszero(info["failed_entries"]) || throw(ProofWitnessUnavailable(
            "the four-product enclosure does not fit the submitted output at $(Tuple(info["first_failure"]))"))
        build(path)
    end
end

# The single-module path keeps all four witnesses in memory. The bound
# controls the producer only. Lean checks each selected coefficient again.
function inline_channels(left,right,out)
    m,n = size(left)
    p = size(right,2)
    lhs,rhs = Matrix{Float64}(undef,m,n),Matrix{Float64}(undef,n,p)
    channels = map(SEPARABLE_CHANNELS) do (_,x,y)
        a = fill_channel!(lhs,left,1,Val(x))
        b = fill_channel!(rhs,right,1,Val(y))
        big(n)*a*b < CHANNEL_INTEGER_LIMIT ||
            throw(ProofWitnessUnavailable("channel dot products exceed the exact integer budget"))
        Int64.(lhs*rhs)
    end
    for j in 1:p, i in 1:m
        mid,diff,mr,rm = map(x->widen(x[i,j]),channels)
        lo,hi = directed_indices(out,i,j)
        4*widen(lo) <= mid+diff-mr-rm && mid+diff+mr+rm <= 4*widen(hi) ||
            throw(ProofWitnessUnavailable("four-product bound does not fit at ($i,$j)"))
    end
    channels
end

function inline_convolution(A,B,C;name="ConvolutionProduct",bits::Int=14,
                            block_size::Int=gcd(size(A,2),8),arithmetic::Symbol=:kernel,
                            rows_per_check::Union{Nothing,Int}=nothing,
                            compact_rows::Bool=false,balanced::Bool=arithmetic in (:residue,:fused,:zero_channel))
    fused = arithmetic in (:fused,:residue,:zero_channel)
    compact_rows && !fused && throw(ArgumentError("compact_rows requires a fused checker"))
    balanced && !fused && throw(ArgumentError("balanced words require a fused checker"))
    if !isnothing(rows_per_check)
        fused || throw(ArgumentError("rows_per_check requires a fused checker"))
        rows_per_check > 0 || throw(ArgumentError("rows_per_check must be positive"))
    end
    fused || arithmetic in (:kernel,:signed,:natural,:natural_kernel) ||
        throw(ArgumentError("unknown convolution arithmetic $arithmetic"))
    left,right,out = directed_inputs(A,B,C,bits,name)
    channels = inline_channels(left,right,out)
    t = convolution_parameters(left,right,out,block_size)
    (;m,n,p,G,K) = t
    compact = compact_convolution_parameters(t,true)
    natural = arithmetic in (:natural,:natural_kernel)
    modulus = natural ? t.q^(p*K) : nothing
    sums = zeros(BigInt,4)
    io = IOBuffer()
    library = fused ? "Intval2Lean.Fused" : "Intval2Lean.ConvolutionKernel"
    arithmetic === :zero_channel && (library = "Intval2Lean.ZeroChannel")
    imports = [library,"Intval2Lean.DirectedGrid"]
    compact_rows && push!(imports,"Intval2Lean.RowWords")
    balanced && push!(imports,"Intval2Lean.HexWord")
    lit = balanced ? balanced_hex : lean_hex
    packed_header(io,name,imports,max(m,n,p))
    println(io,"namespace Coarse")
    convolution_config(io,lit,t)
    isnothing(compact) || emit_convolution_spread(io,lit,compact)
    if fused
        fused_rows(io,lit,left,right,out,channels,t,compact,arithmetic,
                   something(rows_per_check,check_height(n));compact_rows)
    else
        natural && println(io,"def natModulus : ℕ := ((2:ℕ)^$(t.w))^$(p*K)")
        for g in 1:G
            convolution_right(io,lean_hex,right,t,g,modulus,sums)
        end
        convolution_bank(io,t,"bank",1:G)
        if natural
            natural_group(io,lean_hex,"bank",1:G,sums)
            natural_bank(io,lean_hex,["bank"],sums,modulus,t)
        end
        println(io,"set_option exponentiation.threshold ",max(256,t.w*K))
        for i in 1:m
            rows = map(x->view(x,i,:),channels)
            convolution_pair(io,lean_hex,left,out,rows,t,i,arithmetic,compact)
        end
        convolution_conclusion(io,t,"⟨["*join(("row$i" for i in 1:m),",")*"],rfl⟩")
    end
    println(io,"end Coarse")
    emit_grid_gaps(io,"A",left)
    emit_grid_gaps(io,"B",right)
    gaps = emit_grid_gaps(io,"C",out)
    grid_conclusion(io,"Coarse")
    finish_artifact(io,:mul,GridOutput(out,gaps),name)
end
