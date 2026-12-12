using Test, Intval2Lean
const I2LWords=Intval2Lean
@testset "sidecar bytes and numeral signs" begin
    buf=IOBuffer()
    for x in (0,typemin(Int),typemin(Int128),typemax(UInt128),-(big(1)<<191), (big(1)<<192)-1)
        @test I2LWords.sidecar_word(buf,"w.bin",x)==I2LWords.lean_hex(big(x))
        @test position(buf)==0
    end
    # 193 bits require a leading 0x01 byte. Interior and trailing zeros must
    # be preserved, also when a negative word occupies a later file slice.
    bytes=vcat(UInt8[0x01],zeros(UInt8,21),UInt8[0xfe,0x01,0x00])
    z=(big(1)<<192)+0xfe0100
    @test I2LWords.sidecar_word(buf,"w.bin",z)=="((word_at% \"w.bin\" 0 25) : ℕ)"
    @test I2LWords.sidecar_word(buf,"w.bin",-z)=="(-(((word_at% \"w.bin\" 25 25) : ℕ) : ℤ))"
    @test take!(buf)==vcat(bytes,bytes)
end

@testset "signed convolution block packing" begin
    a=[(mod(i+3k,17)-11+(i+k)//11,mod(i+3k,17)-10+(i+k)//11) for i in 1:3,k in 1:6]
    b=[(mod(7k+j,13)//7-1,mod(7k+j,13)//7+1//13) for k in 1:6,j in 1:4]
    c=fill((-20.3,31.9),3,4)
    left,right,out=I2LWords.directed_inputs(a,b,c,3,"Convolution")
    horner(ds,q)=foldr((d,x)->big(d)+q*x,ds;init=big(0))
    function checkword(w,entries,q,offset;z=nothing)
        lo=first.(entries)
        hi=last.(entries)
        @test w.lo==horner(lo.+offset,q)
        @test w.width==horner(hi.-lo,q)
        coefficients=isnothing(z) ? (lo.+hi,abs.(hi).-abs.(lo),abs.(lo).+abs.(hi),hi.-lo) : z
        @test w.scores==map(vals->horner(vals,q),coefficients)
    end
    for K in (1,2,3,6)
        t=I2LWords.convolution_parameters(left,right,out,K)
        @test 2t.H<t.q && 2t.M<t.q^K÷2
        @test t.mask==(t.q-1)*horner(fill(1,t.p),t.q^K)
        for i in axes(a,1)
            lrow=[I2LWords.directed_indices(left,i,k) for k in axes(a,2)]
            checkword(I2LWords.convolution_source_words(left,i,t),lrow,t.q,t.aLayout.offset)
            z=ntuple(ch->[mod(41i*ch-j^2,31)-20 for j in axes(c,2)],4)
            crow=[I2LWords.directed_indices(out,i,j) for j in axes(c,2)]
            full=I2LWords.convolution_output_words(out,i,z,t)
            checkword(full,crow,t.q^K,t.cLayout.offset;z)
            compact=I2LWords.compact_convolution_parameters(t,true)
            if !isnothing(compact)
                dense=I2LWords.convolution_output_words(out,i,z,t;stride=compact.bits,ones=compact.ones)
                function spread(word)
                    for (shift,mask) in compact.steps
                        word=(word | (word<<shift)) & mask
                    end
                    word
                end
                @test spread(dense.lo)==full.lo && spread(dense.width)==full.width
                @test all(j->spread(dense.scores[j]+t.H*compact.ones)-t.H*t.onesOut==full.scores[j],1:4)
            end
        end
        for g in 1:t.G
            brow=[I2LWords.directed_indices(right,g*K-k,j) for j in axes(b,2) for k in 0:K-1]
            checkword(I2LWords.convolution_block_words(right,g,t),brow,t.q,t.bLayout.offset)
        end
    end
    @test_throws ArgumentError I2LWords.convolution_parameters(left,right,out,4)
    t=I2LWords.convolution_parameters(left,right,out,3)
    @test_throws I2LWords.ProofWitnessUnavailable I2LWords.convolution_output_words(out,1,ntuple(_->fill(t.H+1,4),4),t)
end
