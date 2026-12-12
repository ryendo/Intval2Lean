using Test, Intval2Lean

@testset "ordinary integer products for signed interval certificates" begin
    a = [(mod(17i-3k,29)//11-1, mod(17i-3k,29)//11-5//7) for i in 1:9,k in 1:13]
    b = [(mod(5j+3k,31)//17-1, mod(5j+3k,31)//17-7//9) for k in 1:13,j in 1:7]
    c = fill((-100,100),9,7)
    bits = 8
    function transforms(matrix)
        l = floor.(Int64,first.(matrix).*(1<<bits))
        h = ceil.(Int64,last.(matrix).*(1<<bits))
        (m=l+h, d=abs.(h)-abs.(l), e=abs.(h)+abs.(l), r=h-l)
    end
    x,y=transforms(a),transforms(b)
    direct=(x.m*y.m,x.d*y.d,x.e*y.r,x.r*y.e)
    mktempdir() do dir
        name=joinpath(dir,"channels")
        info=Intval2Lean.write_product_channels(name,a,b,c;bits,panel_rows=4)
        @test info["failed_entries"]==0 && info["checked_entries"]==length(c)
        Intval2Lean.foreach_channel_row(name,size(c)...) do i,rows
            @test all(j -> rows[j] == direct[j][i,:], 1:4)
        end
        @test_throws ArgumentError Intval2Lean.write_product_channels(name,a,b,c;bits)
        wrong=Intval2Lean.write_product_channels(joinpath(dir,"wrong"),a,b,fill((0,0),size(c));bits)
        @test wrong["failed_entries"]>0 && min(parse(Int,wrong["min_lower_margin_numerator"]),
                                               parse(Int,wrong["min_upper_margin_numerator"]))<0
        @test_throws ProofWitnessUnavailable Intval2Lean.write_product_channels(joinpath(dir,"unsafe_precision"),
            fill(1,1,1),fill(1,1,1),fill(1,1,1);bits=28)
    end
end
