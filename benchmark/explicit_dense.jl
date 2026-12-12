# Produce a complete numerical C for the seeded dense benchmark. The output can
# be reopened to certify panels without changing their endpoints or inner dimension.
using Intval2Lean, IntervalArithmetic, LinearAlgebra, Mmap, Printf, Random, SHA, TOML
BLAS.set_num_threads(1)

function mapped_factor(dir, name, n; create=false)
    path = joinpath(dir, name * ".decorated")
    T = Interval{Float64}
    if !create
        filesize(path) == sizeof(T)*n*n || error("input file has the wrong length")
    end
    open(path,create ? "w+" : "r") do io
        Mmap.mmap(io,Matrix{T},(n,n))
    end
end

function sample_factor!(a,rng)
    for i in eachindex(a)
        c = 2rand(rng)-1
        r = 0.01*(0.5+rand(rng))
        a[i] = interval(c-r,c+r)
    end
    Mmap.sync!(a)
end

struct OutputFile <: AbstractMatrix{Tuple{Float64,Float64}}
    data::Array{UInt64,3}
end
Base.size(c::OutputFile) = (size(c.data,2),size(c.data,3))
function Base.getindex(c::OutputFile,i::Int,j::Int)
    (reinterpret(Float64,ltoh(c.data[1,i,j])),reinterpret(Float64,ltoh(c.data[2,i,j])))
end

function mapped_output(dir,n)
    file = joinpath(dir,"C.f64le")
    filesize(file) == 16n*n || error("the numerical output has the wrong length")
    open(file,"r") do io
        OutputFile(Mmap.mmap(io,Array{UInt64,3},(2,n,n)))
    end
end

function save_endpoints(file,C)
    open(file,"w") do io
        block = Vector{UInt64}(undef,2min(length(C),1_000_000))
        for indices in Iterators.partition(eachindex(C),length(block)÷2)
            for (k,idx) in enumerate(indices)
                lo,hi = inf(C[idx]),sup(C[idx])
                isfinite(lo) && lo<=hi && isfinite(hi) || error("invalid result at index $idx")
                block[2k-1] = htol(reinterpret(UInt64,lo))
                block[2k] = htol(reinterpret(UInt64,hi))
            end
            write(io,view(block,1:2length(indices)))
        end
    end
end

function full_reference(dir,n)
    n>0 || throw(ArgumentError("matrix order must be positive"))
    mkdir(dir)
    A,B = mapped_factor(dir,"A",n;create=true),mapped_factor(dir,"B",n;create=true)
    rng = Xoshiro(0x1a7021)
    inputs_s = @elapsed begin
        sample_factor!(A,rng)
        sample_factor!(B,rng)
    end
    k = min(n,4)
    A[1:k,1:k] * B[1:k,1:k]
    GC.gc()
    product_s = @elapsed C = A*B
    file = joinpath(dir,"C.f64le")
    save_endpoints(file,C)
    open(joinpath(dir,"reference.toml"),"w") do io
        TOML.print(io,Dict("order"=>n,"width"=>0.01,"seed"=>0x1a7021,
            "julia"=>string(VERSION),"interval_arithmetic"=>string(pkgversion(IntervalArithmetic)),
            "blas"=>string(BLAS.get_config()),"blas_threads"=>BLAS.get_num_threads(),
            "julia_threads"=>Threads.nthreads(),"cpu"=>Sys.CPU_NAME,"arch"=>string(Sys.ARCH),
            "factor_element_bytes"=>sizeof(Interval{Float64}),"output_format"=>"f64le pairs, column-major",
            "input_generation_s"=>inputs_s,"full_product_s"=>product_s,
            "C_sha256"=>bytes2hex(open(sha256,file))))
    end
    println("saved ",length(C)," numerical intervals from the full C = A * B")
end

function verify_panel(dir,n,firstrow,rows,firstcol,cols,dest; group=64,channels=nothing)
    n>0 && rows>0 && cols>0 || throw(ArgumentError("all dimensions must be positive"))
    1<=firstrow<=n-rows+1 && 1<=firstcol<=n-cols+1 || throw(BoundsError())
    A,B = mapped_factor(dir,"A",n),mapped_factor(dir,"B",n)
    C = mapped_output(dir,n)
    ri,ci = firstrow:firstrow+rows-1,firstcol:firstcol+cols-1
    @views gen_s = @elapsed files = write_convolution_product(dest,A[ri,:],B[:,ci],C[ri,ci];
                                         bits=14,channels,name="NumericalProduct",rows_per_module=group)
    check_s = @elapsed verify(files)
    @printf("certified %d submitted intervals, inner dimension %d, Julia %.3f s, Lean %.3f s\n",
            rows*cols,n,gen_s,check_s)
end

function full_channels(dir,n,dest)
    write_product_channels(dest,mapped_factor(dir,"A",n),mapped_factor(dir,"B",n),
                           mapped_output(dir,n);bits=14)
end

function prepare_full(dir,n,channels,dest;rows_per_module=8,right_blocks_per_module=64)
    files = write_convolution_product(dest,mapped_factor(dir,"A",n),mapped_factor(dir,"B",n),
        mapped_output(dir,n);name="NumericalProduct",bits=14,channels,rows_per_module,right_blocks_per_module)
    files
end

if abspath(PROGRAM_FILE) == @__FILE__
    if length(ARGS)==3 && ARGS[1]=="generate"
        full_reference(ARGS[2],parse(Int,ARGS[3]))
    elseif length(ARGS)==4 && ARGS[1]=="channels"
        full_channels(ARGS[2],parse(Int,ARGS[3]),ARGS[4])
    elseif length(ARGS)==5 && ARGS[1]=="prepare-full"
        prepare_full(ARGS[2],parse(Int,ARGS[3]),ARGS[4],ARGS[5])
    elseif length(ARGS)==5 && ARGS[1]=="verify-full"
        n = parse(Int,ARGS[3])
        verify_panel(ARGS[2],n,1,n,1,n,ARGS[5];channels=ARGS[4])
    elseif length(ARGS)==8 && ARGS[1]=="verify-panel"
        verify_panel(ARGS[2],parse.(Int,ARGS[3:7])...,ARGS[8])
    else
        error("usage: explicit_dense.jl generate NEW_DIRECTORY N | channels DIRECTORY N NEW_CHANNELS | prepare-full DIRECTORY N CHANNELS NEW_CERTIFICATE | verify-full DIRECTORY N CHANNELS NEW_CERTIFICATE | verify-panel DIRECTORY N FIRST_ROW ROWS FIRST_COLUMN COLUMNS NEW_CERTIFICATE")
    end
end
