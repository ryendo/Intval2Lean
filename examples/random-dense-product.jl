# julia --project=. examples/random-dense-product.jl 32 fresh-directory
# The same example accepts order 10000. The certificate and checkpoints persist.
using Intval2Lean, LinearAlgebra, Random

function sample_interval(rng)
    center = 2rand(rng) - 1
    radius = 0.01 * (0.5 + rand(rng))
    (center - radius, center + radius)
end

function generate_product(order, directory)
    rng = Xoshiro(0x1a7021)
    A = [sample_interval(rng) for i in 1:order, j in 1:order]
    B = [sample_interval(rng) for i in 1:order, j in 1:order]
    # Generate the proposal and its witnesses in the same four BLAS passes.
    product_proof(A, B; name="NumericalProduct", directory,
                  bits=14, rows_per_module=8, right_blocks_per_module=64)
end

function main(args)
    length(args) == 2 || error("usage: random-dense-product.jl ORDER NEW_DIRECTORY")
    order = parse(Int, args[1])
    order > 0 || error("matrix order must be positive")
    root = abspath(args[2])
    mkdir(root)
    BLAS.set_num_threads(1)
    files = generate_product(order, joinpath(root, "certificate"))
    GC.gc()
    verify(files; checkpoint=joinpath(root, "checkpoints"), native_word=true,
           jobs=1, memory_mib=11264, reserve_mib=3072, cpu_hours=22,
           wall_hours=23, disk_gib=62, timeout=1800)
    println("Lean verified all ", big(order)^2, " proposed product intervals.")
end

if abspath(PROGRAM_FILE) == @__FILE__
    main(ARGS)
end
