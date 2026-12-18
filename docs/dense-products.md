# Dense interval product certificates

For the current single-file planner, proofs and timings through order 1,024, see [Fused convolution](fused-products.md). The measurement and capacity tables below describe earlier implementations.

Choose numerical bounds when your application needs explicit endpoints. If you only need an interval formula, Lean can leave the matrix products unevaluated.

| Julia call | Conclusion for every real $X\in A$ and $Y\in B$ |
|---|---|
| `product_proof(A,B)` | Inclusion in the numerical bounds proposed by `product_candidate(A,B)`. |
| `product_proof(A,B; directory=dir)` | Inclusion in the numerical bounds derived from the four integer products used in the proof. |
| `product_proof(A,B,C)` | $(XY)_{ij}\in C_{ij}$ for **the supplied numerical endpoints**, at every $i,j$. |
| `center_radius_product(A,B)` | $(XY)_{ij}\in[D_{ij}-R_{ij},D_{ij}+R_{ij}]$, with **exact rational matrix expressions** for $D$ and $R$. |
| `center_radius_product(A,B; result=C)` | The center–radius interval is contained in the supplied $C_{ij}$ at every entry, hence $XY\in C$. Direct containment replay is useful for small cases. |

### Float64 candidates

```julia
using Intval2Lean

A = [(1.249,1.25) (0.249,0.25); (0.249,0.25) (1.249,1.25)]
B = [(-0.002,0.002) (-0.001,0.001); (-0.001,0.001) (-0.002,0.002)]
C = product_candidate(A,B)
p = product_proof(A,B,C; name="FloatProduct")
verify(p; expected=(A,B,C))
write_lean("FloatProduct.lean",p)

q = center_radius_product(A,B)
verify(q)
q.result[1,2]                      # exact rational bounds for this entry
```

For input midpoints $A_0,B_0$ and radii $U,V$, the [candidate generator](../src/candidate.jl) evaluates the midpoint product and the two radius terms $|A_0|V$ and $U(|B_0|+V)$ with ordinary Float64 BLAS. It pads each interval according to the inner dimension and the magnitudes of the corresponding row and column. This heuristic allows for cancellation and also gives point inputs a small radius. It can fail. The proof uses the original inputs, including exact rational inputs, regardless of how the candidate was computed. If the proposal is too narrow, supply a revised `C` explicitly and verify it again.

### Reuse four products for numerical output

For large jobs, `product_proof(A,B; directory="proof")` uses a different proposal. It computes the four signed products described [below](#certifying-the-intervals-returned-by-a-dense-julia-product) once and constructs the output from those same integers. It removes its temporary channel files after preparing the bundle. To keep both the candidate matrix and the files for later use, run the following with fresh paths.

```julia
channels = "channels"
C = write_product_channels(channels,A,B; bits=14)
files = product_proof(A,B,C; directory="proof", channels, bits=14)
verify(files)
```

The input grid has step `2.0^(-bits)`. The generator divides the lower and upper integer numerators by four, rounds down and up respectively, and scales both by `2.0^(-2bits)`. This makes the output directly representable on the proof grid. The default is 14 fractional bits. Narrow inputs may need more bits. Large coefficients or long dot products can exceed the exact-integer range of Float64 and raise `ProofWitnessUnavailable`. In that case reduce `bits`, or use the in-memory proposal and the packed checker. The four-product method can return a wider interval than a termwise product, especially for factors crossing zero. Lean checks the integer identities and both endpoint inequalities.

The existing call `write_product_channels(channels,A,B,C; bits=14)` returns a diagnostic manifest for a fixed `C`. Neither call verifies a theorem. Compare the methods on the same inputs only when different output bounds are acceptable.

### Derivation

Let $A_0,B_0$ be chosen rational centers. Suppose $|X-A_0|\le U$ and $|Y-B_0|\le V$ entrywise. Expanding $XY-A_0B_0$ and applying the scalar triangle inequality inside each dot product gives

```math
D=A_0B_0,\qquad R=|A_0|V+U|B_0|+UV,\qquad
D_{ij}-R_{ij}\le(XY)_{ij}\le D_{ij}+R_{ij}.
```

Here $|A_0|$ is entrywise absolute value and juxtaposition is ordinary matrix multiplication. For a single input interval $[l,h]$, the exact midpoint has radius $(h-l)/2$. For any other chosen center $c$, the radius $\max(c-l,h-c)$ covers both endpoints. The Lean structure `Cover` requires proofs of the two endpoint inequalities. The exported theorem quantifies over the original input boxes. Instantiating it leaves all four rational matrix products unevaluated. Computing a numerical entry later costs one pass over the inner dimension. [Mathlib-based proof](../Intval2Lean/CenterRadius.lean) · [Rump, *Fast interval matrix multiplication*](https://www.tuhh.de/ti3/paper/rump/Ru11a.pdf)

Julia can supply externally computed centers with `centers=(X,Y)` for two point matrices `X,Y` of the corresponding shapes. Other options include `centers=:zero` and `centers=:quantized, bits=8, block=(16,16)`. For quantization Julia selects a dyadic step for each block from its maximum midpoint magnitude. Lean defines the rounded center as $2^e\lfloor m/2^e+1/2\rfloor$ and derives its covering radius from the original bounds. Arbitrary choices of centers or scales still give a sound structured theorem.

### Explicit numerical endpoints

The generic `backend=:dense` emits $mnp$ term intervals for an $m\times n$ by $n\times p$ product. The signed `backend=:packed` rescales finite rational bounds to integer grids. It represents a row $v$ by $\sum_j v_j b^j$. Julia supplies right-hand row scores for both endpoints and for their negative parts. The kernel checks each score against the decoded data. Sign-stable left intervals give linear combinations of those scores. For a left interval crossing zero, a guard bit selects the larger endpoint product separately in each column. A second application to the negated left interval supplies the lower bound. Lean verifies the digit bounds, both comparisons with each submitted output row, and the transfer back to real matrices. It accepts wider submitted bounds when the inequalities hold. An incorrect narrower interval fails. [Signed packing proof](../Intval2Lean/PackedInterval.lean) · [Point-product packing proof](../Intval2Lean/RadixProduct.lean)

There are $O(mn+np+mp)$ stored fields for fixed endpoint precision. The output digit width includes the bits needed by the accumulated dot product, and the integers used in row comparisons can have $p$ times as many bits as one digit. Scalar operation counts alone understate kernel time. The automatic route also retains the small termwise checker, the exact point checker, and specialized sparse, uniform and tiled checkers.

### Storage and replay

```julia
files = write_center_radius_product("structured_certificate",A,B)
verify(files)
explicit = write_packed_product("numerical_certificate",A,B,C; rows_per_module=32)
verify(explicit)
```

Both functions write to a new directory and return the modules in dependency order. For a standalone structured source, use `write_lean(path,center_radius_product(A,B))`. The bundle stores each finite binary64 endpoint in ten base-128 digits, most significant first. Input matrices with other rational endpoints use two fixed-width integer fields, a common denominator and a signed offset per group. The Lean decoder interprets the actual bits, including subnormals and signed zero, as rationals. Lean checks payload length and the ASCII encoding when reading a sidecar. Copy the `.a7` files as binary data when moving a certificate. The two decoded endpoints define $[\min(l,h),\max(l,h)]$, which supplies input validity structurally. The Julia API accepts only finite ordered endpoints. Comparing with external data means comparing the saved input literals and their dimensions. Changing an input payload changes the theorem's subject.

For large inputs Julia writes row groups. The final Lean module references the checked data modules. Its mathematical definitions are marked `noncomputable` to keep executable-code generation from copying the payloads again. They remain reducible in the kernel. At order 2,048 the first implementation copied 160 MiB into the final object file. A targeted comparison reduced that object to 19 KiB. At order 10,000 the final object is 30 KiB, in addition to the separately stored inputs. `verify(files)` compiles every module from source and the final theorem undergoes the transitive axiom audit.

For a single file, `backend=:packed` forces the original signed checker. The [earlier kernel study](kernel-products.md) and [current planner](fused-products.md) explain the alternatives and the checked fields. The public theorem and the optional independent `verify(p; expected=(A,B,C))` audit have the same meaning across these encodings.

## Measurements

These are historical measurements. See the [current common-input benchmark](kernel-products.md) for fresh times, endpoint comparisons, axiom checks and a direct Lean baseline.

**Structured midpoint certificate, medium widths.** Each input entry has its own pseudorandom center and positive radius. Both $n\times n$ matrices are materialized in Julia. The theorem bounds every output entry separately. “Build” sums fresh Lean invocations that compile the source modules with the kernel and audit the final theorem. “Replay” is a second pass using the stock `leanchecker` on every new module against its prebuilt imports. It includes process startup and importing in each invocation. These are single-run wall times. [All stages, memory peaks, limits and width regimes](../benchmark/dense-times.tsv)

| Order $n$ | Julia certificate + write (s) | Source + data (MiB) | Build (s) | Independent replay (s) | Peak build RSS (GiB) |
|---:|---:|---:|---:|---:|---:|
| 32 | 0.00019 | 0.040 | 1.49 | 4.60 | 1.70 |
| 64 | 0.00036 | 0.157 | 1.54 | 4.67 | 1.70 |
| 128 | 0.00126 | 0.626 | 1.78 | 5.12 | 1.71 |
| 256 | 0.00478 | 2.50 | 1.85 | 4.94 | 1.70 |
| 512 | 0.01894 | 10.00 | 1.87 | 4.82 | 1.71 |
| 1,024 | 0.09394 | 40.00 | 1.93 | 5.31 | 1.80 |
| 2,048 | 0.458 | 160.00 | 4.16 | 13.67 | 1.70 |
| 4,096 | 1.733 | 640.00 | 9.63 | 30.84 | 1.72 |
| **10,000** | **22.760** | **3,814.70** | **55.07** | **134.94** | **1.70** |

At order 10,000 input construction took 5.41 s and Julia peaked at 4.59 GiB. Lean's cumulative profiler reported 6.0 ms of source parsing, 82.2 ms of elaboration and 1.68 ms under “type checking” across 31 modules. Sidecar reading and embedding happen outside the source parser. Interpretation took 12.41 s. These internal categories exclude startup and differ from a replay of the serialized declarations. The independently replayed conclusion contains 100 million exact rational interval expressions. This timing does not verify 100 million separately supplied numerical output intervals.

**Explicit numerical output.** For the generic versus packed comparison, the two methods receive identical outward-rounded IntervalArithmetic.jl dot-product endpoints for each order. Both verify the full submitted matrix. At order eight the packed certificate checked 64 concrete intervals in 2.29 s, compared with 19.97 s for the generic certificate.

| Checker | Order | Output intervals | Julia generation (s) | Certificate (B) | Build (s) | Independent replay (s) |
|---|---:|---:|---:|---:|---:|---:|
| Generic term intervals | 4 | 16 | 0.00053 | 14,265 | 2.65 | 5.68 |
| Packed signed intervals | 4 | 16 | 0.00107 | 7,909 | 2.05 | 4.89 |
| Generic term intervals | 8 | 64 | 0.00226 | 93,384 | 19.97 | 20.45 |
| Packed signed intervals | 8 | 64 | 0.00138 | 25,385 | 2.29 | 6.57 |
| Packed signed intervals | 16 | 256 | 0.00227 | 90,167 | 2.71 | 5.15 |
| Packed signed intervals | 32 | 1,024 | 0.01271 | 343,632 | 9.15 | 9.51 |
| Packed signed intervals | 64 | 4,096 | 0.06022 | 1,369,086 | 16.10 | 18.75 |

For the Julia expression **`C = A * B`**, the following measurements use decorated IntervalArithmetic.jl matrices and its default multiplication algorithm. Lean proves inclusion in every supplied interval. The largest verified explicit output in this series has **16,384 numerical intervals**.

| Order | Output intervals | Julia `A * B` (s) | Julia certificate (s) | Build (s) | Independent replay (s) |
|---:|---:|---:|---:|---:|---:|
| 64 | 4,096 | 0.0058 | 0.0669 | 17.95 | 16.48 |
| 128 | 16,384 | 0.2978 | 0.2844 | 80.13 | 70.33 |

At order 128 the certificate occupied 5,406,668 bytes, build RSS peaked at 1.90 GiB and the Lean profiler attributed 65.0 s to type checking. Independently timing the full external `A * B` at order 1,024 gave 1.18 s. Eight sampled structured intervals fit in its corresponding output intervals. [Full external product timings](../benchmark/interval-reference.tsv)

The generic order-16 process exceeded a 3,200 MiB RSS cap. For the termwise numerical reference at order 128, the packed producer wrote 5,406,664 bytes in 0.220 s after computing the reference in 0.135 s. The source check exceeded a 70 s wall limit. For exact **point** inputs, the radix checker proved an order-16 signed integer product in 3.47 s. At order 32 the earlier array certificate reached the 2,400 MiB memory limit. Switching to separate bounded-row proofs at this size verified the same point product in 5.15 s (31,427 bytes), with independent replay in 5.75 s. At order 64 the row checker took 24.10 s (107,453 bytes) and replay took 7.82 s. Point equality has different hypotheses from positive-width interval multiplication. [Measured failures and point baseline](../benchmark/dense-times.tsv)

### Enclosure quality and choice of centers

For the width study, centers are uniform on $[-1,1)$ and radii are uniform on $[w/2,3w/2)$, with $w=10^{-6},10^{-2},1$. Each row below reports the largest ratio of structured width to the width of a natural interval dot product in eight deterministic sample positions at order 64. The Lean theorem still covers every position. [All 4-, 6-, 8-, 12- and 16-bit tests, including global, row, column and block scaling](../benchmark/center-quality.tsv)

| Center or residual estimate | Narrow | Medium | Wide |
|---|---:|---:|---:|
| Exact midpoint | 1.000001 | 1.011 | 1.206 |
| Zero center | 274,740 | 28.480 | 1.382 |
| 8-bit center, $16\times16$ blocks | 4,017 | 1.420 | 1.213 |
| 16-bit center, $16\times16$ blocks | 9.053 | 1.011 | 1.206 |
| Midpoint, residual bound in blocks of 4 | 1.332 | 1.346 | 1.518 |
| Midpoint, residual bound in blocks of 16 | 1.495 | 1.510 | 1.778 |

For midpoint $m$ and half-width $r$, changing the center to $c$ requires radius $r+|c-m|$. With the other factor's center $d$ and radius $v$ fixed, the scalar perturbation radius is $v|c|+(v+|d|)(r+|c-m|)$. By the triangle inequality this is at least $v|m|+(v+|d|)r$. Applying the same argument to the other factor proves that exact midpoints minimize this particular radius formula. Quantization remains available when another calculation needs low-bit centers.

The residual experiment used the smaller of $\lVert p\rVert_1\lVert q\rVert_\infty$ and $\lVert p\rVert_\infty\lVert q\rVert_1$ in each inner-index block for each of the three nonnegative products. The Lean lemma `block_dot_le` proves this bound by summing the termwise inequalities. Block size one recovers the entrywise residual. Larger blocks increased widths on these inputs, while the structured proof already leaves the residual unevaluated. This experiment is a Julia diagnostic. The default theorem uses the original residual formula.

### Capacity on 16 GB and 32 GB machines

With concrete binary64 input matrices, the largest tested structured order is **10,000**. Between orders 2,048, 4,096 and 10,000 the observed Julia peak grew by 59.5 and 39.8 bytes per additional matrix cell, respectively. Extrapolating both slopes from the measured 10,000 peak, and reserving 25% of physical RAM for the OS and other work, gives the following **memory planning ranges**. GB here is decimal. The two factors and their decoded numerical data still have quadratic size.

| Installed RAM | Estimated structured order | Explicit numerical output |
|---|---:|---|
| 16 GB | about 14,800–16,700 | Verified through 128, with an 80.13 s build for the submitted Julia product. |
| 32 GB | about 20,500–24,100 | Same measured evidence. Extra RAM alone gives no measured wall-time improvement. |

The estimates assume sequential row-group compilation, comparable data widths, sufficient disk throughput, and the same Julia allocation pattern. Allow roughly $80n^2$ bytes for the two source payloads and their compiled copies together. Wider rational grids, independent downstream evaluation of every output endpoint, and concurrent Julia/Lean processes change the resource requirements. Memory measurements for the structured theorem do not predict a maximum order for a separately supplied $C$.

### Reproduction

The historical reference runs use the [optional IntervalArithmetic.jl environment](product-benchmarks.md#reproduce-the-run). Instantiate it before running any of the reference commands below.

Measurements used Ubuntu 26.04 LTS, an AMD Ryzen 7 H 255, Julia 1.10.14, IntervalArithmetic.jl 1.0.14, Lean 4.33.1 and the pinned Mathlib. Each process used one logical CPU, one Julia thread, one BLAS thread and one Lean worker. Candidate and certificate generation times exclude a small warm-up. Peak Julia RSS covers the producer process, including the sampled quality diagnostic. The runner uses fresh output directories, GNU time and Linux process statistics. Each limit applies per stage and per module.

```sh
lake build
taskset -c 2 python3 benchmark/dense_replay.py /tmp/mid --memory-mib 2020
taskset -c 2 python3 benchmark/dense_replay.py /tmp/large --orders 2048 4096 10000 --regimes medium --memory-mib 5400
taskset -c 2 python3 benchmark/dense_replay.py /tmp/explicit --method packed --orders 4 8 16 32 64 128 --regimes medium --timeout 70 --memory-mib 2400
taskset -c 2 python3 benchmark/dense_replay.py /tmp/generic --method dense --orders 4 8 16 --regimes medium --timeout 50 --memory-mib 3200
taskset -c 2 python3 benchmark/dense_replay.py /tmp/points --method radix --orders 16 32 64 --regimes medium --timeout 65 --memory-mib 2400
julia --project=benchmark benchmark/center_quality.jl
julia --project=benchmark benchmark/interval_reference.jl 32 64 128 256 512 1024
python3 benchmark/dense_replay.py /tmp/ia --method ia-packed --orders 64 128 --regimes medium --timeout 175 --memory-mib 2800
```

## Certifying the intervals returned by a dense Julia product

Let $A,B$ be the supplied interval matrices and let $C$ contain the endpoints returned by `C = A * B`. The exported theorem is

$$
  \forall X\in A,\;\forall Y\in B,\;\forall i,j,\qquad
  C^-_{ij}\leq (XY)_{ij}\leq C^+_{ij}.
$$

The alternative `write_separable_product` certificate uses a dyadic grid for its witnesses. For an interval with integer grid endpoints $[l,h]$, set

$$
m=l+h,\qquad d=|h|-|l|,\qquad e=|l|+|h|,\qquad r=h-l .
$$

Apply these four functions entrywise to the outward-rounded inputs. Julia proposes the integer matrices

$$
P=m(A)m(B),\qquad Q=d(A)d(B),\qquad
S=e(A)r(B),\qquad T=r(A)e(B).
$$

Here juxtaposition denotes ordinary matrix multiplication. If $D$ is the product of the two input grid denominators, Lean proves that every product entry lies between the corresponding entries of $(P+Q-S-T)/(4D)$ and $(P+Q+S+T)/(4D)$. It checks both inequalities against the inward-rounded $C$. Exact rational corrections recover the caller’s original input and output endpoints in the final theorem. [Four-product inequality](../Intval2Lean/SeparableProduct.lean) · [Packed checks](../Intval2Lean/PackedSeparable.lean) · [Exact endpoint reconstruction](../Intval2Lean/DirectedGrid.lean)

```julia
using IntervalArithmetic, Intval2Lean

A = [interval(-0.5, 0.25) interval(0.125, 0.5)]
B = reshape([interval(1, 2), interval(0.5, 1)], 2, 1)
C = A * B
mktempdir() do dir
    channels = joinpath(dir, "channels")
    write_product_channels(channels, A, B, C; bits=14)
    files = write_separable_product(joinpath(dir, "proof"), A, B, C; bits=14, channels)
    verify(files)
end
```

### Checking several inner coefficients in one integer multiplication

`write_convolution_product(directory, A, B, C)` uses the same four-product bound. For a block of $K$ inner indices and an integer radix $q$, the generator packs the left coefficients in forward order and the right coefficients in reverse order within each column. For example, when $K=2$ one left word and two right columns are

$$
U=x_0+x_1q,\qquad
V=y_{10}+y_{00}q+y_{11}q^2+y_{01}q^3.
$$

The coefficients of $q$ and $q^3$ in their formal product are $x_0y_{00}+x_1y_{10}$ and $x_0y_{01}+x_1y_{11}$. Across all blocks, the middle coefficient for column $j$ is the exact dot product for that column. Coefficients can have either sign. Lean verifies a bound $H$ for their absolute values and checks $2H<q$. Adding $H$ to every coefficient makes each a valid base-$q$ digit. Shifts and a mask then select all column results at once. The right factor’s packed blocks are shared across all output rows. The public conclusion still refers to the exact input and output endpoints. [Convolution identity](../Intval2Lean/SignedConvolution.lean) · [Selection of output digits](../Intval2Lean/ConvolutionMask.lean)

```julia
# Use the same 1×2 and 2×1 inputs defined above.
mktempdir() do dir
    files = product_proof(A, B, C; name="DenseProduct", directory=joinpath(dir, "proof"),
                          bits=14, block_size=2)
    verify(ProductFiles(files.directory; name="DenseProduct", family=:product))
end
```

For a supplied `C` with directory output, the default `backend=:auto` switches to exact packed interval products if the internally generated four-product bound does not fit in $C$ or the dyadic or binary64 integer grid is insufficient. For example, $[-1,1]\cdot[-1,1]=[-1,1]$, while the four-product bound gives $[-2,2]$. Both backends check the same submitted $C$. Use `backend=:convolution` to require this specific method. Passing `channels=...` likewise requires the supplied channel witnesses to pass.

For directory output the default convolution block size is the greatest common divisor of four and the inner dimension. For the single-file `backend=:convolution` it is the greatest common divisor of eight and the inner dimension. A custom block size must divide the inner dimension. Verification cost depends on the number of blocks and the bit lengths of their packed integers.

In the historical seeded order-10,000 case, the dense Julia product took **126.07 s**. The output file stores 100,000,000 pairs of binary64 endpoints (1.60 GB). Preparing four candidate integer products and checking their two margins numerically took **191.53 s**. All entries passed this numerical comparison. Kernel verification of the supplied output is measured separately. The input seed, interval width and operation agree with the order-10,000 formula benchmark above.

The [Julia example](../examples/random-dense-product.jl) now uses the standard-library environment. It samples two dense matrices, proposes new bounds with the shared four-product method and calls `verify` with a persistent checkpoint. The historical times above refer to the separate IntervalArithmetic.jl calculation. Run it on Linux with a fresh output directory. The first argument sets the matrix order.

```sh
julia --project=. examples/random-dense-product.jl 32 run-32
julia --project=. examples/random-dense-product.jl 10000 run-10000
```

For the measured benchmark, the following commands use the optional environment and save the original Julia inputs and output so that you can compare every endpoint after serialization, reuse the numerical witnesses or verify a rectangular selection at full inner dimension. Use new output paths.

```sh
julia --project=benchmark benchmark/explicit_dense.jl generate run 10000
julia --project=benchmark benchmark/explicit_dense.jl channels run 10000 channels
julia --project=benchmark benchmark/explicit_dense.jl verify-panel run 10000 9831 1 123 8 panel
julia --project=benchmark benchmark/explicit_dense.jl prepare-full run 10000 channels certificate
python3 benchmark/audit_convolution.py certificate run --shape 10000 10000 10000 --channels channels --transforms
python3 benchmark/check_bundle.py certificate checkpoints --build-only --native-word --memory-mib 11264
```

The readback command decodes the certificate and compares both endpoints at every position with the saved Julia arrays. For an order-$n$ square product this compares $6n^2$ rational endpoint values across $A$, $B$ and $C$. The Lean build checks the four integer products, the two enclosure inequalities at every position and the transfer to the original endpoints. A client with the compiled certificate on its Lean search path can apply the resulting theorem to any two real matrices satisfying the input bounds.

```lean
import Intval2LeanCase_NumericalProduct
open Intval2Lean Intval2Lean.Generated.Case_NumericalProduct

example (X Y : Matrix (Fin 10000) (Fin 10000) ℝ)
    (hX : Encloses inputA X) (hY : Encloses inputB Y) (i j : Fin 10000) :
    ((output i j).lo : ℝ) ≤ (X * Y) i j ∧
    (X * Y) i j ≤ ((output i j).hi : ℝ) :=
  result ⟨X, hX⟩ ⟨Y, hY⟩ i j
```

### Resume a kernel check

On Linux with Python 3.11 or later, pass a separate checkpoint directory to Julia. The first call compiles the bundle and checks the type and axiom dependencies of its public theorem. The second resumes from the saved objects and requires independent kernel replay of every module.

```julia
files = ProductFiles("certificate"; name="NumericalProduct", family=:product)
verify(files; checkpoint="checkpoints", native_word=true)
verify(files; checkpoint="checkpoints", native_word=true, replay=true)
```

Julia accepts the runner limits as keyword arguments, for example `jobs=1`, `memory_mib=6144`, `cpu_hours=4` and `timeout=600` seconds per stage. An incomplete run raises an error and preserves the checkpoint. Start with a new local checkpoint when verifying a bundle from another source. A resumed run reuses its own records of completed checks. With `native_word=true`, use the same option when resuming so the compiler plugin fingerprint matches.

The same runner is also available from the repository root.

```sh
lake build
python3 benchmark/check_bundle.py certificate checkpoints --native-word
```

Packed modules set Lean’s per-declaration `maxHeartbeats` limit to 4,000,000. In the order-10,000 certificate, the default limit of 200,000 stopped the elaboration of output row 1,245. Both Julia and the checkpoint runner apply the higher limit to existing bundles as well. To reproduce a source check directly with Lean, pass `-DmaxHeartbeats=4000000`. Independent kernel replay and the runner’s CPU, wall-time and memory limits are separate from this setting.

The runner compiles each module and replays its proof with `leanchecker`. The optional `--native-word` flag compiles the package’s binary-word reader with the system C compiler. This speeds up reading certificate data during elaboration. The independent replay uses the ordinary kernel. The runner imports the saved final module in a separate Lean file and audits the fully qualified theorem. Use `--root-module Intval2LeanCase_MyProduct --expect-family product` to require the intended final case and its full matrix-product statement. Its axiom report is saved in the audit log.

Add `--build-only` to finish source compilation and the final axiom audit first. A second run without this flag replays the existing objects independently. For a pilot, add `--stop-after 3` to process up to three additional modules in the selected stage. Each checkpoint records hashes of the generated source, sidecars, imported modules, their local theorem sources and the compiled artifact. A change to an input invalidates the affected module and its dependents. Progress and cumulative worker CPU time appear in `checkpoints/status.json`. Set `--jobs`, `--memory-mib`, `--cpu-hours`, `--disk-gib` and `--timeout` to choose worker count, aggregate worker RSS, total worker CPU time, combined bundle and checkpoint size, and the wall-time limit per stage. Use `--wall-hours` for a per-invocation wall-time limit and `--reserve-mib` to keep memory available for other processes. On normal exit or interruption the runner charges the CPU time measured by Linux. If the runner is killed before it can record a worker’s final usage, the next invocation charges that worker’s outstanding CPU reservation. A complete source build reports `"status": "built"`. A completed independent replay reports `"status": "verified"`.
