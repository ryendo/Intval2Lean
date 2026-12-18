# Kernel checking of submitted dense products

[All measurements and ranges](../benchmark/results/kernel3/tables.md) · [Raw samples and hashes](../benchmark/results/kernel3/study.json) · [Earlier study](kernel-products.md)

For interval matrices $A,B,C$ of shapes $m\times n,n\times p,m\times p$, the public result states

$$
\forall X\in A,\quad \forall Y\in B,\quad
\forall i,j,\quad C^-_{ij}\le (XY)_{ij}\le C^+_{ij}.
$$

Each family ranges over **all real matrices** in the corresponding box. Each test here uses $mp$ concrete pairs of output endpoints supplied before generation. In particular, the order-1,024 result checks 1,048,576 separate numerical intervals. An enclosure defined by a formula with unevaluated matrix products has a different verification cost and is excluded from this study.

## Choosing the proof

```julia
using Intval2Lean
p = product_proof(A,B,C)
verify(p)
q = product_proof(A,B,C; backend=:adaptive, grids=(10,14,18,20,22))
r = product_proof(A,B,C; backend=:convolution, bits=14, block_size=8,
                  arithmetic=:residue, rows_per_check=32, balanced=true)
```

These are single-file APIs. To check the binding against a separate literal claim, use `verify(p; expected=(A,B,C))`. This additional comparison can be expensive. For repeated checks `verify([p,q,r])` shares imports. Use distinct namespaces when combining sources manually.

* `:auto` keeps the panel and exact point paths. For a dense product reaching the interval fallback, it tries `:residue` at square orders 32, 64, 128, 256, 512 and 1,024 when all endpoints are dyadic, at least one input lower endpoint is negative and the largest denominator has 48 through 80 bits. It uses 14 fractional bits and $K=8$. Failure to find a grid witness selects `:structural` on the original boxes. Cases outside this rule retain the previous selection.
* `:adaptive` tries the listed grids in order. Exhaustion of the sufficient tests selects the same exact fallback. Invalid arguments propagate. A forced `:convolution` raises `ProofWitnessUnavailable` if its witness does not fit. The previous default arithmetic on that forced path is `:kernel`. The directory API retains its streamed implementation.
* The new arithmetic choices are `:fused` for signed evaluation, `:residue` for natural evaluation, and `:zero_channel` for natural evaluation with a proved zero test. They accept `balanced=false` to use ordinary numerals. The block size must divide the inner dimension. The default number of rows per decision is 32 through $n=128$, 16 through $n=512$, and 8 above it. These choices trade off memory and repeated work.
* At order 512, forcing `block_size=16, arithmetic=:residue` reduced the paired type-checking median from 18.6 to 14.0 s and replay from 24.05 to 19.16 s. The source grew by 736,484 bytes and peak build RSS by 27 MiB. We retain the smaller $K=8$ automatic source, tested across all six orders. The two order-1,024 trials with $K=16$ gave medians of 140.23 s to build and 91.08 s to replay. They ran on a different logical CPU from the extended series, so we report no paired ratio.

## Derivation and formal interface

### From intervals to integers

Round the inputs outward on grids with positive denominators $D_A,D_B$. Round the requested output inward on the grid with denominator $D_A D_B$. For integer endpoints $l\le h$ use the transforms

$$
m=l+h,\qquad d=|h|-|l|,\qquad e=|l|+|h|,\qquad r=h-l.
$$

Apply them entrywise to the two rounded integer matrices $U,V$. Write $P=m(U)m(V)$, $Q=d(U)d(V)$, $S=e(U)r(V)$ and $T=r(U)e(V)$. For the integer output bounds $L,R$, it suffices to check

$$
4L\le P+Q-S-T,\qquad P+Q+S+T\le 4R
$$

entrywise. The existing [four-product theorem](../Intval2Lean/SeparableProduct.lean) proves sufficiency. [DirectedGrid.enclosed](../Intval2Lean/DirectedGrid.lean) restricts the input families and extends the coarse target by the exact rational endpoint differences. This restores precisely the submitted $A,B,C$. The rounded matrices serve only as intermediate witnesses.

The sufficient condition has a real limitation. For two copies of $[-1,1]$ the four-product enclosure is $[-2,2]$ while the exact product is $[-1,1]$. No increase of grid precision fixes this gap. The sharp zero-crossing control uses the exact fallback. In the medium order-128 example the 13-bit grid fails first at $(69,42)$ and 14 bits succeed. Grid selection takes place in Julia before proof emission. A successful Julia test alone proves nothing.

### A whole row from a shared bank

Fix one channel and one left row. Write $n=GK$, $q=2^w$ and number positions from zero. For each block $g$, form

$$
X_g=\sum_{a=0}^{K-1} x_{gK+a}q^a,\qquad
Y_g=\sum_{j=0}^{p-1}\sum_{a=0}^{K-1}y_{gK+a,j}q^{Kj+K-1-a}.
$$

At position $Kj+K-1$ in the formal product $\sum_g X_gY_g$ the only contributing pairs have equal within-block indices. Indeed their difference lies strictly between $-K$ and $K$ and is divisible by $K$. The coefficient is the required dot product. This packs the block index within a column and the column index into different parts of one exponent.

Let $\alpha,\beta$ bound the absolute channel coefficients. Choose $H\ge n\alpha\beta$, require $2H<q$ and put $S_t=\sum_{a<t}q^a$. Every formal coefficient has magnitude at most $H$. Adding $H S_{pK+K-1}$ removes negative digits without carries. The last selected position is $pK-1$, so reducing modulo $M=q^{pK}$ preserves all selected positions. For a left bias $\alpha$ with sufficient digit room, compute

$$
Z=\sum_g (X_g+\alpha S_K)(Y_g\bmod M),\qquad
c=\left(H S_{pK+K-1}-\alpha S_K\sum_g Y_g\right)\bmod M.
$$

Then $Z+c$ is congruent to the desired shifted convolution modulo $M$. The correction $c$ depends only on the channel and right bank. A right shift of $w(K-1)$ bits, a mask selecting the low $w$ bits of each $wK$-bit field, and subtraction of the packed bias $H$ give the exact signed channel row. The [existing identification theorems](../Intval2Lean/ConvolutionKernel.lean) handle both evaluation orders. The new implementation derives the bank, its residues and its correction from endpoint words in Lean. It removes the need to serialize four claimed channel results, four biased input scores and their equality proofs per row.

The [new Lean declarations](../Intval2Lean/Fused.lean) separate three obligations.

1. `Fused.source_eq` proves the bias makes the entire left score nonnegative using each coefficient bound. Conversion to a natural number preserves the signed expression exactly.
2. `Fused.value_eq` proves that either evaluator returns the base-$q^K$ packing of the mathematical channel entries, for every admissible layout, row and channel. In the natural case `Fused.residues` constructs the correction and the bank with the required proofs. The selection identity is deterministic.
3. `Fused.restore` uses a successful Boolean check and the radix equality to construct an ordinary `ConvolutionEnclosure.Row`. Both endpoint words must fit the layout. Two [guarded packed comparisons](../Intval2Lean/PackedSeparable.lean) check all columns of both inequalities. `Fused.collect` turns a single `List.all` proof into a length-indexed list of witnesses, in order. The final real theorem still uses `ConvolutionEnclosure.enclosed`.

For a vanishing channel a smaller proof is possible. If a signed packed score is zero and every coefficient has magnitude strictly less than the radix, reduction modulo the radix forces the lowest coefficient to be zero. Divide by the radix and repeat. [ZeroChannel.zero_sound](../Intval2Lean/ZeroChannel.lean) applies signed packing uniqueness with the checked bound $2c_{\rm row}<q$. `product_eq` proves a whole product row vanishes when the left channel vanishes or every corresponding right block does. `check_eq` proves equality with the ordinary check. Point inputs exactly represented on the grid have $d=r=0$, leaving only $P$. For rounded point inputs the zero checks can fail safely.

### Bit costs and term construction

The core uses at most $4mG$ block multiplications and $2m$ packed comparisons. Left blocks occupy at most $wK$ bits, right residues at most $wpK$. The natural sum takes at most $wK(p+1)+\lceil\log_2 G\rceil$ bits before correction. The nominal convolution length is $w(pK+K-1)$ bits. With $M_{\rm mul}(u,v)$ the cost of unequal-length multiplication, the product work is bounded by

$$
O\left(\frac{4mn}{K} M_{\rm mul}(wK,wpK)\right).
$$

The additions alone can touch $O(mnpw)$ bits. Repeated shifts of the left row also cost up to $O(mwn^2/K)$ bit operations. This estimate excludes data decoding, guard construction, mask expansion, elaboration and repeated reductions across declarations. At $n=1,024$, $K=8$ and $w=48$ there are at most 524,288 such products with widths 384 and 393,216 bits. A quadratic number of integer multiplications does **not** establish subcubic bit complexity.

The producer rounds the required field width up to a nibble boundary, checks digit room and reserves the top comparison bit. The final stride is $wK$. Shorter output words are expanded by shared shifts and masks before the checked comparison. [HexWord.lean](../Intval2Lean/HexWord.lean) splits long literals in half, parses leaves of at most 512 hex digits and combines halves by shifts. It constructs one ordinary natural literal. A leading sentinel preserves zeros and rejects separators. The balanced traversal copies $O(L\log L)$ bits for a word of length $L$ with bounded leaf size. A growing-prefix reader can copy $O(L^2)$ bits. Parsing the token itself and validating the large gap strings still cost time.

The elaborator determines the literals that occur in the proposition. It has no authority to prove inclusion. An erroneous encoder could instead produce a true statement about different inputs. The independent checks below address that distinction.

## What the measurements changed

All speedups use ratios of medians from the same group. The [tables](../benchmark/results/kernel3/tables.md) report ranges, source and object sizes, both RSS peaks and profiler counters for the individual choices.

* **First profile.** At the starting revision `fa48ded` the order-128 automatic path was already a convolution. Its new baseline measured 25.040 s to build, with 11.7 s of elaboration, 4.96 s of interpretation, 3.81 s of type checking and 0.65 s of object serialization. The final path took 4.443 s, with 0.45, 1.08, 1.55 and 0.078 s respectively. Independent replay fell from 8.933 to 6.482 s. The import-only controls took 5.281 and 5.248 s to replay. Subtracting them gives a rough 3.653 versus 1.234 s. Scheduling noise even makes the corresponding order-8 estimate slightly negative. The raw measurements are primary.
* **Proof construction.** [Count.lean](../benchmark/kernel3/Count.lean) follows references from `result` within the generated module, using Lean expression sets. At 128, reachable declarations fell from 3,179 to 96, theorems from 2,437 to 64, and distinct nodes in theorem bodies from 47,391 to 1,244. The outer proof alone had 64 nodes in both cases. One large integer counts as one literal, regardless of bit length. The generated object fell from 8,839,240 to 3,030,696 bytes.
* **Arithmetic.** At order 128 in `arithmetic`, balanced signed evaluation used 2.98 s of type checking and natural evaluation 1.63 s. The natural variants with $K=4,8,16$ took 2.28, 1.63 and 1.66 s. Their right operands have 22,528, 45,056 and 90,112 bits respectively. Grouping all 128 rows into one decision with ordinary literals pushed peak build RSS to 2,100 MiB, versus 1,861 MiB for 16 rows, for similar type-checking medians (1.64 and 1.65 s).
* **Second profile.** Omitting supplied products still left large numeral elaboration costs. In `ordinaryLarge` the ordinary reader took 28.97 s at order 256 and timed out at 512 and 1,024. These were single screening attempts. At 128 the balanced signed and ordinary signed builds in `arithmetic` took 6.12 and 8.19 s. Signed type checking actually increased from 2.77 to 2.98 s. Reading words faster primarily helps the frontend.
* **Direct proofs and reflection.** In `arithmetic` the previous per-row proof supplying intermediate integers at 128 built in 25.36 s and replayed in 9.58 s. The fused row checker took 4.79 and 7.62 s in that group. Both use kernel decisions for closed arithmetic. Two further controls use the same sharp order-8 wide boxes. In `explicit`, direct application of `enclosed_mul` to 512 supplied term witnesses took 8.17 s to build and 9.50 s to replay, versus 1.66 and 5.12 s for the adaptive checker. In `conditions`, a literal entrywise proof computing the four corners inside Lean took 7.63 and 10.86 s versus 2.43 and 7.38 s. No proof search is timed as a proxy for kernel arithmetic.
* **Tight bounds.** The narrow example accepted 18 fractional bits. It built in 2.01 s versus 3.92 s for the starting planner. On the crossing example exact fallback replay increased from 6.80 to 7.59 s. On point data at 128 the zero check reduced the type-checking median from 1.38 to 1.06 s but replay rose from 6.67 to 7.23 s. This option remains explicit.
* **Batching.** Three fresh processes for the new 32, 64 and 128 products used 11.19 s of build time and 20.63 s of replay per round at the median. Sharing the imports in a single module reduced those times to 7.28 and 9.67 s. Type checking changed from 2.90 to 2.70 s. The script changes only the enclosing namespaces and deduplicates identical imports. All three results undergo individual axiom checks. Separate experiments can run concurrently on distinct cores with separate module directories. Within a pair both versions run sequentially.
* **Scale.** Old automatic builds at 256, 512 and 1,024 exceeded the 90 s limit twice. At 256 we also forced the previous convolution with a 250 s limit. The alternating medians fell from 93.53 to 10.92 s to build and from 15.27 to 9.56 s to replay. At 1,024 both automatic builds exceeded the common limit. The new source passed three extended runs. Type checking (110 s) and interpretation (42.6 s) now dominate. The source is 140,157,468 bytes and peak build RSS reached 3,474 MiB. We stopped at 1,024. Multiplying the number of cells by four again would put the next single-file experiment at risk of exceeding the extended memory budget. No performance result is claimed at 2,048.

Generation and disk writes were also timed independently. At 128 automatic generation took 115.4 and 101.7 ms, including planning and in-memory serialization. For the separate forced-path profile, grid preparation and candidate products took 2.49 and 2.46 ms. Packing and emitting the coarse proof took 29.10 and 17.68 ms. The script checks byte equality with the files used for verification. Generation and frontend work are excluded from independent replay.

## Other approaches considered

The following are design conclusions. No timings are assigned to unimplemented algorithms.

| Approach | Exact obligation and reason for the decision |
|---|---|
| One deterministic vector or several random vectors | A nonzero error matrix may annihilate the chosen vectors. A radix vector with a proven digit bound is injective on the admissible row differences. Reversal within each block also lets the kernel multiply several inner coordinates at once. |
| Several small primes and CRT | Equality modulo the product determines a signed residual bounded by $D$ when the product exceeds $2D$. Each modulus needs a proof of the corresponding product and enough combined bits. Inequalities still require ordering or bounded slack. A power of two suffices for the selected coefficients here. |
| Strassen recursion or full multidimensional packing | Seven half-size products save one block product per split, with extra additions, signed range growth and a new assembly proof. Packing another output axis needs separation of unwanted coefficients. Larger words already increased some costs in the block sweep. Neither design was benchmarked. |
| Rank, sparsity and symmetry | Exact factorizations need verification against both submitted factors. General products of symmetric matrices need not be symmetric. The zero-channel theorem handles one exploitable degeneracy without relying on an external flag. Existing sparse and tiled paths remain available. |
| Midpoint and radius, mixed grids | A different sufficient bound may fail for a sharp target. The existing geometric [center-radius formula](dense-products.md#derivation) is a separate structured result. Per-panel denominator outliers are handled by the existing planner. Mixing scales within a dot product would require proving all weights and carries. This study retries whole grids. |

## Reproduction and checks

Run from the repository root on Linux with Python 3.11 or newer, the pinned Lean and mathlib, Julia 1.10.14 and a full checkout containing `fa48dedc95b931010f06307a9d3058742c3de8ba`. Use a fresh scratch directory on one filesystem and allow several GiB of storage. Replace logical CPU 3 with an available one. The benchmark project pins the optional interval package for regenerating the large fixtures.

```sh
export JULIA_LOAD_PATH='@:@stdlib' JULIA_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1 LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
julia --project=. -e 'using Pkg; Pkg.instantiate()'
julia --project=benchmark -e 'using Pkg; Pkg.instantiate()'
lake build Intval2Lean
work=$(mktemp -d)
lake env taskset -c 3 python3 benchmark/kernel3/study.py "$work" all
python3 benchmark/kernel3/report.py --compare-preparation "$work"
python3 benchmark/kernel3/report.py --collect "$work" --out "$work/report"
```

For a shorter comparison replace `all` with `prepare main`. Generation, exact endpoint readback and the small paired experiments then run without the larger Lean jobs. Individual groups can resume from the same files. Run `batch.py` and `check.py` under the same `lake env taskset` after the named groups if staging manually. The complete collector expects all groups. The preparation comparison also works immediately after the shorter run. Read the frozen report offline and run the regressions with

```sh
python3 benchmark/kernel3/report.py
python3 benchmark/kernel3/test_report.py
python3 benchmark/kernel2/test_study.py
julia --project=. test/runtests.jl
julia --project=benchmark test/intervalarithmetic.jl
julia --project=benchmark benchmark/quality.jl "$work/quality" --verify
julia --project="$work/base" "$work/base/benchmark/features.jl" "$work/before"
julia --project=. benchmark/regression.jl "$work/after" "$work/before"
```

### Reading the records

The [study driver](../benchmark/kernel3/study.py) names each file by method, order and input family. For example `balancedk8b14r32-128-ia` uses natural residues, the balanced reader, eight coefficients per block, 14 fractional bits and 32 rows per check. `signed` and `residue` use ordinary numerals. `direct` forces the previous single-file convolution. `old` and `new` use the two automatic planners. Forced files identified as automatic results must have matching SHA-256 digests. The previous generator comes from a Git archive. Its Lean imports are unchanged in this revision. The old and new sources use the same prebuilt dependency tree.

A second preparation in an empty directory matched all 78 cases, including eight unavailable witnesses and 70 byte-identical sources. The medium mixed-sign examples use one fixed binary64 product per order. Orders 8 through 128 reuse the [earlier frozen endpoints](../benchmark/results/kernel2/fixtures). The larger orders use the same seeded generator, IntervalArithmetic 1.0.14 in fast mode and one BLAS thread. [Additional controls](../benchmark/kernel3/fixtures.py) have exact dyadic endpoints with widths $2^{-18}$, $12/16$, both signs across zero or zero width. Their targets sum the exact four-corner extrema. Compare the per-file digests with the archive before comparing machines. Different platform results can change the numerical problem.

Each generator warms up once, runs three times, checks deterministic source bytes and times file writes separately. The split profile bypasses planner overhead. The producer high-water mark can include earlier cases. [The runner](../benchmark/kernel3/run.py) launches fresh processes with one Lean worker, reversing the case list on even trials. Lake environment setup and the initial dependency build are outside the timer. Wall time includes process startup. CPU time and peak RSS come from `wait4`, with additional Linux RSS sampling for the limit. Peak memory is per process. There is no per-phase heap attribution. Lean’s profiler reports overlapping cumulative counters, including type checking with reduction. Independent `leanchecker Case` replays the generated module with its imports already compiled. It does not rebuild mathlib. Separate groups ran concurrently at low priority on distinct logical CPUs. Load, frequency and cache effects are visible in the ranges.

The `development` records retain an initial prototype with missing implicit arguments and its concurrent controls. Two early zero-channel runs hit a noncomputable-definition error. Their corrected runs are trials 2–4. These failed attempts contribute no successful timings. The raw files also retain ineligible grids, resource limits and measurements from the ordinary-reader screening. The isolated Julia phase probe originally timed out hashing a string repeatedly. It now compares bytes directly outside the timer and hashes a stream once.

### What is checked

1. [audit.py](../benchmark/kernel3/audit.py) decodes the submitted words, including reversed right blocks, compact output shifts, masks and all endpoint gaps. Exact cross products against each binary64 rational check $6n^2$ endpoints. This is a separate data audit. A digest identifies the files.
2. [Literals.lean](../benchmark/kernel3/Literals.lean) inspects the generated objects for the six new automatic orders. It compares the endpoint words, shift/mask data and all three gap strings with an independently assembled binary stream. At 1,024 it compared 4,372 natural literals and the three strings. The reference stream supplies no mathematical premise.
3. [binding.py](../benchmark/kernel3/binding.py) proves that the four order-8 wide results transport to the same independent literal proposition and replays these proofs. [Rectangular transfer tests](../test/kernel_products.jl) prove both directions for all supported arithmetic variants in the fixture. The registry regression checks 178 theorem types in both directions on 102 examples covering 92 operation IDs. The large data audits are separate from these formal type comparisons.
4. [Audit.lean](../benchmark/kernel3/Audit.lean) checks the general declarations. Successful generated results reported only `propext`, `Classical.choice` and `Quot.sound`. [check.py](../benchmark/kernel3/check.py) replays the new modules and their main product dependencies. [Negative tests](../test/fused.jl) change a submitted bound, overflow a packed word, change the external expected output and corrupt a numeral. They require rejection. Ordinary kernel checking and the public mathematical conclusion are unchanged.
