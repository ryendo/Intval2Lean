# Kernel checking for explicit interval products at `fa48ded`

This page describes the earlier study. See [Fused convolution](fused-products.md) for the current planner, new theorems and a repeated comparison using this revision as the baseline.

[Measurements](../benchmark/results/kernel2/tables.md) · [Samples, profiles, versions and hashes](../benchmark/results/kernel2/study.json) · [Frozen binary64 files](../benchmark/results/kernel2/fixtures) · [Numerical comparison and earlier study](product-benchmarks.md)

For $m\times n$ and $n\times p$ interval matrices $A,B$, the producer receives a third matrix $C$ of shape $m\times p$. The public result quantifies over every real matrix in each input box and proves entrywise membership of the product in $C$. Julia, the interval library and BLAS supply candidates. A wrong candidate can fail during generation or during kernel checking. The generated Lean proofs and the independent replay use the ordinary Lean kernel.

## Which work changes?

The explicit term certificate stores $mnp$ interval witnesses. The original packed proof uses $O(mn+np+mp)$ endpoint fields at fixed precision, with wider digits as the contraction length and denominator sizes grow. It checks two endpoint scores for a whole row at once. Moving from term witnesses to packed rows changes the mathematical certificate. Replacing a comparison or using a primitive recursor changes the work the kernel does to reduce the same arithmetic. The distinction matters when interpreting the measurements.

| Study | Forced single-file backend | What changes |
|---|---|---|
| A | `:packed` | Signed endpoints, checked right profiles and output scores. |
| B | `:kernel` | Same fields, with primitive list recursion and integer comparisons for the dot product. |
| C | `:biased` | Natural lower offsets and widths for $B,C$, with explicitly supplied signed scores. |
| D | `:hybrid` | C with B's evaluator. |
| Intermediate | `:derived` | D with inferred scores and reflexive proofs for the score identities. |
| H | `:structural` | Derived scores plus lower offsets and widths for $A$. |
| E | `:convolution`, `arithmetic=:signed` | Blocks of consecutive contraction coefficients in the four-product test. |
| F | `:convolution`, `arithmetic=:kernel` | Signed block evaluation by primitive recursion and closed integer comparisons. |
| G | `:convolution`, `arithmetic=:natural_kernel` | Natural residues, a shared modular correction and the specialized recursion. |

The E, F and G rows in the screening table use the directory writer, joined into one Lean module for timing. The `inline8` rows measure F with embedded literals. The implementation also retains the existing `arithmetic=:natural` option for the ordinary natural evaluator.

### Signed rows and natural fields

[PackedInterval.lean](../Intval2Lean/PackedInterval.lean) decodes exact integer endpoints on denominator grids. For $b=2^{w+1}$ it represents a vector by $\sum_j x_j b^j$. One guard bit per field permits a packed maximum. The right profiles contain scores of the endpoints and of their negative parts. For a left interval of fixed sign the extremum splits into two products. When it crosses zero, a lane-wise maximum selects between the two candidates. The two comparisons in `rowOK` check all lower and upper margins.

Lean 4.33.1 defines `Int.ble'`, `Int.blt'` and `Int.beq'` in `Init/Data/Int/Basic.lean`. The `mul_k` in `Init/Data/Int/Linear.lean` operates on linear polynomials. We use `Int.mul`, `Int.add` and `Int.sub` on integers. [PackedKernel.lean](../Intval2Lean/PackedKernel.lean) branches on `Int.ble'` with `Bool.rec` and uses the known signs in the crossing case. `dot_eq` and `check_iff` transfer the result to `dotScores` and `rowOK`. The final `CheckedRow` and `enclosed` theorem are unchanged.

C and D reuse [BulkRows](../Intval2Lean/BulkRows.lean) in the single-file producer. At a given grid scale let $L$ be the unsigned offset of the lower endpoint and $V$ the width. With offset $o$ the two scaled integers are $L-o$ and $L-o+V$. For $s$-bit natural fields, $0\le L,V\le 2^s-1$. Thus $o\le c$ and $2(2^s-1)-o\le c$ imply both endpoint bounds, and $V\ge0$ proves ordering. For $B,C$ masks recover entire natural words and a shared offset correction recovers signed scores. C and D still submit these scores for checking. The intermediate variant and H let Lean compute them and use `rfl` at the constructor. This saves literals and equality decisions but can increase later reduction work. H applies the same width argument to narrow fields of $A$ via `expand_valid`. The guard width is recomputed from the larger caps. These caps bound intermediate integers only. They do not change any entry of $C$.

The signed dot product remains in C, D and H. G performs the contraction itself on natural numbers. Numerical inequalities, field-size checks and the final containment checks still require evidence. The generator keeps `decide +kernel` for these. Reflexivity is used only when the terms really are definitionally equal.

### Convolution and exact grid corrections

For one channel let $q=2^w$ and $K$ divide $n$. In each block the left word stores $x_i$ at position $i$. The right word stores $y_{ij}$ at position $Kj+K-1-i$. The coefficient at position $Kj+K-1$ of the product is $\sum_i x_i y_{ij}$. Guard bounds ensure that extraction after adding the block products recovers the intended signed digits. Each right word is shared across rows. There are $4m(n/K)$ block multiplications for the four channels. Their right operands can occupy $wpK$ bits. Larger blocks reduce the multiplication count while increasing the operand and extraction widths. The compact output writer spreads short output digits with shared masks.

[ConvolutionKernel.lean](../Intval2Lean/ConvolutionKernel.lean) proves both recursors equal to the existing evaluators and calls their identification theorems. For G only the right residue modulo $2^{wpK}$ affects the selected fields. The checked bank provides the correction to the accumulated product. [The block derivation](dense-products.md#checking-several-inner-coefficients-in-one-integer-multiplication) gives the four channels and a worked example.

The auxiliary grid rounds inputs outward and the target inward. The kernel proves the coarse inclusion and then restores the three original boxes with the exact endpoint gaps. The sufficient four-product inequalities can fail even for a true statement. At order 8 the 14-, 20- and 23-bit grids failed on 9, 1 and 1 entries, respectively. At order 16 the 14-bit grid failed on seven entries and the 20-bit grid succeeded. Orders 32, 64 and 128 used 14 bits throughout. A failed grid never contributes a timing for a successful proof. Block length cannot fix a failed bound on the same grid.

## Reading the results

At order 64 the signed baseline took 17.83 s to build and 17.52 s to replay in screening. B took 22.80 and 20.89 s. Specializing the integer comparisons alone gave no reliable advantage. C and D took 13.01 and 11.11 s to build. Their median profiler times for type checking were 6.56 and 4.95 s, compared with 12.3 s for A. The large reduction came from verifying whole words.

D was the fastest exact-grid variant in this order-64 screening run, at a cost of 1,514,552 source bytes. Inferring scores reduced this to 710,117 bytes but increased type checking to 10.3 s. H used 726,884 bytes, took 13.44 s to build and 13.28 s to replay, and cut type checking to 8.23 s. Peak build RSS among these six cases ranged from 1,676 to 1,706 MiB. Lean imports account for much of the memory footprint. Reducing the proof file by half did not halve RSS. H offers smaller files than D while improving both phases over A. Users prioritizing time over source size can force D. These screening measurements use separate fixed cores and include run-to-run load differences. See the [alternating comparison](../benchmark/results/kernel2/tables.md#alternating-comparison) for the same-core comparison with A.

At order 64, inline F took 10.78 s to build and 7.72 s to replay in screening. It used 1,219,870 source bytes and depends on finding a suitable grid. The automatic choice at this revision favored H for its smaller proof and applicability to tight bounds. At orders 8 and 16 even the original signed rows took just 2.15 and 2.83 s to build on the library products. None of the new encodings consistently beat them there.

The [order-128 block sweep](../benchmark/results/kernel2/tables.md#block-size-at-order-128) shows the trade-off. Increasing $K$ from 4 to 128 increases a right operand from 22,528 to 720,896 bits. G built fastest at 16 (15.71 s) and replayed fastest at 4 (7.63 s). At 128, replay exceeded 11 s for all three evaluators. F at 8 used 2,571,373 bytes including sidecars and replayed in 8.72 s. The ordinary signed E at 8 took 8.48 s to replay. The change to block multiplication accounts for the main gain. The data do not establish that the specialized recursion itself is faster.

The single-file writer embeds the gap data as hexadecimal literals. This raises the order-128 F certificate at $K=8$ to 4,577,504 bytes. The planner uses this tested single-file configuration, with a 45,056-bit right operand. The directory measurements do not establish the fastest block size for embedded literals.

In the alternating order-128 comparison on one core, A, H and the automatic inline F took 98.02, 48.40 and 22.78 s to build. Their median independent replay times were 69.83, 41.38 and 8.65 s. The median type-checking counter fell from 80.9 s for A to 3.1 s for inline F. Elaboration still took 10.5 s for inline F. Generation took 180, 173 and 119 ms respectively, including the planner for the last case. H had the smallest source at 2,895,246 bytes. Peak build RSS rose from 1,804 MiB for A to 1,881 MiB for inline F, while replay RSS fell from 1,416 to 1,403 MiB. These are measurements on one input family. The three signed builds ranged from 78.15 to 117.13 s, so the ratios describe the observed medians.

## Choosing a backend at the earlier revision

`product_proof(A,B,C)` retains the existing tiled, panel and point-product paths. For a dense single-file product that reaches the packed interval fallback, `product_plan` considers square orders 32, 64 and 128 with at least one negative input lower endpoint, dyadic data and a maximum denominator bit length from 48 through 80. For 32 and 64 it selects H. At 128 it first tries F with $K=8$ and 14 fractional bits. If the grid, integer budget or four-product bound is insufficient, it uses H on the original boxes. Other packed interval cases keep A. The rule deliberately limits extrapolation from one family of inputs. The block choice is fixed and incurs no timing search during generation.

```julia
using Intval2Lean
p = product_proof(A, B, C; backend=:structural)
verify(p; expected=(A,B,C))
q = product_proof(A, B, C; backend=:convolution, bits=14,
                  block_size=8, arithmetic=:kernel)
verify(q)
```

The second call requires a fitting grid and an inner dimension divisible by eight. A forced convolution raises `ProofWitnessUnavailable` if its sufficient test fails. Specifying a directory keeps the existing streamed planner, with a default block length of `gcd(n,4)`. This avoids inferring a policy for large multi-module jobs from the timing of one module.

## Experimental design

The signed baseline was generated at `cffd9d9233839d7594a9645fd3c2b98070f0229f`. Each order starts from Julia `Xoshiro(0x1a7021)` with the medium-width generator. Each fixture file contains column-major, little-endian binary64 pairs, lower endpoint first. `ia` is the result of library matrix multiplication, `dot` uses scalar interval inner products, and `kv` stores a separate numerical result. The final numerical rerun reproduced the baseline bytes for $A,B$ and both Julia outputs. IA and kv used the same input files. Width totals use exact rational differences of stored endpoints.

The [independent reader](../benchmark/kernel2/readback.py) checks the actual generated fields against the frozen files. It checks literal rational matrices in row order against the column-major fixtures and handles reversed contraction indices, binary sidecars, short output words and both gap formats. [Lean regression tests](../test/kernel_products.jl) check a rectangular mixed-sign fixture against literal boxes and transport the theorem type in both directions. A hash identifies bytes. The Lean proof certifies the proposition expressed by those bytes. For imported claims use `expected=(A,B,C)` to check the binding independently.

The separate CI quality checks at orders 5 and 12 and the compact-output comparison are recorded under `quality` in the JSON. They use one verification per case, with the ordinary Julia verifier and no profiling.

Each Julia generator has one warmup and three timed calls. The single-file timer excludes file output. The alternating and version tables reuse these generation samples because the same Lean files are copied into each experiment. The joined bundle timer includes writing and joining the modules. The direct templates use Python. Each build starts a fresh `lake env lean` with profiling, prebuilt dependencies and an axiom audit. Replay starts a separate `lake env leanchecker` on the resulting object. GNU time records wall time and peak resident memory per stage. The profiler's cumulative elaboration and type-checking counters need not sum to wall time. The explicit study uses a 3,900 MiB per-process RSS cap and 360 seconds per stage, with 60 seconds for `norm_num`. That tactic timed out at order 8. The generic term proof hit the memory cap at order 16, so larger cubic cases were omitted.

Each process used a fixed logical CPU, one Lean worker and one Julia and BLAS thread. Separate studies ran concurrently on different cores. Cache state, frequency and other host work varied. The screening data include the pre-change baseline and the individual CPU assignments. The main large-order comparison reruns the unchanged baseline and automatic source on the same CPU, reversing their order on the second pass. Identical auto and forced sources are checked by SHA-256. No speedup compares a structured midpoint formula to an explicit result.

### Lean version control

The isolated version test compiles the product dependency subset using existing matching Mathlib builds and runs the same generated order-32 files three times per toolchain, without Lake startup on either side. For the pinned 4.33.1 and 4.36.0-rc2 respectively, median build times were 6.13 and 6.10 seconds for A, 4.62 and 4.57 for H and 5.04 and 4.78 for inline F. These small changes on one order do not establish a general compiler gain. The newer test changes Mathlib too. LeanCert's own toolchain and `LeanCertMathlibPin.lean` target the existing Lean and Mathlib pair. This subset experiment does not establish compatibility for the entire library. All production tests and README measurements retain the pins.

## Reproduction

Use Linux, GNU time, Python 3.11 or later and the [Julia and kv setup](product-benchmarks.md#reproduce-the-run). Set `KV_ROOT` to a clean kv checkout and optionally `BOOST_ROOT` to the Boost include directory. Choose an allowed logical CPU. Run from the repository root with several GiB of scratch space for the structured case. The commands below use one core sequentially. They leave raw per-process logs in the scratch directory.

```sh
export JULIA_LOAD_PATH=@:@stdlib JULIA_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d)
cpu=3
lake build
taskset -c "$cpu" python3 benchmark/kernel2/study.py run "$work"
taskset -c "$cpu" python3 benchmark/kernel2/study.py paired "$work"
taskset -c "$cpu" julia --project=benchmark benchmark/kernel2/feasibility.jl "$work/data" "$work"
taskset -c "$cpu" python3 benchmark/kernel2/numerical.py "$work"
taskset -c "$cpu" python3 benchmark/dense_replay.py "$work/formula" \
  --method midpoint --orders 1024 10000 --regimes medium --timeout 420 --memory-mib 6400
mkdir "$work/reference"
git archive cffd9d9233839d7594a9645fd3c2b98070f0229f | tar -x -C "$work/reference"
taskset -c "$cpu" julia --project="$work/reference" "$work/reference/benchmark/features.jl" "$work/before"
taskset -c "$cpu" julia --project=. benchmark/regression.jl "$work/after" "$work/before" > "$work/regression.log"
taskset -c "$cpu" julia --project=. benchmark/features.jl "$work/op" --time-operations
taskset -c "$cpu" julia --project=. benchmark/session.jl "$work/after" "$work/session-times.tsv"
taskset -c "$cpu" julia --project=. benchmark/session.jl "$work/after" "$work/batch-times.tsv" --batch
taskset -c "$cpu" julia --project=benchmark benchmark/quality.jl "$work/quality" --verify
taskset -c "$cpu" julia --project=benchmark benchmark/scope.jl "$work/scope" 3 > "$work/scope.log"
```

For the separate version test supply `LEAN_NEW` (the 4.36.0-rc2 installation prefix) and `NEW_PACKAGES` (its matching built Lake packages directory at Mathlib `d0207795ac79006da92d98544e1ce915ae386160`). The collector and publisher replace the checked-in study files and tables. Use a separate checkout to keep a local rerun separate from the published data.

```sh
taskset -c "$cpu" python3 benchmark/kernel2/versions.py "$work" "$LEAN_NEW" "$NEW_PACKAGES"
python3 benchmark/kernel2/collect.py "$work"
python3 benchmark/kernel2/publish.py --write
```

Run `python3 benchmark/kernel2/publish.py` without `--write` to check the published tables, input hashes and source fingerprints without rerunning any benchmarks. The [offline tests](../benchmark/kernel2/test_study.py) also exercise rejection of mismatched input, source, timing and audit records.
