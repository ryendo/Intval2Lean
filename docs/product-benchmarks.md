# Interval matrix products on common inputs

This is the earlier library and witness comparison. The [kernel study](kernel-products.md) supersedes its timings and uses the same binary fixtures at orders 8 through 128.

[All measurements](../benchmark/results/k12-2026-12-14.md) · [Raw samples, endpoint hashes, versions and audits](../benchmark/results/k12-2026-12-14.json) · [Earlier dense experiments](dense-products.md#measurements)

For each order, fix two interval matrices $A,B$ and let $X\in A$ mean entrywise membership. Numerical multiplication returns a matrix $C$ of binary64 endpoint pairs. The supplied-output theorem is

$$
\forall X\in A,\quad\forall Y\in B,\quad XY\in C\,.
$$

Two algorithms can return different valid $C$. Only rows with the same three endpoint matrices answer the proof representation question. In particular, use the **dot** rows to compare Lean times. Separate **ia** and **kv** rows test whether a library's own result can be certified.

## Reproduce the run

Use Linux, Python 3.11+, GNU time, Julia and the repository Lean toolchain. Start in the repository root. The [Julia manifest](../benchmark/Manifest.toml) resolves Intval2Lean to this checkout. The [Lean manifest](../lake-manifest.json) pins Mathlib and LeanCert. Install the dependencies before timing. The recorded run used the clean package sources at the revision in the JSON with the new benchmark scripts and prebuilt imports. Each generated case started in a fresh directory. Other work was running on the host, so wall times can vary.

For [kv](https://github.com/mskashi/kv/tree/c7f8f2324a0e403cca6b39f46088a22843d440db), set `KV_ROOT` to a clean Git checkout containing `kv/interval.hpp` and `kv/rdouble.hpp`. Set `BOOST_ROOT` to the include directory containing `boost/version.hpp` if outside the compiler's default search path. The recorded compiler flags appear in the JSON.

```sh
lake build
julia --project=benchmark -e 'using Pkg; Pkg.instantiate()'
julia --project=benchmark test/intervalarithmetic.jl

# Example dependency setup when using a new kv checkout
work=$(mktemp -d)
git clone --branch v0.4.62 --depth 1 https://github.com/mskashi/kv.git "$work/kv"
export KV_ROOT="$work/kv"
# export BOOST_ROOT=/path/to/include

cpu=6  # choose one allowed logical CPU
export JULIA_NUM_THREADS=1 LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
nice -n 15 taskset -c "$cpu" python3 -B benchmark/dense_replay.py "$work/formula" \
  --method midpoint --orders 1024 10000 --regimes medium --timeout 300 --memory-mib 6000
nice -n 14 python3 -B benchmark/product/run.py "$work/run" --cpu "$cpu" --formula "$work/formula"
python3 -B benchmark/product/test_product.py "$work/run" "$work/formula"
cp -n "$work/run/results.json" benchmark/results/local-run.json
python3 -B benchmark/product/report.py benchmark/results/local-run.json --write
```

Choose an unused JSON filename on each run. The [report generator](../benchmark/product/report.py) writes the matching detailed Markdown file beside the JSON. Without `--write`, it prints just the section. To regenerate the published section without running a calculation, use

```sh
python3 -B benchmark/product/report.py benchmark/results/k12-2026-12-14.json
```

The separate [formula series](../benchmark/dense_replay.py) needs about 8 GiB for sources and objects. For a supplied-output run alone, omit that command, `--formula` and the second argument to the test script. Missing `KV_ROOT` or a missing C++ compiler gives a recorded skip. Errors in configured adapters, proof generation, verification and replay stop the run. The [driver](../benchmark/product/run.py) saves JSON after each completed proof or comparison. Retain the local run directory to inspect inputs, generated Lean sources, object files, timings and logs.

## Inputs and numerical output

[inputs.jl](../benchmark/product/inputs.jl) reuses [factor and natural](../benchmark/dense_product.jl) and the [binary writer](../benchmark/explicit_dense.jl). For each order it resets Julia's `Xoshiro(0x1a7021)`, fills $A$ then $B$ in column-major order and draws two fresh uniform variates $u,v$ per entry. The center is $2u-1$, the radius is $0.01(0.5+v)$ and both endpoints are computed in binary64. Files contain consecutive little-endian Float64 pairs (lower then upper) in column-major order with no header. The SHA-256 hashes cover the full files. Every adapter receives these endpoints. The certificate producer reads the files back and passes the output directly to `product_proof(A,B,C)`.

* **ia** uses decorated IntervalArithmetic.jl matrices and `A * B`. The script sets and queries both Julia's BLAS and the separate OpenBLASConsistentFPCSR library used by the fast matrix product.
* **kv** uses a [C++ triple loop](../benchmark/product/kv.cpp) over `kv::interval<double>` with directed rounding from `kv/rdouble.hpp`. This measures scalar accumulation in increasing inner index, without a matrix multiplication accelerator.
* **dot** is the original comparison target. It sums products of bare Julia intervals separately at each entry. The archived order-eight timings used this target. At orders 2, 3, 4 and 8 the new kv and dot outputs had identical SHA-256 hashes. The Julia matrix product differed from kv at every tested order.

One warmup at each size precedes nine timed calls per numerical library. Timing includes allocation of the result. Startup, parsing, warmup, saving, width analysis, certificate generation and Lean are outside the timer. The reported statistic is the median. For $w([l,h])=h-l$ the two width columns give

$$
\max_{i,j} w(C_{ij}),\qquad
\frac{\sum_{i,j}w(C_{ij})}{\sum_{i,j}w(C^{\mathrm{ia}}_{ij})}\,.
$$

Python computes widths and their sums as exact fractions of the file values, then converts the statistics to floating point for display. Equality compares complete serialized outputs. A width ratio near one does not imply endpoint equality or entrywise containment.

## Proof terms and verification

The [direct template](../benchmark/product/direct.lean.in) takes the minima and maxima of all four corner products in Lean. The scalar lemma uses the input memberships and `Box.holds_mul`. For each entry, summation of the real inequalities gives the dot-product bounds. The last rational comparisons use `decide +kernel`. The Mathlib variant splits the indices with `fin_cases`, expands finite sums and uses `norm_num` on the resulting inequalities. The variant runs at orders 2, 3, 4 and 8 with a 60 s Build timeout. A timeout gives no proof or replay measurement.

The [explicit generator](../src/emit.jl) supplies $n^3$ scalar intervals for `enclosed_mul`. The [packed generator](../src/packed_interval.jl) scales the binary rationals to integer grids, packs rows and checks their scores and signed inequalities. Both retain the original output bounds. The direct proof supplies no scalar witnesses. Its small source can still require substantial computation in the kernel.

[proofs.py](../benchmark/product/proofs.py) independently decodes every packed endpoint, including offsets and scales, and compares all $6n^2$ rational values with the files. For each successful case through order eight it also generates a separate Lean module. This module reconstructs literal matrices directly from the files using Python fractions, proves the three matrix equalities entry by entry, proves equality of propositions and applies each actual `result` at that common type. The extra audit runs after the timed proofs. Its own Build and Replay appear under `audits` in the JSON. The order-64 and order-128 runs use full packed readback and kernel verification without generating a second literal matrix theorem.

Build measures one fresh `lake env lean` invocation per module, including startup, imports, elaboration, kernel checking, serialization and the transitive `#intval2lean_check`. Replay measures a separate `lake env leanchecker` invocation on each generated object. For a bundle the totals sum the module times. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. GNU time records wall seconds and peak RSS in KiB. Generated Lean source includes the certificate. Integer text counts the ASCII bytes of decimal and hexadecimal integer tokens in the entire source, including dimensions, scales and options. It measures encoded data approximately. The object column gives actual `.olean` bytes. The formula table separates Lean sources from binary input payloads. The JSON field `bytes` also includes bundle metadata. Scalar witnesses count explicit scalar-product intervals only.

The original order-eight observation of 19.97 s and 2.29 s remains in the [historical TSV](../benchmark/dense-times.tsv). The current explicit generator splits large literals into row definitions. The new runs also use current package sources and fresh unprofiled invocations for supplied outputs. Single-run ratios include startup and shared-host effects. They cannot isolate the effect of any one code change.

## Formula versus supplied intervals

With midpoint matrices $A_0,B_0$ and radius matrices $U,V$, define

$$
D=A_0B_0,\qquad R=\lvert A_0\rvert V+U\lvert B_0\rvert+UV\,.
$$

The [formula proof](../Intval2Lean/CenterRadius.lean) bounds $XY$ between $D-R$ and $D+R$ entrywise. The formula series uses the same seeded factors, with the original driver's profiler and separate modules for large input blocks. Its `reference_s` field covers only eight sampled scalar dots. At order 10,000 the result leaves the products unevaluated. [Materializing 100 million numerical intervals](dense-products.md#certifying-the-intervals-returned-by-a-dense-julia-product) is a separate historical experiment. No fresh materialization time or full supplied-output certification at that size is claimed here.
