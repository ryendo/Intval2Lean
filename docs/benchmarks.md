# Verification benchmarks

The measurements below start from fixed inputs and a proposed result. A successful run checks the corresponding Mathlib theorem and audits its transitive axioms.

[Random dense products, separate kernel replay, enclosure widths and memory estimates](dense-products.md#measurements)

## Sizes and timings

Measurements used Julia 1.10.14, Lean 4.33.1 and the pinned dependencies on an AMD Ryzen 7 H 255 under Linux. Each process was pinned to one logical CPU with one Julia thread and one Lean worker. For **Julia generation**, each case has one untimed warm-up followed by three timed calls to generate the Lean source. Fixture construction and writing the file are outside that timer. The README product reads its TOML fixture during generation. Each **Lean verification** starts a fresh `lake env lean -DwarningAsError=true` process with the dependencies already built. Wall time includes Lake and Lean startup, imports, elaboration, kernel checking and the axiom audit. The table gives medians of three runs. Other host activity and filesystem caches can affect these times.

| Feature | Measured input or certified bound | Julia generation (ms) | Lean verification (s) | Lean source (B) |
|---|---|---:|---:|---:|
| Interval intersection | $[-2,3]\cap[1,4]=[1,3]$ | 0.030 | 1.647 | 449 |
| Scalar sine | $\sin([-10,10])\subseteq[-1,1]$ | 0.008 | 2.439 | 364 |
| Entrywise square | Uniform $50{,}000\times50{,}000$, $[-2,4]^2\subseteq[0,16]$ entrywise | 0.047 | 1.964 | 733 |
| README matrix product | Two dense $2\times2$ binary64 interval matrices | 0.271 | 1.735 | 2,287 |
| Nonnegative matrix product | Two dense $6\times6$ inputs with varying positive-width intervals | 0.138 | 2.014 | 2,131 |
| Random dense product | Two signed order-eight matrices, all 64 external interval enclosures | 0.660 | 1.908 | 7,743 |
| Uniform matrix product | Order 50,000, input entries in $[-1,2]$ and $[3,4]$ | 0.018 | 1.756 | 948 |
| Periodic matrix product | Order 32,768, two repeating $2\times2$ tiles | 0.091 | 1.646 | 1,105 |
| Frobenius norm | Uniform order 50,000, $150{,}000\le\lVert X\rVert_F\le200{,}000$ | 0.015 | 2.189 | 915 |
| Determinant | Upper bidiagonal order 32,768, $\det X=1$ | 87.052 | 2.302 | 6,983 |
| Inverse | Diagonal order 16,384, $(2I)^{-1}=I/2$ | 65.795 | 2.267 | 13,043 |
| Right quotient | Order 16,384, unit upper bidiagonal divisor with uncertain superdiagonal | 110.258 | 5.612 | 56,493 |
| Positive definiteness | Interval diagonal of order 50,000, $X_{ii}\in[2,3]$, margin $1$ | 16.201 | 2.457 | 576 |
| Positive definiteness | Symmetric $3\times3$ with diagonal $4$, adjacent entries $1$, margin $1$ | 0.038 | 2.347 | 1,340 |
| Real spectral enclosure | Sparse order 50,000 with 200,000 entries, real eigenvalues in $[11/4,23/4]$ | 397.663 | 1.993 | 600,970 |
| Numbered eigenvalue | Tridiagonal pencil of order 50,000, $\lambda_{25000}\in[1.499999,1.500001]$ | 19.810 | 2.181 | 2,227 |
| Jacobian | Four polynomial expressions in four variables, 16 derivative enclosures | 0.067 | 2.640 | 8,955 |
| Integral | $\int_0^1 x^2\,dx\in[1/4,2/5]$, 16 subintervals | 0.010 | 2.985 | 709 |


The 50,000-dimensional uniform product represents independent entries using one interval per factor. For the tiled product only the intervals repeat. General dense products with unrelated signed coefficients have different proof costs. The sizes above identify measured examples. [All three verification times for each case](../benchmark/scope-times.tsv)

Reproduce the table from the repository root after `lake build` and [setting up the optional environment](../README.md#optional-intervalarithmeticjl-support). An optional odd trial count and case names select a subset.

```sh
julia --project=benchmark benchmark/scope.jl /tmp/intval2lean-scope
julia --project=benchmark benchmark/scope.jl /tmp/intval2lean-products 3 square nonnegative uniform tiled
```

## Comparison with the previous generator

The following pairs use identical input data, output bounds, Lean toolchain and CPU affinity, with separate builds for each checkout. Each entry is the median of three fresh replays per version, alternating which version ran first. This comparison was measured separately from the scope table. [Reference revision](https://github.com/ryendo/Intval2Lean/commit/45b2d616e430eadb7dfb248c310eec2a40e0a2dc)

| Case | Earlier source (B) | Updated source (B) | Earlier replay (s) | Updated replay (s) |
|---|---:|---:|---:|---:|
| Interval intersection | 449 | 449 | 1.860 | 1.696 |
| Nonnegative matrix product | 5,207 | 2,131 | 3.168 | 1.821 |
| Periodic matrix product | 36,609 | 1,105 | 3.687 | 1.606 |
| Positive definiteness | 1,656 | 1,340 | 2.308 | 2.172 |
| Jacobian | 12,126 | 8,955 | 3.162 | 2.697 |

The geometry checker imports scalar lemmas directly. Nonnegative dense products need only their two endpoint matrix products. Aligned small tiles share one dot-product certificate per tile position, independent of the number of repeats. Diagonal dominance uses one row inequality per row, with rational LDL factors available for the general case. A Jacobian shares its input domain and expression for each row across the derivative checks. The choice of certificate and its cost depend on the interval widths, matrix structure and requested enclosure.

## Individual operations

The operation audit generated **102 certificates covering all 92 public operation IDs**, including aliases. Every certificate passed a separate Lean invocation. The TSV records the operand shapes, source size and elapsed time for each case. Each time here is a single fresh-process observation. The grouped modules also exercise the public batch format. [Individual measurements](../benchmark/operation-times.tsv) · [Exact inputs and coverage check](../benchmark/features.jl)

```sh
julia --project=. benchmark/features.jl /tmp/intval2lean-features --time-operations
```

The command emits a module per operation case in `operations/`, a module per feature group beside it, and `operation-times.tsv`. The coverage check fails if the operation registry gains an ID without a fixture.

## Repeated checks across the operation registry

A verification session keeps the checked imports in memory. Each request parses its own source and starts from an immutable environment captured immediately after the imports. It retains **zero certificate declarations** between calls. Two different results can therefore use the same theorem name. A failed proof raises an error, and the next request still undergoes ordinary Lean elaboration, kernel type checking and the transitive axiom audit. Changing the import header starts another worker. The Julia do-block closes its workers and temporary files.

```julia
using Intval2Lean
with_verifier() do session
    verify(session, scalar_proof(:abs, (-2,3); result=(0,3)))
    verify(session, scalar_proof(:abs, (-4,1); result=(0,4)))
end
```

All **102 certificates covering 92 operation IDs** were checked both ways. Each file was timed once per path on one logical CPU. Files were grouped by their exact import header. Across the 73 checks that reused a worker, the median dropped from **1.723 s to 0.0256 s**. Across all 102 checks, including 29 worker starts, elapsed times summed to **196.73 s** for separate invocations and **67.11 s** for the session. Groups with few matching headers can spend most of their time starting workers. [Per-operation inputs, source sizes and timings](../benchmark/session-times.tsv)

When all inputs are available together, `verify(proofs)` groups the certificates into one Lean file. Each theorem has a distinct namespace and keeps its own axiom audit. A single batch of all 102 certificates took **14.31 s**. The last column below times a fresh batch for each group. [Batch measurements](../benchmark/batch-times.tsv)

| Operation group | Claims | Separate invocations (s) | Verification session (s) | One batch (s) |
|---|---:|---:|---:|---:|
| Interval geometry | 25 | 43.78 | 2.46 | 2.05 |
| Real scalar arithmetic and elementary functions | 28 | 54.68 | 7.79 | 4.02 |
| Complex arithmetic | 8 | 13.02 | 2.04 | 2.09 |
| Matrix and vector operations | 9 | 15.21 | 9.98 | 2.72 |
| Reductions, norms and determinants | 14 | 31.42 | 12.95 | 4.52 |
| Linear solves and inverses | 4 | 9.17 | 9.38 | 3.75 |
| Definiteness and spectra | 5 | 9.85 | 10.81 | 2.37 |
| Numbered eigenvalues | 2 | 4.53 | 4.59 | 2.30 |
| Expressions and calculus | 7 | 15.08 | 7.10 | 2.99 |

### Checking the meaning of each theorem

For each of the 102 fixtures, a second test generates the previous and current proofs in distinct namespaces. It compares **all 175 public theorem declarations**, including input validity, the bisection cover and partial derivatives. For each declaration, Lean checks that the new proof inhabits the old theorem’s type **and conversely**, and audits both proofs for additional axioms. This checks domains, quantifiers, literal data occurring in the propositions and the conclusions on these examples. A separate regression runs the README's `C = A * B` example and compares its emitted file byte for byte. Additional negative tests narrow an output, corrupt an auxiliary packing score, truncate a data file and submit a bad result after a good one in the same session.

```sh
julia --project=. benchmark/features.jl /tmp/current-fixtures
julia --project=. benchmark/session.jl /tmp/current-fixtures /tmp/session-times.tsv
julia --project=. benchmark/session.jl /tmp/current-fixtures /tmp/batch-times.tsv --batch
git worktree add --detach /tmp/intval2lean-reference a85187e
julia --project=/tmp/intval2lean-reference /tmp/intval2lean-reference/benchmark/features.jl /tmp/reference-fixtures
julia --project=. benchmark/contracts.jl /tmp/reference-fixtures /tmp/current-fixtures /tmp/contract-proofs
```
