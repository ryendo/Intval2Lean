# Structured solver measurements

[Methods and proof scope](structured.md) · [Benchmark scripts](../interop/structured)

Measured on 2026-12-18 with an AMD Ryzen 7 H 255, Linux, Python 3.12.14, NumPy 2.3.5, SciPy 1.18.1, python-flint 0.9.0, Julia 1.10.14 and Lean 4.33.1. Each benchmark used one pinned logical CPU with single-threaded BLAS, Julia and Lean, at low priority. The host was shared. Times are wall-clock medians of three runs, with [minimum, maximum] where given. Ratios divide unrounded medians. The fixed order and shared host limit conclusions about small differences. The numerical tables and the Lean table time separate workloads.

## Numerical algorithms

Each linear system batch has 9,025 free nodes and 12 right-hand sides. Both methods use the same masks and loads from seed 725. Starting from the assembled family, the timers include per-mask matrix preparation, factorization or preconditioning and solves. The independent residual and solution comparisons follow the timers. The relative residual must be below $3\times10^{-10}$. The reaction, implicit heat, mass and Poisson cases use $(\kappa,\sigma)=(1,15),(1/200,1),(0,1),(1,0)$ respectively.

| Linear system | Direct (ms) | Selected (ms) | Ratio | Max. CG steps |
|---|---|---|---|---|
| reaction | 367.73 [314.58, 411.26] | 78.54 [54.19, 84.04] | 4.68× | 3 |
| heat | 320.61 [318.83, 407.52] | 86.38 [60.94, 100.62] | 3.71× | 4 |
| mass | 322.25 [291.13, 334.82] | 46.52 [39.51, 47.11] | 6.93× | 21 |
| poisson | 33.54 [31.49, 35.52] | 34.41 [29.44, 35.16] | 0.97× | – |

The selected method factors one five-point preconditioner for the first two rows and uses diagonal scaling for pure mass. Both Poisson paths reuse a fixed sparse factor. There is no consistent Poisson speedup.

The eigenvalue test uses 1,225 free nodes per triangle. For each of three diagonal choices it tests levels 1–3. Each method gets the same assembled pencil and the same rational endpoints, with width $4\times10^{-9}$. All 27 intervals passed in each run. Preparing the shared input is outside both timers. The baseline uses 18 endpoint inertia counts per shape. The second timer includes one common cut, approximate trial vectors, integer Gram construction and all comparisons. These timings concern the discrete problem.

| Triangle | Endpoint LDLᵀ (ms) | Shared cut (ms) | Ratio |
|---|---|---|---|
| acute | 3092.92 [2881.34, 3804.70] | 341.49 [324.06, 345.11] | 9.06× |
| obtuse | 3460.20 [2901.86, 3528.30] | 305.08 [224.75, 308.44] | 11.34× |
| thin | 4263.78 [3517.12, 4265.00] | 336.04 [261.66, 344.31] | 12.69× |

A separate test fixes the matrix-vector implementation across preconditioners, including setup and 12 solves per row. The strong reaction case uses $(1,1000)$. Steps are the largest count. The factor size is SuperLU's reported `nnz`.

| Operator | Preconditioner | Time (ms) | Steps | Factor nnz |
|---|---|---|---|---|
| reaction | K | 115.70 [96.50, 125.25] | 5 | 602416 |
| reaction | five | 83.48 [64.97, 86.93] | 3 | 602416 |
| reaction | average | 107.16 [100.07, 107.79] | 3 | 906242 |
| heat | K | 197.23 [192.17, 204.31] | 10 | 602416 |
| heat | five | 88.35 [86.55, 97.82] | 4 | 602416 |
| heat | average | 110.81 [97.12, 126.12] | 4 | 906242 |
| strong reaction | K | 293.61 [262.68, 313.11] | 16 | 602416 |
| strong reaction | five | 105.30 [92.40, 115.37] | 5 | 602416 |
| strong reaction | average | 131.27 [114.56, 143.80] | 5 | 906242 |

## Accuracy and iteration counts

These deterministic diagnostics use one run per configuration. For uniform triangulations with 8,001 free nodes, the Poisson relative residual target was $10^{-9}$. The same physical data were permuted together with the vertices. The last two columns are upper bounds on the preconditioned condition number.

| Triangle | CG | PCG | Reordered PCG | Condition bound | Reordered bound |
|---|---|---|---|---|---|
| acute | 274 | 13 | 13 | 2.24 | 2.24 |
| obtuse | 427 | 42 | 23 | 17.77 | 5.38 |
| right | 317 | 1 | 1 | 1.00 | 1.00 |
| thin | 580 | 90 | 44 | 126.25 | 29.89 |

For comparison of continuous level estimates at 1,225 free nodes, the altitude column intersects three conforming-mesh bounds. These widths assume the projection estimate in [the method notes](structured.md). A ratio below one favors uniform refinement.

| Triangle | Level | Uniform width | Height width | Ratio |
|---|---|---|---|---|
| acute | 1 | 0.1384 | 0.2474 | 0.56× |
| acute | 2 | 0.6852 | 1.5359 | 0.45× |
| acute | 3 | 0.8236 | 1.4942 | 0.55× |
| obtuse | 1 | 5.9207 | 3.2353 | 1.83× |
| obtuse | 2 | 15.7882 | 9.2918 | 1.70× |
| obtuse | 3 | 30.8677 | 18.0282 | 1.71× |
| thin | 1 | 545.9947 | 68.4921 | 7.97× |
| thin | 2 | 893.2484 | 125.5989 | 7.11× |
| thin | 3 | 1280.5275 | 188.6937 | 6.79× |

The next table compares energy norm upper bounds at the same approximate point on 1,225 free nodes before and after estimating a residual correction.

| κ | σ | Raw bound | Corrected bound | Ratio |
|---|---|---|---|---|
| 1 | 0 | 4.161e-12 | 1.41e-12 | 2.95× |
| 1 | 15 | 0.00012854 | 8.9761e-05 | 1.43× |
| 1/200 | 1 | 0.00050919 | 0.00040737 | 1.25× |
| 0 | 1 | 0.14854 | 0.10572 | 1.41× |

For graph least squares, the values below bound the squared weighted error. Sixteen spanning trees enter the mixture. The final column divides the first bound by the corrected one.

| Free vertices | Edges | Single tree | Mixture | With correction | Ratio |
|---|---|---|---|---|---|
| 64 | 128 | 0.000175651 | 0.0000776290 | 0.0000607497 | 2.89× |
| 576 | 1,152 | 0.00325502 | 0.00118825 | 0.000628566 | 5.18× |

At 529 free nodes and 18 variable steps the cumulative algebraic mass-norm bound was $9.970\times10^{-9}$. The observed difference from a double-precision direct trajectory was $3.999\times10^{-10}$. For the compliance experiment with $2^{1260}$ diagonal patterns, the relative widths for the minimum and maximum were $1.115\times10^{-7}$ and $2.530\times10^{-6}$. Exhaustive testing was restricted to the six-rectangle case.

## Lean build and replay

Each row is a separate theorem or group of theorems. Flow uses three vertices and three edges. The two mass variants each enclose three **discrete** levels on a uniform grid with three free nodes. Heat checks 18 rational updates conditional on the real one-step inequalities. None of the large numerical timings above are included here.

Times in milliseconds. Build includes process startup, imports and object output. The profiler counters overlap. Replay runs a separate `leanchecker` process with prebuilt imports. Its wall time includes module discovery. Total is the median of the three paired sums of build and replay. Peak RSS is the largest process measurement in MiB across the three trials.

| Case | Source bytes | Import | Parsing | Elaboration | Type checking | Build | Replay | Total | Build / replay RSS |
|---|---|---|---|---|---|---|---|---|---|
| Flow | 1,226 | 1390 | 2.43 | 49.6 | 27.1 [25.3, 32.7] | 1840 [1653, 1874] | 8671 [8557, 9655] | 10511 | 2138 / 1845 |
| Consistent mass | 1,575 | 1180 | 2.15 | 53.7 | 1010 [944, 1370] | 2589 [2353, 3085] | 9280 [8557, 9887] | 12365 | 2232 / 1903 |
| Lumped mass | 1,614 | 1100 | 2.42 | 46.1 | 1010 [680, 1190] | 2661 [2086, 2697] | 10443 [8684, 10835] | 13140 | 2223 / 1903 |
| Heat | 3,377 | 1040 | 2.51 | 29.9 | 43.6 [40.3, 54.8] | 1446 [1374, 1480] | 8367 [8256, 9531] | 9847 | 2137 / 1847 |

## Reproduction

Use the environment from [the method notes](structured.md), GNU time, a C++17 compiler and a CPU allowed by your system. Run from the repository root. Each command writes into a fresh path. The report reads the resulting CSV files. The check script also compares mesh assembly with direct element integration, verifies exported connectivity, checks small modular traces and runs negative tests.

```sh
s=interop/structured
out=$(mktemp -d)
export PY="$(command -v python)" LEAN_NUM_THREADS=1 JULIA_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
lake build Intval2Lean
lake env lean -DwarningAsError=true test/StructuredAudit.lean
lake env leanchecker Intval2Lean.Structured
nice -n 17 taskset -c 6 bash "$s/benchmark.sh" "$out/numerics"
nice -n 17 taskset -c 6 lake env "$PY" "$s/kernel_bench.py" "$out/kernel"
nice -n 17 taskset -c 6 lake env "$PY" "$s/kernel_bench.py" --heat "$out/heat"
lake env bash "$s/check.sh" "$out/numerics" "$out/check"
"$PY" "$s/report.py" "$out/numerics" "$out/kernel" "$out/heat"
julia --startup-file=no --project=. test/runtests.jl
```
