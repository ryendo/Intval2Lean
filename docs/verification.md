# Verification and large certificates

## Check a submitted claim

```julia
using Intval2Lean
p = read_claim("examples/product.toml")
verify(p)
write_lean("Product.lean", p)
replay("Product.lean", p)
```

The CLI equivalent is `julia --project=. bin/intval2lean.jl replay Product.lean examples/product.toml`. Replay regenerates the certificate and requires identical bytes. Regenerate a proof if the emitter changes. Keep the original TOML as an independent reference.

Generated artifacts retain a private copy of the result. Read `p.result` once into a local variable for repeated indexing, since each access makes a detached copy. A manually assembled `Formalization(op, value, source)` lacks a reference claim and cannot verify a Julia result. Use `with_checks(p, lean_assertions)` to add client examples to generated proofs. Only run trusted Julia and Lean source. The audit checks the proof and its dependencies and does not sandbox executable code.

The TOML reader rejects unknown fields, missing required fields, Boolean numeric endpoints and invalid coordinates. Use `read_claim(path; strict=false)` to warn and ignore extra keys during migration. Numeric validation stays active.

```julia
with_verifier() do worker
    verify(worker, [p,p]; batch_size=8, max_bytes=8<<20)
end
```

The session groups equal import headers and bisects rejected batches to report the original index. Set `merge_imports=true` to combine compatible headers. An individual certificate can exceed the batch byte limit.

## Generate a proposal

Use `p = product_proof(A,B)` to prepare a single-file proof using ordinary Float64 arithmetic. Inspect `p.result` and call `verify(p)`. The [directory method](dense-products.md#reuse-four-products-for-numerical-output) constructs a new proposal from four grid products. Its bounds can differ from the in-memory proposal. Neither method runs Lean until you call `verify`.

## Preserve the original interval product

```julia
a = fill((-1,1), 1, 1)
b = [(-1,1) (2,3)]
c = [(-1,1) (-4,4)]
plan = product_plan(a,b,c; column_block=1)
work = correction_work(a,b)
verify(product_proof(a,b,c; backend=:corrected); expected=(a,b,c))

mktempdir() do tmp
    files = product_proof(a,b,c; directory=joinpath(tmp,"product"), column_block=1)
    verify(files; expected=(a,b,c))
end
```

* The automatic route considers signed packing for mixed-sign dense products from 96 scalar terms. Strided matrices, dense permuted views and common transpose wrappers are supported. A scan can isolate rows or columns whose endpoint denominators require over 128 additional bits. Use `row_block` and `column_block` to cap the output rectangle. Every rectangle retains the full inner dimension.
* The panel theorem appends consecutive finite index sets, checks agreement of the shared input and exports the original product statement. The direct `expected=(A,B,C)` audit additionally compares both endpoints of every entry and checks shapes in Lean. This option costs additional time and space proportional to the explicit inputs and result. It is available for direct product verification, including bundles, outside checkpoint mode.
* Directory output with `:auto` uses at most 256 columns per initial panel unless given a complete channel witness. If some columns miss the four-product enclosure, the emitter can slice successful channels and switch the other runs to exact verification. The channel manifest reports failures per column. Externally supplied channels are always checked as supplied. Explicit panel partitioning requires separate channel generation.
* `:corrected` selects separate finite sets of corrections for the lower and upper endpoints. Only pairs of strict zero crossings can contribute. The rational checker recomputes the underlying sums. Automatic correction is limited to small failed rectangles with at most 512 scalar terms. Larger failed rectangles use the exact packed route. `correction_work` estimates candidate count without enumerating all terms.
* The automatic convolution route enables compact output when the stride permits it. Set `compact_output=false` to measure the uncompressed version. Payloads have a SHA-256 transport digest. Keep the claim separate from the bundle to detect replacement of both the files and manifest.
* The checkpoint runner uses one initial worker for each new module class, then reserves the largest recorded RSS plus 15 percent per concurrent job. The hard aggregate and host reserve limits still apply. If one unit cannot fit, choose a smaller panel width and fresh output and checkpoint directories.

## Indexed spectra, linear solves and derivatives

```julia
using LinearAlgebra
T = SymTridiagonal(fill(2,65),fill(-1,64))
verify(indexed_eigen_proof(T,33,2))
D = Diagonal([2,2,4])
verify(indexed_eigen_proof(D,[1,2],[2,2]))
verify(multiplicity_proof(D,1:2,2; above=3))
```

Rank indices start at one. A batch shares positive definiteness of the mass and identical signed shifts. `multiplicity_proof` certifies the exact count inside a closed interval, including ties at its endpoints. Optional `below` and `above` give strict separating thresholds for the adjacent ranks. Without a threshold the producer tries up to 64 dyadic distances. An interval family may have no common strict gap.

The `:sturm` route uses the rational pivot recurrence with a two-coordinate pivot at a coupled zero. The odd constant-diagonal path has a direct zero-restriction proof for its central rank. The `:sparse` route checks signed squares and the enclosure residual without a dense inverse. For uncertain inputs, both original mirrored boxes remain in the theorem. The proof uses their intersection on symmetric members. Lean still checks all residual rows and may require substantial resources as the order or fill-in increases.

`ResidualCertificate(R,X,r)` accepts a scalar or a nonnegative vector with one radius per quotient row. For `solve_proof` this is one per right-hand side after transposition. The automatic structured quotient can switch to row radii if its global bound fails.

`jacobian_proof` and `gradient_proof` accept `components=false` to omit the legacy `D1.result`, … declarations. The aggregate `result` and `differentiable` theorems remain available. Identical expression trees and domain checks are shared within an environment. Repeated rows with identical bounds share their derivative check.

## Repeat the checks

Run `julia --project=. test/runtests.jl` for the standard-library suite. The candidate tests exercise rounding, cancellation, incorrect endpoints, and reuse of the four BLAS products.

After [setting up the optional environment](../README.md#optional-intervalarithmeticjl-support), run `julia --project=benchmark test/intervalarithmetic.jl` for interval type conversions and external products. Run `julia --project=benchmark benchmark/quality.jl measurements --verify` for paired source, payload and replay measurements. Without `--verify`, a time of −1 indicates an unmeasured check. Run `julia --project=. benchmark/regression.jl current previous` with a previous fixture directory from `benchmark/features.jl` to compare public theorem types in both directions. Use new output directories.
