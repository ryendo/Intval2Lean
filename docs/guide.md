# Using Intval2Lean

Run the commands below from the repository root after [installation](../README.md#getting-started).

## Use results from another language

The MATLAB and C++ examples multiply a row by a column. Both export the inputs and the resulting interval $[-1,7]$ in the same TOML format as the [square product in the README](../README.md#example-usage-verify-an-interval-matrix-product). [Row-by-column input and result](../examples/product.toml)

**MATLAB with INTLAB.** From the repository root in an initialized INTLAB session, run the following. The same example works in GNU Octave with its interval package loaded (`pkg load interval`).

```matlab
addpath('interop/intlab', 'examples')
intlab_product('product.toml')
```

Then run `julia --project=. bin/intval2lean.jl check product.toml Product.lean`. To export your own product, call `intval2lean_write_product('product.toml', A, B, C, 'Product')` with the inputs and proposed enclosure. For other operations, write each table with `intval2lean_write_value`. Use its `'interval'` layout for a scalar bound such as an eigenvalue enclosure. [Product example](../examples/intlab_product.m) · [MATLAB writer](../interop/intlab/intval2lean_write_value.m)

**C++ with kv.** With Boost headers installed, set `KV_ROOT` to the directory containing `kv/interval.hpp`. Build the example and pipe its output directly into the verifier.

```sh
c++ -std=c++17 -O1 -frounding-math -ffp-contract=off -I"$KV_ROOT" examples/kv_product.cpp -o kv_product
./kv_product | julia --project=. bin/intval2lean.jl check - Product.lean
```

The C++ writer reads entries through a row/column callback, so it works with different matrix containers. Both writers preserve finite binary64 endpoints bit for bit. For any other language, export the operation and supported data layouts using exact rational strings or binary64 bit patterns. [C++ example](../examples/kv_product.cpp) · [C++ writer](../interop/kv/intval2lean.hpp) · [TOML format](operations.md#toml-and-dispatch)

## Certify an eigenvalue by number

Supply the **one-based index in ascending order**, counting multiplicity, and the enclosure obtained from your solver. Omit `mass` for the ordinary symmetric eigenproblem. A supplied mass matrix is part of the verified data.

```julia
using Intval2Lean

A = [4 1 0; 1 5 1; 0 1 9]
B = [2 1 0; 1 2 0; 0 0 2]
bracket = (3308373//1000000, 3308374//1000000)
proof = indexed_eigen_proof(A, 2, bracket; mass=B, name="MiddlePencilRoot")
verify(proof)
write_lean("MiddlePencilRoot.lean", proof)
```

For this pencil $Av=\lambda Bv$, write $\lambda_1\le\lambda_2\le\lambda_3$ for the roots of $\det(A-tB)$, ordered with multiplicity. The certificate proves both positive definiteness of the mass matrix and the bound on the specified root.

```math
B\succ 0,\qquad
\frac{3308373}{10^6}\le\lambda_2\le\frac{3308374}{10^6}\,.
```

**How Lean verifies the index.** Let $\ell$ and $u$ be these rational endpoints, and let $\nu_-(H)$ count the strictly negative eigenvalues of a symmetric matrix $H$. Julia supplies rational factors for two shifted matrices. Lean checks the factors and proves

```math
\nu_-(A-\ell B)\le 1,\qquad \nu_-(uB-A)\le 1\,.
```

Since $B\succ0$, the first count bounds how many generalized eigenvalues lie below $\ell$, and the second bounds how many lie above $u$. Among three eigenvalues, these counts put the second one in $[\ell,u]$. An eigenvalue equal to an endpoint is allowed. [Inertia lemma and definition of rank](../Intval2Lean/IndexedSpectrum.lean)

`result` applies to every symmetric member of the serialized families. Here all boxes are points, so `concrete_result` specializes the proof to the two named matrices without taking any hypotheses. Julia's index 2 appears as index 1 in Lean's zero-based `Fin 3`. The generated box stores the upper endpoint in lowest terms as $1654187/500000$. The excerpt preserves the generated terms with line breaks added for readability.

```lean
theorem result (A : SymmetricFamily inputA) (B : SymmetricFamily inputB) :
    B.val.PosDef ∧ RankedEigenvalue A.val B.val (⟨1,by decide⟩ : Fin 3) output :=
  ⟨mass_pos B,ranked_of_inertia A.property.2 (mass_pos B)
    (⟨1,by decide⟩ : Fin 3) output (countLower A B) (countUpper A B)⟩
theorem concrete_result :
    (representative inputB).PosDef ∧
    RankedEigenvalue (representative inputA) (representative inputB)
      (⟨1,by decide⟩ : Fin 3) output :=
  result (checkedMember inputA (by decide +kernel))
    (checkedMember inputB (by decide +kernel))
```

```console
$ julia --project=. bin/intval2lean.jl check examples/indexed-eigen.toml MiddlePencilRoot.lean
'Intval2Lean.Generated.Case_MiddlePencilRoot.result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The module audits both declarations and prints the dependency list for `result`. For repeated roots, the interval $[2,2]$ can certify either of the first two eigenvalues of $\mathrm{diag}(4,2,2)$. The third is 4. [TOML pencil](../examples/indexed-eigen.toml) · [Julia examples](../examples/indexed_eigen.jl) · [Operation guide](operations.md#numbered-eigenvalues)

## Norms and Mathlib interoperability

For $D=\mathrm{diag}(3,4)$ the two calls certify different exact values. The Frobenius norm is the square root of the sum of squared entries. The induced $2$-norm measures the greatest Euclidean stretch.

```math
\lVert D\rVert_{\mathrm F}=\sqrt{3^2+4^2}=5,\qquad
\lVert D\rVert_{2\to2}=\sup_{\lVert v\rVert_2=1}\lVert Dv\rVert_2=4\,.
```

```julia
using Intval2Lean, LinearAlgebra
A = Diagonal([3,4])
F = norm_proof(A, 5; p=2, name="Frobenius")
S = opnorm_proof(A, 4; p=2, name="Spectral")
println(verify([F,S]))
```

The supplied point bounds become $[5,5]$ and $[4,4]$, so membership in each interval proves equality. The batched Julia call prints the following.

```text
'Intval2Lean.Batch1.Case_Frobenius.result' depends on axioms: [propext, Classical.choice, Quot.sound]
'Intval2Lean.Batch2.Case_Spectral.result' depends on axioms: [propext, Classical.choice, Quot.sound]
true
```

<details>
<summary>Generated Mathlib norm statements and their proofs</summary>

The Frobenius proof uses the checked sum of squares, 25, and then bounds its square root.

```lean
open scoped Matrix.Norms.Frobenius
theorem result (A : Family inputA) : output.Holds (‖A.val‖) := by
  rw [← frobenius_eq_norm]
  have ht := h8 A.val A.property
  exact Box.root (a:=⟨25, 25⟩) ht (by decide +kernel)
```

The second proof selects Mathlib's operator norm. Its `enclosed` lemma checks a band bound and uses the diagonal entry 4 for the lower bound.

```lean
open scoped Matrix.Norms.L2Operator
theorem result (A : Family inputA) : output.Holds ‖A.val‖ :=
  enclosed bands output 1 1 (by decide +kernel) A
```

</details>

The induced infinity norm uses `Matrix.Norms.Operator`. The induced 1-norm uses the same norm on the transpose. Flattened entrywise norms use Mathlib's elementwise norm or its finite-dimensional ℓ¹ space.

Matrix entries live in `Matrix (Fin m) (Fin n) ℝ`. Membership in a `Box` is definitionally membership in Mathlib's `Set.Icc`. Theorems expose `Matrix.det`, `Matrix.trace`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Polynomial.eval`, `Module.End.HasEigenvalue`, Mathlib's matrix inverse, and its derivative and integral. A separate [Lean client](../examples/MathlibClient.lean) imports generated modules and proves inequalities in Mathlib notation. Run `julia --project=. examples/mathlib.jl` to compile both sides of this example. [Mathlib matrix norms](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Matrix/Normed.lean) · [Mathlib Euclidean operator norm](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Matrix.lean)

## Matrix arithmetic and spectral guarantees

**Definiteness and eigenvalue bounds.** Consider diagonal matrices $X$ with $X_{11}\in[2,3]$ and $X_{22}\in[4,5]$. The first call proves positive definiteness for every symmetric member. The second encloses every real eigenvalue in the union of the two submitted intervals.

```julia
using Intval2Lean, LinearAlgebra
A = Diagonal([(2,3),(4,5)])
verify(pd_proof(A; margin=1))
verify(eigen_proof(A, [(2,3),(4,5)]))
```

The generated `margin_result` proves $X-qI\succeq0$ for $q=1$, giving $v^\mathsf{T}Xv\ge q\lVert v\rVert_2^2$ for every $v$. The theorem `result` proves $X\succ0$. The spectral conclusion is $\sigma_{\mathbb R}(X)\subseteq[2,3]\cup[4,5]$. To enclose the $k$th eigenvalue specifically, use the [indexed certificate](operations.md#numbered-eigenvalues).

For an interval matrix $P$, write $\mathcal{F}(P)$ for the set of real matrices with one entry in each prescribed interval. For example, `product_proof(P,Q,S)` proves

```math
\forall X\in\mathcal{F}(P),\quad \forall Y\in\mathcal{F}(Q),\quad
XY\in\mathcal{F}(S)\,.
```

| Julia call | Supplied answer | Theorem |
|---|---|---|
| `sum_proof(A, B, C)` | Matrix of intervals | Every entry of the sum lies in `C`. |
| `difference_proof(A, B, C)` | Matrix of intervals | Every entry of the difference lies in `C`. |
| `product_proof(A, B, C)` | Rectangular matrix of intervals | The ordinary matrix product lies in `C`. |
| `quotient_proof(A, B, C)` | Matrix of intervals | Every admissible divisor has nonzero determinant and the right quotient $AB^{-1}$ lies in `C`. |
| `eigen_proof(A, ranges)` | One interval per row | Every real eigenvalue lies in the union of the supplied intervals, using row-wise Gershgorin bounds. |
| `eigen_proof(A, Bounds(lo,hi))` | One global interval | Every real eigenvalue lies in that interval, using bounds on diagonal and off-diagonal entries. |
| `eigen_proof(A, ComplexBox(re,im))` | Global complex rectangle | Every complex eigenvalue of every admissible real matrix lies in the rectangle. |
| `eigen_proof(A, [lo,hi]; isolate=true)` | Two disjoint intervals, lower first | For every admissible real 2×2 matrix there is exactly one real eigenvalue in each interval, and the two exhaust the real spectrum. |

Addition, subtraction, and multiplication treat distinct input occurrences independently. For example, `formalize(:sub,A,A;result=C)` quantifies over two independent matrices from the same family. General spectral enclosures give inclusion. The dedicated 2×2 mode also proves existence and separation. For dense compact families, pass a single `Bounds(lo,hi)` to use the block spectral checker without expanding the matrix. Sparse row enclosures retain their individual endpoints. Counting individual eigenvalues in higher dimensions requires additional evidence beyond the global and row inclusion checks.

## Large matrices

In Julia, pass a native `SparseMatrixCSC` or `Diagonal` when available. External producers can preserve the same structure through TOML layouts such as `sparse`, `diagonal`, or `symmetric_tridiagonal`. A few constructors also express large dense families exactly.

| Representation | Example | Interpretation |
|---|---|---|
| Symmetric tridiagonal | `SymTridiagonal(diagonal, offdiagonal)` | The ranked checker stores one interval per diagonal or adjacent pair. |
| Sparse coordinates | `sparse_bounds(m,n,[(i,j,(lo,hi)), ...])` | One-based coordinates. Every missing entry is exactly zero. Duplicate coordinates are rejected. |
| Constant dense bounds | `UniformMatrix(m,n,(-1,2))` | Each of the m×n entries may independently take any value in the interval. |
| Periodic dense bounds | `TiledMatrix(tile,row_copies,col_copies)` | Repeat the small interval tile vertically and horizontally. Real values vary independently across copies. |
| Dense background with exceptions | `background_bounds(m,n,(-r,r),entries)` | All unlisted positions have the stated interval. A listed position replaces it, including when the replacement is exactly zero. |
| Ordinary dense arrays | `Matrix` of intervals, finite point numbers, or endpoint pairs | The exporter reads the entries of the supplied matrix. |

This bidiagonal interval family has at most two stored entries per row.

```julia
n = 10_000
A = sparse_bounds(n,n,Iterators.flatten((
    ((i,i,(2,3)) for i in 1:n),
    ((i,i+1,(-1//4,1//4)) for i in 1:n-1))))
p = eigen_proof(A,fill((7//4,13//4),n))
verify(p)
```

A dense tiled product can be checked from the command line without materializing its billion entries.

```sh
julia --project=. bin/intval2lean.jl check examples/tiled.toml DenseProduct.lean
```

The current measurements cover every registered operation and give separate Julia and Lean timings for representative sizes. [Verification benchmarks](benchmarks.md)

### Version 0.4 replay measurements

A 16,384-dimensional symmetric tridiagonal pencil took **2.24 s** to verify that its 8,192nd eigenvalue lies in **[0,2]**. The first 8,192 diagonal entries of `A` equal 8, the rest equal 2, every adjacent coupling equals 1, and `B = 2I`. The generated module was **1,650 bytes**. The proof checks the effect of every coupling through a shared row bound and combines two counts. A separate 16,384-dimensional diagonal pencil with independently varying entries took **2.29 s**. These are fresh-process, single-run measurements on the host described below. The [indexed example](../examples/indexed_eigen.jl) includes both claims. A second tridiagonal family has uncertain diagonal and adjacent entries and verifies the narrower interval **[1.499999, 1.500001]** for the same index. Its module is 2,183 bytes. At order **50,000**, the same family certifies rank **25,000** in the same interval. Its certificate was **2,194 bytes**. Julia generated it in 2.510 s and Lean replayed it in **2.835 s** in one run. Reproduce it with `julia --project=. benchmark/scaling.jl indexed-tridiagonal 50000`.

The following comparison uses the same submitted inputs and bounds with the v0.3 and v0.4 emitters. Each time is the median of three fresh `lake env lean -DwarningAsError=true` processes, alternating replay order with prebuilt dependencies. Source sizes count the entire generated module. Recreate the inputs with `julia --project=. benchmark/replay_inputs.jl /tmp/intval2lean-claims`. [Benchmark inputs](../benchmark/replay_inputs.jl)

| Claim | v0.3 bytes | v0.4 bytes | v0.3 replay | v0.4 replay |
|---|---:|---:|---:|---:|
| Signed point product (12 × 16 by 16 × 10) | 35,824 | 2,755 | 14.71 s | 2.19 s |
| Induced 2-norm, bidiagonal (16,384) | 104,161 | 731 | 5.26 s | 1.97 s |
| Induced 2-norm, interval diagonal (16,384) | 65,192 | 597 | 4.55 s | 2.17 s |
| Frobenius norm, bidiagonal (16,384) | 87,565 | 12,604 | 4.89 s | 2.28 s |
| Entrywise 1-norm, tiled intervals (256 × 256) | 31,454 | 3,602 | 3.02 s | 2.08 s |
| Tight induced 2-norm, Gram/LDL fallback (2 × 2) | 19,248 | 19,248 | 3.33 s | 3.10 s |

### Earlier release measurements

These are successful end-to-end checks on an AMD Ryzen 7 H 255 Linux host, with two CPU cores available to the process, one Julia thread, and prebuilt Lean dependencies. Each replay starts a fresh Lake/Lean process and checks a generated module. The times include Lean startup and imports. They exclude Julia generation, dependency downloads, and the initial library build. Each row is one measured run. The following measurements are from version 0.2.

| Claim | Matrix order | Generated Lean source | Kernel replay |
|---|---:|---:|---:|
| Sparse addition, irregular intersecting supports | 20,000 | 336,269 bytes | 2.18 s |
| Sparse subtraction, irregular intersecting supports | 20,000 | 336,299 bytes | 2.09 s |
| Dense product, constant interval families | 50,000 | 971 bytes | 2.41 s |
| Dense product, nonconstant 2×2 interval tiles | 32,768 | 36,571 bytes | 4.06 s |
| Sparse product of two weighted bidiagonal matrices | 32,768 | 38,158 bytes | 3.49 s |
| Sparse spectral enclosure, 200,000 stored entries with irregular column positions | 50,000 | 600,935 bytes | 1.91 s |
| Right quotient by a nonconstant diagonal divisor | 10,000 | 36,686 bytes | 2.89 s |
| Right quotient by an uncertain, nondiagonal divisor | 16,384 | 56,920 bytes | 4.52 s |

Version 0.3 recorded the following end-to-end measurements, including the check of each theorem's transitive axioms. The Julia times include generating the proof in a process after loading the library.

| Operation and input | Matrix order | Source bytes | Julia generation | Lean replay |
|---|---:|---:|---:|---:|
| Frobenius norm, independent entries in [3,4] | 50,000 | 1,579 | 0.25 s | 2.04 s |
| Induced 2-norm, diagonal entries in [2,3] | 16,384 | 65,192 | 0.47 s | 5.85 s |
| Determinant, unit upper bidiagonal | 32,768 | 7,501 | 0.98 s | 2.27 s |
| Trace, same upper bidiagonal | 32,768 | 7,641 | 0.29 s | 2.53 s |

Run these with benchmark names `frobenius`, `spectral-norm`, `det`, or `trace`. The first case represents 2.5 billion independently variable entries by one interval and two dimensions.

To reproduce a case, run `julia --project=. benchmark/scaling.jl irregular-eigen 50000`. The [benchmark script](../benchmark/scaling.jl) prints source bytes, Julia generation time, and kernel replay time. The other case names are `sparse-add`, `sparse-sub`, `dense-product`, `tiled-product`, `sparse-product`, `diagonal-quotient`, and `interval-quotient`.

Dimension alone is a poor cost predictor. A dense matrix with unrelated coefficients requires reading its entire input. For general products, time and proof size depend on the number of distinct interacting blocks. In the worst case the block product can still require cubic work. Arbitrary dense 50,000×50,000 products with unrelated coefficients have **not** been benchmarked. Use `proof_info(p)` to inspect the actual artifact.

## How verification works

- **Entrywise operations.** The palette checker collects distinct triples of left interval, right interval, and submitted interval. Lean checks the rational endpoint inequalities once per triple. A packed table selects the proved triple at each position. The sparse form stores exceptions to a default triple.
- **Dense point products.** Julia clears common denominators, chooses a radix strictly larger than every possible signed coefficient error, and packs each row into an integer. Lean checks the size bound and each row identity. Uniqueness of the bounded digits proves every entry of the product. For longer inputs, separate row declarations use Horner evaluation and shared repeated rows. The cost of large-integer arithmetic grows with row length.
- **Interval products.** Matching `TiledMatrix` periods with at most 256 scalar terms per pair of tiles use a single tile certificate and an exact inner repetition count. The dense checker can use two endpoint products when all input entries are nonnegative. The general block checker recursively partitions matrices into four rectangular blocks. It represents equal submatrices once, skips zero products, reuses previously proved block operations, and emits a separate final inclusion proof against the caller's answer. A uniform block pair needs one scalar product certificate and its inner dimension. The Lean lemmas also cover odd dimensions and rectangular splits.
- **Norms and sums.** Frobenius norms and entrywise sums use one checked contribution per distinct block. For the induced 2-norm of a narrow band matrix, one absolute cap per offset bounds the row and column sums. A lower bound can use a single witnessed entry. Tighter requested bounds retain the Gram/LDL fallback.
- **Sparse spectra.** Julia groups rows by their interval coefficients and supplied bounds. Rows with matching numerical evidence can share a proof even when their column positions differ. Lean uses literal position data to define the matrix and a general theorem showing that relocating the coefficients preserves the row bound.
- **Right quotients.** A diagonal divisor needs scalar reciprocal checks and a proof that every admissible diagonal entry is nonzero. For general structured divisors, Julia prepares bounds on the residuals, and Lean uses a preproved column-norm estimate. The preconditioner, center, and residual calculations are all checked against the matrix definitions.
- **Trust and failure.** Lean checks rational arithmetic and instantiates proved lemmas. The emitted proofs use kernel reduction, with no `native_decide` or Julia-provided axioms. Each module uses `#intval2lean_check result` to reject any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`. It also prints the resulting list. The tested final theorems depend on `propext`, `Classical.choice`, and `Quot.sound`. A claim is verified only after successful replay. A failed sufficient test leaves the supplied conclusion unproved. The exporter never relaxes an output interval to obtain a success.

Lean performs exact rational comparisons and typechecks the proof terms. Elementary-function and calculus certificates also use LeanCert's checked rational evaluators during replay. The block linear-algebra paths precompute numeric witnesses in Julia. It can certify a product of 50,000-dimensional constant interval matrices by applying one general dot-product bound with inner dimension 50,000. A different heuristic or external interval solver can produce the enclosure without changing the Lean lemmas.

The theorem concerns the exact data serialized into the Lean module. The external solver is free to use floating point. Pass its outward-rounded endpoints as stored. Floating-point endpoints and point entries are translated to their exact stored binary rationals. A rounded point product from BLAS may need outward bounds before it can pass replay. To state the mathematical number one tenth in Julia, use `1//10`. All interval endpoints must be finite and ordered.

### Supplying a residual certificate

For a proposed enclosure of $AB^{-1}$, supply a point right preconditioner $R$, a point center $X$, and a rational error radius $r$. For every admissible choice of $A$ and $B$, Lean checks a contraction in the induced column $1$-norm and a bound on each residual entry.

```math
\lVert I-BR\rVert_1\le q<1,\qquad
\forall i,j,\quad \bigl|(AR-XBR)_{ij}\bigr|\le r(1-q)\,.
```

These inequalities give $\det B\ne 0$ and $`\lvert(AB^{-1}-X)_{ij}\rvert\le r`$ for every entry. A final containment check places each $`[X_{ij}-r,X_{ij}+r]`$ inside the submitted output interval. [Residual lemma](../Intval2Lean/Residual.lean)

```julia
using LinearAlgebra
identity = Diagonal(ones(Int,n))
witness = ResidualCertificate(identity,identity,1//100)
p = quotient_proof(identity,divisor,external_inverse_enclosure; certificate=witness)
verify(p)
```

The [complete 10,000-dimensional example](../examples/scalable.jl) defines the divisor and the external enclosure and checks the proof. Supplying the witness lets an existing solver choose R and X. With no witness, the residual path uses the exact inverse of the midpoint for matrices of order at most 32. On larger matrices it tries a diagonal preconditioner from the midpoint diagonal of B, the supplied output midpoint as X, and a radius admitted by that output. A zero diagonal midpoint or an insufficient contraction returns `ProofWitnessUnavailable`. A tighter or row-dependent result may require a different witness or the small dense checker.

## API and file formats

- `formalize(op,A[,B];result,name,certificate,backend)` builds a `Formalization`. The Julia fields `operation` and `result` describe the generated artifact. A result matrix supports normal Julia indexing, including when it is stored as a compressed view. The exported Lean definitions and theorem in `source` specify exactly what `verify(p)` checks.
- `backend=:auto` selects a checker by operation, storage, and size. `:quad` selects the structured routes, `:palette` selects entrywise addition or subtraction, and `:dense` selects the original explicit dense checker. Use `backend=:radix` to require the exact packed point-product checker. Use `backend=:packed` for signed intervals with an explicit output and `center_radius_product(A,B)` for a symbolic output. `write_center_radius_product` and `write_packed_product` emit bundles that `verify` can replay. The dense checker accepts external term-by-term witnesses. A scalar global spectral interval and a `ResidualCertificate` use structured verification. [Dense product design](dense-products.md)
- `proof_info(p)` reports the checker, output shape, source bytes, and number of private theorem declarations. `write_lean(path,p)` emits a module. `verify(p; lake="lake",project=...)` runs the pinned kernel check. Pass a vector of proofs to either function to share one module and one Lean startup. Batch entries have separate namespaces.
- `read_claim(path)` or `read_claim(io)` reads a TOML claim, including scalar, vector, matrix, expression, and calculus claims. All supported operation IDs can be listed with `operations()` or the CLI. Supported matrix formats are `dense`, `sparse`, `diagonal`, `symmetric_tridiagonal`, `uniform`, `tiled`, and `background`. Spectral results use `ranges` or a single `interval`. Endpoints accept integers, quoted rationals such as `"-1/16"`, and tagged binary64 bit patterns.
- The explicit dense product accepts a term witness array of shape `(m,p,n)`. The dense right quotient accepts a named tuple with fields `R,X,C,ct,ar,at,xc,xt,e,w,d,r` for the preconditioner, center, three intermediate products with their terms, the residual, the absolute majorant, the positive margin, and row radii. The 2×2 isolation checker accepts four five-interval determinant witnesses at the supplied endpoints.

```sh
julia --project=. bin/intval2lean.jl inspect examples/tiled.toml
julia --project=. bin/intval2lean.jl emit examples/product.toml Product.lean
julia --project=. bin/intval2lean.jl replay Product.lean examples/product.toml
julia --project=. bin/intval2lean.jl check examples/quotient.toml Quotient.lean
```

`emit` writes source. `check` saves its optional output file after a successful replay. The CLI returns a nonzero status on malformed input or a rejected proof.

## Examples and tests

- [Float64 matrix product](../examples/float-product.jl) generates a candidate, verifies its exact input and output endpoints, and optionally saves the proof. Run `julia --project=. examples/float-product.jl`.
- [Worked examples in Julia](../examples/basics.jl) cover matrices, norms, complex spectra and calculus. [TOML norm](../examples/norm.toml) and [TOML derivative](../examples/derivative.toml) are ready for the CLI.
- [Mathlib consumer example](../examples/MathlibClient.lean) uses a compiled certificate module. Run `julia --project=. examples/mathlib.jl`.
- [Small interval-arithmetic examples](../examples/generate.jl) produce sums, differences, products, right quotients, row spectral enclosures, and separated eigenvalue pairs using IntervalArithmetic.jl. Run `julia --project=benchmark examples/generate.jl OUTPUT_DIRECTORY` in the [optional environment](../README.md#optional-intervalarithmeticjl-support).
- [Scalable Julia example](../examples/scalable.jl) combines three proofs in one replay. [Dense tiled TOML input](../examples/tiled.toml) and [interval inverse TOML input](../examples/quotient.toml) exercise the same public CLI.
- Run `julia --project=. -e 'using Pkg; Pkg.test()'` after `lake build`. Tests include incorrect result endpoints, singular divisors, insufficient residual radii, malformed input, and Lean coordinate checks against the original sparse data.
