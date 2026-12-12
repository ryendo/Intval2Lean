# Intval2Lean

<a id="benefits"></a>Intval2Lean is a Julia library that takes the inputs and proposed result of a verified numerical computation and writes a `.lean` file containing **the mathematical claim and its proof**. The **Lean 4 kernel** checks the proof against the exact input and output bounds. You can <ins>reuse the theorem as a Mathlib lemma</ins> without trusting the verified computation library that supplied the result, such as IntervalArithmetic.jl, INTLAB, kv or GNU Octave’s interval package.

[Verification, panel products and shared eigenvalue certificates](docs/verification.md)

## Getting started

Install **Julia 1.10 or later in the 1.x series** and [Elan](https://github.com/leanprover/elan). The repository pins Lean, Mathlib and LeanCert.

```sh
git clone https://github.com/ryendo/Intval2Lean.git
cd Intval2Lean
julia --project=. -e 'using Pkg; Pkg.instantiate()'
lake exe cache get
lake build
```

**Verify your first certificate.** From the repository root, run the checker on the supplied interval matrix product. It saves the proof as `SquareProduct.lean`. [Example input](examples/square-product.toml)

```console
$ julia --project=. bin/intval2lean.jl check examples/square-product.toml SquareProduct.lean
'Intval2Lean.Generated.Case_SquareProduct.result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The output lists the theorem’s axiom dependencies. The audit permits only the three shown above. [Axiom audit](Intval2Lean/Audit.lean)

<details>
<summary>Migrating from Int2Lean</summary>

Update Julia and Lean imports to `Intval2Lean` and regenerate certificates, or replay archived files at [the pre-rename revision](https://github.com/ryendo/Intval2Lean/tree/1f7a40e0eef857284e4cebcb52479abe51d4e187).

</details>

## Example Usage: Verify an interval matrix product

Let $A$, $B$ and $C$ be $2\times2$ interval matrices. Write $X\in A$ when the real matrix $X$ satisfies $X_{ij}\in A_{ij}$ for every $i,j$. IntervalArithmetic.jl proposes $C$. **Intval2Lean proves that $C$ encloses every product $XY$** with $X\in A$ and $Y\in B$.

```math
\forall X\in A,\quad \forall Y\in B,\quad
(XY)_{ij}=\sum_{k=1}^{2}X_{ik}Y_{kj}\in C_{ij}
\quad (i,j=1,2).
```

```julia
using IntervalArithmetic, Intval2Lean

A = [interval(1.249, 1.25) interval(0.249, 0.25);
     interval(0.249, 0.25) interval(1.249, 1.25)]
B = [interval(-0.002, 0.002) interval(-0.001, 0.001);
     interval(-0.001, 0.001) interval(-0.002, 0.002)]
C = A * B
p = product_proof(A, B, C; name="SquareProduct")
verify(p)
write_lean("SquareProduct.lean", p)
```

The supplied matrix `C` determines the conclusion of `product_proof(A,B,C)`. Its four binary64 intervals appear in Lean with **exact rational endpoints**. For a product whose bounds can stay as formulas, `center_radius_product(A,B)` provides a separate API. It takes only the inputs and proves an interval formula for each entry. [Dense product APIs and measurements](docs/dense-products.md)

### The generated proof file

This is the theorem and proof emitted by the Julia example. `Family inputA` pairs a real matrix with the proof that each entry belongs to its input interval. `Encloses output` expresses the same entrywise condition on the product. [Complete generated file](examples/SquareProduct.lean)

```lean
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
#intval2lean_check result
#print axioms result
```

<details>
<summary>Complete standalone proof with the repeated intervals written once</summary>

The following equivalent file factors the literal matrices into `grid` and the symmetric intervals into `pm`. The definitions represent the same inputs, proposed output and eight term bounds as the generated file.

```lean
import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_SquareProduct

private def grid (diag off : Box) : Boxes 2 2 := ![![diag, off], ![off, diag]]
private def pm (r : ℚ) : Box := ⟨-r, r⟩
-- One quarter of the binary64 endpoint written as 0.001 in Julia.
private def u : ℚ := 1152921504606847 / 2^62

def inputA :=
  grid ⟨2812497967292875 / 2^51, 5/4⟩ ⟨2242792614430507 / 2^53, 1/4⟩
def inputB := grid (pm (8*u)) (pm (4*u))
def output :=
  grid (pm (1585267068834415 / 2^59)) (pm (4035225266123965 / 2^61))

def termBounds : Terms 2 2 2 :=
  ![![![pm (10*u), pm u], ![pm (5*u), pm (2*u)]],
    ![![pm (2*u), pm (5*u)], ![pm u, pm (10*u)]]]

theorem inputA_valid : Valid inputA := by decide +kernel
theorem inputB_valid : Valid inputB := by decide +kernel

theorem result (X : Family inputA) (Y : Family inputB) :
    Encloses output (X.val * Y.val) :=
  enclosed_mul termBounds (by decide +kernel) X Y

#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_SquareProduct
```

</details>

## How it works

An external library proposes a result. Intval2Lean translates the supplied data, builds a proof from them and submits it to Lean. The same workflow applies when the computation runs outside Julia.

**1. Compute a candidate.** In MATLAB with INTLAB initialized, this script multiplies the two interval matrices from the Julia example and exports the input and output endpoints produced in MATLAB. Run it from the repository root.

```matlab
addpath('interop/intlab')
A = [infsup(1.249, 1.25), infsup(0.249, 0.25);
     infsup(0.249, 0.25), infsup(1.249, 1.25)];
B = [infsup(-0.002, 0.002), infsup(-0.001, 0.001);
     infsup(-0.001, 0.001), infsup(-0.002, 0.002)];
C = A * B;

intval2lean_write_product('square-product.toml', A, B, C, 'SquareProduct');
```

**2. Translate the proposed result.** The exporter records the exact endpoint values. Julia reads them as the Lean definitions `inputA`, `inputB` and `output`. For this example the statement is `∀ (X : Family inputA) (Y : Family inputB), Encloses output (X.val * Y.val)`. The command writes that theorem together with its proof.

```sh
julia --project=. bin/intval2lean.jl emit square-product.toml SquareProduct.lean
```

**3. Check and reuse the proof.** Julia supplies an interval for each term $X_{ik}Y_{kj}$. The proof term `enclosed_mul termBounds (by decide +kernel) A B` applies a general Mathlib-based product lemma. Lean checks the endpoint inequalities and the sums, and its kernel checks the resulting proof. Compile the module once to make the theorem importable.

```sh
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/SquareProduct.olean SquareProduct.lean
```

A downstream file can now use the theorem directly on ordinary real matrices. [More Mathlib examples](examples/MathlibClient.lean)

```lean
import SquareProduct
open Intval2Lean Intval2Lean.Generated.Case_SquareProduct

example (X Y : Matrix (Fin 2) (Fin 2) ℝ)
    (hX : Encloses inputA X) (hY : Encloses inputB Y) :
    Encloses output (X * Y) :=
  result ⟨X, hX⟩ ⟨Y, hY⟩
```

## Why checking in the Lean kernel can be fast

Each operation uses a proved lemma that turns the numerical claim into smaller checks. Julia prepares the witnesses. The work left to Lean depends on the conclusion you request.

- **Check a supplied numerical matrix product.** For the $2\times2$ example, the proposition `DotOK` checks four endpoint products per term and both bounds on each sum. For a larger signed dense matrix, `product_proof(A,B,C; backend=:packed)` encodes whole rows as integers. Lean checks the packed row calculations and bounds on their digits. The lemma below turns those checks into inclusion in **every submitted interval** $C_{ij}$. This avoids emitting $n^3$ term intervals. The integers grow with the row length, so kernel time still depends on their bit lengths. [Signed interval packing](Intval2Lean/PackedInterval.lean)

  ```lean
  theorem result (X : Family inputA) (Y : Family inputB) :
      Encloses output (X.val * Y.val) :=
    enclosed cfg right rows (by decide +kernel) (by decide +kernel) X Y
  ```

- **Reuse the right factor across rows of an unstructured dense product.** With `product_proof(A,B,C; directory="proof")`, Julia first tries to bound the product using four integer matrix products. If the grid or its bounds are insufficient, it uses exact packed interval products. Passing `channels=...` selects the supplied witnesses for verification. On the four-product path, one packed multiplication checks several terms for every output column. The first check below ties a word to the original left endpoints. The second checks its product against the shared right-hand blocks and proposed row of integers. Two comparisons place the resulting bounds inside the original $C$. [Construction and worked two-term example](docs/dense-products.md#checking-several-inner-coefficients-in-one-integer-multiplication)

  ```lean
  ConvolutionCertificate.identified radix bank .mid a1 (src1 .mid) (z1 .mid)
    (by decide +kernel) (by decide +kernel)
  ```

- **Prove a formula for each output interval.** For `center_radius_product(A,B)`, let $A_0,B_0$ be the midpoint matrices and $U,V$ their entrywise radii. Define $D=A_0B_0$ and $R=\lvert A_0\rvert V+U\lvert B_0\rvert+UV$, where absolute values are entrywise. Expanding $XY-D$ gives $D_{ij}-R_{ij}\le (XY)_{ij}\le D_{ij}+R_{ij}$ for every $i,j$. Lean applies the following lemma once, leaving the matrix products in the conclusion unevaluated. To obtain the exact rational bounds at one position in Julia, index `center_radius_product(A,B).result[i,j]`. [Center–radius proof](Intval2Lean/CenterRadius.lean)

  ```lean
  theorem result (X : Family inputA) (Y : Family inputB) :
      Encloses (productBox coverA coverB) (X.val * Y.val) :=
    enclosed coverA coverB X Y
  ```

- **Exploit structure when it is present.** Nonnegative matrices need just the products of their lower and upper endpoint matrices. A tiled product shares a dot-product proof across all repetitions. A numbered-eigenvalue certificate uses eigenvalue counts at the two ends of the proposed bracket. For a symmetric pencil it also proves that the mass matrix is positive definite. [Nonnegative products](Intval2Lean/NonnegativeProduct.lean) · [Tiled products](Intval2Lean/TiledProduct.lean) · [Indexed eigenvalue checks](docs/operations.md#numbered-eigenvalues)

### Interval matrix product benchmarks

The dense inputs below have independently sampled binary64 intervals at every position. **Build** includes Lean startup, imports, compilation and the axiom audit, after Julia has written the certificate. **Replay** is a second measurement with Lean’s independent `leanchecker` on all generated modules. Each value is one measured run. [Inputs, timings and reproduction commands](docs/dense-products.md#measurements)

| Order | What Lean proves for every entry | Build | Replay |
|---:|---|---:|---:|
| 64 | Inclusion in all 4,096 numerical intervals from Julia’s `C = A * B` | 17.95 s | 16.48 s |
| **128** | Inclusion in all **16,384 supplied numerical intervals** | **80.13 s** | 70.33 s |
| 1,024 | Inclusion in the exact center–radius formula at all 1,048,576 positions | 1.93 s | 5.31 s |
| **10,000** | Inclusion in the exact center–radius formula at all **100 million positions** | **55.07 s** | 134.94 s |

The **55.07 s** measurement certifies a formula for the two bounds at every position. On the same order-10,000 inputs, IntervalArithmetic.jl computed all **100 million numerical intervals in 126.07 s**. The four-product witness passed an external comparison with every submitted bound. The largest complete kernel verification of a supplied numerical output in the table is order 128. [Exact theorem, witness construction and reproduction commands](docs/dense-products.md#certifying-the-intervals-returned-by-a-dense-julia-product)

## Scope and verification

**Each theorem states its domain and hypotheses.** Write $X\in A$ for entrywise membership. The indexed-eigenvalue guarantee, for example, ranges over the symmetric members of the input boxes. Timings use fresh Lean processes on one logical CPU with dependencies prebuilt. The random order-128 product reports a single run. Other times are medians of three runs. They include startup, imports and the axiom audit. Timing starts after Julia writes the certificate.

| Feature | What Lean proves | Example calculation (Lean verification time) |
|---|---|---|
| [**Interval geometry**](docs/operations.md#interval-geometry) | $K=I\cap J$, $H=\mathrm{hull}(I,J)$, or $I=I_L\cup I_R$ for midpoint bisection. | Intersect $[-2,3]$ and $[1,4]$ — **1.65 s** |
| [**Scalar and entrywise arithmetic**](docs/operations.md#scalar-functions-and-entrywise-maps) | $f(x)\in J$ on the certified domain. Entrywise, $f(X_{ij})\in C_{ij}$. For a complex result $w$, $\Re w\in I_r$ and $\Im w\in I_i$. | Bound $\sin x$ on $[-10,10]$ — **2.44 s**<br>Square each entry of a uniform interval matrix (order 50,000) — **1.96 s** |
| [**Matrix and vector arithmetic**](docs/operations.md#vector-and-matrix-operations) | $X+Y\in C$, $X-Y\in C$, $XY\in C$, $X^\mathsf{T}\in C$, $Xv\in C$, $uv^\mathsf{T}\in C$, or $u^\mathsf{T}v\in J$. | Multiply two independently sampled $128\times128$ interval matrices and verify all 16,384 numerical output intervals — **80.13 s**. [Random dense products](docs/dense-products.md#measurements) |
| [**Norms, reductions and determinants**](docs/operations.md#norms-reductions-and-determinants) | $q(X)\in J$ for $q(X)=\lVert X\rVert_F$, $\lVert X\rVert_{p\to p}$ ($p=1,2,\infty$), $\sum_{i,j}X_{ij}$, $\mathrm{tr}(X)$, or $\det X$. | Bound the Frobenius norm of a uniform interval matrix (order 50,000) — **2.19 s**<br>Compute a bidiagonal determinant (order 32,768) — **2.30 s** |
| [**Linear solves, inverses and right quotients**](docs/operations.md#linear-solves-inverses-and-right-quotients) | $\det X\ne0$ and $X^{-1}Y\in C$ for a solve, or $X^{-1}\in C$ for an inverse. For a right quotient, $\det Y\ne0$ and $XY^{-1}\in C$. Condition bounds certify $\kappa_p(X)=\lVert X\rVert_{p\to p}\lVert X^{-1}\rVert_{p\to p}\in J$. | Invert a diagonal matrix (order 16,384) — **2.27 s**<br>Bound a right quotient with an interval bidiagonal divisor (order 16,384) — **5.61 s** |
| [**Definiteness and spectra**](docs/guide.md#matrix-arithmetic-and-spectral-guarantees) | For symmetric $X$, $X\succeq0$ or $X\succ0$. Real and complex spectral enclosures give $\sigma_{\mathbb R}(X)\subseteq\bigcup_i J_i$ or $\sigma_{\mathbb C}(X)\subseteq R$. The $2\times2$ isolation checker proves $\lambda_1\in J_1$, $\lambda_2\in J_2$, and $\lambda_1<\lambda_2$. | Prove an interval diagonal matrix is positive definite (order 50,000) — **2.46 s**<br>Bound the real eigenvalues of a sparse matrix (order 50,000) — **1.99 s** |
| [**Numbered eigenvalues**](docs/operations.md#numbered-eigenvalues) | For symmetric $X,Y$, $Y\succ0$ and $\ell\le\lambda_k(X,Y)\le u$, where the roots of $\det(X-tY)=0$ are sorted with multiplicity. The ordinary case uses $Y=I$. | Bound the 25,000th eigenvalue of a tridiagonal pencil (order 50,000) — **2.18 s** |
| [**Expressions and calculus**](docs/operations.md#expressions-and-calculus) | $f(x)\in J$, $\partial_j f_i(x)\in C_{ij}$, $\int_a^b f(t)\,dt\in J$, or $\exists!\,x\in J,\ f(x)=0$. | Bound all 16 entries of a $4\times4$ Jacobian — **2.64 s**<br>Bound $\int_0^1 x^2\,dx$ using 16 subintervals — **2.98 s** |

**Computing environment.** AMD Ryzen 7 H 255, Ubuntu 26.04 LTS (x86-64), Julia 1.10.14 and Lean 4.33.1. Each checker used one logical CPU, one worker and prebuilt dependencies.

For repeated checks, use `verify(proofs)` when all results are ready, or `with_verifier() do session` and `verify(session,p)` as results arrive. On **102 certificates covering all 92 operation IDs**, separate Lean invocations took **196.73 s**, a session reusing imports took **67.11 s**, and one batch took **14.31 s**. Lean checks each proof and audits each certificate’s `result`. A separate regression compared the **175 public theorem declarations** from these examples before and after optimization. Lean checked that each old proof has the new theorem’s type and conversely. [Per-operation measurements and theorem comparisons](docs/benchmarks.md#repeated-checks-across-the-operation-registry)

[Full benchmarks and reproducible inputs](docs/benchmarks.md) · [Operation reference](docs/operations.md) · [Slides (PDF)](docs/slides/intval2lean.pdf)

## License

Copyright © 2026 Ryoki Endo. Intval2Lean’s Julia code, Lean formalizations, examples and documentation are licensed under the [Apache License 2.0](LICENSE).
