# Intval2Lean

<a id="benefits"></a> **Intval2Lean** is a Julia library that generates <u>**optimized proof terms**</u> for linear algebra computations on interval matrices, designed to be checked efficiently by the <u>**Lean kernel**</u>.

## Getting started

Install **Julia 1.10 or later in the 1.x series** and [Elan](https://github.com/leanprover/elan). The repository pins Lean, Mathlib and LeanCert.

```sh
git clone https://github.com/ryendo/Intval2Lean.git
cd Intval2Lean
julia --project=. -e 'using Pkg; Pkg.instantiate()'
lake exe cache get
lake build
```

## Example Usage: Verify an interval matrix product

Let $A$ and $B$ the interval matrices defined by

```math
A=
\begin{pmatrix}
[1.249,1.25] & [0.249,0.25]\\
[0.249,0.25] & [1.249,1.25]
\end{pmatrix},
\qquad
B=
\begin{pmatrix}
[-0.002,0.002] & [-0.001,0.001]\\
[-0.001,0.001] & [-0.002,0.002]
\end{pmatrix}.
```

**Intval2Lean generates an optimized Lean proof term certifying**

```math
AB\subset
\begin{pmatrix}
[-0.00275,0.00275] & [-0.00175,0.00175]\\
[-0.00175,0.00175] & [-0.00275,0.00275]
\end{pmatrix}
```

To run the example, start Julia from the repository root:

```sh
julia --project=.
```

Then run:

```julia
using Intval2Lean

A = [(1.249, 1.25) (0.249, 0.25);
     (0.249, 0.25) (1.249, 1.25)]

B = [(-0.002, 0.002) (-0.001, 0.001);
     (-0.001, 0.001) (-0.002, 0.002)]

C = product_candidate(A, B)
p = product_proof(A, B, C; name="FloatProduct")
verify(p; expected=(A, B, C))
write_lean("FloatProduct.lean", p)
```

The computation proceeds in four stages:

#### 1. Julia proposes a numerical enclosure

```julia
C = product_candidate(A, B)
```

returns a `2 × 2` matrix of `Float64` endpoint pairs, approximately

```text
[(-0.00275, 0.00275)  (-0.00175, 0.00175);
 (-0.00175, 0.00175)  (-0.00275, 0.00275)]
```

Internally, the bounds are widened slightly to account for ordinary floating-point rounding. The last few binary digits may therefore depend on the BLAS and hardware environment.

At this stage, `C` is only a numerical candidate. It has not yet been proved correct.

#### 2. Intval2Lean generates a Lean proof

```julia
p = product_proof(A, B, C; name="FloatProduct")
```

creates a `Formalization` object containing the proposed result together with generated Lean source code.

You can inspect the generated theorem with

```julia
println(p.source)
```

The central proof has the form

```lean
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
```

Here:

- `inputA` and `inputB` contain the exact binary values of the original `Float64` endpoints;
- `output` contains the exact binary values of the proposed bounds in `C`;
- `termBounds` contains interval witnesses for the individual products appearing in each dot product;
- `by decide +kernel` checks the resulting exact rational inequalities inside Lean.

#### 3. Lean verifies the claim

```julia
verify(p; expected=(A, B, C))
```

runs Lean on the generated certificate.

A successful run prints an axiom audit such as

```text
'Intval2Lean.Generated.Case_FloatProduct.result' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

and returns

```julia
true
```

#### 4. The verified proof is written to a Lean file

```julia
write_lean("FloatProduct.lean", p)
```

returns

```text
"FloatProduct.lean"
```

and writes a standalone Lean module containing the inputs, witnesses, result bounds, and proof.

Its essential structure is

```lean
import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_FloatProduct

def inputA : Boxes 2 2 := ...
def inputB : Boxes 2 2 := ...
def termBounds : Terms 2 2 2 := ...
def output : Boxes 2 2 := ...

theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B

#intval2lean_check result
#print axioms result

end Intval2Lean.Generated.Case_FloatProduct
```

The resulting theorem says

```math
\forall X \in A,\quad
\forall Y \in B,\quad
XY \in C.
```

So the full workflow is

```text
Julia computes a candidate C
        ↓
Intval2Lean generates witnesses and a Lean proof term
        ↓
Lean checks the exact input, witness, and output inequalities
        ↓
the Lean kernel accepts the theorem
        ↓
FloatProduct.lean can be reused as a verified result
```

## What is optimized in this example?

The numerical result is the same. What changes is the **proof representation presented to Lean**.

For example, the upper-left entry is

```math
(AB)_{11}=A_{11}B_{11}+A_{12}B_{21}.
```

A direct Lean proof can derive this enclosure from the original interval assumptions.
Intval2Lean instead performs the numerical search outside Lean and encodes the resulting checks in a **packed certificate** that is cheaper for the Lean kernel to verify.

\<table> \<tr> \<th width="50%">Intval2Lean: packed certificate\</th> \<th width="50%">Direct Lean formalization\</th> \</tr>

\<tr> \<td valign="top">

Julia first determines useful numerical bounds, for example

```math
A_{11}B_{11}
\subset [-0.0025,0.0025]
```

and

```math
A_{12}B_{21}
\subset [-0.00025,0.00025].
```

For the dot product this gives

```math
(AB)_{11}
\in[-0.00275,0.00275].
```

These numerical bounds are found **before Lean starts checking the proof**.

\</td> \<td valign="top">

Lean starts only from the original assumptions, for example

```math
1.249\le x\le1.25,
\qquad
-0.002\le y\le0.002,
```

and must derive

```math
-0.0025\le xy\le0.0025.
```

This requires reasoning about multiplication of real intervals and the relevant order/sign cases inside Lean.

\</td>
\</tr>

\<tr> \<td valign="top">

For large dense products, Intval2Lean does not emit a separate interval witness for every scalar product.

Instead, many numerical values are encoded together using **packed integer rows and radix representations**.

Schematically,

```text
bounds for many products
        ↓
pack into integer rows
        ↓
Lean checks packed arithmetic
        ↓
decode certified bounds
        ↓
matrix enclosure
```

Thus one arithmetic check can certify many elementary numerical relations at once.

\</td>
\<td valign="top">

A direct proof keeps the real matrix entries explicitly in the proof.

For example, it must construct statements of the form

```lean
have hprod1 :
    -0.0025 ≤ A₁₁ * B₁₁ ∧
                A₁₁ * B₁₁ ≤ 0.0025 := by
  ...

have hprod2 :
    -0.00025 ≤ A₁₂ * B₂₁ ∧
                 A₁₂ * B₂₁ ≤ 0.00025 := by
  ...
```

and then prove

```lean
-0.00275 ≤
    A₁₁ * B₁₁ + A₁₂ * B₂₁

A₁₁ * B₁₁ + A₁₂ * B₂₁
    ≤ 0.00275.
```

The same reasoning is repeated entry by entry.

\</td> \</tr>

\<tr> \<td valign="top">

The packed generated proof has the form

```lean
theorem result
    (X : Family inputA)
    (Y : Family inputB) :
    Encloses output (X.val * Y.val) :=
  enclosed cfg right rows
    (by decide +kernel)
    (by decide +kernel) X Y
```

The large numerical certificate is reduced to finite computations on encoded integers and exact rational bounds.

The Lean kernel checks the resulting proof.

\</td>
\<td valign="top">

The direct proof instead contains the interval-product reasoning itself:

```text
input interval assumptions
        ↓
real multiplication bounds
        ↓
order / sign reasoning
        ↓
bounds for scalar products
        ↓
bounds for dot products
        ↓
bounds for every output entry
        ↓
matrix enclosure
```

Much more of the numerical argument must therefore be elaborated and represented directly inside Lean.

\</td> \</tr> \</table>

The two approaches prove the **same matrix-enclosure statement**:

```math
\forall X\in A,\ \forall Y\in B,
\qquad
XY\in C.
```

The difference is where the numerical work is represented:

```text
          Packed certificate                    Direct Lean proof

find useful bounds outside Lean             derive bounds inside Lean
              ↓                                      ↓
encode many checks together                 reason about real products
              ↓                                      ↓
packed integer arithmetic                   handle order and sign cases
              ↓                                      ↓
small number of kernel checks               construct entrywise bounds
              ↓                                      ↓
kernel verifies certificate                 kernel verifies full proof
```

This difference is already visible in the order-8 benchmark:

| Proof representation      |      Build |     Replay |
| ------------------------- | ---------: | ---------: |
| Direct Lean formalization |    14.25 s |    18.12 s |
| **Packed certificate**    | **2.43 s** | **6.16 s** |

Both versions were checked against the same independently reconstructed proposition.

For Build time, the packed representation reduces

```math
14.25\ \mathrm{s}
\longrightarrow
2.43\ \mathrm{s},
```

an approximately

```math
5.9\times
```

speedup.

Thus the optimization is not a change in the mathematical result:

```math
\boxed{
\text{same theorem}
\;+\;
\text{different proof representation}
\;\Longrightarrow\;
\text{different kernel verification cost}
}
```

For larger dense products, Intval2Lean further uses packed integer rows, radix encodings, and panel decomposition so that Lean does not need to receive and elaborate one explicit proof object for every scalar product.



### Interval matrix product benchmarks

These reference measurements use the original IntervalArithmetic.jl benchmarks. The timings do not measure the new Float64 candidate generator. The dense inputs have independently sampled binary64 intervals at every position. **Build** includes Lean startup, imports, compilation and the axiom audit, after Julia has written the certificate. **Replay** is a second measurement with Lean’s independent `leanchecker` on all generated modules. Each value is one measured run. [Inputs, timings and reproduction commands](docs/dense-products.md#measurements)

| Order | What Lean proves for every entry | Build | Replay |
|---:|---|---:|---:|
| 64 | Inclusion in all 4,096 numerical intervals from Julia’s `C = A * B` | 17.95 s | 16.48 s |
| **128** | Inclusion in all **16,384 supplied numerical intervals** | **80.13 s** | 70.33 s |
| 1,024 | Inclusion in the exact center–radius formula at all 1,048,576 positions | 1.93 s | 5.31 s |
| **10,000** | Inclusion in the exact center–radius formula at all **100 million positions** | **55.07 s** | 134.94 s |

The **55.07 s** measurement certifies a formula for the two bounds at every position. On the same order-10,000 inputs, IntervalArithmetic.jl computed all **100 million numerical intervals in 126.07 s**. The four-product witness passed an external comparison with every submitted bound. The largest complete kernel verification of a supplied numerical output in the table is order 128. [Exact theorem, witness construction and reproduction commands](docs/dense-products.md#certifying-the-intervals-returned-by-a-dense-julia-product)

## Scope and verification

Intval2Lean supports the following interval, linear-algebra, spectral, and calculus certificates.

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
