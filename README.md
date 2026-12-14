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

For example,

```math
(AB)_{11}
=
A_{11}B_{11}+A_{12}B_{21},
```

with

```math
A_{11}=[1.249,1.25],
\qquad
A_{12}=[0.249,0.25],
```

and

```math
B_{11}=[-0.002,0.002],
\qquad
B_{21}=[-0.001,0.001].
```

Hence

```math
A_{11}B_{11}
\subset[-0.0025,0.0025],
\qquad
A_{12}B_{21}
\subset[-0.00025,0.00025],
```

so

```math
(AB)_{11}
\in[-0.00275,0.00275].
```


Let us compare the **packed-certificate approach used by Intval2Lean** with a **naive direct Lean formalization** of the same interval-matrix enclosure.

<table>
<thead>
<tr>
<th width="50%">Intval2Lean: packed certificate</th>
<th width="50%">Direct Lean formalization</th>
</tr>
</thead>

<tbody>

<tr>
<td valign="top">

<b>1. Numerical bounds are chosen before Lean runs.</b>

Julia computes the four endpoint products for

<pre><code>A₁₁B₁₁</code></pre>

namely

<pre><code>1.249 × (-0.002)
1.249 ×   0.002
1.25  × (-0.002)
1.25  ×   0.002
</code></pre>

and obtains

<pre><code>A₁₁B₁₁ ⊆ [-0.0025, 0.0025].
</code></pre>

Likewise,

<pre><code>A₁₂B₂₁ ⊆ [-0.00025, 0.00025].
</code></pre>

Thus the dot-product enclosure is already numerically known:

<pre><code>-0.0025 + (-0.00025)
    = -0.00275

 0.0025 + 0.00025
    =  0.00275.
</code></pre>

Lean is not asked to discover these bounds.

</td>

<td valign="top">

<b>1. Lean starts from quantified real variables.</b>

Lean knows only

<pre><code>1.249 ≤ x₁ ≤ 1.25
-0.002 ≤ y₁ ≤ 0.002

0.249 ≤ x₂ ≤ 0.25
-0.001 ≤ y₂ ≤ 0.001
</code></pre>

and must prove

<pre><code>-0.00275
    ≤ x₁*y₁ + x₂*y₂
    ≤ 0.00275.
</code></pre>

It must first establish

<pre><code>-0.0025 ≤ x₁*y₁ ≤ 0.0025

-0.00025 ≤ x₂*y₂ ≤ 0.00025
</code></pre>

for arbitrary real numbers satisfying the input assumptions.

</td>
</tr>

<tr>
<td valign="top">

<b>2. Many scalar checks are encoded as integer data.</b>

Instead of storing every scalar proof separately, the packed backend places many numerical coefficients into a radix representation.

Schematically, integers

<pre><code>z₀, z₁, ..., zₘ₋₁
</code></pre>

are represented by one integer

<pre><code>Z = z₀ + z₁ R + z₂ R² + ··· + zₘ₋₁ Rᵐ⁻¹,
</code></pre>

for a radix <code>R</code> chosen large enough to separate the encoded coefficients.

Thus a whole row of numerical data can be represented by one packed integer rather than many independent Lean expressions.

</td>

<td valign="top">

<b>2. Each scalar product appears explicitly in the proof.</b>

For the first term Lean constructs something of the form

<pre><code>have h₁ :
    -0.0025 ≤ x₁*y₁ ∧
                x₁*y₁ ≤ 0.0025 := by
  ...
</code></pre>

and separately

<pre><code>have h₂ :
    -0.00025 ≤ x₂*y₂ ∧
                 x₂*y₂ ≤ 0.00025 := by
  ...
</code></pre>

The proof objects corresponding to these real inequalities are represented and elaborated individually.

</td>
</tr>

<tr>
<td valign="top">

<b>3. Integer multiplication checks several coefficients at once.</b>

The key packing idea is that multiplication of radix-encoded integers contains many coefficient products simultaneously.

Schematically,

<pre><code>X = x₀ + x₁R + x₂R² + ···
Y = y₀ + y₁R + y₂R² + ···
</code></pre>

gives

<pre><code>XY
 = x₀y₀
 + (x₀y₁ + x₁y₀)R
 + (x₀y₂ + x₁y₁ + x₂y₀)R²
 + ··· .
</code></pre>

The coefficients are convolution sums.

This lets one exact integer computation encode many elementary multiply-and-add relations that would otherwise appear separately in the Lean proof.

</td>

<td valign="top">

<b>3. Lean performs the multiply-and-add reasoning explicitly.</b>

After proving the two product bounds, Lean still has to combine them:

<pre><code>h₁.lower + h₂.lower
    ≤ x₁*y₁ + x₂*y₂

x₁*y₁ + x₂*y₂
    ≤ h₁.upper + h₂.upper
</code></pre>

numerically,

<pre><code>-0.0025 + (-0.00025)
    ≤ x₁*y₁ + x₂*y₂

x₁*y₁ + x₂*y₂
    ≤ 0.0025 + 0.00025.
</code></pre>

Finally Lean proves

<pre><code>-0.00275
    ≤ x₁*y₁ + x₂*y₂
    ≤ 0.00275.
</code></pre>

This construction is repeated for the other matrix entries.

</td>
</tr>

<tr>
<td valign="top">

<b>4. Lean checks a compact certificate.</b>

For the packed backend the final proof has the form

<pre><code>theorem result
    (X : Family inputA)
    (Y : Family inputB) :
    Encloses output (X.val * Y.val) :=
  enclosed cfg right rows
    (by decide +kernel)
    (by decide +kernel) X Y
</code></pre>

The two <code>by decide +kernel</code> calls check finite propositions about the packed integer data.

The general theorem <code>enclosed</code> then converts those verified integer relations into the desired statement about real matrix multiplication.

</td>

<td valign="top">

<b>4. Lean checks the real-variable derivation itself.</b>

The proof has the schematic structure

<pre><code>1.249 ≤ x₁ ≤ 1.25
-0.002 ≤ y₁ ≤ 0.002
          ↓
-0.0025 ≤ x₁*y₁ ≤ 0.0025

0.249 ≤ x₂ ≤ 0.25
-0.001 ≤ y₂ ≤ 0.001
          ↓
-0.00025 ≤ x₂*y₂ ≤ 0.00025

          ↓

-0.00275
≤ x₁*y₁ + x₂*y₂
≤ 0.00275
</code></pre>

The kernel therefore checks a substantially larger proof representation containing the individual real-order arguments.

</td>
</tr>

</tbody>
</table>

Both approaches prove the same proposition:

```math
\forall X\in A,\ \forall Y\in B,
\qquad
XY\in C.
```

For an $n\times n$ dense product, there are

```math
n^2
```

output entries and

```math
n^3
```

scalar products

```math
X_{ik}Y_{kj}
```

appearing in the dot products.

A direct or explicit term-by-term representation therefore exposes essentially

```math
n^3
```

individual multiplication bounds to Lean.

The packed representation instead groups many such numerical relations into radix-encoded integer computations before they reach the kernel.

<table>
<thead>
<tr>
<th width="50%">Packed certificate</th>
<th width="50%">Direct Lean proof</th>
</tr>
</thead>
<tbody>
<tr>
<td valign="top">

<pre><code>numerical endpoint products
          ↓
integer scaling / encoding
          ↓
z₀ + z₁R + z₂R² + ···
          ↓
packed integer multiplication
          ↓
many coefficient checks at once
          ↓
general enclosure theorem
</code></pre>

</td>

<td valign="top">

<pre><code>real interval assumptions
          ↓
bound XᵢₖYₖⱼ
          ↓
repeat for n³ products
          ↓
sum n terms for each entry
          ↓
repeat for n² entries
          ↓
matrix enclosure
</code></pre>

</td>
</tr>
</tbody>
</table>

The optimization can therefore be summarized as

```math
\boxed{
\begin{array}{c}
\text{same inputs}\\
\text{same output enclosure}\\
\text{same Lean theorem}
\end{array}
\qquad
\text{but}
\qquad
\begin{array}{c}
\text{different certificate}\\
\text{representation}
\end{array}
}
```

rather than as a change in the underlying interval calculation.

### Interval matrix product benchmarks

For interval matrices \(A,B\in\mathbb{IR}^{n\times n}\), we compute the interval matrix product

\[
C_{ij}
=
\sum_{k=1}^n A_{ik}B_{kj},
\]

and certify in Lean that

\[
\boxed{
\forall X\in A,\ \forall Y\in B,\qquad XY\in C.
}
\]

#### Proof representation

The following methods prove the **same theorem** for the same order-8 matrices and the same \(8^2=64\) output intervals.

| Proof representation | Scalar certificates | Source | Build | Replay |
|---|---:|---:|---:|---:|
| Direct entrywise | 0 | 17.9 kB | 14.25 s | 18.12 s |
| `norm_num` | 0 | 18.1 kB | >60 s | — |
| Explicit term bounds | \(8^3=512\) | 94.0 kB | 32.75 s | 37.08 s |
| **Packed signed** | **0** | **25.4 kB** | **2.43 s** | **6.16 s** |

Thus, for the same theorem,

\[
\boxed{
32.75\ \mathrm{s}
\longrightarrow
2.43\ \mathrm{s}
\qquad
(13.48\times)
}
\]

when explicit scalar certificates are replaced by the packed signed representation.

#### Numerical computation

For the same order-128 binary64 interval matrices, the numerical libraries compute \(C=A B\). Times are medians of nine runs after warmup.

| Library | Version | \(A B\) | Total-width ratio |
|---|---:|---:|---:|
| **IntervalArithmetic.jl** | 1.0.14 | **1.615 ms** | 1.000000 |
| kv | 0.4.62 | 281.864 ms | **0.990191** |

kv uses a scalar triple loop and produces a slightly tighter enclosure (about \(0.98\%\) smaller total width). Intval2Lean successfully certified the outputs produced by both libraries at order 8.

#### Larger Lean verification

| \(n\) | Certified statement | Build | Replay |
|---:|---|---:|---:|
| 64 | \(4{,}096\) supplied intervals | 24.53 s | 22.90 s |
| 128 | \(16{,}384\) supplied intervals | 134.87 s | 103.31 s |
| 1,024 | center–radius formula at \(1{,}024^2\) positions | 7.52 s | 7.05 s |
| 10,000 | center–radius formula at \(10^8\) positions | 66.24 s | 177.26 s |

For the last two rows, Lean certifies

\[
D-R\le XY\le D+R,
\qquad
D=A_0B_0,\qquad
R=|A_0|V+U|B_0|+UV,
\]

rather than individually generating \(n^2\) numerical output intervals.

**Build** includes Lean startup, imports, compilation and the axiom audit; **Replay** is an independent `leanchecker` verification. [Reproduction details](docs/product-benchmarks.md).

#### Numerical interval multiplication

For numerical computation alone, the same order-128 binary64 interval matrices were evaluated by IntervalArithmetic.jl and kv. The table reports the median of nine runs after warmup.

| Library | Version | Compute time | Maximum interval width | Total-width ratio |
|---|---:|---:|---:|---:|
| **IntervalArithmetic.jl** | 1.0.14 | **1.615 ms** | 2.95458 | 1.000000 |
| kv | 0.4.62 | 281.864 ms | **2.92821** | **0.990191** |

kv uses a scalar triple-loop implementation in this benchmark. Its output is slightly tighter: the total interval width is about \(0.98\%\) smaller than that produced by IntervalArithmetic.jl.

The two libraries do not produce identical endpoints. At order 8, Intval2Lean successfully certified the actual output matrices produced by **both** libraries and independently replayed both proofs.

These timings measure only numerical interval multiplication; they should not be compared directly with Lean Build times, which certify a mathematical statement about all real matrices contained in the input intervals.

#### Large Lean certificates

Fresh measurements for larger products are:

| Order | What Lean certifies | Build | Replay |
|---:|---|---:|---:|
| 64 | all \(64^2=4{,}096\) supplied numerical intervals | 24.53 s | 22.90 s |
| **128** | all \(128^2=\mathbf{16{,}384}\) supplied numerical intervals | **134.87 s** | 103.31 s |
| 1,024 | exact center–radius formula at \(1{,}024^2\) positions | 7.52 s | 7.05 s |
| **10,000** | exact center–radius formula at \(10^8\) positions | **66.24 s** | 177.26 s |

For the order-64 and order-128 cases, Lean certifies the submitted numerical enclosure

```math
\forall X\in A,\ \forall Y\in B,
\qquad
XY\in C.
```

For the larger cases, Lean instead certifies the center–radius enclosure

```math
D-R\le XY\le D+R,
```

with

```math
D=A_0B_0,
\qquad
R=|A_0|V+U|B_0|+UV.
```

Thus the order-10,000 result covers

```math
10{,}000^2
=
100{,}000{,}000
```

matrix positions, but it does **not** generate and individually certify 100 million explicit numerical output intervals.

All successful benchmark certificates passed Lean Build, independent replay and the axiom audit. The benchmark inputs, raw results and reproduction commands are available in [the benchmark documentation](docs/product-benchmarks.md).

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
