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

Let $A$ and $B$ be the interval matrices defined by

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

## What is optimized?

The numerical result is the same. What changes is the **proof representation presented to Lean**.

The $2\times2$ walkthrough above uses the explicit `termBounds` certificate shown in its generated theorem. Intval2Lean also provides a more compact **packed backend** for dense products. The comparison below explains that packed representation; it is a different certificate representation from the one shown in the walkthrough above.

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

## Interval matrix product benchmarks

For unstructured dense interval matrices $A,B\in\mathbb{IR}^{n\times n}$, we compute

$$
C_{ij}=\sum_{k=1}^{n}A_{ik}B_{kj},
$$

and certify in Lean that

$$
\forall X\in A,\qquad
\forall Y\in B,\qquad
XY\in C.
$$

### Explicit output intervals with the fused convolution checker

We rebuilt the automatic certificates produced by [the starting revision](https://github.com/ryendo/Intval2Lean/commit/fa48dedc95b931010f06307a9d3058742c3de8ba) and by the new generator on **identical binary64 endpoints for all three matrices**. Each result quantifies over both real input families. Every one of the $n^2$ submitted output intervals is checked.

| Order | Type checking, old → new | Fresh build, old → new | Separate `leanchecker`, old → new |
|---:|---:|---:|---:|
| 32 | 2.27 → 0.311 s | 5.11 → 2.27 s | 7.51 → 5.60 s |
| 64 | 9.37 → 0.658 s | 14.17 → 2.83 s | 14.93 → 6.00 s |
| 128 | 3.81 → 1.55 s | 25.04 → 4.44 s | 8.93 → 6.48 s |

Medians of three alternating runs per method on one logical CPU, Lean 4.33.1 with prebuilt imports. Type checking is Lean’s profiler counter. Build and replay include process startup. At order 128 the source shrank from 4,577,504 to 2,267,154 bytes. Median peak RSS fell from 2,009 to 1,871 MiB during build and rose from 1,533 to 1,606 MiB during replay. Orders 8 and 16 produced byte-identical sources.

Under a shared 90 s limit per stage, the previous automatic builds timed out twice at 256, 512 and 1,024. The new builds and replays completed twice at 256 and 512. Both new builds timed out at 1,024. A separate series with a 540 s limit gave these medians over three successful runs.

| Order | Submitted intervals | Type checking | Fresh build | Replay | Peak MiB, build / replay |
|---:|---:|---:|---:|---:|---:|
| 256 | 65,536 | 4.27 s | 9.47 s | 8.38 s | 1,970 / 1,653 |
| 512 | 262,144 | 17.0 s | 30.68 s | 20.78 s | 2,370 / 1,954 |
| 1,024 | 1,048,576 | 110 s | 161.75 s | 106.91 s | 3,465 / 2,538 |

For a single file, use `product_proof(A,B,C)` for automatic selection or `product_proof(A,B,C; backend=:adaptive)` for grid retries with exact fallback. The kernel derives the convolution products from the input words and checks both bounds on each row. Exact rational corrections restore the original endpoints. IntervalArithmetic.jl was used to supply these benchmark outputs and remains optional.

[Proof and reproduction](docs/fused-products.md) · [Measurements and ranges](benchmark/results/kernel3/tables.md) · [Raw trials](benchmark/results/kernel3/study.json)

### Dense products with related columns

Use `product_proof(A,B,C; backend=:envelope, scales=s)` when the columns of B fit in positive integer multiples of a common interval column. The same multiplier must carry the verified output into each submitted column of C. Each B and C cell has its own numerical corrections. The generator tries the existing adaptive and exact methods if a cover fails. The automatic backend is unchanged.

We tested this on a **favorable dense family** with mixed signs, independent endpoint perturbations and one prototype. Both methods received the same A, B and C. The table compares [the previous fused implementation](https://github.com/ryendo/Intval2Lean/commit/e70c2a90704582f6a6b4efeccaf48bb64d5688bb) with the column cover. All $n^2$ output intervals are explicit, with independent readback of the encoded endpoints.

| Order | Full block length | Type checking, full → cover | Fresh build, full → cover | Separate `leanchecker`, full → cover |
|---:|---:|---:|---:|---:|
| 128 | 8 | 1.07 → 0.912 s | 2.88 → 3.38 s | 5.64 → 6.55 s |
| 1,024 | 32 | 54.0 → 5.05 s | 73.87 → 14.83 s | 57.52 → 8.98 s |
| 2,048 | 16 | 284.5 → 14.35 s | 343.16 → 46.03 s | 268.32 → 15.53 s |

These are two-run medians on Lean 4.33.1. Type checking uses the profiler counter. Build and replay include startup. At order 1,024, build peak RSS fell from 2,575 to 2,008 MiB and source size fell from 41,046,998 to 14,822,779 bytes. Small cases can take longer. At order 2,048 the length-8 baseline hit the 3,550 MiB limit twice. The length-16 baseline and cover both used a 5,070 MiB limit and completed twice.

At order 4,096 the cover alone checked 16,777,216 submitted intervals in 116.52 s including 32.1 s of type checking, with 32.59 s for replay. The study provides no general near-quadratic bound for arbitrary dense products.

[Proof, input binding and reproduction](docs/column-covers.md) · [Results and ranges](benchmark/results/kernel4/tables.md) · [Raw measurements](benchmark/results/kernel4/study.json) · [Exact reductions and research limits](docs/verification-landscape.md)

### Research on unrestricted integer products

The [sign-matrix experiment](docs/sign-products.md) reduces general bounded integer verification to checking whether a dense matrix of signs squares to zero. Lean checks [the reconstruction identities](Intval2Lean/SignProduct.lean) and [the square-zero transformation](Intval2Lean/SignSquare.lean). The certificate size analysis is a mathematical argument. The prototype checked all 6,561 pairs of two-by-two ternary matrices and rejected a one-unit output error for each. The [timed Python reference](benchmark/results/sign_product/trials.json) still uses a cubic final check up to logarithmic factors. The general near-quadratic verifier remains open here.

### Earlier comparisons

The following methods target the same theorem for identical order-8 matrices and 64 output intervals. Each output is a scalar interval inner product. The `norm_num` build exceeded the 60-second limit.

| Method | Scalar witnesses | Source | Build | Replay |
|---|---:|---:|---:|---:|
| Direct entrywise | 0 | 18.0 kB | 12.92 s | 16.32 s |
| `norm_num` | 0 | 18.1 kB | >60 s | — |
| Explicit term bounds | 512 | 94.0 kB | 30.95 s | 38.38 s |
| Packed signed (auto) | 0 | 25.4 kB | 2.23 s | 4.94 s |
| Structural fields | 0 | 16.6 kB | 2.85 s | 5.95 s |

The termwise proof stores $8^3=512$ interval witnesses. The packed proof checks each row as an integer identity or inequality. Its median build took **2.23 s** versus **30.95 s** for the termwise proof (13.88×). Startup and imports account for much of the time on small examples.

#### Earlier explicit-output study at `fa48ded`

Here $C$ is the matrix returned by IntervalArithmetic.jl's matrix multiplication. For each order, both methods use identical $A,B,C$ endpoint files. Lean checks **all** $n^2$ submitted intervals. The baseline is the signed checker explained above. The automatic path at that revision used lower endpoints and widths at orders 32 and 64, and an eight-term convolution with exact endpoint corrections at order 128.

| Order | Signed source | Auto source | Signed build | Auto build | Signed replay | Auto replay |
|---:|---:|---:|---:|---:|---:|---:|
| 32 | 343.7 kB | 192.1 kB | 6.30 s | 4.44 s | 8.69 s | 6.57 s |
| 64 | 1,369.1 kB | 726.9 kB | 18.54 s | 10.54 s | 19.19 s | 10.83 s |
| 128 | 5,406.7 kB | 4,577.5 kB | 98.02 s | 22.78 s | 69.83 s | 8.65 s |

At order 128 the automatic certificate reduced median build time by a factor of **4.30** and independent replay time by **8.07**. If the auxiliary grid cannot certify the submitted bounds, the planner falls back to exact packed rows.

**Source** counts the generated Lean file in decimal kB. **Build** includes startup, prebuilt imports, elaboration, kernel checking and the axiom audit. **Replay** uses a separate `leanchecker` process. Timings above use three fresh runs per completed case. The larger comparison alternates execution order. [Methods, block sizes and planner](docs/kernel-products.md) · [Raw samples](benchmark/results/kernel2/study.json) · [All tables](benchmark/results/kernel2/tables.md)

#### Numerical interval multiplication

These libraries computed their own output intervals for the same order-128 binary64 inputs. Times are medians of nine products after warmup. The width ratio compares the sum of interval widths to the Julia result.

| Library | Version | Time | Total-width ratio |
|---|---:|---:|---:|
| [IntervalArithmetic.jl](https://github.com/JuliaIntervals/IntervalArithmetic.jl) | 1.0.14 | 1.712 ms | 1.000000 |
| [kv](https://verifiedby.me/kv/) | 0.4.62 | 81.283 ms | 0.990191 |

The kv scalar triple loop returned about 0.98% less total width. These times cover numerical multiplication alone.

#### Structured Lean verification for larger matrices

These certificates describe the enclosure for every entry by a shared formula. They **do not** verify $n^2$ independently submitted numerical output intervals. Each timing sums the fresh module checks in one complete run.

| Order | Build | Replay |
|---:|---:|---:|
| 1,024 | 2.53 s | 5.50 s |
| 10,000 | 65.54 s | 177.22 s |

## Scope and verification

The table below records the earlier scope benchmarks at `fa48ded`. The [current dense product measurements](#explicit-output-intervals-with-the-fused-convolution-checker) appear above.

| Capability                                                   | Lean certifies                                               | Representative benchmark                                     |                    Build |
| ------------------------------------------------------------ | ------------------------------------------------------------ | ------------------------------------------------------------ | -----------------------: |
| [**Interval geometry**](docs/operations.md#interval-geometry) | Intersection, hull, and midpoint bisection of intervals      | $[-2,3]\cap[1,4]$                                            |               **2.28 s** |
| [**Scalar & entrywise arithmetic**](docs/operations.md#scalar-functions-and-entrywise-maps) | $f(x)\in J$ and entrywise $f(X_{ij})\in C_{ij}$, including complex real/imaginary bounds | $\sin x$ on $[-10,10]$<br>Entrywise square, order 50,000     | **2.92 s**<br>**2.53 s** |
| [**Matrix & vector arithmetic**](docs/operations.md#vector-and-matrix-operations) | $X\pm Y$, $XY$, $X^\mathsf{T}$, $Xv$, $uv^\mathsf{T}$, and $u^\mathsf{T}v$ enclosures | Dense $128\times128$ interval product; 16,384 output intervals |             **22.78 s** |
| [**Norms, reductions & determinants**](docs/operations.md#norms-reductions-and-determinants) | Bounds for $\lVert X\rVert_F$, $\lVert X\rVert_{p\to p}$, sums, traces, and determinants | Frobenius norm, order 50,000<br>Bidiagonal determinant, order 32,768 | **2.65 s**<br>**2.85 s** |
| [**Linear solves & inverses**](docs/operations.md#linear-solves-inverses-and-right-quotients) | $\det X\ne0$, $X^{-1}$, $X^{-1}Y$, $XY^{-1}$, and condition-number bounds | Diagonal inverse, order 16,384<br>Right quotient, order 16,384 | **3.35 s**<br>**8.10 s** |
| [**Definiteness & spectra**](docs/guide.md#matrix-arithmetic-and-spectral-guarantees) | Positive (semi)definiteness and real/complex spectral enclosures | Positive-definite diagonal matrix, order 50,000<br>Sparse real spectrum, order 50,000 | **2.89 s**<br>**2.62 s** |
| [**Numbered eigenvalues**](docs/operations.md#numbered-eigenvalues) | $\ell\le\lambda_k(X,Y)\le u$ for symmetric generalized eigenproblems with $Y\succ0$ | 25,000th eigenvalue of an order-50,000 tridiagonal pencil    |               **3.15 s** |
| [**Expressions & calculus**](docs/operations.md#expressions-and-calculus) | Function, derivative, integral, and unique-root enclosures   | $4\times4$ Jacobian<br>$\int_0^1x^2\,dx$ on 16 subintervals  | **3.43 s**<br>**3.78 s** |

**Computing environment.** AMD Ryzen 7 H 255, Ubuntu 26.04 LTS (x86-64), Julia 1.10.14 and Lean 4.33.1. Each checker used one logical CPU, one worker and prebuilt dependencies.

For repeated checks, use `verify(proofs)` when all results are ready, or `with_verifier() do session` and `verify(session,p)` as results arrive. On **102 certificates covering all 92 operation IDs**, separate Lean invocations took **271.48 s**, a session reusing imports took **93.29 s**, and one batch took **19.85 s**. Lean checks each proof and audits each certificate’s `result`. A separate regression compared the **178 public theorem declarations** from these examples before and after optimization. Lean checked that each old proof has the new theorem’s type and conversely. [Per-operation measurements and theorem comparisons](docs/benchmarks.md#repeated-checks-across-the-operation-registry)

[Full benchmarks and reproducible inputs](docs/benchmarks.md) · [Operation reference](docs/operations.md) · [Slides (PDF)](docs/slides/intval2lean.pdf)

## License

Copyright © 2026 Ryoki Endo. Intval2Lean’s Julia code, Lean formalizations, examples and documentation are licensed under the [Apache License 2.0](LICENSE).
