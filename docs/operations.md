# Choosing a certificate

Use points, endpoint pairs or `Bounds` in the standard Julia environment. You can supply results from an ordinary numerical solver or ask `product_proof(A,B)` to propose a matrix product. `product_proof(A,B,C)` preserves the supplied endpoints. Loading [IntervalArithmetic.jl](../README.md#optional-intervalarithmeticjl-support) adds support for its interval types. MATLAB with INTLAB and C++ with kv can submit the same data through TOML. For a single-file `Formalization`, call `verify(p)` to check the claim or `write_lean(path,p)` to save the module. A vector of artifacts shares one Lean invocation.

## Interval geometry

For finite closed intervals $I=[a,b]$ and $J=[c,d]$, `formalize(:intersection, I, J; result=K)` certifies the exact intersection. Set $\ell=\max(a,c)$ and $u=\min(b,d)$. Supply $K=[\ell,u]$ when $\ell\le u$ and `nothing` when $\ell>u$. For example, the first call proves $[-2,3]\cap[1,4]=[1,3]$. The second proves that the closed interval with center $3$ and radius $1/2$ is $[5/2,7/2]$.

```julia
using Intval2Lean
verify(formalize(:intersection, (-2,3), (1,4); result=(1,3)))
verify(formalize(:midrad, 3, 1//2; result=(5//2,7//2)))
```

| Operation passed to `formalize` | Inputs | Submitted result |
|---|---|---|
| `:infsup`, `:midrad` | Two point inputs, respectively endpoints or center and nonnegative radius | Exact resulting box |
| `:inf`, `:sup`, `:mid`, `:rad`, `:diam` | One interval | Enclosure of the endpoint, midpoint, radius, or diameter |
| `:mag`, `:mig` | One interval | Enclosure of the maximum or minimum absolute value |
| `:distance` | Two intervals | Enclosure of the Hausdorff distance |
| `:hull`, `:intersection` | Two intervals | Exact endpoints, or `nothing` for an empty intersection |
| `:bisect` | One interval | Two intervals meeting at its exact midpoint. The theorem `cover` characterizes membership in their union. |
| `:subset`, `:interior`, `:disjoint`, `:overlap`, `:contains` | Two intervals, or an interval and a point for `:contains` | `true` or `false`. Interior requires strict inclusion at both endpoints. Touching closed intervals overlap. |

## Scalar functions and entrywise maps

Pass the input interval $I$ and the proposed result $J$ to `scalar_proof`. For a unary function $f$, the theorem states $\forall x\in I,\ f(x)\in J$. For a binary function $g$ with input intervals $I,K$, it states $\forall x\in I,\ \forall y\in K,\ g(x,y)\in J$. The bounds must hold on the entire input domain. For example, $x^{-2}$ is defined throughout $[-2,-1]$, and its exact range there is $[1/4,1]$.

```julia
using Intval2Lean
verify(scalar_proof(:power, (-2,-1); power=-2, result=(1//4,1)))
verify(map_proof(:square, [(0,1),(-2,3)]; result=[(0,1),(0,9)]))
verify(complex_proof(:abs, ComplexBox(3,4); result=5))
```

The vector example certifies two enclosures at once. The complex example certifies $|3+4\mathrm{i}|=5$. In general, `ComplexBox(I,J)` denotes $\{z\in\mathbb C:\Re z\in I,\ \Im z\in J\}$.

```math
(x_1,x_2)\in[0,1]\times[-2,3]
\quad\Longrightarrow\quad
(x_1^2,x_2^2)\in[0,1]\times[0,9].
```

For matrices the same call verifies $f(X_{ij})\in C_{ij}$ for every admissible $X$ and index $(i,j)$. For instance, `map_proof(:mul,A,B;result=C)` certifies $X_{ij}Y_{ij}\in C_{ij}$, while `product_proof(A,B,C)` certifies $\sum_k X_{ik}Y_{kj}\in C_{ij}$.

`scalar_proof(op, a[,b]; result, power, depth)` handles scalar boxes. `map_proof` takes matching vectors or matrices and applies the same operation to each entry. Repeated input and output blocks share proofs.

- Arithmetic includes `:add`, `:sub`, `:mul`, `:divide`, `:neg`, `:reciprocal`, `:abs`, `:square`, `:sqrt`, integer `:power`, and pointwise `:min` and `:max`. Use `map_proof(:mul,A,B;result=C)` or `formalize(:hadamard,A,B;result=C)` for entrywise multiplication. `formalize(:mul,A,B;result=C)` on matrices proves the matrix product.
- Elementary functions include `:exp`, `:log`, `:sin`, `:cos`, `:tan`, `:asin`, `:acos`, `:atan`, `:sinh`, `:cosh`, `:tanh`, `:asinh`, `:acosh`, `:atanh`, `:erf`, and Julia's normalized `:sinc`. Division, negative powers, and tangent need certified pole exclusion. Inverse trigonometric functions use their principal real branch. Square root accepts a zero endpoint.
- `ComplexBox(real_box, imaginary_box)` represents a closed rectangle. `complex_proof` checks scalar addition, subtraction, negation, multiplication, division, conjugation, absolute value, and squared absolute value. Complex multiplication uses independent rectangular components. The denominator rectangle in a division must exclude the origin.

## Vector and matrix operations

Write $X\in A$ when $X_{ij}\in A_{ij}$ for every entry. Given interval matrices $A,B,C$ of sizes $m\times n$, $n\times p$, $m\times p$, the certificate proves

```math
\forall X\in A,\quad\forall Y\in B,\quad
C^-_{ij}\le \sum_{k=1}^{n}X_{ik}Y_{kj}\le C^+_{ij}
\qquad(1\le i\le m,\ 1\le j\le p).
```

```julia
using Intval2Lean
A = [(1,2) (-1,1); (0,1) (2,3)]
B = [2 1; 1 -1]
C = product_candidate(A,B)
verify(product_proof(A,B,C; backend=:packed))
```

The candidate includes a small allowance for rounding. For example, $(XY)_{11}=2X_{11}+X_{12}\in[1,5]$. Lean checks all four entries against the original endpoints. Vector products use the same interpretation. Given vectors $u\in U$, $v\in V$, `dot_proof(U,V,J)` certifies $\sum_i u_i v_i\in J$ and `outer_proof(U,V,C)` certifies $u_i v_j\in C_{ij}$.

| Julia entry point | Mathematical quantity |
|---|---|
| `norm_proof(A,s; p=1, 2, Inf)` | Flattened entrywise norm. For a matrix, `p=2` or `:fro` is the Frobenius norm. |
| `opnorm_proof(A,s; p=1, 2, Inf)` | Maximum absolute column sum, largest singular value, or maximum absolute row sum, including rectangular matrices |
| `reduction_proof(op,A,s)` | `:sum`, `:mean`, `:minimum`, `:maximum` over all entries, or `:trace` for square matrices |
| `scale_proof(A,t,C)`, `transpose_proof(A,C)` | Scalar multiplication with one shared scalar, and matrix transpose |
| `dot_proof(x,y,s)`, `outer_proof(x,y,C)`, `matvec_proof(A,x,y)` | Real inner product, outer product, and matrix–vector product |
| `determinant_proof(A,s)` | Enclosure of the Mathlib determinant |
| `inverse_proof(A,C)` | Regularity and enclosure of the Mathlib matrix inverse |
| `solve_proof(A,B,X)` | Regularity and unique solution of AX=B for every input, with one or more right-hand sides |
| `condition_proof(A,invbox,s; p, normA, normInv)` | Regularity and enclosure of the product of the two induced norms. Submit the inverse box and both norm enclosures. |
| `pd_proof(A; margin=q)` | For every symmetric $X\in A$, `result` proves $X\succ0$ and `margin_result` proves $X-qI\succeq0$ for the supplied $q>0$. |
| `psd_proof(A)` | Mathlib positive semidefiniteness for every **symmetric** member of the submitted real matrix family |
| `indexed_eigen_proof(A,k,s; mass=B)` | The kth smallest real eigenvalue, with multiplicity, of a symmetric definite pencil. Omit `mass` for the ordinary problem. |
| `eigen_proof(A,s)` | Real row-wise or global inclusion, 2×2 isolated real roots with `isolate=true`, or a global complex rectangle with `s::ComplexBox` for a real matrix |

For a single real spectral interval, pass two endpoints as a tuple. For example, `eigen_proof(Diagonal([-1,1]), (-2,2))` proves that every real eigenvalue lies in $[-2,2]$. A single number specifies a point interval. To supply one interval per row, use a vector such as `[-1,1]` (two point intervals) or a tuple of boxes such as `((-2,-1),(1,2))`. In the row-wise case Lean proves inclusion in their union.

For a diagonal definiteness check, Lean checks the lower endpoint and validity of each distinct diagonal interval. For dense symmetric members, row dominance is sufficient when the off-diagonal magnitude sum fits below the diagonal lower bound, after subtracting the requested margin for strict positivity. Other dense cases use the rational LDL certificate. [Definiteness lemmas](../Intval2Lean/Dominance.lean)

### Norms, reductions and determinants

For every $X\in A$, pass the proposed scalar interval $J$ as the second argument of `norm_proof(A,J)`, `opnorm_proof(A,J)` or `determinant_proof(A,J)`. The choice of norm matters even for a diagonal matrix. For $D=\mathrm{diag}(3,4)$, the following statements certify three different quantities.

```math
\lVert D\rVert_F=\sqrt{\sum_{i,j}D_{ij}^2}=5,\qquad
\lVert D\rVert_{2\to2}=\sup_{\lVert v\rVert_2=1}\lVert Dv\rVert_2=4,\qquad
\det D=12.
```

```julia
using Intval2Lean, LinearAlgebra
D = Diagonal([3,4])
verify([norm_proof(D,5; p=2), opnorm_proof(D,4; p=2),
        determinant_proof(D,12), reduction_proof(:trace,D,7)])
```

For an interval matrix the conclusions are enclosures. For example, `reduction_proof(:trace,A,J)` proves $\sum_i X_{ii}\in J$ for every square $X\in A$. The induced $1$- and infinity norms bound $\max_j\sum_i |X_{ij}|$ and $\max_i\sum_j |X_{ij}|$, respectively.

### Linear solves, inverses and right quotients

`solve_proof(A,B,S)` certifies that every $X\in A$ is invertible and that for each $b\in B$ the unique solution to $Xz=b$ belongs to $S$. Here $X=\mathrm{diag}(2,4)$, so $z=(b_1/2,b_2/4)$ and the verified claim is

```math
b\in[2,4]\times[-4,4]\quad\Longrightarrow\quad
\exists!\,z\in\mathbb R^2:\ Xz=b,\qquad X^{-1}b\in[1,2]\times[-1,1].
```

```julia
using Intval2Lean, LinearAlgebra
X = Diagonal([2,4])
verify(solve_proof(X, [(2,4),(-4,4)], [(1,2),(-1,1)]))
verify(inverse_proof(X, Diagonal([1//2,1//4])))
```

For a right quotient `quotient_proof(A,B,C)` proves $\det Y\ne0$ and $XY^{-1}\in C$ for every $X\in A$, $Y\in B$. For the condition number, supply an inverse enclosure and bounds on both induced norms to `condition_proof`. Lean verifies $\kappa_p(X)=\lVert X\rVert_{p\to p}\lVert X^{-1}\rVert_{p\to p}\in J$.

### Numbered eigenvalues

`indexed_eigen_proof(A,k,bracket; mass=nothing, method=:auto, name="indexedEigenvalue")`, `eigen_proof(A,bracket; index=k, mass=B)` and `formalize(:eigenindex,A,B; index=k,result=bracket)` accept an externally computed enclosure. The CLI uses `operation="eigenindex"`, a one-based integer `index`, `A`, an optional `B`, and an interval `result`. To use tridiagonal TOML storage set `format="symmetric_tridiagonal"` with arrays `diagonal` and `offdiagonal` of lengths n and n−1.

For every symmetric $X\in A$ and symmetric $Y\in B$, Lean proves $Y\succ0$ and exhibits ordered roots $\lambda_1\le\cdots\le\lambda_n$, counted with multiplicity, such that

```math
\det(X-tY)=\det(Y)\prod_{i=1}^n(\lambda_i-t)\quad(t\in\mathbb R),
\qquad \ell\le\lambda_k\le u.
```

```julia
using Intval2Lean
A = [2 1; 1 2]
verify(indexed_eigen_proof(A, 2, (3,3)))
```

Here $Y=I$, $\det(A-tI)=(1-t)(3-t)$, and Julia's one-based index $k=2$ selects $3$. Supply `mass=B` for a pencil. Writing $\nu_-(H)$ for the number of strictly negative eigenvalues of $H$, the certificate checks $\nu_-(X-\ell Y)\le k-1$ and $\nu_-(uY-X)\le n-k$. Endpoint equality is allowed.

The lemma `Intval2Lean.Indexed.RankedEigenvalue.exists_eigenvector` gives a nonzero real vector for an enclosed eigenvalue. Dense point certificates also export `concrete_result`. For uncertain dense coefficients, `SymmetricFamily` requires equal mirrored entries and the generated module verifies that this family is inhabited. [Worked generalized eigenproblem](guide.md#certify-an-eigenvalue-by-number)

| Method | Witness and scope |
|---|---|
| `:ldl` | Dense rational signed factors of a lower bound on each shifted matrix. Julia accounts for interval error in the diagonal and changes basis when a nonzero off-diagonal pair has zero diagonal. Lean checks a right inverse, the residual's diagonal dominance, and the negative pivot budget. A separate factor proves strict positivity of the mass. Factor generation takes cubic arithmetic work and rational bit sizes may grow. |
| `:counts` | Diagonal interval families with a positive diagonal mass, and symmetric tridiagonal families with that same mass structure. For a tridiagonal matrix, twice the largest off-diagonal magnitude bounds the lost diagonal margin. Equal consecutive coefficient pairs share a count, and a balanced tree adds counts for disjoint index sets. Symmetric CSC inputs with these patterns are recognized directly. |
| `:sturm` | Exact scalar pivots for tridiagonal shifts. A zero pivot with a nonzero neighbor uses two signed squares. The middle rank of an odd constant-diagonal path also admits an alternating-coordinate certificate. |
| `:sparse` | Sparse rational factors with explicit column supports. Lean checks the residual and an upper bound on the number of negative squares. A separate strictly positive margin certifies the mass. Fill-in and rational bit growth depend on the matrix. |
| `:auto` | Uses structured counts and special cases where possible, then a sparse or dense factor. Mirrored intervals are intersected for symmetric members. The input definitions retain both original entries. |

The tridiagonal comparison can be too coarse for tightly spaced eigenvalues. Dense interval residuals can also be inconclusive. Julia reports `ProofWitnessUnavailable` when a sufficient witness fails. Supply the original problem and bracket to verify any enclosure obtained from an external solver, including a VEIGS run. Intval2Lean implements its own certification methods for the numbered-eigenvalue problem described by Liu and Yanagisawa. [Upstream veigs](https://github.com/yuuka-math/veigs)

### Minimum diagonal information for an eigenvalue bound

Suppose each diagonal entry of a real symmetric matrix lies in a coarse interval. Which intervals must be refined to prove a bound on the first eigenvalue? The matrix below has exact diagonal entries equal to 2. Start from the wider interval $[1,2]$ at all three sites.

```julia
using Intval2Lean, LinearAlgebra
A = SymTridiagonal([2,2,2], [-1,-1])
prior = fill((1,2), 3)
p = minimal_eigen_proof(A; prior, lower=0)
@assert p.result.retained == [2]
@assert p.result.cover == [Bounds(1,2), Bounds(2,2), Bounds(1,2)]
verify(p)
write_lean("ThreeSites.lean", p)
```

The selected lower endpoint at site 2 suffices. At the smallest allowed diagonal $(1,2,1)$ the quadratic form is $(x_1-x_2)^2+(x_2-x_3)^2$. Increasing either outer entry preserves nonnegativity. Dropping the final refinement permits $(1,1,1)$, whose quadratic form is negative on $(1,1,1)$.

Use either `lower=L` for $\lambda_1\ge L$ or `upper=U` for $\lambda_1\le U$. Supply a nonempty real symmetric matrix. Dense, sparse CSC, diagonal and symmetric tridiagonal inputs are supported. Point and interval entries are allowed everywhere. The two boxes at reflected positions must agree. Missing sparse entries are zero. Each original diagonal interval must lie inside its prior. Retaining a coordinate restores only the requested endpoint, leaving its other endpoint at the prior. The off-diagonal boxes stay fixed. Julia indices start at 1 and Lean indices at 0.

For example, consider the dense matrix of ones. Retaining two upper endpoints suffices because the vector $(1,-1,0)$ then belongs to the kernel for every admissible third diagonal entry. With at most one retained endpoint, setting the other entries to 2 gives a positive definite matrix. Its quadratic form is $(x_1+x_2+x_3)^2$ plus the squares of the coordinates whose endpoints were dropped.

```julia
dense = ones(Int,3,3)
hi = minimal_eigen_proof(dense; prior=fill((1,2),3), upper=0)
@assert hi.result.retained == [1,2]
verify(hi)
```

[The dense Lean example](../examples/SymmetricMinimum.lean) performs the search and the proof without Julia. Try `lake env lean examples/SymmetricMinimum.lean` or `julia --project=. bin/intval2lean.jl check examples/symmetric-minimum.toml` for the [same input as TOML](../examples/symmetric-minimum.toml).

For the [tridiagonal TOML example](../examples/minimal-eigen.toml), run

```sh
julia --project=. bin/intval2lean.jl inspect examples/minimal-eigen.toml
julia --project=. bin/intval2lean.jl emit examples/minimal-eigen.toml ThreeSites.lean
lake env lean -o ThreeSites.olean ThreeSites.lean
LEAN_PATH=. lake env leanchecker -v ThreeSites
```

For a complete example in Lean alone, run `lake env lean examples/MinimalEigen.lean`. [This example](../examples/MinimalEigen.lean) uses `problem.search` to select the indices and `Problem.checkChain` to certify the result. The Lean search recomputes suffix tables during backtracking and is intended for small problems with scalar pivots. The Julia planner stores backtracking decisions and also supports coupled zero pivots.

After generation, only the Lean source and the pinned Lean project are needed. The single-input theorem `result` has type `problem1.Certified keep1 k`. Its fields include

| Projection | What Lean checks |
|---|---|
| `result.bound` | The requested bound for every symmetric realization of the original input. |
| `result.concrete` | The bound on the representative matrix. This is the submitted matrix for a point input. |
| `result.uniform` | The same bound for every symmetric realization of the wider family. |
| `result.prior_ok` | Each prior interval contains the original diagonal interval. |
| `result.cost`, `result.pass`, `result.minimum` | The mask has cardinality $k$, passes the selected test and costs no more than any passing mask. |

**Scope of minimality.** The search space contains all subsets of diagonal sites with the prior, off-diagonal boxes, direction and threshold held fixed. Every selected endpoint costs one unit. Lean proves minimality for the selected predicate, either `SymmetricProblem.Pass` in [SymmetricMinimum.lean](../Intval2Lean/SymmetricMinimum.lean) or `Problem.Pass` in [MinimizeEigen.lean](../Intval2Lean/MinimizeEigen.lean). A separate inertia argument establishes the spectral bound. There is no claim of minimum serialized size, minimum verification time or optimality over other proof systems.

**General symmetric matrices.** Lean forms the interval shift $S=A-tI$ for a lower bound or $S=tI-A$ for an upper bound. Write $m_{ij}$ and $r_{ij}$ for the midpoint and radius of each shifted interval. The rational matrix $C$ has $C_{ij}=m_{ij}$ off the diagonal and $C_{ii}=\inf S_{ii}-\sum_{j\ne i}r_{ij}$. Every symmetric realization of $S-C$ is positive semidefinite by diagonal dominance. Lean reconstructs a signed rank-one decomposition from $C$. If all diagonal entries of the remaining matrix vanish, a nonzero entry at $(i,j)$ supplies a pivot along $e_i+e_j$. Lean checks the residual against the original shifted boxes and counts negative squares. The permitted count is zero for a lower bound and at most $n-1$ for an upper bound. Off-diagonal uncertainty can make this sufficient test inconclusive. In that case Julia raises `ProofWitnessUnavailable`.

Only the strict upper triangle of the off-diagonal data is emitted. Julia tries masks by increasing cardinality. Lean rules out every cheaper mask after discarding sites whose selected endpoint already equals its prior. A lemma shows that discarding those sites leaves the cover unchanged. With $m$ endpoints that can change, the search and verification may visit up to $2^m$ masks. This is intended for small problems or a small number of refinements.

**Tridiagonal matrices with exact off-diagonal entries.** Intval2Lean recognizes this case in dense and sparse storage as well.

The planner evaluates the endpoint tridiagonal matrix shifted by the threshold $t$ from right to left. For a positive suffix pivot $x$ the next pivot is $a_i-t-e_i^2/x$. This function increases with $x$. With a fixed budget the lower test therefore keeps the largest available pivot and the upper test the smallest. A nonpositive pivot witnesses failure of strict positivity for the upper test. In the lower test a zero pivot can continue across a zero edge. The final lower pivot may be zero. A dynamic program grows the budget geometrically. For $n$ sites and optimum $k$, the planner uses $O(n(k+1))$ rational operations, with bit costs depending on the inputs. Lean checks the chosen mask and, when $k>0$, proves that no mask can pass at budget $k-1$. It reconstructs a bidiagonal factor from the endpoints whenever scalar pivots suffice. Coupled zero pivots use explicit sparse factors. Both routes check the residual and the negative-square count. The residual check still ranges over all matrix positions. The planner’s arithmetic count does not bound kernel time.

**Sharing and export.** For a batch, the planner uses a hash to look for identical widened families. It compares their exact intervals and edges. For general matrices Lean checks equality of every entry before reusing a check. For tridiagonal inputs it verifies diagonal inclusion with the same edges. Each original input retains its own cost proof. The batch result conjoins the certificates in input order.

```julia
B = SymTridiagonal([1,2,1], [-1,-1])
pair = minimal_eigen_proof([A,B]; prior, lower=0, key = _ -> 0)
verify(pair)  # even a constant key is safe
cover = eigen_cover_proof(A; prior, lower=0)
verify(cover)
```

Use `eigen_cover_proof` to publish just the universal theorem over the wider family. It omits the original diagonal and the minimum-cost proof. Applying that theorem to an external matrix still requires evidence of membership. Use `minimal_eigen_proof` to include that link. As with all generated certificates, the guarantee concerns the exact inputs encoded in Lean. Compare those inputs to the intended external data.

### Operator norms

The Euclidean operator norm checker first tries the row/column (Schur) upper bound and column lower bounds. It can then use the Gram matrix. For small difficult cases it prepares a rational LDLᵀ certificate for u²I−AᵀA and a direction v for the lower bound. A floating-point SVD can suggest v. Lean checks ‖Av‖² ≥ l²‖v‖² and v ≠ 0 using exact rational data. Pass `vector=[...]` to supply your own direction. Automatic SVD search is limited to inputs with both dimensions at most 64. The dense LDLᵀ spectral fallback is limited to Gram order 64. The bounds obtained from interval enclosures can be conservative.

Determinants of block triangular matrices recurse only into the diagonal blocks. General blocks use pivoted elimination with exact interval witnesses for the row updates. If a pivot cannot be separated from zero, the automatic path uses division-free cofactor expansion on blocks of order at most six. `method=:laplace` explicitly requests cofactor expansion inside unstructured blocks. Its worst-case cost grows factorially.

For a complex spectral rectangle, Lean applies Mathlib's Gershgorin theorem over ℂ to the complexification of each real matrix. The global checker uses a common interval for the diagonal and a common magnitude bound for the off-diagonal. A rectangle certifies inclusion of the spectrum. The real 2×2 isolation certificate additionally counts and separates eigenvalues.

## Expressions and calculus

The named tuple fixes the box $D=[1,2]\times[3,4]$ and variable order $(x,y)$. For every $(x,y)\in D$, the example certifies $xy+\log x\in[3,9]$ and $\partial_x(xy+x^2)=y+2x\in[5,8]$. For $F(x,y)=(xy,x+y)$ it certifies all four coordinate derivatives, one row per function.

```math
DF(x,y)=\begin{pmatrix}y&x\\1&1\end{pmatrix}
\in\begin{pmatrix}{[3,4]}&{[1,2]}\\{[1,1]}&{[1,1]}\end{pmatrix}.
```

The last two calls prove $\int_0^1 x^2\,dx\in[1/4,2/5]$ and $\exists!\,x\in[1,2],\ x^2-2=0$, respectively.

```julia
using Intval2Lean
xy = (x=(1,2), y=(3,4))
proofs = [
    expression_proof(:(x*y + log(x)), xy, (3,9)),
    polynomial_proof([1,0,2], (1,2), (3,9)),
    derivative_proof(:(x*y+x^2), xy, (5,8); wrt=:x),
    gradient_proof(:(x*y), xy, [(3,4),(1,2)]),
    jacobian_proof([:(x*y), :(x+y)], xy, [(3,4) (1,2); (1,1) (1,1)]),
    integral_proof(:(x^2), (0,1), (1//4,2//5); partitions=16),
    root_proof(:(x^2-2), (1,2))
]
verify(proofs)
```

Expressions use quoted Julia syntax, named input intervals, finite numeric literals, pi, arithmetic, integer powers, and supported elementary functions. The translator reads the syntax tree as data. It accepts no callbacks, macros, assignments, or arbitrary Lean code. Scalar `:asin`, `:acos`, and `:acosh` have dedicated checkers and currently require standalone or entrywise calls. The analytic checkers have different supported expression subsets. For example, certifying a value of `abs` across zero does not establish differentiability there.

The polynomial theorem uses Mathlib’s `Polynomial.eval`. Coefficients may be interval-valued and run from the constant term upward. Gradient positions follow the named tuple's variable order. Jacobian rows follow the expression order. The coordinate derivative uses Mathlib's `HasDerivAt` and `deriv`. The root theorem proves existence **and uniqueness** in the supplied bracket when the interval Newton test succeeds. The definite integral uses Mathlib's interval integral. The expression, differentiation, integration, and root paths use pinned LeanCert soundness lemmas. These paths evaluate rational interval expressions during replay. `depth` controls Taylor depth where supported and `partitions` controls the integral partition.

## TOML and dispatch

A producer writes the operation, any options, the input boxes and the claimed result. Use `read_claim(path)` or `read_claim(io)` from Julia. In the CLI, `check claim.toml Output.lean` reads a file and `check - Output.lean` reads standard input. Both run the same checker as the native API.

| TOML endpoint | Exact real value |
|---|---|
| `2` or `"2"` | The integer 2. Quoted integers can have arbitrary length. |
| `"1/10"` | The rational 1/10. The denominator must be positive. |
| `"f64:3fb999999999999a"` | The stored binary64 approximation to 0.1, exactly 3602879701896397/36028797018963968. |

A bit pattern has 16 hexadecimal digits, most significant first, including leading zeros. Both signed zeros denote real zero. Endpoints must be finite and ordered. A bare TOML floating-point literal is rejected. For higher-precision endpoints, export their exact rational values. For an interval, write `[lo, hi]`. A single endpoint denotes a point interval. In a dense matrix, `values` is an array of rows. A scalar answer uses `format = "interval"` even when the input is a matrix. For example, the numbered eigenvalue input supplies a matrix `A`, an optional mass matrix `B`, a one-based `index`, and an interval `result`. [Product claim](../examples/product.toml) · [Indexed eigenvalue claim](../examples/indexed-eigen.toml)

For MATLAB/INTLAB, the writer obtains the infimum and supremum of each real `intval` and serializes them with `num2hex`. For C++/kv, the writer reads the `lower()` and `upper()` values of `kv::interval<double>`. The helpers cover dense matrices and individual boxes. For large sparse or structured data, emit its TOML layout directly to retain compression. A proof concerns exactly the data encoded by the producer. [MATLAB/Octave writer](../interop/intlab/intval2lean_write_value.m) · [C++ writer](../interop/kv/intval2lean.hpp) · [MATLAB binary64 representation](https://www.mathworks.com/help/matlab/ref/num2hex.html)

Run `julia --project=. bin/intval2lean.jl operations` for the registry. Use `A`, optionally `B`, and `result` for positional numeric operands. `format="vector"` takes `values`, `"interval"` takes `value`, `"boolean"` takes a Boolean `value`, `"complex"` takes `real` and `imag`, and `"empty"` represents an empty intersection. For matrix layouts and their semantics, see the [guide to large matrices](guide.md#large-matrices). For functions of named variables, supply `formula` and a `domain` table with parallel `variables` and `bounds` arrays. A Jacobian takes a list of `formulas`. Root certificates take a formula and the bracket in `result`. Integration takes its domain in `A`. The operation-specific options include `index`, `p` (1, 2, or the string `"Inf"`), `power`, `depth`, `method`, `variable`, `wrt`, `partitions`, `direction`, `normA`, and `normInv`.

[Norm claim](../examples/norm.toml) · [Derivative claim](../examples/derivative.toml) · [Julia examples](../examples/basics.jl)

## Coverage

The kv and INTLAB manuals cover specialist packages in addition to elementary interval analysis. Intval2Lean accepts finite closed real boxes, rectangular complex scalar boxes and nonempty real matrices. Infinite bounds, NaI/decorations, interval unions as arithmetic inputs, complex interval matrix arithmetic, arbitrary eigenpair isolation, general nonlinear systems, ODE integration, and global optimization are outside this release. A valid enclosure can still be too tight for an available sufficient checker. In that case the certificate fails and the caller's result stays visible for inspection.

[IntervalArithmetic.jl manual](https://juliaintervals.github.io/IntervalArithmetic.jl/stable/) · [kv interval arithmetic](https://verifiedby.me/kv/interval/index-e.html) · [INTLAB toolbox](https://www.tuhh.de/ti3/rump/intlab/) · [Pinned LeanCert source](https://github.com/alerad/leancert/tree/621a43d7cf21f87872392a01e874f2f1dbddc926)
