# Auxiliary witnesses for products over the reals

The [integer problem](sign-products.md) allows bit operations. Here is a separate argument for a model where the inputs and the witness range over the reals. It follows the perturbation idea in [Chen, v1, Section 4](https://arxiv.org/abs/2611.34814). The extra issue is that the correct output is unique but its witnesses can form an unbounded set of positive dimension. We keep the witnesses among the variables of a quadratic system, localize by compactness and differentiate a choice of minimizer with respect to the perturbation itself. This gives a proof without assuming a smooth witness function or a nonsingular accepting path.

This is a mathematical argument. Only the [four-term tensor identity](../benchmark/sign_product/Polarization.lean) has been checked in Lean. The result below is separate from the trust chain of every numerical certificate. We make no priority claim.

## Model and statement

Let $g(x)=T(u,v)$ for a real bilinear map $T$ with finite-dimensional domain and codomain and $x=(u,v)$. At each fixed dimension allow a finite real arithmetic decision tree on $(x,y,w)$ with real constants, addition, subtraction, multiplication, division and sign comparisons. Require that every accepting path have defined divisions. The verifier must satisfy

$$
(\exists w\in\mathbb R^k\ \text{accepted on }(x,y,w))\quad\Longleftrightarrow\quad y=g(x)
$$

for **all real** $x,y$. The witness dimension may depend on the input dimension. Let $q$ be the largest number of multiplication and division gates on any accepting path. A bilinear tensor has rank at most $r$ if its values can be written as a sum of $r$ products of two linear forms times constant vectors. Its real Euclidean border rank is the least $r$ allowing coefficientwise limits of such tensors.

**Proposition.** The real Euclidean border rank of $T$ is at most $4q$.

### A compact family of accepting witnesses

Split comparisons into the three signs. Introduce a variable for each gate value on a fixed accepting path. Put $y,w$ and the gate variables together in $z$. For fixed $x$ the constraints have two parts.

* The equations $Q_i(x,z)=0$ are affine or have the form $\ell_i m_i-d_i=0$ with affine factors. A division $a/b=c$ gives $bc-a=0$. There are at most $q$ non-affine equations.
* The open conditions enforce every strict test and nonzero divisor.

Thus every zero satisfying the open conditions projects to the correct output. There is no need to differentiate any of the comparison instructions.

Take closed input boxes $X$ and closed balls $D=\overline B(c,r)$ in the $z$ variables, with rational parameters, whose products satisfy all the open conditions of their path. For each pair project the common zeros in $X\times\overline B(c,r/3)$ onto the input space. These compact projections cover the input space as the path, box and ball vary. Indeed every accepting tuple has a product neighborhood satisfying the open conditions and one can choose the rational center close enough to the tuple. By the Baire category theorem one projection contains a nonempty open box $U$. Fix these choices. On $U$, a correct tuple always exists in the smaller ball. Every zero anywhere in $D$ has output $g(x)$.

### A perturbation with an invertible Jacobian

Write $P=\frac12\sum_i Q_i^2$, and let $\pi z=y$. For $t>0$, $\|v'\|<r/6$ choose the lexicographically least minimizer $h(x,v',t)$ on $D$ of

$$
 P(x,z)+\tfrac t2\|z-c-v'\|^2.
$$

Compactness gives a minimizer and permits the successive coordinate minima. A zero in the small ball has distance at most $r/2$ from $c+v'$, whereas a boundary point has distance at least $5r/6$. Thus $h$ is interior and $P(x,h)\le tr^2/8$. For each fixed $x,v'$ every accumulation point as $t\downarrow0$ is a zero, so $\pi h\to g(x)$. The witnesses themselves need not converge to any prescribed choice.

The graph of $h$ is semialgebraic by [Tarski–Seidenberg](https://hankyang.seas.harvard.edu/Semidefinite/SOS.html), since the comparison with every other point of $D$ and the tie-breaking rule are first-order conditions. Wherever $h$ is locally smooth in all parameters, stationarity gives

$$
 F(x,h)=t v',\qquad
 F(x,z)=\nabla_z P(x,z)+t(z-c).
$$

With $J=D_z F(x,h)$, differentiation in $v'$ gives $J D_{v'}h=tI$. In particular the square matrix $J$ is invertible, regardless of how singular the original equation system was.

### Simultaneous recovery of all mixed derivatives

We give details because pointwise convergence of functions alone gives no such conclusion about their derivatives.

A semialgebraic function on an open set is smooth off a semialgebraic subset of empty interior. Here is one justification for the use of this fact. Project its graph to one output coordinate at a time. In a finite polynomial sign description of the scalar graph, some nonzero polynomial must vanish at each graph point, since the graph has no interior. Factor the product of the nonzero polynomials. Exclude from the parameter space the zero sets of the parameter-only factors, leading coefficients of the remaining factors in the output variable, their discriminants and pairwise resultants, taking distinct irreducible factors. The excluded polynomials are nonzero by squarefreeness and coprimality over the rational function field. Locally all remaining real roots are simple smooth branches. Each sign test along a branch is identically zero or has locally constant strict sign. The graph selects a unique branch. Intersect the resulting open sets for the finitely many coordinates. The partial derivatives on this open set are semialgebraic by the first-order limit definition.

Fix $\epsilon>0$. Consider the exceptional set just excluded and both strict tests against $\pm\epsilon$ for each mixed $u_i,v_j$ partial of each component of $\pi h-g$. They admit a common finite list of polynomial sign tests in $(x,v',t)$. For each nonzero polynomial take its lowest nonzero coefficient in powers of $t$. These are nonzero polynomials in $(x,v')$. Choose a closed box $K$ of positive volume in $U\times B(0,r/6)$ on which none vanish. For some $t_0>0$ every sign is fixed throughout $K\times(0,t_0)$. The exceptional set cannot contain that open region. Hence all selected branches there are smooth.

If one error derivative exceeded $\epsilon$ anywhere on this region, it would exceed $\epsilon$ throughout. Fix all but the two relevant input coordinates and integrate over a fixed interior rectangle. The four-corner alternating sum of the errors would be at least $\epsilon$ times its area for every sufficiently small $t$, contradicting pointwise convergence at the four corners. The negative case follows by negating the error. Thus there is a single regular point where **all** mixed coefficients are within $\epsilon$ of the target. Taking $\epsilon\downarrow0$ gives the desired sequence.

### Four rank-one terms per nonlinear equation

At such a point fix $v',t$. Lift directions $a=(U_1,0)$ and $b=(0,V_1)$ in the two input groups to $A=(a,D_xh\,a)$ and $B=(b,D_xh\,b)$. Twice differentiating stationarity gives

$$
 D_x^2(\pi h)[a,b]=-\pi J^{-1} D^2 F[A,B].
$$

Pair the output with any covector $\lambda$ and put $Z=(0,-J^{-\mathsf T}\pi^{\mathsf T}\lambda)$. The pairing is $D^3P[A,B,Z]$. The penalty has zero third derivative. An affine equation contributes zero. For $Q=\ell m-d$ the contribution of $Q^2/2$ is the sum of all six permutations of $D\ell,Dm,DQ$ on $A,B,Z$. This follows by the product rule since $D^3Q=0$ and $D^2Q=D\ell\otimes Dm+Dm\otimes D\ell$.

For linear forms $a_1,a_2,a_3$ the sum of their six permuted tensor products equals

$$
 \tfrac14\sum_{\sigma,\tau\in\{-1,1\}}\sigma\tau
       (a_1+\sigma a_2+\tau a_3)^{\otimes 3}.
$$

Indeed only terms with one copy of each form survive. Substitution of $A,B,Z$ is linear in $U_1,V_1,\lambda$ respectively. Each summand therefore has rank at most one in those three groups. This is the identity checked by `Polarization.factor`. At each selected point the mixed tensor has rank at most $4q$. Taking the coefficientwise limit proves the proposition.

## Consequences and limits

A real coefficientwise limit satisfies every complex polynomial identity vanishing on the complex rank-$4q$ tensors. Consequently a complex geometric border-rank lower bound $R$ implies $q\ge R/4$. With the [fixed-size lower bound stated by OpenAI](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026) this gives $q\ge n^{9/4}/4$ for square matrix products in this model. This numerical corollary depends on that external bound. The argument for the proposition does not. See also [the scope of the separate formalization](https://github.com/openai/math/blob/main/lean/docs/107.md).

The argument uses coverage of an **open input region**. A finite input grid has empty interior. The verifier may use bitwise operations, integer quotient, modular reduction or discrete addressing. The proof does not give a superquadratic bit lower bound for the original problem. Constraining only the witnesses to finite bit strings while retaining correctness for all real inputs would still allow a finite union of paths at each fixed dimension.
