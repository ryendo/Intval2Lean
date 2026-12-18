# How much of integer product verification is already present in sign matrices?

Take the certificate model of [Künnemann, Section 1](https://arxiv.org/abs/1806.09189). For every input, a deterministic verifier accepts **some** bounded-length witness exactly when the claimed relation holds. Charge bit work for all input, witness and intermediate data. Write $\widetilde O(n^2)$ for $O(n^2\log^c(2n))$ with a fixed constant $c$. There is no bound on the prover here.

**Reduction.** The following three problems admit such verifiers in $\widetilde O(n^2)$ bit time simultaneously.

1. Verify $AB=C$ for arbitrary square integer matrices of order $n$ with polynomially bounded entries.
2. Verify $LR=0$ for two square matrices of order $n$ with **every entry equal to $+1$ or $-1$**.
3. Given one square matrix of signs $S$, verify $S^2=0$ over the integers.

A verifier for 1 handles 2, and a verifier for 2 handles 3. We show how a verifier for 3 would handle 1. This is an equivalence of the existence of verifiers. The reference implementation still checks the sign products in cubic bit work up to logarithmic factors. We do not have a near-quadratic checker for problem 2.

The distinction matters for fixed precision. Even a complete near-quadratic verifier for interval products of **point** sign matrices with **all point outputs zero** would suffice for problem 1. Conversely, [the alphabet reduction](verification-landscape.md) brings ordered independent interval boxes on any fixed finite grid to polynomially bounded integer products, with a potentially very large constant depending on the grid.

## Why the obvious reduction loses precision

Multiplying the block row $[A,-C]$ by the block column with blocks $B,I$ gives $AB-C$. Even for sign inputs the entries of $C$ can equal $n$. Expanding each such coefficient in unary would lose a factor $n$ in the width. The construction below first breaks up coherent sums. It then represents each smaller sum by a short concatenation of signed Walsh transforms with small integer coefficients. The verifier checks those transforms and the final claimed C independently of how the prover found the coefficients.

## Small signed digits for the inner index

Pad to order $N$, the smallest power of two at least $n$. Write each input as a signed binary expansion with ternary matrix digits. For example the $i$-th digit of $x$ is $\operatorname{sgn}(x)(\lfloor |x|/2^i\rfloor\bmod 2)$. There are $O(\log(2N))$ planes per input. Treat each pair of planes separately and combine with weights $2^{i+j}$ at the end. It suffices to work with $A,B$ having entries in $\{-1,0,1\}$.

Let $\lambda$ be the ceiling of the square root of twice the binary digit count of $8N^2$. Thus $2N^2 e^{-\lambda^2/2}<1$. We will use the following elementary consequence of [Hoeffding's inequality](https://perso.ens-lyon.fr/aurelien.garivier/teaching/lectureNotes.pdf#page=33). Given at most $N^2$ sums, each containing at most $b$ independent centered variables bounded in absolute value by $M$, there is a simultaneous outcome in which every sum has magnitude at most $\lambda M\lceil\sqrt b\rceil$. For $M>0$ each failure probability is at most $2 e^{-\lambda^2/2}$, and the union bound needs no independence **between** sums. For $M=0$ the assertion is immediate.

Start with all inner indices active, $S_0=\{1,\ldots,N\}$. At stage $t$ choose signs on $S_t$ and put zero elsewhere to obtain $d_t$. Put $X_t=A\operatorname{diag}(d_t)$. Independent fair signs make the preceding bound applicable to all entries of $D_t=X_tB$ with $b=N$ and $M=1$. Negate all signs if needed so that at most half the active signs are negative. Let $S_{t+1}$ be the negative indices. Then

$$
 d_t=\mathbf 1_{S_t}-2\mathbf 1_{S_{t+1}},\qquad
 \|D_t\|_{\max}\le\lambda\lceil\sqrt N\rceil .
$$

There are at most $1+\log_2 N$ stages. Telescoping gives $\sum_t2^td_t=\mathbf1$ and $A=\sum_t2^t X_t$. This construction also works for the all-ones input whose product entries are all $N$.

## Representing a small digit product

For one stage let $R=D_t$. For $b=N,N/2,\ldots,1$ use the block diagonal matrix $H_b$ consisting of copies of the symmetric Sylvester matrix of order $b$. Its base is $[1]$ and the doubling rule takes rows of blocks $(H,H)$ and $(H,-H)$. It satisfies $H_b^2=bI$. We represent $R$ by successive terms $U_b W_b$ where $W_b=H_b S_b$ and $S_b$ is a diagonal matrix of signs. Only the diagonal signs and the integer matrices $U_b$ are supplied.

For $b>1$, apply the bound to independent signs of $S_b$ to obtain

$$
 Z=R S_b H_b,\qquad
 \|Z\|_{\max}\le\lambda \lceil\sqrt b\rceil\|R\|_{\max}.
$$

The exact rational matrix $Z/b$ would give $(Z/b)W_b=R$. Round each entry independently to an adjacent integer with the correct expectation. This can be done using $\lfloor(Z_{ij}+s)/b\rfloor$ with $s$ uniform on $\{0,\ldots,b-1\}$, including for negative entries. Each entry of $R-U_b W_b$ is a sum of $b$ independent centered errors of magnitude at most one. Therefore a rounding exists with

$$
 \|R-U_b W_b\|_{\max}\le\lambda\lceil\sqrt b\rceil.
$$

Replace $R$ by this exact integer residual. At entry to a level its magnitude is at most $\lambda\lceil\sqrt{2b}\rceil$ by induction. Hence

$$
 \|U_b\|_{\max}\le
  1+\lambda^2\frac{\lceil\sqrt{2b}\rceil\lceil\sqrt b\rceil}{b}
  \le 1+4\lambda^2=:K.
$$

For $b\ge2$ the last inequality follows from $(\sqrt{2}+1/\sqrt b)(1+1/\sqrt b)<4$. At $b=1$ choose $W_1=I$ and $U_1=R$, which fits the same bound. Concatenate the $U_b$ horizontally into $U_t$ and the $W_b$ vertically into $W_t$. Then $D_t=U_t W_t$ exactly. All intermediate errors have disappeared. In particular no margin in C is required.

The random choices prove existence of bounded witnesses. They can all be exhausted over finite sets. The [producer](../benchmark/sign_product/reduction.py) tries a seeded stream first, then enumerates if necessary. The verifier never assumes a probability bound or trusts the producer's choice.

## Deterministic checks

For each ternary pair the verifier checks the stage limit, the digit alphabet and weighted sum, the sizes, the sign diagonals and the coefficient bound $K$. Recompute $U_tW_t$ by the butterfly transforms, accumulate the weighted outputs over stages and plane pairs, and compare every entry against the padded C. No digit product $X_t B$ has been assumed correct. To bind it, form

$$
 P=[X_t,\ -U_t],\qquad Q=\begin{pmatrix}B \\ W_t\end{pmatrix}.
$$

We need $PQ=0$. Write $a=\max(1,\|P\|_{\max})$, so $a\le K$, and $|Q_{kj}|\le1$. Given $|x|\le a$, form $s_a(x)$ with $a+x$ positive signs followed by $a-x$ negative signs. Its sum is $2x$. For each inner index use a Cartesian product of sign positions $(u,v)$ of lengths $2a$ and $2$. Put $s_a(P_{ik})_u$ on the left and $s_1(Q_{kj})_v$ on the right. Summation over $(u,v)$ gives $4P_{ik}Q_{kj}$. Thus the full sign product is $4PQ$. Bounds must be checked before encoding because the code would silently saturate outside its domain.

Each rectangular sign problem has inner width $4aN(2+\log_2 N)$ and outer dimensions $N,N$. Repeating existing rows of the left matrix and existing columns of the right matrix to the inner width produces a square sign problem with exactly the same zero condition. The reference implementation avoids that redundant padding. If a single instance is desired, form block diagonals over all square tests and apply the same sign conversion again with both bounds one to eliminate the zero padding. The resulting square size is still $\widetilde O(N)$ after repeating rows and columns.

**Soundness.** Each accepted sign test implies $X_t B=U_tW_t$. The digit check gives $AB=\sum_t 2^t U_tW_t$ for the plane pair. Summing with the plane weights gives the submitted C. Arbitrary malicious choices of diagonals, coefficients and digits are covered. **Completeness.** For a true product the finite choices above give all required local equalities, and the exact reconstruction agrees with C. Choose an accepting subwitness for each true sign instance if the sign verifier needs one.

## A single square-zero sign matrix suffices

In fact the verifier in problem 2 need only handle **one** input matrix $S$ and check $S^2=0$ over the integers. Given a rectangular sign pair $L,R$, form a three-by-three block matrix $M$ with $M_{12}=L$, $M_{23}=R$ and all other blocks zero. The only possibly nonzero block of $M^2$ is $LR$. For a list of pairs take the direct sum of these matrices. Its dimension is the sum of the three dimensions of each pair over the whole list, still $\widetilde O(n)$.

To remove every zero, let $J$ be the four-by-four all-ones matrix and put

$$
 u=(1,1,-1,-1)^{\mathsf T},\quad
 v=(1,-1,1,-1)^{\mathsf T},\quad D=uv^{\mathsf T}.
$$

Set $F(0)=D$, $F(1)=J$, $F(-1)=-J$. Since $u,v$ have zero sum and $v^{\mathsf T}u=0$, we get $JD=DJ=D^2=0$. Hence $F(x)F(y)=4xyJ$ for every pair of ternary entries. Replacing each entry $M_{ij}$ by $F(M_{ij})$ gives a dense sign matrix satisfying

$$
 (S^2)_{ij}^{\rm block}=4(M^2)_{ij}J,\qquad
 S^2=0\ \Longleftrightarrow\ M^2=0.
$$

[`SignSquare.entry` and `SignSquare.square_iff`](../Intval2Lean/SignSquare.lean) check block multiplication and the three-part construction. The routine `square_rows` streams the single matrix for all stages including the cross-stage zero blocks. The two-stage example has order $4(2+24+2)\cdot2=224$ after this conversion. We test both a true instance and the cancelling-error instance. The timing series uses the individual rectangular tests to avoid the large padding constants.

This reduction also isolates a graph problem. Let $P$ have blocks $(S,-S)$ and $(-S,S)$ in its two block rows. All row and column sums are zero, and $P^2=0$ exactly when $S^2=0$. With $d$ the order of $P$, let $E$ be the all-ones matrix of order $d$. The binary adjacency matrix $G=(E+P)/2$ gives a directed graph allowing loops, with all in-degrees and out-degrees $d/2$. We have $4G^2=dE+P^2$. The remaining question is equivalently whether every ordered pair of vertices, including equal vertices, has exactly $d/4$ walks of length two. Conversely that count can be verified by a general integer product verifier. This reformulation by itself saves no bit operations.

## Bit cost and trust boundary

For a ternary pair there are $O(\log N)$ stages, each with $O(\log N)$ matrices of $N^2$ entries bounded by $K=O(\log N)$. Each transform costs $O(N^2\log N)$ additions on $O(\log N)$-bit integers. Intermediate magnitudes are bounded by $N K$ per transform. Polynomially many units of weight in the signed binary reconstruction add only $O(\log N)$ bits. There are $O(\log^2 N)$ plane pairs. Reading the data, checking the bounds, executing all butterflies, building the sign matrices and checking C therefore cost $\widetilde O(n^2)$ bits and bit operations. The same bound holds for the additional subwitnesses and checks **if** the sign-zero problem has a near-quadratic certificate verifier. Use length-delimited data and reject oversized witnesses before materializing them. The Python experiment accepts already parsed objects with size checks, as distinct from a hardened wire parser.

The producer here explicitly computes digit products in $O(N^3)$ scalar work per stage. With independent trials the existence bounds give constant expected retries per signing or rounding. Exhaustive fallback may take exponential time. Those costs belong to the prover. The last subroutine in the supplied verifier counts Hamming distances with bitwise XOR and population counts. Its worst-case bit cost is still $\widetilde O(n^3)$.

[`SignProduct.decode`, `zero_iff`, `check_iff`, `sound` and `recombine`](../Intval2Lean/SignProduct.lean) prove the algebraic checks and reconstruction for arbitrary dimensions and weights. `complete` is conditional on the supplied bounded factorization. The existence and cost argument above is on paper. The correctness of the Python implementation and its running time are outside the formal proof. A [concrete two-stage Lean example](../benchmark/sign_product/Example.lean) checks the signs themselves in the kernel. The output equality is derived using the general theorem.

## Why short adaptive projections alone cannot finish the proof

Consider a restricted verifier that knows the entire right matrix and has access to the left matrix only through matrix-vector queries on either side. It may have an arbitrary witness and choose queries adaptively. For $n\times n$ sign matrices $A,B$ take the left input $[A,B]$ and fix the right input to be $[H;-H]$ in block-column notation. Here $H$ has the all-positive column and the $n$ columns obtained by flipping one coordinate each. Subtracting a flipped response from the all-positive response recovers twice that coordinate. Thus the product vanishes exactly when $A=B$.

Choose one accepting witness for each $[A,A]$. Record the queries and the contributions from each half separately. Two identical records for $[A,A]$ and $[B,B]$ permit using the first witness on $[A,B]$. Inductively its next query is unchanged and the separate contributions combine to the original answer. Hence it accepts and $A=B$. The records must distinguish $2^{n^2}$ inputs. A fixed-length binary record needs at least $n^2$ bits. With $O(\log n)$-bit integer weights, each ordinary projection costs $O(n\log n)$ bits of record, giving $\Omega(n/\log n)$ projections even with a witness. The argument also holds for modular linear projections with word-size moduli. It gives no time lower bound for arbitrary bit algorithms or even for batching the queries.

[`SignTranscript.only_equal` and `capacity`](../Intval2Lean/SignTranscript.lean) prove the matrix identity and counting bound given the mixing implication. The transcript simulation above supplies that implication for the specified access model. A verifier that directly reads both halves can simply compare them in quadratic time on this example. See [the separate real-witness argument](real-witnesses.md) for another model boundary.

## Reproduction

The [raw trials](../benchmark/results/sign_product/trials.json) measure Python stages, in seconds, on a single hardware thread. Each input uses three seeds. The unsigned bit-pair count sums $N^2$ times each sign width. It is a work count for the final reference loop. The peak memory is cumulative process RSS in KiB. Generation, in-memory JSON serialization, decoding, reconstruction, sign expansion and direct zero checks are separate. The two families have mixed signs and all-positive entries respectively. No timing here measures Lean kernel performance.

At order 256 the mixed-sign medians were 5.44 s for generation, 0.95 s for reconstruction after decoding, 0.97 s for sign expansion and 1.03 s for the last check. That check covered 14,763,950,080 sign pairs. Fast native population counting affects wall time but does not remove the width factor. This prototype is not selected by the Julia planner.

```sh
lake build Intval2Lean
lake env lean -DwarningAsError=true benchmark/sign_product/Example.lean
lake env lean -DwarningAsError=true benchmark/sign_product/Polarization.lean
lake env leanchecker Intval2Lean.SignProduct
lake env leanchecker Intval2Lean.SignSquare
lake env leanchecker Intval2Lean.SignTranscript
python3 benchmark/sign_product/test_reduction.py
python3 benchmark/sign_product/trials.py
python3 benchmark/sign_product/trials.py --run /tmp/new-sign-trials.json
```

Tests cover all 6,561 pairs of order-two ternary inputs, signed bit planes, padding, malformed witnesses, and a pair of corrupted stages whose weighted output errors cancel. The latter passes reconstruction and fails both sign checks.
