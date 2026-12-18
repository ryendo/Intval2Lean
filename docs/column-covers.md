# Certifying a dense interval product with a small set of columns

A cover works when columns of the right input fit inside positive multiples of a few common interval vectors, and the submitted output accommodates those vectors. The columns may contain independent errors. In particular the input need not have low algebraic rank. All claims quantify over the original real input families. See the [complete reduction and research context](verification-landscape.md) and [raw measurements](../benchmark/results/kernel4/study.json).

## Using the Julia interface

```julia
using Intval2Lean
A = fill(1, 1, 1)
B = [(1,4) (3,7) (4,12)]
C = [(1,4) (0,11) (3,13)]
p = product_proof(A, B, C; backend=:envelope, scales=[1,2,3])
verify(p; expected=(A,B,C))
```

Here the prototype is $[1,4]$. For the second column the input corrections are $(1,1)$ and the output corrections are $(2,3)$, giving exactly $[3,7]$ and $[0,11]$. The witness parameters can come from a user, a heuristic or a numerical solver. Incorrect choices can cost time or prevent construction.

The single-file backend uses one prototype, unit multipliers, `bits=0` and `fallback=true` by default. Set `groups=r` to group columns by their zero-based index modulo $r$, supply one positive integer scale per column, and choose `bits` as the number of binary fractional places on the input grid. Increasing it can improve the fit within the producer's integer budget. The default automatic backend has its previous behavior.

* `fallback=false` throws `ProofWitnessUnavailable` when a cover does not fit or exceeds a numerical budget. A malformed option or shape raises an argument or dimension error.
* With fallback enabled the existing adaptive generator tries the requested grid, then its usual finer grids, then the structural exact endpoint checker. Each receives the original A, B and C. A generated proof must still pass Lean. A false claim can produce source that fails kernel checking.
* `compact_rows=true` packs the useful input bits tightly and expands them in Lean. This option also works for single-file fused convolution via `backend=:convolution, arithmetic=:residue`. It can save source bytes and build time while increasing replay time. `compact=false` on the envelope backend selects the two-field hex representation instead of the small-offset encoding.

## The inclusion theorem

Let $A,B,C$ have shapes $m\times n,n\times p,m\times p$. Write the grouping map as $g$ and the positive column multipliers as $s_j$. Choose $r$ prototype columns $V$ and targets $T$ satisfying

$$
 B_{kj}\subseteq s_j V_{k,g(j)},\qquad
 s_j T_{i,g(j)}\subseteq C_{ij}.
$$

Assume $V$ is valid and every real $X\in A,Z\in V$ satisfies $XZ\in T$. Fix $Y\in B$ and a **single** output column $j$. Put $Y_{:j}/s_j$ in column $g(j)$ of $Z$, and fill the remaining columns with any admissible values. Then

$$
 (XY)_{ij}=s_j(XZ)_{i,g(j)}\in s_j T_{i,g(j)}\subseteq C_{ij}.
$$

The choice of $Z$ can change with $j$. Requiring the same choice across all columns would incorrectly impose a rank constraint. [`ColumnCover.lift` and `ColumnCover.enclosed`](../Intval2Lean/ColumnCover.lean) implement this quantifier order.

For given groups and scales, the smallest possible prototype box is the hull of the normalized input boxes. The largest admissible thin target is the intersection of the normalized output boxes. If even the exact interval product of these extremal choices fails, no other pair of boxes for this plan works. The converse for a numerical producer requires care. Grid rounding and the four-channel bound are sufficient tests and can reject a feasible exact plan.

### How much error can the output absorb?

[`ColumnCover.margin`](../Intval2Lean/ColumnMargin.lean) gives a separate sufficient condition. For real $X,Y,V$, suppose $XV\in T$ and

$$
 |Y_{kj}-s_jV_{k,g(j)}|\le d_k e_j,\qquad e_j\ge0,\qquad
 \sum_k |X_{ik}|d_k\le R_i.
$$

The absolute residual in position $(i,j)$ is bounded by $R_i e_j$ by the triangle inequality. If both distances from $s_jT_{i,g(j)}$ to the respective boundaries of $C_{ij}$ are at least this large, then $XY\in C$. Row budgets can be shared across columns. One can use the maximum endpoint magnitude of each input box to make $R$ uniform over $X$. This theorem quantifies the required slack. The timed generator uses the full interval hull and intersection test above.

## Exact data representation and trust

[The generator](../src/column_cover.jl) first rounds the two inputs outwards to denominator $D=2^b$ and the output inwards to denominator $D^2$. In integer units, the normalized lower and upper endpoints of a prototype use floor and ceiling division by $s_j$. The target uses ceiling and floor. Hulls and intersections are taken in those units. An empty intersection fails. Normalized grid entries must fit the signed producer range, with magnitudes at most $2^{60}$ before division. Input and output offsets must fit UInt64. The producer uses widened multiplication. The inner four-channel generator also has its existing exact-integer budget for numerical proposals.

The core proof invokes [`Fused.collect` and `Fused.restore`](../Intval2Lean/Fused.lean) for a product of shape $(m,n,r)$ with one inner block of length $n$. The kernel recomputes the four convolution channels from the packed source data. The thin numerical target is checked on both sides. No product computed by Julia or BLAS enters as an assumption.

The full matrices use a change of coordinates. In grid units, the two offsets in each full B cell are $B^- - sV^-$ and $sV^+ - B^+$. In each C cell they are $sT^- - C^-$ and $C^+ - sT^+$. All four offsets are nonnegative. Each pair with both entries at most three can be encoded as one ASCII byte $97+4x+y$ when the whole table fits. The other representation uses fixed-width hex. The decoder for input boxes clips to enforce order for arbitrary offsets. On the submitted ordered inputs both clips are identities. A second layer of [directed grid corrections](../Intval2Lean/DirectedGrid.lean) reconstructs the original rational endpoints exactly, including off-grid ones. The Lean input and output definitions include these tables. There are two independent numerical coordinates per output cell even when the two fit into one byte.

In the optional compressed source format [`row_words%`](../Intval2Lean/RowWords.lean) groups four literals per row. It constructs ordinary natural-number literals and applications of the supplied Lean shift-and-mask functions. Each stage separates adjacent half-blocks by a shift, then clears unused bits with a common mask. The masks and the resulting terms are part of the checked declaration. This elaborator does not assert any arithmetic equality.

**Binding matters.** The theorem is unconditional for the matrices its definitions denote. Changing a well-formed data literal can change the proposition. The kernel has no way to know which external file a user meant. In the large study, [independent readback](../benchmark/kernel4/decode.py) decodes all six endpoints per position from source, including the submitted masks and offsets, and compares them to the original binary64 files before reporting results. This checks the transport independently in Python. It is not a formal proof about a filesystem or parser. For a separate Lean assertion of equality to independently supplied matrices, use `verify(p; expected=(A,B,C))` as above. The eight small controls and regression tests do this explicitly. Their timings are separate. The large timings include verification of the encoded numerical proposition, with no expansion into a second literal copy. Hashes only identify experiments. No digest is used as mathematical evidence.

## Cost model

For square matrices let $b$ denote the maximum integer magnitude bit length on the working grids in this paragraph, including precision adjustments. The submitted grids and the exact intermediate sums may have different widths. If both inputs use $b$ bits, an unrounded accumulation takes $2b+\lceil\log_2 n\rceil+O(1)$ bits. The guard radix has field width $w=O(b+\log n)$, rounded to a nibble boundary. Account separately for the bit widths of the output, scales and exact offsets. The following bounds assume these are fixed or logarithmic. Let $M(L)$ denote the cost of multiplying two $L$-bit integers.

| Quantity | Full convolution, inner block $K$ | Cover, $r$ prototypes |
|---|---:|---:|
| Logical channel products | $4n(n/K)$ | $4n$ |
| Left block bits | $Kw$ | $nw$ |
| Right block bits | $nKw$ | $rnw$ |
| Raw product bits, upper bound | $(n+1)Kw$ | $(r+1)nw$ |
| Dense correction coordinates for B and C | grid dependent | $4n^2$ plus grid corrections |
| Julia generation arithmetic | four dense products plus packing | $O(n^2r+n^2)$ on grid scalars plus packing |

The tables report the span $(pK+K-1)w$ used for the long coefficient mask, with $p$ equal to the number of target columns in the core proof. Raw multiplication can use one further field. Adding $G$ terms may need $\lceil\log_2 G\rceil$ extra bits. Logical counts describe channel identities. Kernel reduction can revisit a term.

For a bounded number of prototypes, one row uses a constant number of operations on $O(nw)$ bits, including four multiplications, bit masks and powers of two. The optional expansion uses $O(\log n)$ shifts and masks per row. More generally the cost of the convolution arithmetic is bounded by $O(n M((r+1)nw))$ up to logarithmic factors, with the same order for the guard arithmetic under fast integer arithmetic. Data, including the explicit corrections, require $\widetilde O(n^2)$ bits to read for fixed precision and polylogarithmic $r$. An ideal verifier using quasilinear multiplication and sharing the constants therefore has $\widetilde O(n^2)$ bit cost **under these conditions**. The Julia implementation uses a fixed-width numerical eligibility test, so its accepted sizes are also bounded by the channel budget. The Lean theorems prove soundness, without a formal running-time bound on Lean's parser, elaborator, kernel, allocation or integer library. The empirical fits include sizeable fixed costs.

For unrestricted inputs the cover may need $r=n$ or fail. Taking all columns loses the bit bound. A sign pattern by itself does not imply the required slack. For sharp outputs and sparse changes between columns the [forest of column differences](verification-landscape.md#sharp-intervals-with-a-small-number-of-column-changes) gives a second conditional bound. The [finite-alphabet theorem](verification-landscape.md) is complete for ordered independent boxes, with the general product-equality costs still present. [A two-symbol example](../benchmark/kernel4/AlphabetExample.lean) verifies the four exact rational products and proves that decreasing one upper endpoint by one makes the claim false.

## Experiment and reproduction

[Tables](../benchmark/results/kernel4/tables.md) · [Raw JSON](../benchmark/results/kernel4/study.json) · [Pilot runs and interruptions](../benchmark/results/kernel4/pilots.json)

The baseline is [e70c2a9](https://github.com/ryendo/Intval2Lean/commit/e70c2a90704582f6a6b4efeccaf48bb64d5688bb), using the balanced fused natural-residue backend. We use `bits=0` for all integer cases and test $K=8$, with $K=16,32$ variants at larger orders. The full series uses the same code path as `product_proof(...; backend=:convolution, arithmetic=:residue)`. A tuning sweep cannot establish an absolute optimum over implementations. The fastest completed baseline median in each column is identified in the ratio table.

The [fixture](../benchmark/kernel4/generate.jl) uses small mixed-sign dense A intervals and a sign-varying prototype $[1,4]$ or $[-4,-1]$ per inner index. Multipliers cycle through 1, 2, 3. B has independent inward perturbations of zero or one in each endpoint, with column one left at the prototype. C contains the scaled exact thin hull with independent margins of zero through three, again fixing the first column. All six integer endpoints per position are materialized in binary64 before either method runs. These are constructed favorable inputs. The [controls](../benchmark/kernel4/conditions.jl) include tight, wide, point, crossing and unrelated columns. Alternate C matrices are distinct experiments. The solver never changes a submitted C to gain eligibility.

* `thin` uses the one-column proof, `zip` also uses compact rows and batches of 64, and `hex` disables the small-offset byte encoding. `row8` applies the compact rows and batch change to the full product. The effects of compression and batch size are combined in the latter two compact-row experiments.
* Julia times cover three warm generator calls including construction of source in memory. Timed source writes, allocations and cumulative process peak RSS through each case are in the raw JSON. Each Lean build starts a fresh process with prebuilt dependencies and writes a fresh object. Replay is a separate `leanchecker Case` process with those dependencies available. It uses Lean's kernel in a separate process. The general modules are also replayed separately.
* The profiler's `type checking` counter is the closest available measure of kernel work here. Import controls, parsing, elaboration, interpretation and object serialization are reported separately. Counters can overlap. Empty imports also give a startup reference for replay. Subtraction would produce a noisy estimate, especially for small cases.
* Two observations per primary case, one hardware thread per process on the same shared host. Some independent processes ran concurrently on different logical CPUs. The raw records include affinity, CPU time and wall time. The driver applies elapsed-time and RSS limits to each stage. The order-2048 full $K=8$ runs stopped at the RSS limit. The paired $K=16$ comparison uses extended limits. At 4096 only the two covers were tested. The three binary64 data matrices alone would occupy 4.8 GB at order 10000, before keeping producer buffers and proof terms, so we stopped at 4096.
* The full cover series disables fallback so that no substituted backend enters its timings. The eight order-eight controls enable it. Four took the cover, three used convolution and one used structural verification. All eight passed including the additional Lean endpoint equalities. This selected set does not estimate a population success rate.

### Where time went

At order 2,048, switching from the completed full product ($K=16$) to a single prototype reduced the four-channel multiplications from 1,048,576 to 8,192. The right operand span fell from 786,432 to 49,152 bits even though the inner block grew. Median warm Julia generation fell from 8.88 to 4.74 seconds. The type-checking counter fell from 284.5 to 14.35 seconds (19.83×), fresh build from 343.16 to 46.03 (7.45×), and replay from 268.32 to 15.53 (17.27×). The largest build RSS fell from 4,496 to 2,319 MiB. Source size fell from 154,639,370 to 59,002,085 bytes and the compiled object from 95,158,064 to 47,700,496 bytes.

The change in bottleneck led to two further experiments.

* At 1,024, storing paired offsets in one byte instead of two hex digits reduced source from 16,919,985 to 14,822,779 bytes. The median build fell from 17.23 to 14.83 seconds. At 128, hex had the faster build. The number of channel products is unchanged.
* At 4,096, the ordinary cover spent 58.7 seconds in the profiler's interpretation category, compared with 32.1 in type checking. Packing row literals and changing batch size reduced interpretation to 10.75 seconds and source from 235,439,752 to 67,764,116 bytes. Median build fell from 116.52 to 61.05 seconds, and peak RSS from 3,437 to 2,717 MiB. The additional reductions raised type checking to 37.95 seconds and replay from 32.59 to 43.11 seconds. We kept this option off by default.

A log-log least-squares fit over the **same five orders** from 128 to 2,048 gives type-checking slopes of 1.879 for full $K=16$ and 0.989 for the cover. Source-byte slopes are 1.966 and 2.037 respectively. Fixed costs dominate small cases, and the kernel can apply a general theorem without evaluating each dense correction. Reading the explicit data is still quadratic. The [full fits](../benchmark/results/kernel4/tables.md#log-log-fits) use all completed orders for each method. None of these estimates proves an asymptotic bound.

### Running the study

Use a checkout with the baseline commit available, a prebuilt pinned Lean installation, Julia 1.10 and Python 3.11 or newer on little-endian Linux. `lake env` is invoked outside the timers. Choose an available logical CPU and a fresh directory. The small smoke test uses the same driver.

```sh
lake build
julia --project=. test/runtests.jl
python3 benchmark/kernel4/report.py
python3 benchmark/kernel4/test_report.py
lake env python3 benchmark/kernel4/study.py /tmp/cover-smoke --max-order 8
cpu=$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')
taskset -c "$cpu" lake env python3 benchmark/kernel4/study.py /tmp/cover-full --max-order 4096
```

The reproduction driver runs cases serially. It archives the baseline producer from Git and uses the same Lean environment for both certificate formats. It retains fixture bytes, sources, object files, profiler logs, input and source hashes, trial records, and regenerated tables in the chosen directory. The generator and readback process need several GiB for the largest case. Serialization of the host files, fixture generation, Python readback and initial library compilation are outside the fresh build and replay numbers.
