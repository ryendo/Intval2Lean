# Structured linear systems and spectral bounds

[Implementation](../interop/structured) · [Lean declarations](../Intval2Lean/Structured) · [Measurements](structured-measurements.md)

The optional numerical routines use Python, SciPy and python-flint. The Julia package and its Lean proofs do not require them. Build the pinned project with `lake build Intval2Lean`. The narrow Lean import is `Intval2Lean.Structured`.

## Weighted least squares

For edge $e=(i,j)$ with positive weight $w_e$ and observation $z_e$, put $(Dy)_e=y_i-y_j$ and $L(y)=\sum_e w_e((Dy)_e-z_e)^2$. The theorem `Graph.excess` bounds

$$L(x)-\inf_{y\in\mathbb R^n} L(y).$$

This equals the squared error in the weighted edge differences relative to a minimizer, by the normal equations. Constant shifts leave the loss invariant. One may set the last potential to zero in a connected graph. The Lean theorem uses the infimum over all real potentials, so it also applies to disconnected graphs.

A trial $t$ gives a lower bound $L(x)-L(t)$. A circulation $f$ has zero divergence at every vertex. Thus $\sum_e f_e(Dy)_e=0$. Completing the square gives

$$L(y)\ge \sum_e (-2 f_e z_e-f_e^2/w_e)=d(f).$$

Lean checks positivity, every balance equation and both rational comparisons $\ell\le L(x)-L(t)$ and $L(x)-d(f)\le u$. Its output is an enclosure of the excess for the supplied point. This example has a nonzero irreducible residual.

```julia
using Intval2Lean
p = graph_least_squares_proof([(1,2,1), (2,3,1), (3,1,1)], [1,1,1], [1,0,0];
    trial=[0,0,0], flow=[-1,-1,-1], result=(2,2))
verify(p)
```

To obtain witnesses, `graph_ls.py` grounds vertex `N` and uses vertices `0:N` inclusive. It balances the residual on spanning trees, then minimizes the weighted flow energy on their affine span using a rational Gram system. Dependent directions are omitted. Adding that residual flow to the original weighted misfit yields a circulation. The proposed trial includes an optional correction and one exact line search. Tree choice, linear solves and rounding affect tightness. The checker can use any feasible pair.

Run from the repository root with the optional environment described below.

```sh
PYTHONPATH=interop/structured python - <<'PY'
from graph_ls import Graph
g = Graph(2, [(0,1,2), (1,2,3), (2,0,1)])
g.add_tree([2,0,1])
g.write_witness("flow.toml", [1,2,-1], [1,2], 3, [1,0])
PY
```

The arguments after the path are integer observations, the point numerator, a positive denominator and the optional correction numerator. Supply the original problem independently in Julia, shift vertex indices by one and append the ground potential. The TOML file provides only `trial`, `flow` and proposed endpoints. Compare `p.result` with any separately prescribed interval or pass that interval explicitly via `result`.

```julia
using Intval2Lean
w = graph_witness("flow.toml")
p = graph_least_squares_proof([(1,2,2), (2,3,3), (3,1,1)],
    [1,2,-1], [1//3,2//3,0]; w...)
verify(p)
```

The current Lean balance test sums over all edges for each vertex. Large graph timings for the numerical algorithm do not measure this checker.

## Discrete systems

For a triangular domain with homogeneous Dirichlet data, consider conforming piecewise linear elements and $A_s=\kappa K+\sigma M_s$ with nonnegative coefficients, at least one positive. Here $s$ selects one diagonal in each rectangle on the two sides of the altitude to the longest edge. A diagonal flip preserves the stiffness form. Up to the common local scale, the mass contribution changes from its mean by $\pm(a+b+c+d)(a+d-b-c)$ in the four nodal values. See `diagonal` and `Shared.channels`.

- `shared.Select` reuses a fixed sparse factor when possible. For changing mass matrices it uses diagonal scaling in the pure mass case, or preconditioned conjugate gradients with the mean operator or $P_5=\kappa K+2\sigma\,\mathrm{diag}(\bar M)$. Here $\bar M$ is the mean mass matrix. `Shared.pencil` and `Shared.five` give the local and comparison inequalities used in these estimates.
- For $r=b-A_sx$ and a correction $v$, the squared energy error equals $2v^\top r-v^\top A_sv+\|r-A_sv\|_{A_s^{-1}}^2$. `shared.error_bound` combines horizontal and vertical flux bounds and a diagonal mass estimate with rational arithmetic. It intersects the corrected estimate with the uncorrected one. The compliance is $b^\top A_s^{-1}b$. `robust.py` bounds its extrema over all diagonal choices using the mean operator, signed local corrections and a uniform remainder. The masks are trial configurations. The bounds alone do not identify the optimizers.
- `heat.evolve` advances a fixed mesh by variable-step backward Euler. `Trajectory.check_sound` proves the cumulative bound for every real sequence starting at zero that satisfies the supplied one-step inequalities $e_j\le a_j e_{j-1}+u_j$. The generated theorem retains these local inequalities as a hypothesis. The numerical driver computes the damping factors from a gap estimate and the local allowances from residuals. Time and space discretization errors are outside this estimate.
- `check_shared.py` compares small cases against rational direct solves. `fast_tests.py` checks repeated eigenvalues, invalid inputs and agreement with full endpoint factorizations.

### Optional environment and commands

Use Python 3.12 and a new virtual environment. Keep assertions enabled. Use new paths for outputs.

```sh
python3 -m venv /tmp/structured-env
. /tmp/structured-env/bin/activate
s=interop/structured
python -m pip install -r "$s/requirements.txt"
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
python "$s/run_linear.py" input.json solution.json
python "$s/make_mesh.py" 0 0 1 0 .3 .26 --budget 36 --all --certify --out mesh
python "$s/generate.py" obtuse 4 --dest Discrete.lean
python "$s/generate_heat.py" --dest Heat.lean
lake env lean Discrete.lean
lake env lean Heat.lean
```

A minimal `input.json` uses zero-based free-node indices. For subdivision parameter $n$ the altitude grid has $(n-1)^2$ free nodes. `point_loads` are nodal loads. A full integer vector `load` is also accepted. `denominator` defaults to one. Masks are `height`, `reverse`, `alternating` or binary strings of length $n(n-1)$. The output records the free-node ordering, rectangles, solution numerators and common denominator.

```json
{"vertices":[[0,0],[1,0],["3/10","13/50"]],"n":8,"kappa":1,"sigma":15,
 "cases":[{"mask":"height","point_loads":[[4,1],[3,-2]],"extrema":true},
          {"mask":"reverse","point_loads":[[4,1],[3,-2]]}]}
```

## Spectral checks and scope

`generate.py` emits integer comparison spaces on a uniform triangular grid with $(n-1)(n-2)/2$ interior nodes. Lean reconstructs the discrete forms cell by cell. For level $j$ it checks strict positivity on a complementary space of dimension $N+1-j$ at the lower endpoint and strict negativity on a $j$-dimensional trial space at the upper endpoint. See `certified` and `certified_lumped`. Use `--lumped` for the diagonal mass variant. `generate_flip.py` accepts a triangle name, subdivision count and integer upper bound for the third lumped level. The full comparison spaces are intended for small grids.

`common_eigen.py` handles a different workflow. A shifted inertia count for the mean operator yields a common spectral cut $\theta$ for a family of orientations. For a block of $k$ modes, `Joint.enclose` assumes a linear map into $\mathbb R^k$ whose kernel satisfies $K\ge\theta M$, a completed-square estimate and strict comparisons on small trial spaces. The dimension inequality $k<j+r$ excludes a level below the lower endpoint. Integer residual Gram matrices and principal minors implement the small comparisons. `make_mesh.py` checks assembly against the selected mask and falls back to endpoint inertia if the common test is inconclusive. `--full-ldl` forces the endpoint method. The large numerical examples use Arb for inertia. The general Lean theorems do not check those individual factorizations.

The continuous lower bound $t/(1+C^2t)$ requires a conforming projection estimate with constant $C$ and the corresponding discrete lower bound $t$. `projection_lower` proves the algebraic step. The analytic estimate, domain identification and mesh validity must still be justified for the continuous application. `level_gap` and `straddle` compare enclosures given both bounds. Any reference intervals supplied to `experiment.py` in `data/ref_<case>.json` are external comparisons only. Without them the reference-dependent fields remain empty.

Other routines cover midpoint enrichment (`enhance.py`), vertex permutations and the reference preconditioner (`bench.py`), boundary commutators (`structure.py`), exact modes (`resonance.py`), and inverse reconstruction from a **full** discrete spectrum (`inverse.py`). `trace3.cpp` tests the cubic trace coefficient by modular elimination. Run `bash path/to/interop/structured/run_inverse.sh` in a fresh directory with a C++17 compiler. The modular computations and floating reconstruction are numerical checks. The Lean scope includes `commutator`, `Rim.exact_mode`, `Rim.Five.exact_mode` and the characteristic polynomial implication `recover4`.
