#!/usr/bin/env bash
# Run under lake env after benchmark.sh, with a new output directory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
measure=$(cd "${1:?supply the numerical benchmark directory}" && pwd)
dest=${2:?supply an unused directory}
export PY="${PY:-python3}" PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONPATH="$src${PYTHONPATH:+:$PYTHONPATH}"
mkdir "$dest"
cd "$dest"
mkdir data examples
for p in check_shared fast_tests bubble_test; do
  "$PY" "$src/$p.py"
done
for tag in acute obtuse thin; do
  cp "$measure/data/mesh_$tag.csv" data/
done
for tag in acute obtuse; do
  "$PY" -c 'import experiment,sys; experiment.run(sys.argv[1],(4,6))' "$tag"
  for n in 4 6; do
    "$PY" "$src/generate.py" "$tag" "$n" --dest "examples/$tag$n.lean"
  done
done
"$PY" "$src/make_mesh.py" 0 0 1 0 0.3 0.26 --budget 36 --all --certify --out meshes/sample
"$PY" "$src/tests.py"
"$PY" "$src/generate_flip.py" obtuse 8 560 --dest Upper.lean
lean -DwarningAsError=true -o Upper.olean Upper.lean
LEAN_PATH="$PWD:$LEAN_PATH" leanchecker Upper
g++ -std=c++17 -Wall -Wextra -O2 "$src/trace3.cpp" -o trace3
./trace3 4 12 > data/trace3.csv
"$PY" - <<'PY'
import csv
import numpy as np
from inverse import modular_check, recover
from p1 import small,EXAMPLES
from structure import compare,trace_tests
from resonance import test
from graph_ls import Graph

if not __debug__:
    raise RuntimeError("assertions must be enabled")
with open("data/trace3.csv") as f:
    rows=list(csv.DictReader(f))
assert [int(row["n"]) for row in rows]==list(range(4,13))
for row in rows:
    n=int(row["n"])
    modular_check(row)
    compare(n,(7,3,5),True)
    trace_tests(n,(-2,4,7))
    test(n)
for T in EXAMPLES.values():
    a,b=float(T.a),float(T.b)
    v,_=small(T,8)
    assert np.max(np.abs(recover(8,v)-np.sort([1.,np.hypot(a,b),np.hypot(1-a,b)])))<2e-5
g=Graph(2,[(0,1,2),(1,2,3),(2,0,1)])
g.add_tree([2,0,1])
from fractions import Fraction as Q
for y in [None,[1,0],[999,-999]]:
    doc=g.witness([1,2,-1],[1,2],3,y)
    assert doc['flow']==[Q(-12,11)]*3
    assert 0<=doc['lower']<=doc['upper']==Q(236,33)
print("Trace, inverse, resonance and graph tests passed")
PY
# Exercise both rejection paths and check the negative Bool result in Lean.
"$PY" "$src/generate_heat.py" --dest Heat.lean
"$PY" - <<'PY'
from pathlib import Path
import re

src=Path("Heat.lean").read_text()
Path("HeatBad.lean").write_text(re.sub(r"def upper : ℚ := .*", "def upper : ℚ := 0", src))
Path("HeatReject.lean").write_text(src.split("theorem result")[0] +
    "theorem reject : check 0 plan 0 = false := by decide +kernel\n"
    "#intval2lean_check reject\nend Intval2Lean.Generated.Heat\n")
p=Path("examples/obtuse4.lean").read_text()
upper=re.search(r"eig m 1 ≤ \(([0-9]+):ℝ\)",p)[1]
Path("BadUpper.lean").write_text(p.replace(upper,"1",2))
PY
lean -DwarningAsError=true HeatReject.lean
for module in HeatBad BadUpper; do
  if lean "$module.lean" >"$module.log" 2>&1; then
    echo "Accepted a corrupt upper bound in $module" >&2
    exit 1
  fi
  grep -Fq 'Tactic `decide`' "$module.log" || { cat "$module.log"; exit 1; }
done
echo "Rejected both corrupt upper bounds"
