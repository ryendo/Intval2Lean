#!/usr/bin/env bash
# Run from the repository root with an unused output path.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
dest=${1:?supply a new output directory}
mkdir "$dest"
export PY="${PY:-python3}" PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONPATH="$src${PYTHONPATH:+:$PYTHONPATH}"
cd "$dest"
"$PY" -c 'import sys,numpy,scipy,flint; assert __debug__; print(sys.version,numpy.__version__,scipy.__version__,flint.__version__)'
for run in 1 2 3; do
  mkdir -p "run$run/fastdata"
  (
    cd "run$run"
    "$PY" "$src/solve_bench.py" 96 12 1
    "$PY" "$src/eigen_bench.py" 36
    "$PY" -c 'from precondition import run,write; write(run(repeats=1),"precond")'
  )
done
mkdir data fastdata
"$PY" -c 'from bench import table,test,EXAMPLES; table("iterations",(test(tag,128) for tag in EXAMPLES))'
for p in family_test heat graph_ls robust; do
  "$PY" "$src/$p.py"
done
for tag in acute obtuse thin; do
  "$PY" "$src/design.py" "$tag"
  "$PY" "$src/enhance.py" "$tag"
done
"$PY" "$src/summarize.py"
