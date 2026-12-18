#!/bin/bash
# Copyright 2026 Cavallina formalization contributors. Apache-2.0. Adapted for Intval2Lean.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mkdir -p data
test ! -e data/trace3.csv && test ! -e data/inverse.csv || exit 1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/trace3" "$tmp/main" "$tmp/extra"; rmdir "$tmp"' EXIT
g++ -std=c++17 -O3 -Wall -Wextra -o "$tmp/trace3" "$src/trace3.cpp"
"$tmp/trace3" 4 128 > "$tmp/main"
for n in 256 512; do
 "$tmp/trace3" "$n" "$n" > "$tmp/extra"
 tail -1 "$tmp/extra" >> "$tmp/main"
done
cp "$tmp/main" data/trace3.csv
"${PY:-python3}" "$src/inverse.py"
