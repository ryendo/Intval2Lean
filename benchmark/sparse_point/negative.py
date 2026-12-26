"""Narrow one strict interval to each of its two (wrong) point endpoints."""
import argparse
import json
from pathlib import Path
import re
import subprocess


def mutations(source):
    pattern = r'(?m)^  sparse_row% \d+ \d+ \d+ "[^"]*" "([^"]*)" "([^"]*)"'
    for i, row in enumerate(re.finditer(pattern, source)):
        fields = [dict(x.split(":") for x in side.split()) for side in row.groups()]
        for key in sorted(fields[0].keys() & fields[1].keys(), key=int):
            l, u = (int(f[key]) for f in fields)
            if l < u:
                for j, new in enumerate((u, l)):
                    word = fields[j].copy()
                    word[key] = str(new)
                    start, end = row.span(j+1)
                    changed = " ".join(f"{k}:{v}" for k, v in word.items())
                    yield (i+1, int(key)+1, ("raise_lower", "lower_upper")[j],
                           source[:start] + changed + source[end:])
                return
    raise ValueError("no nondegenerate output interval found")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("case", type=Path)
    ap.add_argument("dest", type=Path)
    args = ap.parse_args()
    source = (args.case / "Case.lean").read_text()
    args.dest.mkdir(parents=True, exist_ok=False)
    results = []
    for i, j, kind, bad in mutations(source):
        path = args.dest / f"{kind}.lean"
        path.write_text(bad)
        run = subprocess.run(["lean", "-j1", "-DwarningAsError=true", str(path)], timeout=25,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        path.with_suffix(".log").write_text(run.stdout)
        if run.returncode != 1 or "decide" not in run.stdout or "false" not in run.stdout:
            raise RuntimeError(f"expected a false kernel check for {kind}: {run.stdout[:600]}")
        results.append(dict(row=i, column=j, change=kind, exit=run.returncode, status="rejected"))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
