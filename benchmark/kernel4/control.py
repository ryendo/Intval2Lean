"""Build the condition controls together with explicit Lean endpoint assertions."""

import json
import sys
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1] / "kernel3"))
from run import measure

for d in sorted((Path(sys.argv[1]).resolve() / "conditions").iterdir()):
    dst = d / "run1.json"
    if dst.exists():
        continue
    record = measure(d, 1, 100, 3550)
    dst.write_text(json.dumps(record, indent=2) + "\n")
    print(
        d.name,
        record["build"]["status"],
        record.get("replay", {}).get("status"),
        flush=True,
    )
