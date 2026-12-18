"""Fresh Lean builds and independent kernel replay. Use lake env once, outside the timer."""

import argparse
import hashlib
import json
import os
import re
import signal
import subprocess
import time
import tomllib
from pathlib import Path


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def run(d, cmd, log, timeout, rss_limit):
    env = dict(
        os.environ,
        LEAN_PATH=str(d) + ":" + os.environ["LEAN_PATH"],
        LEAN_NUM_THREADS="1",
    )
    start = time.monotonic()
    reason = None
    peak = 0
    with log.open("w") as f:
        p = subprocess.Popen(cmd, stdout=f, stderr=f, env=env, start_new_session=True)
        while True:
            pid, status, usage = os.wait4(p.pid, os.WNOHANG)
            if pid:
                p.returncode = os.waitstatus_to_exitcode(status)
                break
            try:
                pages = Path(f"/proc/{p.pid}/statm").read_text().split()
                if pages:
                    peak = max(peak, int(pages[1]) * os.sysconf("SC_PAGE_SIZE") // 1024)
            except (FileNotFoundError, ProcessLookupError):
                pass
            if peak > rss_limit * 1024 or time.monotonic() - start > timeout:
                reason = "rss" if peak > rss_limit * 1024 else "timeout"
                os.killpg(p.pid, signal.SIGKILL)
            time.sleep(0.025)
    return {
        "status": reason or ("ok" if not p.returncode else f"exit{p.returncode}"),
        "wall_s": round(time.monotonic() - start, 5),
        "peak_KiB": max(peak, usage.ru_maxrss),
        "cpu_s": round(usage.ru_utime + usage.ru_stime, 5),
    }


def measure(d, trial, timeout, memory, control=False, claims=("Study",)):
    obj = d / "Case.olean"
    src = d / "Case.lean"
    obj.unlink(missing_ok=True)
    row = {
        "cpu": sorted(os.sched_getaffinity(0)),
        "trial": trial,
        "seconds": timeout,
        "MiB": memory,
        "source": sha(src),
        "source_B": src.stat().st_size,
    }
    log = d / f"build{trial}.log"
    build = run(
        d,
        [
            "lean",
            "--profile",
            "-Dprofiler.threshold=999999",
            "-DwarningAsError=true",
            "-R",
            d,
            "-o",
            obj,
            src,
        ],
        log,
        timeout,
        memory,
    )
    row["build"] = build
    if build["status"] != "ok":
        return row
    text = log.read_text()
    row["profile_s"] = {
        name: float(x) * {"s": 1, "ms": 1e-3, "us": 1e-6, "μs": 1e-6}[u]
        for name, x, u in re.findall(
            r"^\t(.+?) ([.\d]+)(s|ms|us|μs)$", text, re.MULTILINE
        )
    }
    if not control:
        audit = re.findall(
            r"'Intval2Lean.Generated.Case_(\w+)\.result' depends on axioms:\s*\[([^\]]*)\]",
            text,
        )
        if sorted(key for key, _ in audit) != sorted(claims) or any(
            set(ax.replace(",", " ").split())
            != {
                "propext",
                "Classical.choice",
                "Quot.sound",
            }
            for _, ax in audit
        ):
            raise ValueError(text[-1500:])
        row["claims"] = list(claims)
        row["axioms"] = sorted(audit[0][1].replace(",", " ").split())
    row["olean_B"] = obj.stat().st_size
    row["replay"] = run(
        d, ["leanchecker", "Case"], d / f"replay{trial}.log", timeout, memory
    )
    return row


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("work", type=Path)
    ap.add_argument("cases", nargs="+")
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=90)
    ap.add_argument("--memory", type=int, default=3456)
    a = ap.parse_args()
    root = a.work.resolve() / "study"
    for t in range(1, a.trials + 1):
        for case in a.cases[:: 1 if t % 2 else -1]:
            d = root / case
            target = d / f"run{t}.json"
            if target.exists():
                if json.loads(target.read_text())["source"] != sha(d / "Case.lean"):
                    raise ValueError("changed source")
                continue
            control = case.startswith("imports")
            if (
                not control
                and tomllib.loads((d / "generation.toml").read_text())["status"] != "ok"
            ):
                continue
            print(case, t, flush=True)
            r = measure(d, t, a.timeout, a.memory, control)
            target.write_text(json.dumps(r, indent=2) + "\n")
            print(r["build"], r.get("replay"), flush=True)


if __name__ == "__main__":
    main()
