"""Run from the project root on Linux after lake build. Outputs a TSV and per-stage logs."""
import argparse
import csv
import os
import re
import signal
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
COLUMNS = ("method regime n status inputs_s reference_s generate_s bytes ratio julia_rss_kib "
           "lean_s parse_s elab_s typecheck_s interpret_s lean_rss_kib replay_s replay_rss_kib").split()


def phase(directory, tag, cmd, args, env):
    log = directory / (tag + ".log")
    usage = directory / (tag + ".time")
    with log.open("w") as stream:
        proc = subprocess.Popen(["/usr/bin/time", "-f", "%e %M", "-o", str(usage), *cmd],
                                cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                start_new_session=True)
        start = time.monotonic()
        status = None
        while proc.poll() is None:
            if time.monotonic() - start >= args.timeout:
                status = "timeout"
            # The timed Julia/Lean child dominates RSS. Stop this benchmark's
            # process group if any member crosses the chosen per-process limit.
            for pid in Path("/proc").glob("[0-9]*"):
                try:
                    if os.getpgid(int(pid.name)) != proc.pid:
                        continue
                    rss = int((pid / "statm").read_text().split()[1])*os.sysconf("SC_PAGE_SIZE")
                    if rss > args.memory_mib*1024**2:
                        status = "memory-limit"
                except (FileNotFoundError, ProcessLookupError, PermissionError):
                    pass
            if status:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                return status, "", ""
            time.sleep(0.12)
    wall, peak = usage.read_text().splitlines()[-1].split()
    return ("ok" if proc.returncode == 0 else f"exit{proc.returncode}"), wall, peak


def run(directory, method, regime, n, args):
    case = directory / f"{method}-{regime}-{n}"
    case.mkdir()
    bundle = case / "certificate"
    row = dict(method=method, regime=regime, n=n)
    env = dict(os.environ, LEAN_NUM_THREADS="1", JULIA_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    status, _, row["julia_rss_kib"] = phase(case, "julia", [
        "julia", "--project=benchmark", "benchmark/dense_product.jl", str(bundle), method, regime, str(n)
    ], args, env)
    row["status"] = "julia-" + status
    if status != "ok":
        return row
    row.update(re.findall(r"(inputs_s|reference_s|generate_s|ratio)=([\d.e+\-]+)",
                          (case / "julia.log").read_text()))
    row["bytes"] = sum(p.stat().st_size for p in bundle.iterdir())
    mod = "Intval2LeanCase_Dense"
    # Row groups import only HexData; the root imports all row groups.
    modules = sorted(p.stem for p in bundle.glob("*.lean") if p.stem != mod) + [mod]
    env["LEAN_PATH"] = str(case) + os.pathsep + env.get("LEAN_PATH","")
    metrics = {"lean_s":0.0, "lean_rss_kib":0, "parse_s":0.0, "elab_s":0.0,
               "typecheck_s":0.0, "interpret_s":0.0, "replay_s":0.0, "replay_rss_kib":0}
    for index, module in enumerate(modules):
        tag = f"lean-{index}"
        status, wall, rss = phase(case, tag, [
            "lake", "env", "lean", "--profile", "-Dprofiler.threshold=999999",
            "-DwarningAsError=true", "-R", str(bundle), "-o", str(case / (module+".olean")),
            str(bundle / (module+".lean"))
        ], args, env)
        if status != "ok":
            row["status"] = "lean-" + status
            return row
        metrics["lean_s"] += float(wall)
        metrics["lean_rss_kib"] = max(metrics["lean_rss_kib"],int(rss))
        report = (case / (tag+".log")).read_text()
        if module == mod and "depends on axioms:" not in report:
            raise RuntimeError("missing theorem audit")
        for key, label in (("parse_s","parsing"), ("elab_s","elaboration"),
                           ("typecheck_s","type checking"), ("interpret_s","interpretation")):
            match = re.search(r"^\s+"+label+r" ([.\d]+)(s|ms|us|μs)$", report, re.M)
            if match:
                metrics[key] += float(match[1])*{"s":1,"ms":1e-3,"us":1e-6,"μs":1e-6}[match[2]]
    for index, module in enumerate(modules):
        status, wall, rss = phase(case, f"kernel-{index}", [
            "lake", "env", "leanchecker", module
        ], args, env)
        if status != "ok":
            row["status"] = "replay-" + status
            return row
        metrics["replay_s"] += float(wall)
        metrics["replay_rss_kib"] = max(metrics["replay_rss_kib"],int(rss))
    row.update({k: round(v,7) for k,v in metrics.items()})
    row["status"] = "ok"
    return row


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    cli.add_argument("--method", choices=["midpoint","inline","dense","packed","ia-packed","radix","point-dense"], default="midpoint")
    cli.add_argument("--orders", nargs="+", type=int, default=[32,64,128,256,512,1024])
    cli.add_argument("--regimes", nargs="+", choices=["narrow","medium","wide"], default=["narrow","medium","wide"])
    cli.add_argument("--timeout", type=float, default=90)
    cli.add_argument("--memory-mib", type=int, default=1850)
    args = cli.parse_args()
    out = args.directory.resolve()
    out.mkdir(parents=True,exist_ok=False)
    with (out / "measurements.tsv").open("w") as dest:
        writer = csv.DictWriter(dest, fieldnames=COLUMNS, delimiter="\t")
        writer.writeheader()
        for regime in args.regimes:
            for n in args.orders:
                result = run(out,args.method,regime,n,args)
                writer.writerow(result)
                dest.flush()
                print(result, flush=True)
                if result["status"] != "ok":
                    break
