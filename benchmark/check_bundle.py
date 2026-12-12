"""Build and independently replay a generated Lean bundle on Linux, with restartable checkpoints.

Run lake build first. Example:
  python3 benchmark/check_bundle.py certificate checkpoints --native-word --jobs 2
Rerun the same command after an interruption. The budget in CPU hours includes
jobs completed or interrupted in earlier invocations using this checkpoint.
"""
import argparse
import ctypes
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import time
from graphlib import TopologicalSorter
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^(?:(?:public|meta)[ \t]+)*import[ \t]+([\w.]+)[ \t]*(?:--[^\n]*)?$", re.M)
SIDECAR = re.compile(r'(?:include_str|word_at%)\s+"([^"]+)"')
BLOCK = 2**20
PACKED_HEARTBEATS = 4_000_000


class Worker(NamedTuple):
    stage: str
    process: subprocess.Popen
    started: float
    cpu_limit: int


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def key(*parts):
    return hashlib.sha256(json.dumps(parts, ensure_ascii=False).encode()).hexdigest()


def stamp(path):
    s = path.stat()
    return s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns


def atomic_json(path, obj):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, indent=2)+"\n")
    tmp.replace(path)


def configure(bundle, env, plugin, expected_root, expected_family, project_root=ROOT):
    """Select all generated sources and their dependency order; hash external inputs once."""
    manifest = bundle/"modules.txt"
    declared_root = bundle/"root-module.txt"
    controls = {p:stamp(p) for p in (manifest,declared_root) if p.is_file()}
    if manifest.is_file():
        mods = manifest.read_text().splitlines()
        if len(set(mods)) != len(mods) or any(not n.isidentifier() for n in mods):
            raise ValueError("invalid or duplicate generated module in modules.txt")
        files = {n: bundle/(n+".lean") for n in mods}
    else:
        files = {p.stem: p for p in sorted(bundle.glob("*.lean"))}
    if not files:
        raise ValueError(f"no generated Lean modules found in {bundle}")
    generated = {p.stem for p in bundle.glob("Intval2LeanCase_*.lean")}
    if generated.difference(files):
        raise ValueError("modules.txt omits a generated Lean source: "+min(generated.difference(files)))
    family, denominator = None, None
    if declared_root.exists():
        lines = declared_root.read_text().splitlines()
        if not 1 <= len(lines) <= 3:
            raise ValueError("invalid root-module.txt")
        root = lines[0]
        family = lines[1] if len(lines) >= 2 else None
        if family == "channel_bounds":
            if len(lines) != 3 or not re.fullmatch(r"[1-9][0-9]*",lines[2]):
                raise ValueError("expected a positive channel normalization denominator")
            denominator = lines[2]
        elif family not in (None,"product") or len(lines) > 2:
            raise ValueError("unrecognized claim in root-module.txt")
        if not root.isidentifier() or (expected_root and root != expected_root):
            raise ValueError("root-module.txt does not name the expected public case")
        expected_root = root
    graph, keys = {}, {}
    external, payloads, snapshots, library_stamps = {}, {}, {}, {}
    search = [Path(p) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    prefix = subprocess.check_output([env["LEAN"],"--print-prefix"],env=env,text=True).strip()
    search.append(Path(prefix)/"lib"/"lean")
    toolchain = subprocess.check_output([env["LEAN"], "--version"], env=env, text=True).strip()
    project = [digest(project_root/n) for n in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]
    if plugin:
        project.append(digest(plugin))
    shared = key(toolchain,project,2)

    def external_key(module):
        if module not in external:
            rel = Path(*module.split(".")).with_suffix(".olean")
            obj = next((d/rel for d in search if (d/rel).is_file()),None)
            if obj is None:
                raise ValueError(f"missing import {module}; run lake build")
            library_stamps[obj] = stamp(obj)
            # Fingerprint the transitive Intval2Lean dependencies actually used
            # by this module. The Mathlib checkout and toolchain are pinned.
            local = project_root/rel.with_suffix(".lean")
            children = []
            local_source = None
            if module.split(".")[0] == "Intval2Lean" and local.is_file():
                library_stamps[local] = stamp(local)
                local_source = digest(local)
                children = [external_key(i) for i in IMPORT.findall(local.read_text())]
            external[module] = key(digest(obj),local_source,children)
        return external[module]

    roots = set(files)
    for name, path in files.items():
        watch = [(path,stamp(path))]
        raw = path.read_bytes()
        source = raw.decode()
        imports = IMPORT.findall(source)
        graph[name] = [i for i in imports if i in files]
        roots.difference_update(graph[name])
        others = []
        for i in imports:
            if i in files:
                continue
            if i.startswith("Intval2LeanCase_"):
                raise ValueError(f"missing generated dependency {i} for {name}")
            others.append((i,external_key(i)))
        sources = []
        for side in sorted(set(SIDECAR.findall(source))):
            pp = bundle/side
            if pp.parent != bundle or not pp.is_file():
                raise ValueError(f"expected a bundle sidecar for {name}: {side}")
            if side not in payloads:
                original = stamp(pp)
                payloads[side] = (digest(pp), original)
            h,original = payloads[side]
            sources.append((side,h))
            watch.append((pp,original))
        if any(stamp(p) != original for p,original in watch):
            raise RuntimeError(f"source or sidecar changed while fingerprinting {name}")
        snapshots[name] = watch
        keys[name] = key(shared,name,hashlib.sha256(raw).hexdigest(),sources,others)
    order = list(TopologicalSorter(graph).static_order())
    for n in order:
        keys[n] = key(keys[n],[keys[i] for i in graph[n]])
    if generated:
        case = min(generated,key=len)
        if roots != {case} or not all(n.startswith(case) for n in generated):
            raise ValueError("the generated modules must assemble into the top-level case theorem")
    if expected_root and roots != {expected_root}:
        raise ValueError(f"expected terminal module {expected_root}, found {sorted(roots)}")
    audited = {}
    for n in roots:
        src = files[n].read_text()
        if n.startswith("Intval2LeanCase_") and family is None:
            # Older channel-only bundles already contain their denominator in
            # both bounds of the generated statement. Product bundles expose X*Y.
            if "def channel (t : PackedSeparable.Channel)" in src:
                ds = re.findall(r"\)/(?:\s*)\(4\s*\*\s*([1-9][0-9]*)\)",src)
                if len(ds) != 2 or ds[0] != ds[1]:
                    raise ValueError("cannot determine the channel normalization denominator")
                family, denominator = "channel_bounds",ds[0]
            else:
                family = "product"
        if expected_family and family != expected_family:
            raise ValueError(f"expected theorem family {expected_family}, found {family}")
        keys[n] = key(keys[n],n,family,denominator)
        audit = set(re.findall(r"^#intval2lean_check[ \t]+([\w.']+)[ \t]*$",src,re.M))
        reports = set(re.findall(r"^#print[ \t]+axioms[ \t]+([\w.']+)[ \t]*$",src,re.M))
        if not audit.intersection(reports):
            raise ValueError(f"final module {n} is missing its theorem audit")
        audited[n] = audit.intersection(reports)
        if n.startswith("Intval2LeanCase_") and "result" not in audited[n]:
            raise ValueError(f"{n} is missing the public result theorem audit")
    def unchanged(name):
        return all(stamp(p) == old for p,old in snapshots[name])
    def same_libraries():
        return (all(stamp(p) == old for p,old in library_stamps.items()) and
                all(stamp(p) == old for p,old in controls.items()))
    return order, graph, keys, audited, family, denominator, unchanged, same_libraries


def audit_names(module, statements, log):
    if module.startswith("Intval2LeanCase_"):
        case = module.removeprefix("Intval2LeanCase_")
        return [f"Intval2Lean.Generated.Case_{case}.result"]
    # Nonstandard modules may place their statements inside a namespace.
    reports = re.findall(r"^'([\w.]+)' (?:depends on axioms|does not depend on any axioms)",log,re.M)
    result = []
    for name in sorted(statements):
        full = [n for n in reports if n == name or n.endswith("."+name)]
        if len(set(full)) != 1:
            raise ValueError(f"missing or ambiguous axiom report for {module}/{name}")
        result.append(full[0])
    return result


def native_word(state, env, project_root=ROOT):
    """Compile only the existing Lean elaborator. leanchecker never loads this plugin."""
    c = project_root/".lake/build/ir/Intval2Lean/BinaryWord.c"
    if not c.is_file():
        raise ValueError("run lake build Intval2Lean.BinaryWord before using --native-word")
    d = state/("word-"+digest(c)[:24]+".so")
    if not d.exists():
        tmp = d.with_suffix(".tmp.so")
        prefix = subprocess.check_output([env["LEAN"],"--print-prefix"],env=env,text=True).strip()
        subprocess.run(["cc", "-shared","-fPIC","-DLEAN_EXPORTING","-O2","-I",str(Path(prefix)/"include"),
                        "-o",str(tmp),str(c)],env=env,check=True)
        tmp.replace(d)
    return d


def worker_limits(cpu_seconds):
    # Workers also inherit the checkpoint lock, closing the restart race.
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(1, signal.SIGKILL, 0, 0, 0):
        raise OSError(ctypes.get_errno(),"prctl(PR_SET_PDEATHSIG)")
    if os.getppid() == 1:
        os._exit(128+signal.SIGKILL)
    _,hard = resource.getrlimit(resource.RLIMIT_CPU)
    if hard != resource.RLIM_INFINITY:
        cpu_seconds = min(cpu_seconds,hard)
    resource.setrlimit(resource.RLIMIT_CPU,(cpu_seconds,cpu_seconds))


def proc_usage(pid):
    try:
        stat = Path(f"/proc/{pid}/stat").read_text().rsplit(")",1)[1].split()
    except FileNotFoundError:
        return 0, 0
    return ((int(stat[11])+int(stat[12])) / os.sysconf("SC_CLK_TCK"),
            int(stat[21])*os.sysconf("SC_PAGE_SIZE"))


def disk_bytes(directory):
    return sum(p.stat().st_size for p in directory.rglob("*") if p.is_file())


def resource_class(mod, stage):
    # Adjacent groups have similar shapes. Keep kernels, replay and imports separate.
    group = re.search(r"(RightGroup|RowGroup|LeftGroup|Gaps|Rows|Right|Left)[0-9]+$", mod)
    return (stage, group[1] if group else re.sub(r"[0-9]+", "#", mod))


def run(args,lock):
    bundle, state = args.bundle, args.checkpoint
    invocation_started = time.monotonic()
    bundle_bytes = disk_bytes(bundle)
    if bundle_bytes > args.disk_gib*1024**3:
        raise RuntimeError("the input bundle already exceeds the disk limit")
    objects,logs = state/"oleans",state/"logs"
    objects.mkdir(exist_ok=True)
    logs.mkdir(exist_ok=True)
    # Only atomically committed .olean files can satisfy an import or a
    # resume marker. Discard interrupted outputs from this checkpoint.
    for source in bundle.glob("*.lean"):
        (objects/(source.stem+".partial")).unlink(missing_ok=True)
    if bundle_bytes+disk_bytes(state) > args.disk_gib*1024**3:
        raise RuntimeError("bundle and checkpoint disk limit reached")
    env = os.environ.copy()
    env.update(dict(x.split("=",1) for x in subprocess.check_output(
        [args.lake,"env"],cwd=args.project,text=True).splitlines() if "=" in x))
    env["LEAN_NUM_THREADS"] = "1"
    plugin = native_word(state,env,args.project) if args.native_word else None
    modules, graph, keys, roots, family, denom, unchanged, same_libraries = configure(
        bundle,env,plugin,args.root_module,args.expect_family,args.project)
    env["LEAN_PATH"] = str(objects)+os.pathsep+env["LEAN_PATH"]
    checker = shutil.which("leanchecker",path=env["PATH"])
    if not checker:
        raise ValueError("leanchecker unavailable in the pinned toolchain")
    ledger = state/"status.json"
    if not ledger.exists() and any(state.glob("*.json")):
        raise ValueError("module checkpoints exist without their cumulative CPU ledger")
    try:
        previous = json.loads(ledger.read_text()) if ledger.exists() else {}
        if ledger.exists() and ("cpu_seconds" not in previous or previous.get("status") not in {
                "running","checkpointed","built","verified","interrupted"}):
            raise ValueError("missing usage or status")
        spent = float(previous.get("cpu_seconds",0.0))
        reserved = float(previous.get("reserved_cpu_seconds",spent))
        if not all(math.isfinite(v) and v >= 0 for v in (spent,reserved)):
            raise ValueError("invalid usage")
    except (ValueError,AttributeError,TypeError) as exc:
        raise ValueError("invalid cumulative CPU ledger; restore the checkpoint ledger before resuming") from exc
    if previous.get("status") == "running":
        # A hard-killed parent cannot reap final CPU usage. Each live worker
        # has a kernel-enforced reservation recorded before it starts.
        spent = max(spent,reserved)
    peaks = {}
    def observe(mod, stage, value):
        cls = resource_class(mod,stage)
        if isinstance(value,int) and value>0:
            peaks[cls] = max(peaks.get(cls,0),value*1024)
    done, build_done, compiled, active = set(),set(),set(),{}
    for mod in modules:
        rec = state/(mod+".json")
        obj = objects/(mod+".olean")
        if rec.is_file() and obj.is_file() and all(d in compiled for d in graph[mod]):
            try:
                entry = json.loads(rec.read_text())
            except (ValueError,UnicodeError):
                entry = None
            if not isinstance(entry,dict) or entry.get("key") != keys[mod] or entry.get("object_sha256") != digest(obj):
                print(f"rebuilding {mod}: invalid checkpoint", flush=True)
                continue
            for stage in ("build","audit","replay"):
                observe(mod,stage,entry.get(stage,{}).get("peak_rss_kib"))
            compiled.add(mod)
            if mod not in roots or entry.get("audited") is True:
                build_done.add(mod)
                if entry.get("replayed") is True and all(d in done for d in graph[mod]):
                    done.add(mod)
    complete = build_done if args.build_only else done
    print(f"{len(build_done)}/{len(modules)} built, {len(done)}/{len(modules)} independently replayed",flush=True)
    pending = [m for m in modules if m not in complete]
    if args.stop_after is not None:
        pending = pending[:args.stop_after]
    last_write = 0.0
    output_bytes = disk_bytes(state)
    if bundle_bytes+output_bytes > args.disk_gib*1024**3:
        raise RuntimeError("bundle and checkpoint disk limit reached")
    stop = False

    def request_stop(signum, _):
        nonlocal stop
        stop = True
    signal.signal(signal.SIGTERM,request_stop)
    signal.signal(signal.SIGINT,request_stop)

    def start(mod,stage,allowance):
        src = bundle/(mod+".lean")
        tmp = objects/(mod+".partial")
        if stage == "build":
            cmd = [env["LEAN"],"-s","65536","-DwarningAsError=true",
                   f"-DmaxHeartbeats={PACKED_HEARTBEATS}","-R",str(bundle)]
            if plugin:
                cmd.append(f"--plugin={plugin}=initialize_intval2lean_Intval2Lean_BinaryWord")
            cmd += ["-o",str(tmp),str(src)]
        elif stage == "audit":
            log = "" if mod.startswith("Intval2LeanCase_") else (logs/(mod+".build.log")).read_text()
            decls = audit_names(mod,roots[mod],log)
            source = state/(mod+".audit.lean")
            checks = [f"#intval2lean_check {n}\n#print axioms {n}" for n in decls]
            if family is not None:
                ns = decls[0].removesuffix(".result")
                checks.append("namespace "+ns)
                if family == "product":
                    checks.append("example (X : Family inputA) (Y : Family inputB) : "
                                  "Encloses output (X.val * Y.val) := result X Y")
                else:
                    checks.append("example : ∀ i j, (output i j).lo ≤ "
                        f"(PackedSeparable.low (fun t => channel t i j) : ℚ) / (4*{denom}) ∧ "
                        f"(PackedSeparable.high (fun t => channel t i j) : ℚ) / (4*{denom}) ≤ (output i j).hi := result")
                checks.append("end "+ns)
            source.write_text("import Intval2Lean.Audit\nimport "+mod+"\n"+"\n".join(checks)+"\n")
            cmd = [env["LEAN"],"-DwarningAsError=true",f"-DmaxHeartbeats={PACKED_HEARTBEATS}",str(source)]
        else:
            cmd = [checker,mod]
        record("running",starting_reserve=allowance)
        with (logs/(mod+"."+stage+".log")).open("w") as stream:
            proc = subprocess.Popen(cmd,cwd=bundle,env=env,stdout=stream,stderr=subprocess.STDOUT,
                start_new_session=True,pass_fds=(lock.fileno(),),preexec_fn=lambda: worker_limits(allowance))
        active[mod] = Worker(stage,proc,time.monotonic(),allowance)

    def record(status,live=0.0,starting_reserve=0):
        reserved = sum(worker.cpu_limit for worker in active.values())+starting_reserve
        atomic_json(ledger,{"status":status,"built":len(build_done),"replayed":len(done),"modules":len(modules),
            "cpu_seconds":spent+live,"reserved_cpu_seconds":spent+reserved,
            "root_modules":sorted(roots),"claim_family":family,"normalization_denominator":denom,
            "bundle_bytes":bundle_bytes,"checkpoint_bytes":output_bytes,
            "workers":{m:{"stage":s,"pid":p.pid} for m,(s,p,_,_) in active.items()},"time":time.time()})

    try:
        while any(m not in complete for m in pending):
            now = time.monotonic()
            live = rss = 0
            for mod,(stage,proc,t0,_) in list(active.items()):
                pid,status,usage = os.wait4(proc.pid,os.WNOHANG)
                if not pid:
                    seconds,memory = proc_usage(proc.pid)
                    live += seconds
                    rss += memory
                    if now-t0 >= args.timeout:
                        raise RuntimeError(f"{mod} {stage} reached the per-stage time limit")
                    continue
                proc.returncode = os.waitstatus_to_exitcode(status)
                del active[mod]
                cpu = usage.ru_utime+usage.ru_stime
                spent += cpu
                if now-t0 > args.timeout or usage.ru_maxrss > args.memory_mib*1024:
                    raise RuntimeError(f"{mod} {stage} exceeded its time or peak-memory budget")
                if proc.returncode:
                    raise RuntimeError(f"{mod} {stage} failed, see {logs/(mod+'.'+stage+'.log')}")
                if not same_libraries():
                    raise RuntimeError("a library import changed during verification; rebuild the library and resume")
                obj = objects/(mod+".olean")
                marker = state/(mod+".json")
                if stage == "build":
                    if not unchanged(mod):
                        raise RuntimeError(f"source or sidecar changed while building {mod}")
                    obj.with_suffix(".partial").replace(obj)
                    entry = {"key":keys[mod],"object_sha256":digest(obj),"audited":False,"replayed":False}
                    compiled.add(mod)
                    if mod not in roots:
                        build_done.add(mod)
                elif stage == "audit":
                    entry = json.loads(marker.read_text())
                    entry["audited"] = True
                    build_done.add(mod)
                else:
                    entry = json.loads(marker.read_text())
                    entry["replayed"] = True
                    done.add(mod)
                entry[stage] = {"wall_s":now-t0,"cpu_s":cpu,"peak_rss_kib":usage.ru_maxrss}
                observe(mod,stage,usage.ru_maxrss)
                atomic_json(marker,entry)
                print(f"{stage} {mod}  {now-t0:.2f}s  {len(build_done)} built, {len(done)} replayed",flush=True)
            if stop:
                raise KeyboardInterrupt
            if spent+live >= args.cpu_hours*3600:
                raise RuntimeError("total CPU-hour limit reached")
            if now-invocation_started >= args.wall_hours*3600:
                raise RuntimeError("invocation wall-hour limit reached")
            if rss > args.memory_mib*BLOCK:
                raise RuntimeError("aggregate worker RSS limit reached")
            if args.reserve_mib:
                available = re.search(r"^MemAvailable:\s*(\d+) kB",Path("/proc/meminfo").read_text(),re.M)
                if not available or int(available[1]) < args.reserve_mib*1024:
                    raise RuntimeError("host memory reserve reached")
            if now-last_write >= 3 or not active:
                output_bytes = disk_bytes(state)
                record("running",live)
                if bundle_bytes+output_bytes > args.disk_gib*1024**3:
                    raise RuntimeError("bundle and checkpoint disk limit reached")
                last_write = now
            for mod in pending:
                if len(active) == args.jobs:
                    break
                if mod in complete or mod in active or not all(i in complete for i in graph[mod]):
                    continue
                free = int(args.cpu_hours*3600-spent-sum(w.cpu_limit for w in active.values()))
                if free < 1:
                    if not active:
                        raise RuntimeError("less than one worker CPU second remains")
                    break
                allowance = min(math.ceil(args.timeout),max(1,free//(args.jobs-len(active))))
                if mod not in compiled:
                    stage = "build"
                elif mod not in build_done:
                    stage = "audit"
                else:
                    stage = "replay"
                # Run one probe per unknown class. For subsequent admissions allow
                # 15% headroom over measured peaks, including resumed checkpoints.
                budget = args.memory_mib*BLOCK
                if args.reserve_mib:
                    budget = min(budget,rss+int(available[1])*1024-args.reserve_mib*BLOCK)
                estimate = peaks.get(resource_class(mod,stage))
                committed = sum(1.15*peaks.get(resource_class(m,w.stage),budget)
                                for m,w in active.items())
                if active and (not estimate or max(committed,rss)+estimate*1.15>budget):
                    continue
                if not active and estimate and estimate>budget:
                    raise RuntimeError(f"{mod} cannot fit its measured peak. Use narrower panels in a new bundle and checkpoint.")
                start(mod,stage,allowance)
            if active:
                time.sleep(0.25)
        if not all(unchanged(n) for n in modules) or not same_libraries():
            raise RuntimeError("source, sidecar or library changed during verification")
        if time.monotonic()-invocation_started >= args.wall_hours*3600:
            raise RuntimeError("invocation wall-hour limit reached")
        status = "checkpointed"
        if len(build_done) == len(modules):
            status = "built"
        if len(done) == len(modules):
            status = "verified"
        record(status)
        if len(complete) != len(modules):
            print(f"pilot checkpointed at {len(complete)}/{len(modules)} modules in this stage",flush=True)
        return len(complete) == len(modules)
    except BaseException:
        for _,proc,_,_ in active.values():
            try:
                os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError:
                pass
        for _,proc,_,_ in active.values():
            _,status,usage = os.wait4(proc.pid,0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            spent += usage.ru_utime+usage.ru_stime
        active.clear()
        record("interrupted")
        raise


def main():
    p = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("bundle",type=Path)
    p.add_argument("checkpoint",type=Path)
    p.add_argument("--lake",default="lake",help="Lake executable for resolving the pinned Lean environment")
    p.add_argument("--project",type=Path,default=ROOT,help="Intval2Lean Lake project and compiled library")
    p.add_argument("--require-complete",action="store_true",
                   help="exit unsuccessfully if a pilot ends before the requested stage is complete")
    p.add_argument("--root-module",help="require this exact terminal theorem module")
    p.add_argument("--expect-family",choices=["product","channel_bounds"],help="require this public theorem family")
    p.add_argument("--native-word",action="store_true",help="compile the word_at%% elaborator as a native plugin")
    p.add_argument("--build-only",action="store_true",help="compile every source with the theorem audit and defer independent replay")
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--stop-after",type=int,help="checkpoint after this many additional builds (--build-only) or replays")
    p.add_argument("--memory-mib",type=float,default=6144,help="maximum aggregate resident memory of all workers")
    p.add_argument("--cpu-hours",type=float,default=24,help="cumulative worker CPU hours, including resumed attempts")
    p.add_argument("--wall-hours",type=float,default=24,help="wall-hour limit for the current invocation")
    p.add_argument("--reserve-mib",type=float,default=0,help="stop if Linux available host memory drops below this reserve")
    p.add_argument("--timeout",type=float,default=3600,help="wall seconds allowed per build or replay")
    p.add_argument("--disk-gib",type=float,default=100,help="maximum combined size of input bundle and checkpoint")
    args=p.parse_args()
    args.project=args.project.resolve()
    limits = [args.memory_mib,args.cpu_hours,args.wall_hours,args.timeout,args.disk_gib]
    if (args.jobs < 1 or any(not math.isfinite(v) or v <= 0 for v in limits)
            or not math.isfinite(args.reserve_mib) or args.reserve_mib < 0):
        p.error("all resource limits must be positive")
    if args.stop_after is not None and args.stop_after < 0:
        p.error("--stop-after must be nonnegative")
    args.bundle,args.checkpoint=args.bundle.resolve(),args.checkpoint.resolve()
    if not args.bundle.is_dir() or args.checkpoint.is_relative_to(args.bundle) or args.bundle.is_relative_to(args.checkpoint):
        p.error("choose an existing input bundle and a separate checkpoint directory")
    args.checkpoint.mkdir(parents=True,exist_ok=True)
    with (args.checkpoint/".lock").open("a") as lock:
        try:
            fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:
            p.error("another checker is using this checkpoint")
        complete = run(args,lock)
        if args.require_complete and not complete:
            raise RuntimeError("the requested verification stage is incomplete; resume with the same checkpoint")


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError,ValueError,OSError,subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
    except KeyboardInterrupt:
        sys.exit("interrupted; rerun with the same checkpoint to continue")
