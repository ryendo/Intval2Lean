"""Generate independent exact endpoint specifications and check fresh Lean modules."""

import os
import re
import struct
import sys
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from dense_replay import phase


def endpoints(path, n):
    data = path.read_bytes()
    if len(data) != 16 * n * n:
        raise ValueError(f"invalid size {path}")
    pairs = [(Fraction(l), Fraction(h)) for l, h in struct.iter_unpack("<dd", data)]
    if any(l > h for l, h in pairs):
        raise ValueError(f"unordered interval {path}")
    return pairs


def boxes(d, key, n):
    def vec(xs):
        return "![" + ", ".join(xs) + "]"

    def rat(x):
        return f"({x.numerator} / {x.denominator})"

    def matrix(file, name):
        values = [f"⟨{rat(l)}, {rat(h)}⟩" for l, h in endpoints(d / file, n)]
        rows = vec(vec(values[i::n]) for i in range(n))
        return f"def {name} : Boxes {n} {n} :=\n  {rows}"

    return "\n".join(
        matrix(file, name) for file, name in (("A", "inputA"), ("B", "inputB"), (key, "output"))
    )


def direct(d, n, name):
    check = "decide +kernel"
    if name == "Norm":
        check = (
            "intro i j\n    fin_cases i <;> fin_cases j <;>\n"
            "      norm_num [inputA, inputB, output, Fin.sum_univ_succ, corners, min_def, max_def]"
        )
    src = (HERE / "direct.lean.in").read_text().replace("@NAME@", name)
    (d / f"{name}.lean").write_text(
        src.replace("@BOXES@", boxes(d, "dot", n)).replace("@CHECK@", check)
    )


def comparison(d, n, key, modules):
    # Independent of the Julia encoder. Each actual type equals the same literal proposition.
    src = "".join(f"import {m}\n" for m in modules)
    src += "namespace Intval2Lean.Generated.Reference\nset_option maxHeartbeats 4000000\n"
    src += boxes(d, key, n) + "\n"
    src += "def claim := ∀ (X : Family inputA) (Y : Family inputB), Encloses output (X.val * Y.val)\n"
    for m in modules:
        src += f"""
namespace Check{m}

theorem same : (∀ (X : Family Case_{m}.inputA) (Y : Family Case_{m}.inputB),
    Encloses Case_{m}.output (X.val * Y.val)) = claim := by
"""
        for v in ["inputA", "inputB", "output"]:
            src += f"""  have h{v} : Case_{m}.{v} = Reference.{v} := by
    have e : ∀ (i j : Fin {n}), (Case_{m}.{v} i j == Reference.{v} i j) = true := by decide +kernel
    exact funext fun i => funext fun j => eq_of_beq (e i j)
"""
        src += f"""  rw [hinputA, hinputB, houtput]
  rfl
theorem result : claim := same.mp Case_{m}.result
#intval2lean_check same
#intval2lean_check result
#print axioms result
end Check{m}
"""
    (d / "Compare.lean").write_text(src + "end Intval2Lean.Generated.Reference\n")


def check(d, name, n, timeout):
    source = d / f"{name}.lean"
    obj = d / f"{name}.olean"
    src = source.read_text()
    literals = re.findall(r"(?<![\w.])-?(?:0x[\da-f]+|\d+)\b", src)
    row = {
        "n": n,
        "module": name,
        "source_B": source.stat().st_size,
        "sha256": sha256(source.read_bytes()).hexdigest(),
        "integer_tokens": len(literals),
        "integer_text_B": sum(map(len, literals)),
        "scalar_witnesses": n**3 if name == "DotDense" else 0,
        "timeout_s": timeout,
    }
    env = dict(os.environ, LEAN_PATH=str(d) + os.pathsep + os.getenv("LEAN_PATH", ""))
    args = SimpleNamespace(timeout=timeout, memory_mib=4200)
    for stage, cmd in [
        ("build", ["lean", "-DwarningAsError=true", "-R", str(d), "-o", str(obj), str(source)]),
        ("replay", ["leanchecker", name]),
    ]:
        tag = name + "-" + stage
        status, seconds, rss = phase(d, tag, ["lake", "env", *cmd], args, env)
        log = (d / (tag + ".log")).read_text()
        if status != "ok":
            if status == "timeout" and name == "Norm" and stage == "build":
                return dict(row, status="timeout")
            raise RuntimeError(f"{name} {stage} {status}\n{log[-1800:]}")
        row[stage + "_s"] = float(seconds)
        row[stage + "_rss_KiB"] = int(rss)
        if stage == "build":
            row["olean_B"] = obj.stat().st_size
            reports = re.findall(r"\.result' depends on axioms: \[(.*?)\]", log, re.DOTALL)
            if not reports or any(
                set(r.replace(",", " ").split()) != {"propext", "Classical.choice", "Quot.sound"}
                for r in reports
            ):
                raise ValueError(log)
            row["axioms"] = reports
    return dict(row, status="ok")


def readback(d, name, key, n):
    """Decode actual unpack literals, including field offsets, order and denominators."""
    src = (d / f"{name}.lean").read_text()
    a, b = map(int, re.search(r"def output := outputBoxes rows (\d+) (\d+)\n", src).groups())

    def require(s):
        if s not in src:
            raise ValueError("unexpected packed wiring: " + s[:90])

    require(f"def inputA := leftBoxes rows {a}\n")
    require(f"def inputB := rightBoxes right {b}\n")
    for prefix in ("r", "pair"):
        require("⟨[" + ",".join(f"{prefix}{i + 1}" for i in range(n)) + "],rfl⟩")
    for i in range(1, n + 1):
        require(f"def pair{i} : CheckedRow cfg right := ⟨a{i}, c{i},")
    for prefix, file, scale in (("a", "A", a), ("r", "B", b), ("c", key, a * b)):
        expected = endpoints(d / file, n)
        rows = re.findall(
            rf"private def {prefix}(\d+) : .*?unpack {n} (\d+) (0x\w+) (0x\w+) (0x\w+),", src
        )
        if len(rows) != n:
            raise ValueError("missing packed row")
        for i, (idx, bits, cap, lo, hi) in enumerate(rows):
            bits, cap = int(bits), int(cap, 16)
            fields = [int(lo, 16), int(hi, 16)]
            if int(idx) != i + 1 or max(fields).bit_length() > n * bits:
                raise ValueError("malformed packed row")
            for j in range(n):
                actual = tuple(Fraction(((x >> (j * bits)) % (1 << bits)) - cap, scale) for x in fields)
                if actual != expected[i + j * n]:
                    raise ValueError(f"endpoint mismatch {file} at {i},{j}")
    return 6 * n * n
