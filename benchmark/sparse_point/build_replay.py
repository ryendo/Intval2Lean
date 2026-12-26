"""Build a one-module launcher for the installed Lean 4.33.1 replayer.

No changes to Lean, the environment or the input module. The normal leanchecker
CLI supports prefix selection and scans every search root. The benchmark knows
the exact module name. Use the identical upstream replay function on that name.
"""
from pathlib import Path
from hashlib import sha256
from subprocess import run, check_output
import sys


def main():
    target = Path(sys.argv[1]).resolve()
    target.mkdir(parents=True, exist_ok=False)
    prefix = Path(check_output(["lean", "--print-prefix"], text=True).strip())
    source = (prefix / "src/lean/LeanChecker.lean").read_bytes()
    checksum = sha256(source).hexdigest()
    if checksum != "eb5dee411837629f09c5c18d63cc833d30335a46048bc586642742e90aa65d5f":
        raise RuntimeError(f"Expected Lean 4.33.1 LeanChecker source, found {checksum}")
    body = source.decode().split("unsafe def replayFromFresh", 1)[0]
    driver = """
-- Single-module front end. The preceding code is verbatim from LeanChecker.lean.
unsafe def main (args : List String) : IO Unit := do
  let [arg] := args | throw <| IO.userError "expected one module name"
  initSearchPath (← findSysroot)
  let name := arg.toName
  if name.isAnonymous then throw <| IO.userError "anonymous module"
  replayFromImports name
  IO.println s!"replayed {name}"
"""
    (target / "ReplayOne.lean").write_text(body + driver)
    run(["lean", "-c", "ReplayOne.c", "ReplayOne.lean"], cwd=target, check=True)
    run(["leanc", "-O2", "-o", "replay-one", "ReplayOne.c"], cwd=target, check=True)
    print(f"Built {target / 'replay-one'} with LeanChecker.lean {checksum}")


if __name__ == "__main__":
    main()
