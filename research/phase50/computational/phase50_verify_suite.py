#!/usr/bin/env python3
"""Phase 50 verification suite.

1. Re-runs the Phase 49 verification suite (chains to Phase 17).
2. Structural checks on Phase50Adjoin.lean (5 adjoin-continuation
   theorems, no forbidden markers in code).

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]

failures = 0
checks = 0


def check(cond: bool, label: str) -> None:
    global failures, checks
    checks += 1
    if not cond:
        failures += 1
        print(f"FAIL {label}", file=sys.stderr)


def strip_comments(src: str) -> str:
    src = re.sub(r"/-!.*?-/", "", src, flags=re.S)
    src = re.sub(r"/--.*?-/", "", src, flags=re.S)
    return "\n".join(l.split("--")[0] for l in src.splitlines())


def main() -> int:
    print("Phase 50 verification suite")
    p49 = ROOT / "research" / "phase49" / "computational" / "phase49_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p49)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase49 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase49 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase50Adjoin.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    names = re.findall(r"^theorem (mem_A_\S+)", src, flags=re.M)
    check(len(names) == 5, f"Phase50Adjoin.lean has 5 theorems (got {len(names)})")
    for nm in ("mem_A_neg_26_475749230901986627019428656483165045460915550",
               "mem_A_neg_34_1569224462169"):
        check(nm in names, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase50Adjoin.lean (code lines)")

    print(f"  phase50 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
