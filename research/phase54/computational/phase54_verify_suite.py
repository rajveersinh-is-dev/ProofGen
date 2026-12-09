#!/usr/bin/env python3
"""Phase 54 verification suite.

1. Re-runs the Phase 53 verification suite (chains to Phase 17).
2. Structural checks on Phase53LocalFactor.lean Phase-54 part
   (isGalois_KMN, numberField_KMN, finrank_KMN_eq present;
   no forbidden markers in code).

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
    print("Phase 54 verification suite")
    p53 = ROOT / "research" / "phase53" / "computational" / "phase53_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p53)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase53 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase53 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase53LocalFactor.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in ("isGalois_KMN", "numberField_KMN", "finrank_KMN_eq"):
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase53LocalFactor.lean (code lines)")

    print(f"  phase54 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
