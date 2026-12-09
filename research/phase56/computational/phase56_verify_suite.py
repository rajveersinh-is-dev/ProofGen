#!/usr/bin/env python3
"""Phase 56 verification suite.

1. Re-runs the Phase 55 verification suite (chains to Phase 17).
2. Structural checks on Phase56LemmaR.lean
   (lemmaR, lemmaR_generic, inertiaDeg_span_aeval_eq_natDegree,
    ramificationIdx_span_aeval_eq_multiplicity present;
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
    print("Phase 56 verification suite")
    p55 = ROOT / "research" / "phase55" / "computational" / "phase55_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p55)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase55 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase55 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase56LemmaR.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in ("lemmaR", "lemmaR_generic",
               "inertiaDeg_span_aeval_eq_natDegree",
               "ramificationIdx_span_aeval_eq_multiplicity",
               "forall_eq_one_iff_forall_factors",
               "forall_factors_eq_one_iff_exists_root"):
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase56LemmaR.lean (code lines)")

    print(f"  phase56 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
