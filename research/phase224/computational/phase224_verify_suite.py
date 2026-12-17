#!/usr/bin/env python3
"""Phase 224 verification suite (Kummer round 6, four Lean files +
computational truth gate).

1. Re-runs the Phase 223 verification suite (chains to Phase 17).
2. Structural checks on the four Phase 224 Lean files
   (declarations present; no forbidden markers in code).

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
    src = re.sub(r"/--.*? -/", "", src, flags=re.S)
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(l.split("--")[0] for l in src.splitlines())


FILES = [
    "Phase224CubicReciprocity.lean",
    "Phase224HeckeUniform.lean",
    "Phase224SingleDPieces.lean",
    "Phase224Shortcut2.lean",
]


def main() -> int:
    print("Phase 224 verification suite")
    prev = ROOT / "research" / "phase223" / "computational" / "phase223_verify_suite.py"
    proc = subprocess.run([sys.executable, str(prev)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase223 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase223 suite exit 0")

    for fname in FILES:
        src = (ROOT / "ProofGen" / "Erdos479" / fname).read_text(encoding="utf-8")
        code = strip_comments(src)
        decls = set(re.findall(r"^(?:theorem|lemma) (\S+)", src, re.M))
        check(bool(decls), f"{fname} has declarations")
        for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
            hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
            check(not hits, f"no {bad} in {fname} (code lines)")

    print(f"  phase224 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
