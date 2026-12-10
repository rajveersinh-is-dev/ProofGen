#!/usr/bin/env python3
"""Phase 79 verification suite.

1. Re-runs the Phase 78 verification suite (chains to Phase 17).
2. Structural checks on Phase79Continuation.lean
   (all theorem names present; no forbidden markers in code).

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
    print("Phase 79 verification suite")
    p78 = ROOT / "research" / "phase78" / "computational" / "phase78_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p78)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase78 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase78 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase79Continuation.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase79Continuation.lean (code lines)")

    print(f"  phase79 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['idealCount_eq_ofReal', 'idealPartialSum_eq_ofReal', 'idealSummatory_nonneg', 'idealError_eq_ofReal', 'norm_idealError', 'locallyIntegrableOn_idealPartialSum', 'locallyIntegrableOn_idealError', 'aestronglyMeasurable_idealError', 'aestronglyMeasurable_cpow_Ioi', 'log_le_rpow_div', 'integrableOn_idealError_mul_cpow', 'hasDerivAt_idealErrorIntegral', 'isBigO_ideal_count_partialSum', 'cpow_mul_cpow', 'dedekindZeta_eq_add_zetaRemainder', 'zetaExtension_eq', 'differentiableAt_zetaRemainder', 'differentiableAt_zetaExtension', 'isZetaKRightExtension_of_bound', 'ZetaKContinuationHyp_of_idealCountingHyp', 'ZetaKContinuationHyp_of_exists_idealCountingHyp', 'primeIdealTheoremHyp_of_idealCountingHyp', 'primeIdealTheoremHyp_KMN_of_idealCountingHyp']


if __name__ == "__main__":
    sys.exit(main())
