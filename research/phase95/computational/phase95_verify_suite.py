#!/usr/bin/env python3
"""Phase 95 verification suite.

1. Re-runs the Phase 93 verification suite (chains to Phase 17).
2. Structural checks on Phase95SubfieldBridge.lean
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
    print("Phase 95 verification suite")
    p93 = ROOT / "research" / "phase93" / "computational" / "phase93_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p93)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase93 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase93 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase95SubfieldBridge.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase95SubfieldBridge.lean (code lines)")

    print(f"  phase95 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['finiteDimensional_KMN_all', 'finiteDimensional_subfield_KMN', 'isPrimitiveRoot_subtype', 'alphaFa_pow_two_mul', 'isIntegral_betaMk', 'betaMk_pow_two_mul', 'betaOMk_pow', 'adjoin_betaMk_eq_top', 'totient_two_mul_eq_sub_one', 'not_exists_pow_four_fcyc', 'not_exists_pow_k_fcyc', 'le_finrank_M4', 'le_finrank_Mk', 'splits_minpoly_map_of_pow', 'restrictScalars_falpha_eq', 'restrictScalars_mkField_eq', 'isGalois_M4', 'isGalois_Mk', 'conductorM4_spec', 'conductorMk_spec', 'excInt4_ne_zero', 'excIntk_ne_zero', 'splitCompletely_M4_iff', 'splitCompletely_Mk_iff', 'card_bad4SetFour_le', 'card_badkSetFour_le', 'card_splitPrimesLe_mul_finrank_le', 'le_natAbs_of_pow_eq', 'one_le_log_of_three_le', 'sqrt_mul_log_ge_two', 'one_add_log_sqrt_mul_log_le', 'exists_forall_primeCounting_ge', 'eventually_log_cube_le', 'UBAveragedHypFour_of_uniform']


if __name__ == "__main__":
    sys.exit(main())
