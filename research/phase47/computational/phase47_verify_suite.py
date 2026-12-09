#!/usr/bin/env python3
"""Phase 47 verification suite.

1. Re-runs the Phase 46 verification suite (chains to Phase 17).
2. Structural checks on Phase47Seeds.lean (51 witness theorems) and
   Phase47LargeSeeds.lean (38 large witnesses), no forbidden markers.
3. Census sanity: phase47_search.json summary totals.

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import json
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
    print("Phase 47 verification suite")
    p46 = ROOT / "research" / "phase46" / "computational" / "phase46_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p46)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase46 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase46 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase47Seeds.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    names = re.findall(r"^theorem (mem_A_\S+)", src, flags=re.M)
    check(len(names) == 51, f"Phase47Seeds.lean has 51 witness theorems (got {len(names)})")
    for nm in ("mem_A_12_3763", "mem_A_12_1803962", "mem_A_14_1010",
               "mem_A_20_2951", "mem_A_neg_62_2817889", "mem_A_94_8973478"):
        check(nm in names, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase47Seeds.lean (code lines)")

    src2 = (ROOT / "ProofGen" / "Erdos479" / "Phase47LargeSeeds.lean").read_text(encoding="utf-8")
    code2 = strip_comments(src2)
    names2 = re.findall(r"^theorem (mem_A_\S+)", src2, flags=re.M)
    check(len(names2) == 38, f"Phase47LargeSeeds.lean has 38 theorems (got {len(names2)})")
    for nm in ("mem_A_30_6588043", "mem_A_neg_54_3752623", "mem_A_18_6469715"):
        check(nm in names2, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code2.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase47LargeSeeds.lean (code lines)")

    data = json.loads(
        (ROOT / "research" / "phase47" / "computational" / "phase47_search.json")
        .read_text(encoding="utf-8"))
    check(data["summary"]["total_hits"] == 746, "census total_hits == 746")
    check(data["metadata"]["reverification_mismatches"] == 0, "census mismatches == 0")

    print(f"  phase47 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
