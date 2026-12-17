# Phase 17 — Verification Report

**Date:** 2026-12-08
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1b954d1` plus uncommitted Phases 10–17.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8272 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase17/computational/axiom_audit_phase17.txt`
- **Audited declarations:** `441` (`433` pre-Phase-17 + `8` Phase 17 entries).
- **Non-standard axioms:** `0`.
- New entries (both tracks): `not_dvd_ordFour_of_gt`,
  `omegaFour_eq_zero_iff_smooth`, `mainTermFour_le_errFour_of_nuFour_eq_zero`,
  `bounded_mainFour_of_bounded_hits`, and the four `Two` analogues — all on
  `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan over all `ProofGen/Erdos479/*.lean`: **0 code hits**.

## 4. Computational verification

- **Command:** `python research/phase17/computational/phase17_verify_suite.py`
- **Exit code:** `0`, `PASS`
- Re-runs the Phase 16 suite; independently recomputes the p-smooth leftover for
  every recorded admissible `p ≤ 5000` (1,172 records, incl. the unique smooth case
  `k=10, p=3`); checks Zsigmondy summary consistency and, now that it has landed,
  monotonicity of the HD′ divergence-extension checkpoints.
  **1,201 Phase 17 records, 0 failures.**
- The HD′ divergence extension section auto-activates when
  `phase17_hd_divergence2.json` lands; it has now landed (`X ≤ 10^6`, exit 0,
  125.9 s) and the suite passes with it active.

## 5. Lean changes

- `Phase15HDBridge.lean`: +4 theorems (redundancy, smoothness iff, dichotomy, summed dichotomy).
- `Phase16HDBridgeTwo.lean`: +4 base-2 analogues (scripted port; order bound via
  `ordTwo p ∣ p−1` instead of the half-bound).

## 6. Honest scope

The build and audit certify the eight new theorems with standard axioms. `omega(p) = 0`
eventual absence, `HDPrimeHalf`, and any fixed-`k` infinitude are **not** proved.
See `PHASE17_FINAL_REPORT.md`.
