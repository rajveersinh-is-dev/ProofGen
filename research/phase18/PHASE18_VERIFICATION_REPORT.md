# Phase 18 — Verification Report

**Date:** 2026-12-08
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1b954d1` plus uncommitted Phases 10–18.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8272 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase18/computational/axiom_audit_phase18.txt`
- **Audited declarations:** `441` (`433` pre-Phase-18 + `8` Phase 18 entries).
- **Non-standard axioms:** `0`.
- New entries (both tracks): term comparison, prefix comparison, divergence transfer —
  all on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan over all `ProofGen/Erdos479/*.lean`: **0 code hits**.

## 4. Computational verification

- **Command:** `python research/phase18/computational/phase18_verify_suite.py`
- **Exit code:** `0`, `PASS`
- Re-runs the Phase 17 suite; independently recomputes base-2 smooth leftovers for all
  1,395 records with `p ≤ 5000` (0 mismatches, using `|R| = 1` as the smoothness test,
  which correctly handles `k=11, p=3` where `2³−11 = −3`); checks primitive-track count
  consistency. **1,397 Phase 18 records, 0 failures.**
- The base-2 HD′ divergence section checks checkpoint monotonicity of
  `S` / `Main_lb` / admissible counts. It is now active (track landed at
  `X = 10^6`, exit 0): **1,417 Phase 18 records, 0 failures**.
- Programme probes: smoothness-two (`p ≤ 500000`, exit 0), primitive route (exit 0).

## 5. Lean changes

- `Phase15HDBridge.lean`: +`invTotientFour`, `sumInvTotientFour`, term comparison,
  disjoint/split lemmas, prefix comparison, divergence transfer.
- `Phase16HDBridgeTwo.lean`: + the four `Two` analogues (scripted port; order bound via
  `ordTwo p ∣ p−1`).

## 6. Honest scope

The build and audit certify the new theorems with standard axioms. Eventual
non-smoothness, reciprocal-totient divergence, the error clause, and any fixed-`k`
infinitude are **not** proved. See `PHASE18_FINAL_REPORT.md`.
