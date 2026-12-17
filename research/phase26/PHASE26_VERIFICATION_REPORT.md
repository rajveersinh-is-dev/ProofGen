# Phase 26 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `86a06a5` plus uncommitted Phase 26.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8330 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase26/computational/axiom_audit_phase26.txt`
- **Audited declarations:** `535` (`524` pre-Phase-26 + `11` Phase 26 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `parseval_sum_norm_sq_four`, `norm_AvgCharSumFour_sq_le`
  on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase26/computational/phase26_verify_suite.py`
- **Exit code:** `0`, `PASS` (**13 records, 0 failures** at first run; chains
  to Phase 17; offdiag-JSON section auto-activates when S2 lands).

## 5. Lean changes

- `Phase26LSQ.lean` (new): Parseval identities (extracted), erased forms,
  pairs/OffDiag/LSQHyp defs, generic CS, defect bounds, CS barriers.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 36.
- `AxiomAudit.lean`: +11 entries.

## 6. Honest scope

LSQHyp is plausibly true but **insufficient** for HT-AD (countermodels +
CS loss, S1/S3). No derivation of MVHyp from LSQ is claimed — the proved
content is the identity, the bound, and the barrier. See final report.
