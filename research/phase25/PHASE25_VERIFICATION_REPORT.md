# Phase 25 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `0fe4ef4` plus uncommitted Phase 25.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8328 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase25/computational/axiom_audit_phase25.txt`
- **Audited declarations:** `524` (`515` pre-Phase-25 + `9` Phase 25 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `AvgCharSumFour_eq_double`, `MVHypFour_iff_AvgCharHypFour`,
  `mem_A_27_174934013` on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase25/computational/phase25_verify_suite.py`
- **Exit code:** `0`, `PASS` (**16 records, 0 failures**; chains to Phase 17;
  k=27 seed independently re-verified by powmod).

## 5. Lean changes

- `Phase25MV.lean` (new): double-sum defs, MVHyp, rearrangements,
  equivalences, complete MV chains, k=27 seed alias.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 35.
- `AxiomAudit.lean`: +9 entries.

## 6. Honest scope

MVHyp ≡ HT-AD (repackaging, S2): no analytic weakening. Seeds finite.
See `PHASE25_FINAL_REPORT.md`.
