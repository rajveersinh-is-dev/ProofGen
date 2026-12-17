# Phase 35 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `9dc64cb` plus uncommitted Phase 35.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8348 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase35/computational/axiom_audit_phase35.txt`
- **Audited declarations:** `615` (`606` pre-Phase-35 + `9` Phase 35 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `filter_top_eq_t1Four`, `UTCHypFour_of_UTCHyp1Four`
  on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase35/computational/phase35_verify_suite.py`
- **Exit code:** `0`, `PASS` (**12 records, 0 failures**; chains to Phase 17).

## 5. Lean changes

- `Phase35TopT1.lean` (new): t_p=1 filter characterization, TopT1CharSum
  defs, identities, UTCHyp1 defs, derivations, CS bounds, chains.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 45.
- `AxiomAudit.lean`: +9 entries.

## 6. Honest scope

UTCHyp1 ≡ UTCHyp (filter equality): no analytic weakening. Uniform
Chebotarev route blocked at every θ (Phase 34 S1). See final report.
