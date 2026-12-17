# Phase 170 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `27ec989` plus uncommitted
Phase 170 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9206 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase170/computational/axiom_audit_phase170.txt`
- **Audited declarations:** `20838` (`20825` + `13` Phase 170 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase170NotAvgCheb.lean`: **0 code hits**.

## 4. Computational verification

- `phase170_verify_suite.py`: exit 0 PASS (19 checks; chains to
  Phase 169 suite, thence to Phase 17).

## 5. Lean changes

- `Phase170NotAvgCheb.lean` (new file, 13 theorems; headlines
  `not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170`,
  `tendsto_apFinset169_three170`,
  `not_AveragedChebotarevHypFour_of_cubic170`).
- `Main.lean`: import + documentation item 175.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +13 entries.

## 6. Honest scope

¬AC conditional on ℓ=3 lower bound (∀k form proved); AP piece
unconditional; cubic sums named/blocked.
