# Phase 129 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `76cdd77` plus uncommitted
Phase 129 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8990 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase129/computational/axiom_audit_phase129.txt`
- **Audited declarations:** `19629` (`19605` + `24` Phase 129 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase129TailCount.lean`: **0 code hits**.

## 4. Computational verification

- `phase129_verify_suite.py`: exit 0 PASS (30 checks; chains to
  Phase 128 suite, thence to Phase 17).

## 5. Lean changes

- `Phase129TailCount.lean` (new file, 24 theorems; headlines
  `card_filter_orderOf_eq_four_le`, `prime_dvd_natAbs_cyclotomic_eval_of_orderOf_eq`,
  `tailSum_badFour_le_eps`).
- `Main.lean`: import + documentation item 134.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +24 entries.

## 6. Honest scope

Tail discharged; intermediate range remains in named hypothesis.
No unconditional claim.
