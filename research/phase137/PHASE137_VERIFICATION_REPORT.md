# Phase 137 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `2240de0` plus uncommitted
Phase 137 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9048 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase137/computational/axiom_audit_phase137.txt`
- **Audited declarations:** `19800` (`19780` + `20` Phase 137 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase137HrAllClass.lean`: **0 code hits**.

## 4. Computational verification

- `phase137_verify_suite.py`: exit 0 PASS (26 checks; chains to
  Phase 136 suite, thence to Phase 17).

## 5. Lean changes

- `Phase137HrAllClass.lean` (new file, 20 theorems; headlines
  `not_hrAll_iff_exists_dvd_valGcd`, `hrAll_of_valGcd_eq_pow_two`,
  `hrAll_162`).
- `Main.lean`: import + documentation item 142.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +20 entries.

## 6. Honest scope

Classification of finite HrAll side only. No hypothesis discharged.
