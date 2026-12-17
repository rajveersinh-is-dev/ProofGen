# Phase 174 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `ab2d271` plus uncommitted
Phase 174 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9214 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase174/computational/axiom_audit_phase174.txt`
- **Audited declarations:** `20902` (`20880` + `22` Phase 174 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase174ConductorGroup.lean`: **0 code hits**.

## 4. Computational verification

- `phase174_verify_suite.py`: exit 0 PASS (28 checks; chains to
  Phase 173 suite, thence to Phase 17).

## 5. Lean changes

- `Phase174ConductorGroup.lean` (new file, 22 theorems; headlines
  `psiChi_changeLevel_eq_sub_primePowers174`,
  `sum_eq_sum_primitive_of_lift174`,
  `psiAP_two_mul_prime_correction_norm_le174`).
- `Main.lean`: import + documentation item 179.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +22 entries.

## 6. Honest scope

G2 closed; G1 ψ-rate and G3 conversion open.
