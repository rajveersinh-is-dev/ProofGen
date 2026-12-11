# Phase 139 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `bdcb668` plus uncommitted
Phase 139 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9052 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase139/computational/axiom_audit_phase139.txt`
- **Audited declarations:** `19848` (`19823` + `25` Phase 139 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase139AbcBypass.lean`: **0 code hits**.

## 4. Computational verification

- `phase139_verify_suite.py`: exit 0 PASS (31 checks; chains to
  Phase 138 suite, thence to Phase 17).

## 5. Lean changes

- `Phase139AbcBypass.lean` (new file, 25 theorems; headlines
  `exists_prime_dvd_cycloFourNatAbs_not_dvd`,
  `omegaFour_pos_eventually_four_pow_of_even`).
- `Main.lean`: import + documentation item 144.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +25 entries.

## 6. Honest scope

Bang base 4 + even-a omega positivity. k=4^a already known family;
odd a open. No new coverage claimed.
