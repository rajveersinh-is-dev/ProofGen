# Phase 173 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `09d5bf7` plus uncommitted
Phase 173 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result**: `Build completed successfully (9212 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase173/computational/axiom_audit_phase173.txt`
- **Audited declarations:** `20880` (`20858` + `22` Phase 173 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase173PsiRate.lean`: **0 code hits**
  (only a docstring sentence mentioning the markers).

## 4. Computational verification

- `phase173_verify_suite.py`: exit 0 PASS (28 checks; chains to
  Phase 172 suite, thence to Phase 17).

## 5. Lean changes

- `Phase173PsiRate.lean` (new file, 22 theorems; headlines
  `psiContourErr173_lower173`, `lam_eq_sum_log_mul_mu173`,
  `psiNat173_eq_sum_mu173`).
- `Main.lean`: import + documentation item 178.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +22 entries.

## 6. Honest scope

G1 open; obstruction + conditional route. Prover subagent hit
usage limit; lead completed the two remaining theorems (verified
in scratch then ported; final file compiles).
