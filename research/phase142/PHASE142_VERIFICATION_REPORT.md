# Phase 142 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `6e587e5` plus uncommitted
Phase 142 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9058 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase142/computational/axiom_audit_phase142.txt`
- **Audited declarations:** `19938` (`19929` + `9` Phase 142 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase142OddBang.lean`: **0 code hits**.

## 4. Computational verification

- `phase142_verify_suite.py`: exit 0 PASS (15 checks; chains to
  Phase 141 suite, thence to Phase 17).

## 5. Lean changes

- `Phase142OddBang.lean` (new file, 9 theorems; headlines
  `omegaFour_pos_eventually_four_pow_of_odd`,
  `omegaFour_pos_eventually_four_pow`).
- `Main.lean`: import + documentation item 147.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +9 entries.

## 6. Honest scope

All-a omegaFour positivity for k=4^a (known family). General AbcPow10 open.
