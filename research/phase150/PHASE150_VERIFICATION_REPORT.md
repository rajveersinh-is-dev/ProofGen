# Phase 150 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `70042ac` plus uncommitted
Phase 150 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9146 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase150/computational/axiom_audit_phase150.txt`
- **Audited declarations:** `20469` (`20451` + `18` Phase 150 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase150MertensRate.lean`: **0 code hits**.

## 4. Computational verification

- `phase150_verify_suite.py`: exit 0 PASS (24 checks; chains to
  Phase 149 suite, thence to Phase 17).

## 5. Lean changes

- `Phase150MertensRate.lean` (new file, 18 theorems; headline
  `norm_riemannZeta_one_add_I_le`).
- `Main.lean`: import + documentation item 155.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +18 entries.

## 6. Honest scope

Fragments only; quantitative Mertens/BT open (documented).
