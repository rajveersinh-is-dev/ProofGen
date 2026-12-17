# Phase 128 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `ba701ff` plus uncommitted
Phase 128 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8988 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase128/computational/axiom_audit_phase128.txt`
- **Audited declarations:** `19605` (`19590` + `15` Phase 128 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase128SplitChar.lean`: **0 code hits**.

## 4. Computational verification

- `phase128_verify_suite.py`: exit 0 PASS (21 checks; chains to
  Phase 124 suite — Phases 125–127 had no Lean changes).

## 5. Lean changes

- `Phase128SplitChar.lean` (new file, 15 theorems; headlines
  `splitCompletely_M4/Mk_iff_twoMul`, `mem_splitPrimesLe_M4/Mk_iff`,
  orderOf variants, `*_of_ne` corollaries).
- `Main.lean`: import + documentation item 133.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +15 entries.

## 6. Honest scope

Elementary characterization only; analytic hypotheses unchanged.
No unconditional claim.
