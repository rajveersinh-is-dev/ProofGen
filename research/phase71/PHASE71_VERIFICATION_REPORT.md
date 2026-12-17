# Phase 71 — Verification Report

**Date:** 2026-12-10
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `a466330` plus uncommitted
Phase 71 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8886 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase71/computational/axiom_audit_phase71.txt`
- **Audited declarations:** `1086` (`1004` + `82` Phase 71
  theorems; 1080 with axiom lists + 6 axiom-free).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase71SquareTests.lean`: **0 code hits**.

## 4. Computational verification

- `phase71_verify_suite.py`: exit 0 PASS (88 checks; chains to
  Phase 70 suite, thence to Phase 17). No new census this phase
  (Phase 70 census reused as regime characterisation).

## 5. Lean changes

- `Phase71SquareTests.lean` (new file, 82 theorems + 6 defs;
  headline `finrank_KMN_eq_arith_uncond`).
- `Main.lean`: import + documentation item 82.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +82 entries.

## 6. Honest scope

(T-sq) unconditional; `Dep₁` quartic test named residual;
PIT/continuation and non-squarefree case open. No infinitude
claim. Stale-process check at phase open: clean.
