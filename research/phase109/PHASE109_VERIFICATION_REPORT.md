# Phase 109 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `2d7cf2e` plus uncommitted
Phase 109 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8956 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase109/computational/axiom_audit_phase109.txt`
- **Audited declarations:** `7148` (`6475` + `673` Phase 109 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase109MoreK9.lean`: **0 code hits**.

## 4. Computational verification

- `phase109_verify_suite.py`: exit 0 PASS (679 checks; chains to
  Phase 108 suite, thence to Phase 17).
- Python mirror validated vs Phase102-108 bases pre-generation.
- k=108: ¬HrAll verified by prover in scratch (not in deliverable).

## 5. Lean changes

- `Phase109MoreK9.lean` (new file, 673 theorems, 5 k-values;
  headlines `A_{102,104,106,110,-34}_infinite_of_uniformSplit_abc_HTAD`).
- `Main.lean`: import + documentation item 117.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +673 entries.

## 6. Honest scope

Five more conditional capstones (UniformSplit+abc+HTAD named/open);
k=108 excluded with HrAll refuted. No unconditional claim.
Stale-process check at phase open: clean.
