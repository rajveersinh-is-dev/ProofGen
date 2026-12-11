# Phase 120 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `4d2a05f` plus uncommitted
Phase 120 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8978 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase120/computational/axiom_audit_phase120.txt`
- **Audited declarations:** `16862` (`15962` + `900` Phase 120 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase120MoreK20.lean`: **0 code hits**.

## 4. Computational verification

- `phase120_verify_suite.py`: exit 0 PASS (906 checks; chains to
  Phase 119 suite, thence to Phase 17).
- Python mirror validated vs Phase102-119 bases pre-generation.

## 5. Lean changes

- `Phase120MoreK20.lean` (new file, 900 theorems; headlines
  `A_{222,224,226,228,230,-82}_infinite_of_uniformSplit_abc_HTAD`).
- `Main.lean`: import + documentation item 128.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +900 entries.

## 6. Honest scope

Six more conditional capstones (UniformSplit+abc+HTAD named/open).
No unconditional claim. Stale-process check at phase open: clean.
