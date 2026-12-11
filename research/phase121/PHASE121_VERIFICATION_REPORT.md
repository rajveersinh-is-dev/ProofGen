# Phase 121 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1d996db` plus uncommitted
Phase 121 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8980 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase121/computational/axiom_audit_phase121.txt`
- **Audited declarations:** `17770` (`16862` + `908` Phase 121 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase121MoreK21.lean`: **0 code hits**.

## 4. Computational verification

- `phase121_verify_suite.py`: exit 0 PASS (914 checks; chains to
  Phase 120 suite, thence to Phase 17).
- Python mirror validated vs Phase102-120 bases pre-generation.

## 5. Lean changes

- `Phase121MoreK21.lean` (new file, 908 theorems; headlines
  `A_{232,234,236,238,240,-86}_infinite_of_uniformSplit_abc_HTAD`).
- `Main.lean`: import + documentation item 129.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +908 entries.

## 6. Honest scope

Six more conditional capstones (UniformSplit+abc+HTAD named/open).
No unconditional claim. Stale-process check at phase open: clean.
