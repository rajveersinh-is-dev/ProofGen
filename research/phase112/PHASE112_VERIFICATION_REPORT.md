# Phase 112 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `fd07295` plus uncommitted
Phase 112 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8962 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase112/computational/axiom_audit_phase112.txt`
- **Audited declarations:** `9717` (`8947` + `770` Phase 112 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase112MoreK12.lean`: **0 code hits**.

## 4. Computational verification

- `phase112_verify_suite.py`: exit 0 PASS (776 checks; chains to
  Phase 111 suite, thence to Phase 17).
- Python mirror validated vs Phase102-111 bases pre-generation.

## 5. Lean changes

- `Phase112MoreK12.lean` (new file, 770 theorems; headlines
  `A_{134,136,138,140,144,-46}_infinite_of_uniformSplit_abc_HTAD`).
- `Main.lean`: import + documentation item 120.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +770 entries.

## 6. Honest scope

Six more conditional capstones (UniformSplit+abc+HTAD named/open).
No unconditional claim. Stale-process check at phase open: clean.
