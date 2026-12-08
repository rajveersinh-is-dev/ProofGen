# Phase 22 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `3c20d51` plus uncommitted Phase 22.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8322 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase22/computational/axiom_audit_phase22.txt`
- **Audited declarations:** `481` (`474` pre-Phase-22 + `7` Phase 22 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: both complete signed chains and
  `tendsto_nuSumFour_of_tendsto_mainFour_of_signed` on
  `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase22/computational/phase22_verify_suite.py`
- **Exit code:** `0`, `PASS`
- Re-runs the Phase 21 suite; structural checks on `Phase22SignedEquid.lean`;
  nusum-JSON monotonicity checks (active after S2 landed).
  **17 records, 0 failures.**

## 5. Lean changes

- `Phase22SignedEquid.lean` (new): signed hypotheses (×2 tracks), tendsto
  transfers, base-2 signed supply, two complete chains.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 32.
- `AxiomAudit.lean`: +7 entries.

## 6. Honest scope

Signed equidistribution, abc, reciprocal divergence, and (base 2) eventual
ω₂≥1 for general k are hypotheses. See `PHASE22_FINAL_REPORT.md`.
