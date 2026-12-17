# Phase 27 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `a33d3e8` plus uncommitted Phase 27.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8332 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase27/computational/axiom_audit_phase27.txt`
- **Audited declarations:** `544` (`535` pre-Phase-27 + `9` Phase 27 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `bmSumFour_one_per_prime`, `HTADFour_of_BMHypFour`
  on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase27/computational/phase27_verify_suite.py`
- **Exit code:** `0`, `PASS` (**15 records, 0 failures**; chains to Phase 17;
  k=6 seed independently re-verified by powmod).

## 5. Lean changes

- `Phase27BM.lean` (new): bmSum/BMHyp defs, specialization identities,
  HT-AD derivations, complete BM chains, k=6 census alias.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 37.
- `AxiomAudit.lean`: +9 entries.

## 6. Honest scope

BMHyp is stronger than HT-AD and heuristically doubtful (audits);
derivation is specialization. Seeds finite. See final report.
