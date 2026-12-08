# Phase 31 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `927e718` plus uncommitted Phase 31.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8340 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase31/computational/axiom_audit_phase31.txt`
- **Audited declarations:** `583` (`573` pre-Phase-31 + `10` Phase 31 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `exactOrdHypFour_of_tendsto_mainFour`,
  `HTADFour_of_UniDyadicHyp` on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase31/computational/phase31_verify_suite.py`
- **Exit code:** `0`, `PASS` (**11 records, 0 failures**; chains to Phase 17).

## 5. Lean changes

- `Phase31Dyadic.lean` (new): dyadic defs, partition identities, per-d free
  theorems, UniDyadicHyp defs, derivations, complete chains.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 41.
- `AxiomAudit.lean`: +10 entries.

## 6. Honest scope

UniDyadicHyp open (WEAK data support, uniform rate strained at top
blocks). No input proved. See final report.
