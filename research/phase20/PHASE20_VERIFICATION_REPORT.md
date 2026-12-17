# Phase 20 — Verification Report

**Date:** 2026-12-08
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1b954d1` plus uncommitted Phases 10–20.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8316 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase20/computational/axiom_audit_phase20.txt`
- **Audited declarations:** `463` (`451` pre-Phase-20 + `12` Phase 20 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `abcConjecture_imp_abcPow10`, `no_primorial_constant_for_base_two`,
  `inv_le_invTotientFour`, `tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`
  all on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase20/computational/phase20_verify_suite.py`
- **Exit code:** `0`, `PASS`
- Re-runs the Phase 19 suite; checks `10·log 2 < 66/5` and
  `10·log 4 − 66/5 > 0.66`; checks S3 reciprocal JSON checkpoint monotonicity
  and final-S agreement with Phase 17/18 values; structural checks on
  `Phase20AbcBridge.lean`. **48 records, 0 failures.**

## 5. Lean changes

- `Phase20AbcBridge.lean` (new): `AbcConjecture`, rpow bridge, base-2
  obstruction (3 lemmas), reciprocal reductions (both tracks), combined chain.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 30.
- `AxiomAudit.lean`: +12 entries.

## 6. Honest scope

`AbcConjecture` is a hypothesis; base-2 non-smoothness is *not* proved (the
primorial route is proved impossible); reciprocal divergence is reduced but
not proved. See `PHASE20_FINAL_REPORT.md`.
