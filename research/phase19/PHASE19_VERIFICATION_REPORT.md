# Phase 19 — Verification Report

**Date:** 2026-12-08
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1b954d1` plus uncommitted Phases 10–19.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8314 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase19/computational/axiom_audit_phase19.txt`
- **Audited declarations:** `451` (`447` pre-Phase-19 + `4` Phase 19 entries).
- **Non-standard axioms:** `0`.
- Phase 19 entries, each on `[propext, Classical.choice, Quot.sound]`:
  `radical_four_pow`, `radical_le_primorial_of_smooth`, `exists_primorial_le_exp`,
  `omegaFour_pos_eventually_of_abcPow10`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan over `ProofGen/Erdos479/*.lean`: **0 code hits** (one prose
  mention of the word "axiom" in a docstring, `SpecialCases.lean:9`, as before).

## 4. Computational verification

- **Command:** `python research/phase19/computational/phase19_verify_suite.py`
- **Exit code:** `0`, `PASS`
- Re-runs the Phase 18 suite (which re-runs Phase 17); checks the numeric
  constants `δ = 10·log 4 − 66/5 > 0.66` and `(6/5)·11 < 10·log 4`; checks the
  five Phase 19 declarations exist by name in `Phase19ABC.lean` and no
  forbidden markers appear in its code lines. **14 records, 0 failures.**

## 5. Lean changes

- `Phase19ABC.lean` (new): `AbcPow10`, radical/primorial wrappers, PNT
  primorial bound, main conditional theorem.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 29.
- `AxiomAudit.lean`: +4 entries.

## 6. Honest scope

The build and audit certify the conditional theorem with standard axioms.
`AbcPow10` is a **hypothesis** (unproved), eventual non-smoothness is **not**
proved unconditionally, the rpow bridge from full abc is paper-only, and no
fixed-`k` infinitude follows. See `PHASE19_FINAL_REPORT.md`.
