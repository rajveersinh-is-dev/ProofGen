# Phase 46 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `0d5a698` plus uncommitted Phase 46.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8780 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase46/computational/axiom_audit_phase46.txt`
- **Audited declarations:** `663` (`659` pre-Phase-46 + `4` Phase 46 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `idealCount_mul`, `dedekindZeta_eq_eulerProduct`
  on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research\phase46\computational\phase46_verify_suite.py`
- **Exit code:** `0`, `PASS` (**11 records, 0 failures**; chains to Phase 17).
- S2: local factor identity verified (ℚ(i), ℚ(√−3)): a(p^e) formulas exact
  at all 181 prime powers ≤10⁵; partial products → ζ_K(s) at s=1.5/2/3.

## 5. Lean changes

- `Phase46Euler.lean` (new): importing EulerProduct.Basic; idealCount,
  multiplicativity Equiv, summability via partial summation, rational
  Euler product for dedekindZeta.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 56.
- `AxiomAudit.lean`: +4 entries.

## 6. Honest scope

Rational Euler product proved; prime-ideal local factors, analytic
continuation, nonvanishing, Λ_K/Wiener–Ikehara (PIT) remain open.
K_{m,n} construction audited only (ℂ-adjoin route, scratch-verified by
S1; splitting characterization + degree formula are Phase 47+).
S3 red team did not complete (provider usage limit) — Euler formalization
was lead-only; S2 numerics independently verify the local identity.
See final report.
