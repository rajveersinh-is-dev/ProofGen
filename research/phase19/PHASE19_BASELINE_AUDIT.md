# Phase 19 — Baseline Audit

**Date:** 2026-12-08
**Branch:** `erdos-479-phase9`, **HEAD** `1b954d1` (Phases 10–19 uncommitted).
**Mandate:** Formalize the conditional implication `abc ⇒ eventual non-smoothness`
(`omegaFour k p ≥ 1` eventually), using the Mathlib theta/radical ingredients audited
in Phase 18 (S4).

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8314` jobs |
| Axiom audit | exit 0, `451` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits (1 known prose mention, `SpecialCases.lean:9`) |

Pre-Phase-19 baseline was 8272 jobs / 447 declarations; Phase 19 added 4 audited
theorems and 1 new module (job count +42 from the WeakPNT import chain).

## 2. New Lean module `ProofGen/Erdos479/Phase19ABC.lean`

- `AbcPow10` (definition, **hypothesis**): ∃ C₀>0, ∀ coprime positive a+b=c,
  `c^10 ≤ C₀ * rad(a*b*c)^11` — abc at ε = 1/10 in integer-power form.
  Radical is `UniqueFactorizationMonoid.radical`.
- `radical_four_pow`: `rad (4^p) = 2` for `p ≠ 0`.
- `radical_le_primorial_of_smooth`: `n ≠ 0`, all prime factors `≤ p` ⟹
  `rad n ≤ primorial p`.
- `exists_primorial_le_exp`: ∃ P₀, ∀ p ≥ P₀, `(primorial p : ℝ) ≤ exp ((6/5) p)`,
  extracted from `Nat.tendsto_log_primorial_div_atTop` (PNT).
- `omegaFour_pos_eventually_of_abcPow10` (**main theorem**): for fixed `k ≠ 0`,
  `AbcPow10` ⟹ ∃ P₀, ∀ p ≥ P₀ with `p ∈ admissibleFourPrimes k`,
  `0 < omegaFour k p`.

## 3. Proof architecture of the main theorem

1. Thresholds: `p` large gives `4^p > |k|` (so `4^p − k ≠ 0` in ℤ) and the
   PNT primorial bound.
2. Assume `omegaFour k p = 0`; by `omegaFour_eq_zero_iff_smooth` every prime
   divisor of `4^p − k` is `≤ p`, hence `rad(|4^p − k|) ≤ primorial p`.
3. ℕ triple by sign of `k` (k>0: `(4^p−|k|, |k|, 4^p)`; k<0:
   `(4^p, |k|, 4^p+|k|)`), divided by `g = gcd` to make it coprime
   (the Phase 19 S5 fix: the naive triple is never coprime for even `k`).
4. `AbcPow10` on the reduced triple + radical bounds
   (`rad ≤ 2·|k|·primorial p`) gives `10 log Z' ≤ log C₀ + 11(log 2 + log|k| + log primorial p)`,
   while `Z' ≥ 4^p/|k|`.
5. Log contradiction: `δ = 10 log 4 − 66/5 ≈ 0.6629 > 0` bounds `p`,
   contradicting the threshold. (Uses `Real.log_two_gt_d9`.)

## 4. Scope

Touched `Phase19ABC.lean` (new), `Main.lean`, `ProofGen.lean`, `AxiomAudit.lean`,
`research/phase19/`, and the status indexes. `Statement.lean` untouched.
