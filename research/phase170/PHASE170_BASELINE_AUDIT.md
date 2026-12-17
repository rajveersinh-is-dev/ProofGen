# Phase 170 — Baseline Audit

**Date:** 2026-12-11
**Branch:** `erdos-479-phase9`, HEAD `27ec989` (Phase 169,
independently audited PASS, 9204 jobs / 20825 declarations).
**Mandate (roadmap Track T):** unconditional
`¬AveragedChebotarevHypFour` via ℓ=3 term (fixed-field Chebotarev
lower bound), fallback conditional on named ℓ=3 lower-bound hyp.

Outcome: **tier B proved + tier C(i) unconditional; tier A blocked
at cubic sums.** `¬AC` ∀k under named `ℓ3SplitLowerHyp170`
(ℓ=3 discrepancy 41/900·X/logX vs CX/(logX)²). Mod-6 AP lower bound
unconditional via Mathlib PNT-AP
(`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`); |E4' 3 k|≤2.
Cubic sums `S_j (j=1,2,4,5)` reduced to named
`CubicCharSumSmall170` (k≠0) — blocked: no cubic reciprocity /
Chebotarev density in Mathlib (finite-modulus impossibility
examples: 2¹⁴≡1 mod 43 vs 2²≢1 mod 7, both ≡7 mod 9).
