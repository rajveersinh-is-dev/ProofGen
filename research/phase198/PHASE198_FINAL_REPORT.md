# Phase 198 — Vertical integral components (Tier C + named gap)

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `2b5d458` (Phase 197,
18788 jobs, 21490 declarations).

## Result

`Phase198VerticalIntegral.lean` (12 theorems):

- Summability of the log-derivative weight summands
  (`summable_norm_logDeriv_weight195`), summand norm bound.
- Pointwise log-derivative bound (`norm_logDeriv_riemannZeta_le195`)
  from Phase 195.
- Digamma log bound on the segment and its integral
  (`∫ ‖ψ((σ₀+tI)/2)‖ ≤ C·T·log(T+2)`).
- `∫_{−T}^{T} ‖(d+tI)⁻¹‖ ≤ 10·log(T+2)` (`d ≥ 1/2`), `∫₀^T 1/(d+t) = log(d+T) − log d`.
- Integral monotonicity with an integrable majorant.
- **Tier B:** `exists_integral_norm_logDeriv_le198_of_zeroSum` for
  `3/2 ≤ σ₀ ≤ 2` under named `ZeroSumIntegralHyp198`.

## Critical finding (statement correction)

The planned goal for `1/2 ≤ σ₀ ≤ 2` is **false**: as `σ₀ → 1⁺` the
segment passes the pole of ζ at 1, and `∫ ≈ asinh(δ/(σ₀−1)) → ∞`
while the RHS is fixed (counterexample documented in the module
docstring). The true version is the `3/2 ≤ σ₀` form proved here;
for the ψ-contour the line is `σ₀ = 1−δ(T) < 1`, where the pole term is
`O(log T)`.

## Verification evidence

- `lake build`: **exit 0**, **18790 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21502** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase198_verify_suite.py`: **exit 0**, PASS (7 checks).

## Remaining blocker

`ZeroSumIntegralHyp198` needs the sharp local zero count
(`LocalZeroCountHyp184`, `Phase184IsolationRepair.lean:69`):
global disc counts cannot bound `Σ_ρ m ∫ dt/‖z−ρ‖` by `log²T`
uniformly. This is the same wall as before: a multiplicity-aware local
count requires a lower bound for `‖Ξ‖` near zeros.
