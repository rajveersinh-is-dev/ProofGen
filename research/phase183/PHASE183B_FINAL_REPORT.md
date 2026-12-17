# Phase 183b — Partial fractions attempt + Phase 182 correction

**Date:** 2026-12-12
**Branch:** `erdos-479-phase9`, HEAD `5eb5521` (Phase 183a,
9342 jobs, 21140 declarations).
**Source:** Wall-1 Hadamard-substitute lead (miner L5, classical
alternative using the zero count).

## Results (`Phase183PartialFractions.lean`, tier B)

- **Cauchy representation** of the logarithmic derivative:
  `logDeriv_eq_sum_div_add_two_pi_I_inv_mul_circleIntegral`
  (`f'/f z = Σ_w m_w/(z−w) + (2πi)⁻¹∮(u−z)⁻¹ f'/f u du`), from
  Mathlib’s off-countable Cauchy formula.
- Boundary bound `‖(2πi)⁻¹∮(u−z)⁻¹g u‖ ≤ R·M/(R−‖z−c‖)`.
- Principal part near a zero: `Re(f'/f)(z) ≥ 1/(z.re−ρ.re) − 2M`
  for `z.re−ρ.re ≤ R/2`, `m ≥ 1`.
- **Divisor/factorization bridge CLOSED**
  (`exists_factorization_riemannZeta_of_isolation`):
  `ζ = (·−ρ)^m·h` with `h` differentientiable zero-free on the
  isolation disc (the gap named in Phase 182 is now closed).
- **CORRECTION of Phase 182:** `LocalZeroCountHyp182` is
  INCONSISTENT (`not_localZeroCountHyp182_of_exists_zero`):
  at a zero, `localZeroCount182 ρ h ≥ 1` for every `h>0`, while
  the claimed bound `C·h·log(|Im ρ|+h+2) → 0`. Hence
  `zero_isolation_of_localZeroCount` (Phase 182) is vacuous as an
  implication. A corrected input must carry the multiplicity
  `m(ρ)`; a count bound alone cannot distinguish a double zero
  from two simple zeros.
- Assembled: isolation + `LeftLogDerivHyp182` ⟹
  `Re(ζ'/ζ)(z) ≥ 1/(σ−β) − 4K·log²(|Im ρ|+2)` for `σ−β ≤ R/2`.
- Full `ZeroPrincipalPartHyp182` NOT reached (kernel degrades as
  `z` approaches the boundary; beyond the isolation radius a
  second zero on the same horizontal line could falsify it).

## Verification evidence

- `lake build`: **exit 0**, **9344 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21150** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase183a_verify_suite.py` (now 4 files): **exit 0**, `PASS`
  (25 checks).

## Honest scope / next

Phase 182’s isolation chain needs a corrected local-count input
(multiplicity-aware). The principal-part bound is now proved on the
inner half of the isolation disc given the left bound.
