# Phase 194 — Hadamard factorization of Ξ (Tier A)

**Date:** 2026-12-12
**Branch:** `erdos-479-phase9`, HEAD `a3adfd0` (Phase 193b,
18780 jobs, 21454 declarations).

## Result

`Phase194XiAffine.lean` (17 theorems), headline:

```lean
theorem exists_affine_exp_mul_riemannProductWeighted194 :
    ∃ a b : ℂ, ∀ z,
      riemannXi181 z = Complex.exp (a * z + b) * riemannProductWeighted191 z
```

i.e. the **Hadamard factorization**
`Ξ(z) = e^{a·z+b}·∏_ρ (1−z/ρ)^{m(ρ)}·e^{z·m(ρ)/ρ}`.

Route: Ξ circle growth (Phase 181 sphere bound + max modulus);
`P_w` lower bound on the selected circle (circle selection Phase 191,
tail Phase 193, middle distance Phase 193); new dyadic first-moment
bound `Σ_{‖ρ‖≤2r} m(ρ)/‖ρ‖ = O(log² r)` (telescoped `weightLayer191_le`)
to control the `exp(Σ m·Re(z/ρ))` factors; quotient bound
`‖Ξ/P_w‖ ≤ exp(C(r+2)log²(r+2))`; then
`exists_affine_of_re_le_mul_log_sq193` gives `a b`.

## Verification evidence

- `lake build`: **exit 0**, **18782 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21471** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase194_verify_suite.py`: **exit 0**, PASS (7 checks).

## What this unlocks

With `Ξ = e^{a+bs}·P_w` and `logDeriv P_w = Σ m(ρ)(1/(z−ρ)+1/ρ)`:

`logDeriv ζ(s) = a + Σ_ρ m(ρ)(1/(s−ρ)+1/ρ) − 1/s − 1/(s−1) − (1/2)·digamma(s/2) + (1/2)·log π`

which is the exact principal-part input for the sharp-width assembly.
Next: prove this identity and bound the non-principal part (the sum
over other zeros at distance ≥ isolation radius) to get
`PrincipalPartAt185`-type input.
