# Phase 195 — Partial fractions for ζ'/ζ (Tier A)

**Date:** 2026-12-12
**Branch:** `erdos-479-phase9`, HEAD `b9581ef` (Phase 194,
18782 jobs, 21471 declarations).

## Result

`Phase195ZetaLogDeriv.lean` (13 theorems), headline:

```lean
theorem logDeriv_riemannZeta_eq195 {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hz : ζ s ≠ 0) :
    ζ'/ζ s = (a + Σ'_ρ w(ρ)·(1/(s−ρ) + 1/ρ)) − 1/s − 1/(s−1) − ½·ψ(s/2) + ½·log π
```

with `a` from the Hadamard factorization (`exists_logDeriv_riemannZeta_eq195` packages
the witness form). Also: `zeta_eq195` (Ξ relation), `Gamma_div_two_ne_zero195`
(Γ(s/2)≠0 from `s≠0`, `ζ s≠0` via `Gamma_eq_zero_iff` + trivial zeros),
`logDeriv_exp_affine195` (=a), `logDeriv_cpow_div_two195` (=½logπ),
`logDeriv_Gamma_div_two195` (=½ψ(s/2)), `logDeriv_sub_one195`,
`summable_logDeriv_weight195`, and the **principal-part form**
`logDeriv_riemannZeta_eq_principal195`:

```lean
ζ'/ζ z = w(ρ₀)·(1/(z−ρ₀) + 1/ρ₀)
  + [a + Σ_ρ (if ρ=ρ₀ then 0 else w(ρ)(1/(z−ρ)+1/ρ)) − 1/z − 1/(z−1) − ½ψ(z/2) + ½logπ]
```

## Verification evidence

- `lake build`: **exit 0**, **18784 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21484** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase195_verify_suite.py`: **exit 0**, PASS (7 checks).

## Next

Principal-part bound with `K·log²` **unconditionally**:
split the zero sum at `|ρ−ρ₀|<1` — near zeros have `β<σ` by the
proved weak ZFR (β=5/8) so their `Re` terms are positive and are
dropped; far zeros bounded dyadically by `N(T) ≪ TlogT` and
`Σ w/‖ρ‖² < ∞`; `digamma` by the Phase 188 log bound. This yields
`Re(ζ'/ζ)(σ+it) ≥ 1/(σ−β) − K log²` without named inputs, which
with the third-slot bound gives a `(log)²`-width zero-free region.
