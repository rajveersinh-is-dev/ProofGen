# Phase 192 — Hadamard: Ξ = e^g·P_w and the R log²R order theorem

**Date:** 2026-12-12
**Branch:** `erdos-479-phase9`, HEAD `2316fcf` (Phase 191,
18770 jobs, 21388 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase192XiFactor.lean` | **A** | `exists_exp_mul_riemannProductWeighted192 : ∃ g, Differentiable ℂ g ∧ ∀ z, Ξ z = e^{g z}·P_w z`. Supports: `Ξ 0 = Ξ 1 = 1/2`, Ξ zeros ↔ nontrivial zeros, order of Ξ at ρ = `weight190 ρ`, local factorization `P_w = (z−ρ)^w·U` with `U(ρ)≠0` (analytic order `= weight`), quotient `Ξ/P_w` extended by limits, continuous/differentiable/zero-free, then entire log. |
| `Phase192OrderPolyLog.lean` | **A** | `exists_affine_of_re_le_mul_log_mul_log192`: `Re g ≤ A + B·R·log(R+2)` on all circles ⟹ `g = a·z + b`. Route: max modulus on `e^g`, BC at `R=2(‖z‖+s)`, Cauchy `n=2`, `log s = o(s²)`. |

## Verification evidence

- `lake build`: **exit 0**, **18774 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21426** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase192_verify_suite.py`: **exit 0**, PASS (13 checks).

## Next

1. Sharpen the product tail to `exp(−C R log R)` using the dyadic zero
   count (currently `exp(−CR²K)`), and the middle distance factor by
   dyadic annuli (currently `(ε/2R)^{N(2R)}`).
2. Then `|h(z)| ≤ exp(C R log R)` on selected circles, max modulus for
   all radii, `g` affine by the theorem above ⟹
   `Ξ = e^{a+bs}·P_w`.
3. `logDeriv ζ = logDeriv Ξ − 1/s − 1/(s−1) − (1/2)digamma(s/2) + (1/2)log π`
   ⟹ principal part ⟹ `SharpWidth173` assembly.
