# Phase 191 — Hadamard chain: weighted product, circle selection, order theorem

**Date:** 2026-12-12
**Branch:** `erdos-479-phase9`, HEAD `a4cdb3d` (Phase 190,
18764 jobs, 21330 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase191OrderPoly.lean` | **A** | `exists_affine_of_re_le_one` (`Re g ≤ A+B‖z‖` ⟹ `g = az+b`) and `exists_polynomial_of_exp_order_le_one` (`‖e^g‖ ≤ exp(A+B‖z‖)` ⟹ affine). Route: BC at radius `2‖z‖` → polynomial growth → Liouville + degree ≤1. |
| `Phase191CircleSelection.lean` | **A** | For all large `R`: `∃ r ∈ [R,2R]`, every zero at distance `≥ 1/(8R log(R+2))` from the sphere (volume of forbidden set `< R` from `N(2R+1)`); on-sphere corollary; weak variant `1/(R²log)`. |
| `Phase191WeightedProduct.lean` | **B** | `weight190 ρ = divisor Ξ ρ = order ζ ρ ≥ 1`; `Summable (weight/‖ρ‖²)` via multiplicity-aware disc count; weighted product `∏ ((1−z/ρ)e^{z/ρ})^{w}` multipliable with `logDeriv = Σ w(1/(z−ρ)+1/ρ)`; entire, zero iff ζ. Item 5 (`Ξ = e^g·P_w`) not completed: needs divisor equality + removable-singularity bookkeeping. |

## Verification evidence

- `lake build`: **exit 0**, **18770 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21388** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase191_verify_suite.py`: **exit 0**, PASS (19 checks).

## Next

1. Finish `Ξ = e^{a+bs}·P_w` (divisor of the weighted tprod at zeros;
   `h = Ξ/P_w` entire zero-free ⟹ `h = e^g` by Phase 190 EntireLog).
2. Generalize `OrderPoly` to `R·log²R` growth (what the product lower
   bound + circle selection actually give): still forces affine since
   the logarithmic factor is sub-polynomial.
3. `logDeriv ζ = logDeriv Ξ − 1/s − 1/(s−1) − (1/2)digamma(s/2) + (1/2)log π`
   ⟹ principal part from the zero sum ⟹ `SharpWidth173` assembly.
