# Phase 190 — Hadamard chain: entire log, Riemann product, lower bound

**Date:** 2026-12-12
**Branch**: `erdos-479-phase9`, HEAD `005f2a0` (Phase 189,
18758 jobs, 21286 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase190EntireLog.lean` | **A** | `exists_entire_exp_eq_of_zeroFree`: zero-free entire `h` ⟹ `h = e^g`, `g` entire (primitive of `h'/h` via `isExactOn_univ`, normalized by `exp` surjectivity; derivative-zero ⟹ constant). Ξ-style corollary `F = e^g·P` for `F/P` zero-free. |
| `Phase190RiemannProduct.lean` | **A** | General-index canonical product port; `riemannProduct190 := ∏'_ρ (1−z/ρ)e^{z/ρ}` over the ζ-zero subtype; entire; nonzero off zeros; **`logDeriv_riemannProduct190 z = Σ'_ρ (1/(z−ρ) + 1/ρ)`** (Mathlib `logDeriv_tprod_eq_tsum`); zero characterization matches Ξ. |
| `Phase190ProductLowerBound.lean` | **A−** | One-factor lower bound `exp(−(15/2)‖u‖²) ≤ ‖(1+u)e^{−u}‖` (‖u‖≤1/2); tail `exp(−(15/2)R²K)`; middle `exp(−2R²K)·∏_{‖ρ‖≤2R}‖z−ρ‖/‖ρ‖`; headline `tprod` lower bound with the distance factor. Honest limits: the pure `exp(−CRlogR)` form is FALSE at `z=ρ` (`canonicalFactor190_self`); exponent `R²` not `RlogR`; circle-selection not formalized. |

## Verification evidence

- `lake build`: **exit 0**, **18764 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21330** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase190_verify_suite.py`: **exit 0**, PASS (19 checks).

## Honest scope / next steps

Now available: the product `P` and `logDeriv P = Σ(1/(z−ρ)+1/ρ)`, and `Ξ = e^g·P`.
Remaining for Hadamard:
1. Order-1 affinity of `g` (`Ξ = e^{a+bs}·P`) — the deep remaining step
   (needs the circle-selection + growth matching and an order argument).
2. Then `ζ'/ζ` partial fractions: `ζ'/ζ = Ξ'/Ξ − (s−1)⁻¹ − ...` assembled from `P'/P + g'`.
3. Principal-part input ⟹ `SharpWidth173` assembly (already proved).
