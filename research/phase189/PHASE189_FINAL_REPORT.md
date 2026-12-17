# Phase 189 — Hadamard foundations: zero-sum convergence + canonical product

**Date:** 2026-12-12
**Branch:** `erdos-479-phase9`, HEAD `dcbf836` (Phase 186b,
9362 jobs, 21,264 declarations).
**Goal:** Wall 1 via classical Hadamard factorization. `N(T) ≪ T log T`
(Phase 181) gives `Σ_ρ 1/‖ρ‖² < ∞`, exactly what the canonical product
needs. Subagents: foundations scout + two provers.

## Results

| File | Tier | Content |
|---|---|---|
| `Phase189ZeroSum.lean` | **A** | `summable_zeroSum189 : Summable (fun ρ : {ρ // 0<Re ρ ∧ Re ρ<1 ∧ ζ ρ=0} => 1/‖ρ‖²)` + explicit bound `tsum_zeroSum189_le`. Dyadic annuli: `N(2^{k+1}) ≤ 4C(k+2)2^k`, each zero in layer k has `1/‖ρ‖² ≤ 4^{-k}`, telescoped `≤ Σ (k+2)/2^k < ∞` (geometric). |
| `Phase189CanonicalProduct.lean` | **A** | `multipliable_canonicalProduct`: `Σ‖aₙ‖⁻¹²` summable ⟹ `Multipliable (fun n => (1 − z/aₙ)·e^{z/aₙ})` for all z; uniform convergence on closed discs; `differentiable_tprod_canonicalProduct`. Core exp-Taylor estimate `‖(1+u)e^{−u} − 1‖ ≤ (5/2)‖u‖²` (‖u‖≤1/2). |
| scout | — | Infinite-product API fully present (`Multipliable`, `tprod`, `multipliable_one_add_of_summable`, `cexp_tsum_eq_tprod`); no order theory / Hadamard factorization in Mathlib; `Complex.exp_log`, `Differentiable.isExactOn_univ` available; zero packing exists. |

## Verification evidence

- `lake build`: **exit 0**, **18758 jobs** (the canonical-product file
  imports Mathlib’s root, pulling the full closure), 0 errors,
  0 `sorry` warnings.
- Axiom audit: **exit 0**, **21286** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase189_verify_suite.py`: **exit 0**, PASS (13 checks).

## Honest scope / next steps

No Hadamard factorization theorem yet. Remaining chain:
1. `P(z) = ∏_ρ (1 − z/ρ)e^{z/ρ}` over the zero subtype (from the
   two results above; index type general form needed).
2. `h := Ξ/P` entire zero-free ⟹ `Ξ = e^g·P` with `g` entire
   (log via primitive; next subagent).
3. Lower bound `|P(z)| ≥ exp(−CRlogR)` (canonical-product lower bound
   from the zero sum; next subagent).
4. `g` affine from order-1 growth (Hadamard’s order argument; the deep
   remaining piece).
5. Partial fractions for `ζ'/ζ` ⟹ principal-part input ⟹ the proved
   `SharpWidth173` assembly.
