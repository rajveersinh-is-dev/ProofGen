# Phase 347 Final Report

**Module:** [`Phase347ChiStripLogLower.lean`](../../ProofGen/Erdos479/Phase347ChiStripLogLower.lean)
**Plan:** `ChiStripLogLower251` attempt after `ChiNarrowStripLower251`.

## What was done (honest partial)

```lean
theorem exists_norm_logDeriv_LFunction_chi3_le_sq_of_good_height_narrow :
    ∃ Cd2, 1 ≤ Cd2 ∧ ∃ K, 0 < K ∧ ∀ T ≥ 3, ∀ T' ∈ [T, 2T],
      (∀ ρ : ZeroChi234, goodHeightChiConst339/log(T+2) ≤ |T' − Im ρ|) →
      ∀ σ, 1 − width159 Cd2 T' ≤ σ → σ ≤ 1 →
        ‖logDeriv (LFunction chi3Dir226) (σ + iT')‖ ≤ K·(log(T+2))²
```
Unconditional, using the Phase 346 narrow strip for the value bound and the
Phase 341 disc upper bound / BC step.

```lean
theorem chiStripLogLower251_of_chiLeftLogDerivSharp251 :
    ChiLeftLogDerivSharp251 → ChiStripLogLower251
```
(= `chiStripLogLower_of_leftLogDerivSharpChi251 h chiNarrowStripLower251`.)  This
reduces `ChiStripLogLower251` to a **single** named input.

```lean
theorem exists_norm_logDeriv_LFunction_chi3_le_sq_of_good_height_of_stripLower ...
```
The exact primary target conclusion, with one added hypothesis: a strip lower
bound `log‖L(σ+iT',χ₃)‖ ≥ −A·log(T+2)` (`1/2 ≤ σ ≤ 2`) at the same separation.

## Why the primary target as briefed is not claimed

The BC step `norm_logDeriv_le_of_ball_L251` needs a lower bound
`V ≥ −A log T` for `log‖L s‖` at the centre.  The tree has such a bound only on
the narrow strip (`width159 ≍ T^{−5/8}/(log T)^5`); the `1/log` zero-free region
gives nonvanishing without a lower bound, and the Hadamard zero-sum route loses
a factor `T` (needing the open local zero count).

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker hit docstring-only.
- Full gate: `lake build` exit 0, 19430 jobs, zero `sorry` warnings.
- Axiom audit: 27881 declarations, 0 non-standard; the two headline lemmas depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

`ChiLeftLogDerivSharp251` (equivalently the strip lower bound) remains OPEN.
No infinitude.  Erdős 479 remains OPEN.
