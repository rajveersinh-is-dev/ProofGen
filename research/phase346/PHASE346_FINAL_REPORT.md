# Phase 346 Final Report

**Module:** [`Phase346ChiNarrowStrip.lean`](../../ProofGen/Erdos479/Phase346ChiNarrowStrip.lean)
**Plan:** `ChiNarrowStripLower251` (the derivative-exponent blocker solved in Phase 345).

## What was done

```lean
theorem chiNarrowStripLower251 : ChiNarrowStripLower251
```
i.e. `∃ Cd2 ≥ 1, ∀ s, 2 ≤ |Im s| → 1 − width159 Cd2 |Im s| ≤ Re s → Re s ≤ 2 →
L(s, χ₃) ≠ 0 ∧ width159 Cd2(|Im s|)³/(196608 log(|Im s|+2)) ≤ ‖L(s, χ₃)‖⁴`.

Supporting lemmas:
- `norm_LFunction_chi3_one_add_width_add_I_le` : χ derivative transfer
  `‖L(1+w+it)‖ ≤ ‖L(σ+it)‖ + (1+w−σ)·C·F(t)` on `σ ∈ [1−w, 1+w]`;
- `width159_pow_three_div_le_norm_LFunction_chi3_pow_four_strip` : unified
  strip bound for `σ ∈ [1−w, 2]`, given `Cd2 ≥ 2C`.

The width is exactly `width159` (same as the ζ template).  The Phase 345
derivative constant is absorbed into `Cd2 = max 1 (2C)`, so the derivative error
`w·D159 Cd2 t` has fourth power `1/16` of the Phase 342 3-4-1 bound
`w³/(96ℓ)` (the χ constant `96` is twice ζ's `48`, so an error of `2wD` would
leave no slack).

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker hit docstring-only.
- Full gate: `lake build` exit 0, 19428 jobs, zero `sorry` warnings.
- Axiom audit: 27879 declarations, 0 non-standard; `chiNarrowStripLower251` depends only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

One of the two inputs of `ChiStripLogLower251`; the other,
`ChiLeftLogDerivSharp251`, remains open (needs the local zero count).  No
infinitude.  Erdős 479 remains OPEN.
