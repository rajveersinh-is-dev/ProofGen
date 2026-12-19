# Phase 335 Final Report

**Module:** [`Phase335KEdgeVertical.lean`](../../ProofGen/Erdos479/Phase335KEdgeVertical.lean)
**Plan:** KEdge vertical assembly Move 1 (uniform half-band bound); Move 2 obstructed.

## What was done

```lean
theorem exists_halfBand_verticalLogDerivBound_uniform237 {κ θ C : ℝ} (hθ : θ < 1)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ c : ℝ, 1 ≤ c → ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 < σ₀ → θ < σ₀ → σ₀ < 1 →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      StripSeparation236 c σ₀ T → ChiStripSeparation237 c σ₀ T →
      (∫ t in (-T)..T, ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ Cv * T * (Real.log (T + 2)) ^ 2
```

This is the Phase 237 assembly re-run with the Phase 334 uniform-in-`c ≥ 1` band
bounds for `ζ₁` and `L(χ₃)`.

## Move 2 not delivered (documented obstruction)

`KEdgeVertical237` (all `c₀`) is not provable from in-tree results:
1. `κ` is an arbitrary parameter, but the vertical L¹ assembly needs the counting
   package `|idealSummatory K x − κx| ≤ C x^θ`; only the specific counting constant
   of `zetaExtension_three_factor232`/`counting_three237` is available.
2. Separation at the edge `σ₀ = 1 − c₀/log(T+2)` is known only for `c₀` below the
   separation constants (`Phase333`, `Phase237LChi3Rate:578`); for larger `c₀` a
   zero can have `Re ρ = σ₀`, making `∫‖1/(s−ρ)‖` diverge.
The full statement needs a below-band `L¹` bound / local zero count
(`ZeroSumIntegralHyp198` obstruction).

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker hit docstring-only.
- Full gate: `lake build` exit 0, 19406 jobs, zero `sorry` warnings.
- Axiom audit: 27862 declarations, 0 non-standard; standard axioms only.

## Remaining obligations

`KEdgeVertical237` remains OPEN for all `c₀`; `DedekindPsiRate226` remains OPEN.
Erdős 479 remains OPEN.
