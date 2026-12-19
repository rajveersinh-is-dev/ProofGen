module

public import ProofGen.Erdos479.Phase237Separated

/-!
# Phase 333: separation at the edge of the zero-free region for `ζ`

## What this phase does

`StripSeparation236 c σ₀ T` (`Phase236VerticalL1Assembly.lean`) is the side
condition of the corrected vertical `L¹` bound for `ζ'/ζ`: the abscissa `σ₀` is
at distance at least `c/(2 log²(T+2))` from the real part of every nontrivial
zero `ρ` of `ζ` with `|Im ρ| ≤ 2T`.

This file proves the separation at the edge of the zero-free region, i.e. at
the abscissa `σ₀ = 1 − c₀/log(T+2)` used by the Perron contour, with the
separation constant taken proportional to `log(T+2)`:

`stripSeparation236_edge237`:
there is `c > 0` such that for every `c₀ > 0` with `4 c₀ ≤ c` and every
`T ≥ 3`, one has
`StripSeparation236 (2 c₀ log(T+2)) (1 − c₀/log(T+2)) T`.

Because the first argument is `2 c₀ log(T+2)`, the required separation
`(2 c₀ log(T+2))/(2 log²(T+2))` is exactly `c₀/log(T+2)`: the abscissa
`σ₀ = 1 − c₀/log(T+2)` must be `c₀/log(T+2)` away from every zero's real part.

## Proof

Let `SharpWidth173 c₂` (unconditional, `exists_sharpWidth173_unconditional219`)
and `SmallStripZeroFree200 cS` (proved, `exists_smallStripZeroFree200_small237`)
and take `c = min c₂ (cS/2)`.

* For a zero with `|Im ρ| ≤ 2` the compact-strip input gives `Re ρ < 1 − cS`,
  hence `σ₀ − Re ρ > cS − c₀/log(T+2) ≥ c₀/log(T+2)` since
  `2 c₀ ≤ cS log(T+2)` (from `4 c₀ ≤ cS/2` and `log(T+2) ≥ 1`).
* For a zero with `|Im ρ| ≥ 2` the sharp width gives
  `Re ρ < 1 − c₂/log(|Im ρ|+2)`, and `log(|Im ρ|+2) ≤ 2 log(T+2)`
  (`log_abs_add_two_le_two_mul_log237`), so
  `σ₀ − Re ρ > c₂/(2 log(T+2)) − c₀/log(T+2) ≥ c₀/log(T+2)` since
  `4 c₀ ≤ c₂`.

In both cases `Re ρ < σ₀`, so the absolute value is `σ₀ − Re ρ`. This is
exactly the reused project lemma
`Phase237.stripSeparation236_of_sharpWidth_of_smallStrip` applied at
`c = 2 c₀ log(T+2)`, since `sigma199 (2 c₀ log(T+2)) T = 1 − c₀/log(T+2)`.

## Scope

This is a separation lemma only. It does not prove `KEdgeVertical237` for all
`c₀ > 0` (that needs the above-band `L¹` input for `H'/H`) and gives no
infinitude statement. Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

noncomputable section

/-- **Separation at the edge of the zero-free region (Phase 333).** There is
`c > 0` such that for every `c₀ > 0` with `4 c₀ ≤ c` and every `T ≥ 3` the
abscissa `σ₀ = 1 − c₀/log(T+2)` is `c₀/log(T+2)`-separated from the real parts
of all nontrivial zeros `ρ` of `ζ` with `|Im ρ| ≤ 2T`.

Since `StripSeparation236 c σ₀ T` requires
`c/(2 log²(T+2)) ≤ |σ₀ − Re ρ|` and we pass `c = 2 c₀ log(T+2)`, the atom is
`(2 c₀ log(T+2))/(2 log²(T+2)) = c₀/log(T+2)`. -/
theorem stripSeparation236_edge237 :
    ∃ c : ℝ, 0 < c ∧ ∀ c0 : ℝ, 0 < c0 → 4 * c0 ≤ c → ∀ T : ℝ, 3 ≤ T →
      StripSeparation236 (2 * c0 * Real.log (T + 2))
        (1 - c0 / Real.log (T + 2)) T := by
  obtain ⟨c₂, hc₂, hW⟩ := exists_sharpWidth173_unconditional219
  obtain ⟨cS, hcS, hS⟩ := exists_smallStripZeroFree200_small237
  refine ⟨min c₂ (cS / 2), lt_min hc₂ (by linarith), ?_⟩
  intro c0 hc0 hc0le T hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hLpos : (0 : ℝ) < Real.log (T + 2) := Real.log_pos (by linarith)
  have hL1 : (1 : ℝ) ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hc : (0 : ℝ) < 2 * c0 * Real.log (T + 2) := by positivity
  -- first size condition: `2 c ≤ c₂ log(T+2)`, from `4 c₀ ≤ c₂`
  have hc2 : 2 * (2 * c0 * Real.log (T + 2)) ≤ c₂ * Real.log (T + 2) := by
    have h4 : 4 * c0 ≤ c₂ := le_trans hc0le (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_right h4 hLpos.le
    nlinarith [h]
  -- second size condition: `c ≤ cS log²(T+2)`, from `4 c₀ ≤ cS/2` and `log ≥ 1`
  have hLc : 2 * c0 * Real.log (T + 2) ≤ cS * (Real.log (T + 2)) ^ 2 := by
    have h4 : 4 * c0 ≤ cS / 2 := le_trans hc0le (min_le_right _ _)
    have h2c : 2 * c0 ≤ cS * Real.log (T + 2) := by
      have h2 : 2 * c0 ≤ cS / 4 := by linarith
      have h3 : cS / 4 ≤ cS * Real.log (T + 2) := by
        have h := mul_le_mul_of_nonneg_left hL1 hcS.le
        linarith
      linarith
    calc 2 * c0 * Real.log (T + 2)
        ≤ (cS * Real.log (T + 2)) * Real.log (T + 2) :=
          mul_le_mul_of_nonneg_right h2c hLpos.le
      _ = cS * (Real.log (T + 2)) ^ 2 := by ring
  have hsep := Phase237.stripSeparation236_of_sharpWidth_of_smallStrip
    (c₂ := c₂) (c0 := cS) (c := 2 * c0 * Real.log (T + 2)) (T := T)
    hW hcS hS hc hT0 hLc hc2
  -- `sigma199 (2 c₀ log(T+2)) T = 1 − c₀/log(T+2)`
  have hsigma : sigma199 (2 * c0 * Real.log (T + 2)) T
      = 1 - c0 / Real.log (T + 2) := by
    have hLne : Real.log (T + 2) ≠ 0 := ne_of_gt hLpos
    rw [sigma199, delta199]
    field_simp
  rwa [hsigma] at hsep

end

end ProofGen.Erdos479
