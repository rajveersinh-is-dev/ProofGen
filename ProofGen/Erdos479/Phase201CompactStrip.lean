module

public import ProofGen.Erdos479.Phase200SmallHeight
public import ProofGen.Erdos479.Phase181ZeroCount

/-!
# Phase 201: the compact strip `|Im s| ≤ 2`, `1/2 ≤ Re s ≤ 2`

## Outcome (tier C)

The target statement

`∃ m > 0, ∀ s, |Im s| ≤ 2 → 1/2 ≤ Re s → Re s ≤ 2 → ζ s ≠ 0`

is **not proved** in this file.  What is proved:

* `riemannZeta_ne_zero_of_one_le_re201`: `Re s ≥ 1` is zero-free (Mathlib).
* `riemannZeta_ne_zero_imaginary_axis201`: the imaginary axis is zero-free
  (Mathlib's classification of the zeros in `Re s ≤ 0`).
* `exists_riemannZeta₁_ne_zero_on_ball201`,
  `exists_riemannZeta_ne_zero_on_ball_one201`,
  `exists_norm_riemannZeta_mul_dist_ge201`: there is `r > 0` such that
  `ζ s ≠ 0` on the ball `‖s - 1‖ ≤ r`, with the quantitative form
  `‖ζ s‖ * ‖s - 1‖ ≥ 1/2` (the simple pole at `1`).
* `exists_riemannZeta_ne_zero_left_log_sq201`: the mirror on the left of the
  critical strip of Phase 200's zero-free region: for `|Im s| ≥ 1/2` and
  `Re s ≤ c/(log(|Im s|+2))²`, `ζ s ≠ 0` (from the functional-equation
  symmetry `ξ(1-s) = ξ(s)` and Phase 200).
* `exists_zero_re_ge201`, `exists_zero_re_le201`: confinement of the zeros
  at height `≥ 1/2` to the band
  `c/(log(|Im|+2))² ≤ Re s ≤ 1 - c/(log(|Im|+2))²`.
* `compactStripZeroFree201_iff_halfStrip201`: the target is equivalent to
  zero-freeness on `1/2 ≤ Re s < 1`, `|Im s| ≤ 2`;
  `compactStripZeroFree201_of_criticalStrip201` reduces it to the whole open
  critical strip at height `≤ 2`, and `criticalStripXi201_iff201` transfers
  that to `Ξ`.

## Why the compact strip is not closed here

Every available tool is either a zero-free *region* opening to the right of
`Re s = 1` (Phase 200, mirrored here), or an *upper* bound for `|ζ|`.  What
is missing is a positive lower bound for `|ζ|` (equivalently for `|Ξ|`) on
the compact set `{1/2 ≤ Re ≤ 1, |Im| ≤ 2}`:

* the Ξ product lower bounds of Phases 190/194 carry the distance factors
  `|z - ρ|/|ρ|` over the zeros `ρ` in the middle set, which vanish at `z = ρ`,
  so they cannot exclude a zero;
* the zero-free region only covers `Re ≥ 1 - c/(log(|Im|+2))²` (and its
  mirror), a thin band near `Re = 1` (resp. `Re = 0`);
* the ball around `1` proved here has a non-explicit radius: an explicit
  radius such as `1/4` would need an explicit bound for `ζ₀ = ζ - 1/(s-1)`
  on the ball, which the repository does not have;
* the strip part `1/2 ≤ Re ≤ 1` at height `|Im| ≤ 2` is zero-free in fact
  (the first zero is at height `≈ 14.13`), but proving that requires
  rigorous numerics (e.g. Turing's method), which the repository does not
  have.

Accordingly this file isolates the target as a `Prop`
(`CompactStripZeroFree201`) and reduces it exactly to zero-freeness of the
half-strip `1/2 ≤ Re < 1` at height `≤ 2`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter
open scoped Topology

noncomputable section

/-! ## 1. Zero-free regions that are free -/

/-- `ζ` does not vanish on `Re s ≥ 1` (Mathlib). -/
theorem riemannZeta_ne_zero_of_one_le_re201 {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

/-- `ζ` does not vanish on the imaginary axis.  For `Re s ≤ 0` the zeros of
`ζ` are exactly the trivial ones `-2, -4, …` (Mathlib), which are real, while
`I * y` has real part `0` and is not real. -/
theorem riemannZeta_ne_zero_imaginary_axis201 (y : ℝ) :
    riemannZeta (Complex.I * (y : ℂ)) ≠ 0 := by
  intro h
  have hre : (Complex.I * (y : ℂ)).re = 0 := by simp
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (le_of_eq hre)).mp h
  have h2 := congrArg Complex.re hn
  simp at h2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-! ## 2. The zero-free ball around `s = 1` -/

/-- There is `r > 0` with `ζ₁ s ≠ 0` on the ball `‖s - 1‖ < r`
(`ζ₁ = (s-1)ζ` completed at `1`, Mathlib's `riemannZeta₁`). -/
theorem exists_riemannZeta₁_ne_zero_on_ball201 :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℂ, dist s 1 < r → riemannZeta₁ s ≠ 0 :=
  Metric.eventually_nhds_iff.mp riemannZeta₁_ne_zero_of_near_one

/-- There is `r > 0` with `ζ s ≠ 0` on the closed ball `‖s - 1‖ ≤ r`. -/
theorem exists_riemannZeta_ne_zero_on_ball_one201 :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℂ, dist s 1 ≤ r → riemannZeta s ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := exists_riemannZeta₁_ne_zero_on_ball201
  refine ⟨r / 2, by positivity, fun s hs hz => ?_⟩
  rcases eq_or_ne s 1 with rfl | hne
  · exact riemannZeta_one_ne_zero hz
  · rw [riemannZeta_eq_inv_sub_mul hne] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact inv_ne_zero (sub_ne_zero.mpr hne) h
    · exact hball s (by linarith) h

/-- Quantitative form of the pole at `1`: on a small ball,
`‖ζ s‖ * ‖s - 1‖ ≥ 1/2`, i.e. `‖ζ s‖ ≥ 1/(2‖s - 1‖)`. -/
theorem exists_norm_riemannZeta_mul_dist_ge201 :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℂ, dist s 1 ≤ r → s ≠ 1 →
      (1 : ℝ) / 2 ≤ ‖riemannZeta s‖ * ‖s - 1‖ := by
  have hev : ∀ᶠ s in 𝓝 (1 : ℂ), ‖riemannZeta₁ s - 1‖ < 1 / 2 := by
    have hcont : ContinuousAt (fun s : ℂ => ‖riemannZeta₁ s - 1‖) 1 :=
      (continuous_norm.comp
        (differentiable_riemannZeta₁.continuous.sub continuous_const)).continuousAt
    have h0 : ‖riemannZeta₁ 1 - 1‖ = 0 := by simp
    obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousAt_iff.mp hcont) (1 / 2) (by norm_num)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun x hx => ?_⟩
    have h := hδ' hx
    simpa [h0] using h
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r / 2, by positivity, fun s hs hne => ?_⟩
  have hlt : dist s 1 < r := by linarith
  have hb' : ‖riemannZeta₁ s - 1‖ < 1 / 2 := hb hlt
  have hge : (1 : ℝ) / 2 ≤ ‖riemannZeta₁ s‖ := by
    have h := abs_norm_sub_norm_le (riemannZeta₁ s) (1 : ℂ)
    rw [norm_one] at h
    have := (abs_le.mp h).1
    linarith
  have heq : ‖riemannZeta s‖ * ‖s - 1‖ = ‖riemannZeta₁ s‖ := by
    rw [riemannZeta_eq_inv_sub_mul hne, norm_mul, norm_inv]
    have h0 : ‖s - 1‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact sub_ne_zero.mpr hne
    field_simp
  rwa [heq]

/-! ## 3. The left zero-free region (mirror of Phase 200) -/

/-- **Zero-free region on the left of the critical strip:** there is `c > 0`
with `ζ s ≠ 0` whenever `|Im s| ≥ 1/2` and `Re s ≤ c/(log(|Im s|+2))²`.

This is the mirror of Phase 200's right zero-free region
`Re s ≥ 1 - c/(log(|Im s|+2))²` under the functional-equation symmetry
`ξ(1-s) = ξ(s)`: inside the critical strip a zero `s` of `ζ` is a zero of
`Ξ`, hence so is `1 - s`, and `Re(1-s) = 1 - Re s`. -/
theorem exists_riemannZeta_ne_zero_left_log_sq201 :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 / 2 ≤ |s.im| →
      s.re ≤ c / (Real.log (|s.im| + 2)) ^ 2 → riemannZeta s ≠ 0 := by
  obtain ⟨c, hc0, hc⟩ := exists_riemannZeta_ne_zero_log_sq_small_height200
  refine ⟨c, hc0, fun s ht hre hz => ?_⟩
  rcases lt_or_ge s.re 1 with hlt | hge
  · have h1 : 0 < s.re := by
      refine lt_of_not_ge fun h => ?_
      obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h).mp hz
      have him : s.im = 0 := by rw [hn]; simp
      rw [him] at ht
      norm_num at ht
    have hxi : xi180 s = 0 := (xi180_eq_zero_iff h1 hlt).mpr hz
    have hxi' : xi180 (1 - s) = 0 := by rw [xi180_one_sub, hxi]
    have h1' : 0 < (1 - s).re := by simp; linarith
    have h2' : (1 - s).re < 1 := by simp; linarith
    have hz' : riemannZeta (1 - s) = 0 := (xi180_eq_zero_iff h1' h2').mp hxi'
    have ht' : 1 / 2 ≤ |(1 - s).im| := by simpa using ht
    have hreg : 1 - c / (Real.log (|(1 - s).im| + 2)) ^ 2 ≤ (1 - s).re := by
      have hlog : Real.log (|(1 - s).im| + 2) = Real.log (|s.im| + 2) := by
        have him : (1 - s).im = -s.im := by simp
        rw [him, abs_neg]
      have hre' : (1 - s).re = 1 - s.re := by simp
      rw [hlog, hre']
      linarith
    exact hc (1 - s) ht' hreg hz'
  · exact riemannZeta_ne_zero_of_one_le_re hge hz

/-! ## 4. Confinement of the zeros at height `≥ 1/2`

The two zero-free regions (Phase 200 and the left mirror) confine every zero
of height `≥ 1/2` to the band `c/(log(|Im|+2))² ≤ Re s ≤ 1 - c/(log(|Im|+2))²`
around the critical line. -/

/-- Zeros at height `≥ 1/2` satisfy `Re s ≥ c/(log(|Im s|+2))²`
(contrapositive of the left zero-free region). -/
theorem exists_zero_re_ge201 :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 ≤ |s.im| →
      c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re := by
  obtain ⟨c, hc0, hc⟩ := exists_riemannZeta_ne_zero_left_log_sq201
  refine ⟨c, hc0, fun s hz ht => ?_⟩
  by_contra h
  rw [not_le] at h
  exact hc s ht h.le hz

/-- Zeros at height `≥ 1/2` satisfy `Re s ≤ 1 - c/(log(|Im s|+2))²`
(contrapositive of Phase 200's zero-free region). -/
theorem exists_zero_re_le201 :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 ≤ |s.im| →
      s.re ≤ 1 - c / (Real.log (|s.im| + 2)) ^ 2 := by
  obtain ⟨c, hc0, hc⟩ := exists_riemannZeta_ne_zero_log_sq_small_height200
  refine ⟨c, hc0, fun s hz ht => ?_⟩
  by_contra h
  rw [not_le] at h
  exact hc s ht h.le hz

/-! ## 5. The compact strip target -/

/-- The compact-strip zero-freeness target (tier A statement, not proved). -/
def CompactStripZeroFree201 : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∀ s : ℂ, |s.im| ≤ 2 → 1 / 2 ≤ s.re → s.re ≤ 2 →
    riemannZeta s ≠ 0

/-- The target is equivalent to zero-freeness on the left half
`1/2 ≤ Re s < 1` of the critical strip at height `≤ 2` (the half-plane
`Re ≥ 1` is free in Mathlib). -/
theorem compactStripZeroFree201_iff_halfStrip201 :
    CompactStripZeroFree201 ↔
      ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → |s.im| ≤ 2 → riemannZeta s ≠ 0 := by
  constructor
  · rintro ⟨m, hm, h⟩ s h1 h2 ht
    exact h s ht h1 (by linarith)
  · intro h
    refine ⟨1, one_pos, fun s ht h1 h2 => ?_⟩
    rcases lt_or_ge s.re 1 with hlt | hge
    · exact h s h1 hlt ht
    · exact riemannZeta_ne_zero_of_one_le_re hge

/-- Zero-freeness of the whole open critical strip at height `≤ 2` suffices
for the compact-strip target. -/
theorem compactStripZeroFree201_of_criticalStrip201
    (h : ∀ s : ℂ, 0 < s.re → s.re < 1 → |s.im| ≤ 2 → riemannZeta s ≠ 0) :
    CompactStripZeroFree201 :=
  compactStripZeroFree201_iff_halfStrip201.mpr
    fun s h1 h2 ht => h s (by linarith) h2 ht

/-- In the critical strip, `Ξ` and `ζ` have the same zeros
(`riemannXi181_zero_iff`), so the critical-strip statement can equally be
phrased for `Ξ`. -/
theorem criticalStripXi201_iff201 :
    (∀ s : ℂ, 0 < s.re → s.re < 1 → |s.im| ≤ 2 → riemannXi181 s ≠ 0) ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → |s.im| ≤ 2 → riemannZeta s ≠ 0 := by
  constructor
  · intro h s h1 h2 ht hz
    exact h s h1 h2 ht ((riemannXi181_zero_iff h1 h2).mpr hz)
  · intro h s h1 h2 ht hz
    exact h s h1 h2 ht ((riemannXi181_zero_iff h1 h2).mp hz)

end

end ProofGen.Erdos479

