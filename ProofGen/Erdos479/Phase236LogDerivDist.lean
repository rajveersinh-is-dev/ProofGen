module

public import ProofGen.Erdos479.Phase235LogDeriv177
public import ProofGen.Erdos479.Phase182Isolation
public import ProofGen.Erdos479.Phase219LogPrincipal

/-!
# Phase 236: the Borel–Carathéodory assembly of `LogDerivBound177` with separation

## Goal

`LogDerivBoundDist235 r c A B` (`Phase235LogDeriv177.lean`) is `LogDerivBound177`'s
quantifiers plus the separation hypothesis `r/log(|Im s|+2) ≤ ‖s - ρ‖` for every zero
`ρ` of `ζ`.  This file proves

  `exists_logDerivBoundDist236 (r) (hr : 0 < r) :
     ∃ c A B, 0 < c ∧ 0 < B ∧ LogDerivBoundDist235 r c A B`,

i.e. the separation-aware log-derivative bound in `log²` form (`A = 2`).

## Route

Fix `s` in the strip, `L = log(|Im s| + 2) ≥ 1`, and the auxiliary point
`c₁ = 1 + δ + i·Im s` with `δ = max δ_min (Re s - 1)`, `δ_min = min(1/64, r/(64L))`.
The separation hypothesis makes the disc `ball c₁ R`, `R = min(1/4, r/(2L))`,
zero-free, and `s` lies in its quarter disc.  On that disc:

* upper bound for `log ‖ζ‖`: the Phase 235 polynomial strip bound
  `exists_norm_riemannZeta_le_ball235` on `1/2 ≤ Re ≤ 3/2`, the Phase 153
  right-half bounds `norm_riemannZeta_le_of_mem_one_le` / `norm_riemannZeta_le_of_one_lt_re`
  beyond `Re = 3/2`;
* lower bound at the centre: the 3-4-1 inequality
  `exists_riemannZeta_pow_four_lower_at_one_add235`, valid because `δ ≤ 1` and
  `|Im s| ≥ 2`.

Then `norm_logDeriv_le_of_zeroFree` (Phase 182) gives
`‖ζ'/ζ s‖ ≤ 8M/R` with `M = O(L)`, and `1/R ≤ 4 + 2L/r`, hence the `L²` bound.

## What else is proved here

* `exists_logDerivBound177_largeIm`: the `LogDerivBound177` quantifiers for
  `|Im s| ≥ 3`, with the separation discharged from the sharp width
  `exists_sharpWidth173_unconditional219` (a zero at height `≥ 2` is excluded
  from the strip at its own height; a zero of height `< 2` is at distance
  `≥ 1` from `s`).

## What remains (not done here)

* `not_logDerivBound177_of_exists_zero`: the conditional refutation of the
  distance-free statement from a zero in the critical strip (needs isolation of
  that zero, which the tree only has under `LocalZeroCountHyp182`).

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

/-! ## 1. Borel–Carathéodory on a normalized zero-free disc -/

/-- **BC step for `ζ'/ζ` on a zero-free disc.**  If `ζ` is differentiable and
zero-free on `ball c R`, `ζ c ≠ 0`, `log ‖ζ z‖ ≤ U` on that ball and
`V ≤ log ‖ζ c‖`, then for `s ∈ ball c (R/4)`,

  `‖ζ'/ζ s‖ ≤ 8·(U - V + 1)/R`.

Proof: apply `norm_logDeriv_le_of_zeroFree` to `g = ζ / ζ c` (which satisfies
`g c = 1`, is zero-free and has `log ‖g‖ ≤ U - V + 1`), and note that
`g'/g = ζ'/ζ`. -/
theorem norm_logDeriv_le_of_ball236 {c s : ℂ} {R U V : ℝ}
    (hR : 0 < R) (_hs1 : s ≠ 1)
    (hdiff : DifferentiableOn ℂ riemannZeta (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, riemannZeta z ≠ 0)
    (hc0 : riemannZeta c ≠ 0)
    (hU : ∀ z ∈ Metric.ball c R, Real.log ‖riemannZeta z‖ ≤ U)
    (hV : V ≤ Real.log ‖riemannZeta c‖)
    (hs : s ∈ Metric.ball c (R / 4)) :
    ‖logDeriv riemannZeta s‖ ≤ 8 * (U - V + 1) / R := by
  have hcmem : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hsR : s ∈ Metric.ball c R :=
    Metric.ball_subset_ball (by linarith : R / 4 ≤ R) hs
  have hζs : riemannZeta s ≠ 0 := hne s hsR
  -- the pointwise bound at the centre forces `0 ≤ U - V`
  have hUV : (0 : ℝ) ≤ U - V := by
    have h1 : Real.log ‖riemannZeta c‖ ≤ U := hU c hcmem
    linarith
  have hM : (0 : ℝ) < U - V + 1 := by linarith
  have hg : DifferentiableOn ℂ (fun z => riemannZeta z / riemannZeta c)
      (Metric.ball c R) := hdiff.div_const _
  have hg_ne : ∀ z ∈ Metric.ball c R, riemannZeta z / riemannZeta c ≠ 0 :=
    fun z hz => div_ne_zero (hne z hz) hc0
  have hg_c : riemannZeta c / riemannZeta c = 1 := div_self hc0
  have hg_bound : ∀ z ∈ Metric.ball c R,
      Real.log ‖riemannZeta z / riemannZeta c‖ ≤ U - V + 1 := by
    intro z hz
    have hz0 : riemannZeta z ≠ 0 := hne z hz
    have h1 : Real.log ‖riemannZeta z / riemannZeta c‖
        = Real.log ‖riemannZeta z‖ - Real.log ‖riemannZeta c‖ := by
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr hc0)]
    have h2 : Real.log ‖riemannZeta z‖ ≤ U := hU z hz
    have h3 : Real.log ‖riemannZeta c‖ ≥ V := hV
    rw [h1]
    linarith
  have hmain := norm_logDeriv_le_of_zeroFree hR hM hg hg_ne hg_c hg_bound s hs
  have hlog : logDeriv (fun z => riemannZeta z / riemannZeta c) s
      = logDeriv riemannZeta s := by
    have hd : deriv (fun z : ℂ => riemannZeta z / riemannZeta c) s
        = deriv riemannZeta s / riemannZeta c := by
      exact (((differentiableAt_riemannZeta _hs1).hasDerivAt).div_const (riemannZeta c)).deriv
    rw [logDeriv_apply, logDeriv_apply, hd]
    field_simp
  rwa [hlog] at hmain

/-! ## 2. The existential `LogDerivBoundDist235` -/

/-- **Separation-aware log-derivative bound.**  For every `r > 0` there are
`c > 0`, `A`, `B > 0` with `LogDerivBoundDist235 r c A B` (in fact `A = 2`).

The proof is the Borel–Carathéodory assembly described in the file header: the
disc of radius `R = min(1/4, r/(2L))` around `c₁ = 1 + δ + i·Im s` is zero-free
by separation, `log ‖ζ‖` is `O(L)` there and `log ‖ζ c₁‖` is `-O(L)` by 3-4-1. -/
theorem exists_logDerivBoundDist236 (r : ℝ) (hr : 0 < r) :
    ∃ c A B : ℝ, 0 < c ∧ 0 < B ∧ LogDerivBoundDist235 r c A B := by
  obtain ⟨Cup, hCup, hUp⟩ := exists_norm_riemannZeta_le_ball235
  obtain ⟨Clo, hClo, hLo⟩ := exists_riemannZeta_pow_four_lower_at_one_add235
  -- strip parameter
  set c : ℝ := min (r / 64) (1 / 64) with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]; exact lt_min (by positivity) (by norm_num)
  have hcr : c ≤ r / 64 := by rw [hcdef]; exact min_le_left _ _
  have hc1 : c ≤ 1 / 64 := by rw [hcdef]; exact min_le_right _ _
  -- the big constant
  set K : ℝ := max (Real.log Cup) 0 + |Real.log Clo| + |Real.log r| + 100 with hKdef
  have hKpos : 0 < K := by
    have h1 : (0 : ℝ) ≤ max (Real.log Cup) 0 := le_max_right _ _
    have h2 : (0 : ℝ) ≤ |Real.log Clo| := abs_nonneg _
    have h3 : (0 : ℝ) ≤ |Real.log r| := abs_nonneg _
    rw [hKdef]; linarith
  set B : ℝ := 16 * K * (4 + 2 / r) with hBdef
  have hBpos : 0 < B := by
    rw [hBdef]
    have h4 : (0 : ℝ) < 4 + 2 / r := by positivity
    positivity
  refine ⟨c, 2, B, hcpos, hBpos, ?_⟩
  intro s hT hs1 hσlo hσhi hζs hsep
  set T : ℝ := s.im with hTdef
  set L : ℝ := Real.log (|T| + 2) with hLdef
  have hT2 : 2 ≤ |T| := hT
  have hL1 : 1 ≤ L := one_le_log_abs_add_two235 hT2
  have hLpos : 0 < L := by linarith
  have hT1 : 1 ≤ |T| := by linarith
  -- parameters of the auxiliary point and of the disc
  set δmin : ℝ := min (1 / 64) (r / (64 * L)) with hδmindef
  have hδminpos : 0 < δmin := by
    rw [hδmindef]; exact lt_min (by norm_num) (by positivity)
  have hδmin1 : δmin ≤ 1 / 64 := by rw [hδmindef]; exact min_le_left _ _
  have hδminr : δmin ≤ r / (64 * L) := by rw [hδmindef]; exact min_le_right _ _
  set δ : ℝ := max δmin (s.re - 1) with hδdef
  have hδpos : 0 < δ := lt_of_lt_of_le hδminpos (le_max_left _ _)
  have hδs : s.re - 1 ≤ δ := le_max_right _ _
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    apply max_le
    · linarith
    · linarith
  set c1 : ℂ := ((1 + δ : ℝ) : ℂ) + Complex.I * (T : ℂ) with hc1def
  have hc1re : c1.re = 1 + δ := by rw [hc1def]; simp
  have hc1im : c1.im = T := by rw [hc1def]; simp
  set R : ℝ := min (1 / 4) (r / (2 * L)) with hRdef
  have hRpos : 0 < R := by
    rw [hRdef]; exact lt_min (by norm_num) (by positivity)
  have hR4 : R ≤ 1 / 4 := by rw [hRdef]; exact min_le_left _ _
  have hRr : R ≤ r / (2 * L) := by rw [hRdef]; exact min_le_right _ _
  -- distance from `s` to the auxiliary point
  have hsub : s - c1 = ((s.re - 1 - δ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re, hc1re, Complex.ofReal_re]; ring
    · rw [Complex.sub_im, hc1im, Complex.ofReal_im]; simp [hTdef]
  have hdist_abs : ‖s - c1‖ = |s.re - 1 - δ| := by
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have hdist_hi : s.re - 1 - δ ≤ 0 := by linarith
  have hdist_lo : -(δmin + c / L) ≤ s.re - 1 - δ := by
    have hcL : (0 : ℝ) ≤ c / L := div_nonneg hcpos.le hLpos.le
    rcases le_or_gt (s.re - 1) δmin with hle | hlt
    · have hδeq : δ = δmin := by rw [hδdef]; exact max_eq_left hle
      rw [hδeq]
      have h1 : -(c / L) ≤ s.re - 1 := by linarith
      have h2 : -c / L = -(c / L) := by ring
      linarith
    · have hδeq : δ = s.re - 1 := by rw [hδdef]; exact max_eq_right hlt.le
      rw [hδeq]
      linarith
  have hdist_le : ‖s - c1‖ ≤ δmin + c / L := by
    rw [hdist_abs, abs_of_nonpos hdist_hi]
    linarith
  have hcLr : c / L ≤ r / (64 * L) := by
    have h1 : c / L ≤ (r / 64) / L := div_le_div_of_nonneg_right hcr hLpos.le
    have h2 : (r / 64) / L = r / (64 * L) := by ring
    linarith
  have hd_r : ‖s - c1‖ ≤ r / (32 * L) := by
    have h1 : δmin + c / L ≤ r / (64 * L) + r / (64 * L) := by linarith
    have h2 : r / (64 * L) + r / (64 * L) = r / (32 * L) := by ring
    linarith
  have hd_32 : ‖s - c1‖ ≤ 1 / 32 := by
    have h2 : c / L ≤ 1 / 64 := by
      have h3 : c / L ≤ (1 / 64) / L := div_le_div_of_nonneg_right hc1 hLpos.le
      have h4 : (1 / 64 : ℝ) / L ≤ 1 / 64 := by
        rw [div_le_iff₀ hLpos]; nlinarith
      linarith
    have h1 : δmin + c / L ≤ 1 / 64 + 1 / 64 := by linarith
    linarith
  -- `s` lies in the quarter disc
  have hsball : s ∈ Metric.ball c1 (R / 4) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h4 : 4 * ‖s - c1‖ < R := by
      rw [hRdef]
      apply lt_min
      · linarith [hd_32]
      · have h4m : 4 * (r / (32 * L)) = r / (8 * L) := by ring
        have hlt : r / (8 * L) < r / (2 * L) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h1 : 4 * ‖s - c1‖ ≤ 4 * (r / (32 * L)) := by linarith [hd_r]
        linarith
    linarith
  -- geometric bounds on the disc
  have hz_aux : ∀ z ∈ Metric.ball c1 R, ‖z - c1‖ < R ∧
      3 / 4 ≤ z.re ∧ z.re ≤ 9 / 4 ∧ 7 / 4 ≤ |z.im| ∧ |z.im| ≤ |T| + R := by
    intro z hz
    have hzR : ‖z - c1‖ < R := by
      have h := hz
      rw [Metric.mem_ball, dist_eq_norm] at h
      exact h
    have hre_abs : |z.re - c1.re| ≤ ‖z - c1‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - c1)
    have him_abs : |z.im - c1.im| ≤ ‖z - c1‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - c1)
    have hre1 : 3 / 4 ≤ z.re := by
      have h1 := (abs_le.mp hre_abs).1
      rw [hc1re] at h1
      linarith [hR4]
    have hre2 : z.re ≤ 9 / 4 := by
      have h1 := (abs_le.mp hre_abs).2
      rw [hc1re] at h1
      linarith [hR4, hδ1]
    have him1 : 7 / 4 ≤ |z.im| := by
      have h1 : |T| ≤ |z.im| + ‖z - c1‖ := by
        calc |T| = |c1.im| := by rw [hc1im]
          _ = |z.im + (c1.im - z.im)| := by
              congr 1
              ring
          _ ≤ |z.im| + |c1.im - z.im| := abs_add_le _ _
          _ = |z.im| + |z.im - c1.im| := by rw [abs_sub_comm]
          _ ≤ |z.im| + ‖z - c1‖ := by linarith [him_abs]
      linarith [hT2, hR4]
    have him2 : |z.im| ≤ |T| + R := by
      have h1 : |z.im| ≤ |T| + ‖z - c1‖ := by
        calc |z.im| = |T + (z.im - T)| := by
              congr 1
              ring
          _ ≤ |T| + |z.im - T| := abs_add_le _ _
          _ = |T| + |z.im - c1.im| := by rw [hc1im]
          _ ≤ |T| + ‖z - c1‖ := by linarith [him_abs]
      linarith [hzR.le]
    exact ⟨hzR, hre1, hre2, him1, him2⟩
  -- differentiability and zero-freeness on the disc
  have hne1 : ∀ z ∈ Metric.ball c1 R, z ≠ 1 := by
    intro z hz h
    have h2 := (hz_aux z hz).2.2.2.1
    rw [h] at h2
    simp at h2
    linarith
  have hdiff : DifferentiableOn ℂ riemannZeta (Metric.ball c1 R) := fun z hz =>
    (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hne : ∀ z ∈ Metric.ball c1 R, riemannZeta z ≠ 0 := by
    intro z hz hz0
    have hzR : ‖c1 - z‖ < R := by
      have h := (hz_aux z hz).1
      rwa [norm_sub_rev] at h
    have hsepz : r / L ≤ ‖s - z‖ := hsep z hz0
    have htri : ‖s - z‖ ≤ ‖s - c1‖ + ‖c1 - z‖ := by
      calc ‖s - z‖ = ‖(s - c1) + (c1 - z)‖ := by ring_nf
        _ ≤ ‖s - c1‖ + ‖c1 - z‖ := norm_add_le _ _
    have hlt : ‖s - z‖ < r / L := by
      have h5 : r / (32 * L) + r / (2 * L) < r / L := by
        have h6 : r / (32 * L) + r / (2 * L) = 17 * r / (32 * L) := by ring
        rw [h6, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith [hd_r, hzR.le, hRr]
    linarith
  -- upper bound for `log ‖ζ‖` on the disc
  set U : ℝ := max (Real.log Cup) 0 + 6 * (L + 1) + 10 with hUdef
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog_le : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.log x ≤ max 0 (Real.log y) := by
    intro x y hx0 hxy
    rcases eq_or_lt_of_le hx0 with h | h
    · rw [← h, Real.log_zero]
      exact le_max_left _ _
    · exact (Real.log_le_log h hxy).trans (le_max_right _ _)
  have hUbound : ∀ z ∈ Metric.ball c1 R, Real.log ‖riemannZeta z‖ ≤ U := by
    intro z hz
    obtain ⟨hzR, hre1, hre2, him1, him2⟩ := hz_aux z hz
    have him1' : 1 ≤ |z.im| := by linarith
    have hzT : ‖z‖ + 2 ≤ 2 * (|T| + 2) := by
      have h1 : ‖z‖ ≤ ‖c1‖ + R := by
        calc ‖z‖ = ‖c1 + (z - c1)‖ := by ring_nf
          _ ≤ ‖c1‖ + ‖z - c1‖ := norm_add_le _ _
          _ ≤ ‖c1‖ + R := by linarith [hzR.le]
      have h2 : ‖c1‖ ≤ |T| + 2 := by
        have h3 : ‖c1‖ ≤ ‖((1 + δ : ℝ) : ℂ)‖ + ‖Complex.I * (T : ℂ)‖ := by
          rw [hc1def]
          exact norm_add_le _ _
        have h4 : ‖((1 + δ : ℝ) : ℂ)‖ = 1 + δ := by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith : (0 : ℝ) < 1 + δ)]
        have h5 : ‖Complex.I * (T : ℂ)‖ = |T| := by
          rw [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
        rw [h4, h5] at h3
        linarith
      linarith [hR4]
    have hlogz : Real.log (‖z‖ + 2) ≤ L + 1 := by
      have h1 : Real.log (‖z‖ + 2) ≤ Real.log (2 * (|T| + 2)) :=
        Real.log_le_log (by positivity) hzT
      rw [Real.log_mul (by norm_num) (by linarith [abs_nonneg T]), ← hLdef] at h1
      linarith
    have hlogim : Real.log (|z.im| + 2) ≤ L + 1 := by
      have h5 : |z.im| + 2 ≤ 2 * (|T| + 2) := by linarith [abs_nonneg T]
      have h1 : Real.log (|z.im| + 2) ≤ Real.log (2 * (|T| + 2)) :=
        Real.log_le_log (by positivity) h5
      rw [Real.log_mul (by norm_num) (by linarith [abs_nonneg T]), ← hLdef] at h1
      linarith
    rcases le_or_gt z.re (3 / 2) with h32 | h32
    · have hp := hUp z (by linarith) h32 him1'
      have hlog : Real.log ‖riemannZeta z‖
          ≤ max 0 (Real.log (Cup * (‖z‖ + 2) ^ 6)) :=
        hlog_le (norm_nonneg _) hp
      have h2 : max 0 (Real.log (Cup * (‖z‖ + 2) ^ 6)) ≤ U := by
        rw [Real.log_mul hCup.ne' (by positivity), Real.log_pow]
        push_cast
        rw [max_le_iff, hUdef]
        constructor
        · linarith [le_max_right (Real.log Cup) 0]
        · linarith [le_max_left (Real.log Cup) 0, hlogz]
      linarith
    · have h1 : 1 ≤ z.re := by linarith
      rcases le_or_gt z.re 2 with h2 | h2
      · have hp := norm_riemannZeta_le_of_mem_one_le h1 h2 him1'
        have hlog : Real.log ‖riemannZeta z‖
            ≤ max 0 (Real.log (8 + Real.log (|z.im| + 2))) :=
          hlog_le (norm_nonneg _) hp
        have h2' : max 0 (Real.log (8 + Real.log (|z.im| + 2))) ≤ U := by
          have h3 : Real.log (8 + Real.log (|z.im| + 2)) ≤ L + 9 := by
            have hpos : (0 : ℝ) < 8 + Real.log (|z.im| + 2) := by
              have h0 : (0 : ℝ) < Real.log (|z.im| + 2) :=
                Real.log_pos (by linarith [abs_nonneg z.im])
              linarith
            have h4 : Real.log (8 + Real.log (|z.im| + 2)) ≤ Real.log (L + 9) := by
              apply Real.log_le_log hpos
              linarith [hlogim]
            have h5 : Real.log (L + 9) ≤ L + 9 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 9 by linarith)
              linarith
            linarith
          have h6 : (0 : ℝ) ≤ L + 9 := by linarith
          have h7 : L + 9 ≤ U := by
            rw [hUdef]
            linarith [le_max_right (Real.log Cup) 0]
          rw [max_le_iff]
          exact ⟨h6.trans h7, h3.trans h7⟩
        linarith
      · have hp := norm_riemannZeta_le_of_one_lt_re (s := z) (by linarith)
        have hlog : Real.log ‖riemannZeta z‖
            ≤ max 0 (Real.log (1 + 1 / (z.re - 1))) :=
          hlog_le (norm_nonneg _) hp
        have h2' : max 0 (Real.log (1 + 1 / (z.re - 1))) ≤ U := by
          have h3 : 1 + 1 / (z.re - 1) ≤ 2 := by
            have h5 : 1 ≤ z.re - 1 := by linarith
            have h6 : 1 / (z.re - 1) ≤ 1 := by
              rw [div_le_one (by linarith)]
              exact h5
            linarith
          have h4 : Real.log (1 + 1 / (z.re - 1)) ≤ 1 := by
            have h5 : Real.log (1 + 1 / (z.re - 1)) ≤ Real.log 2 :=
              Real.log_le_log (by positivity) h3
            linarith [hlog2]
          have h5 : (1 : ℝ) ≤ U := by
            rw [hUdef]
            linarith [le_max_right (Real.log Cup) 0]
          rw [max_le_iff]
          exact ⟨by linarith, by linarith⟩
        linarith
  -- lower bound at the centre
  have hlow : Clo * δ ^ 3 / (10 + L) ≤ ‖riemannZeta c1‖ ^ 4 := by
    have h := hLo δ T hδpos hδ1 hT2
    rw [← hLdef, ← hc1def] at h
    exact h
  have hc10 : riemannZeta c1 ≠ 0 := by
    intro h0
    rw [h0] at hlow
    norm_num at hlow
    have hpos : (0 : ℝ) < Clo * δ ^ 3 / (10 + L) := by positivity
    linarith
  set V : ℝ := (1 / 4) * Real.log (Clo * δmin ^ 3 / (10 + L)) with hVdef
  have hVbound : V ≤ Real.log ‖riemannZeta c1‖ := by
    have h1 : Clo * δmin ^ 3 / (10 + L) ≤ Clo * δ ^ 3 / (10 + L) := by
      apply div_le_div_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ 10 + L)
      have h2 : δmin ^ 3 ≤ δ ^ 3 :=
        pow_le_pow_left₀ hδminpos.le (le_max_left δmin (s.re - 1)) 3
      exact mul_le_mul_of_nonneg_left h2 hClo.le
    have h3 : (0 : ℝ) < Clo * δmin ^ 3 / (10 + L) := by positivity
    have h4 : Real.log (Clo * δmin ^ 3 / (10 + L)) ≤ Real.log (‖riemannZeta c1‖ ^ 4) :=
      Real.log_le_log h3 (h1.trans hlow)
    rw [Real.log_pow] at h4
    push_cast at h4
    rw [hVdef]
    linarith
  -- the BC conclusion
  have hmain := norm_logDeriv_le_of_ball236 hRpos hs1 hdiff hne hc10 hUbound hVbound hsball
  -- `M = U - V + 1` is `O(L)`
  have hlog64 : Real.log 64 ≤ 63 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 by norm_num)
    linarith
  have hlogDL : Real.log (10 + L) ≤ L + 10 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 + L by linarith)
    linarith
  have hlogdelta : -Real.log δmin ≤ 63 + L + |Real.log r| := by
    have hinv : -Real.log δmin = Real.log δmin⁻¹ := (Real.log_inv δmin).symm
    rw [hinv]
    rcases le_total (1 / 64 : ℝ) (r / (64 * L)) with h | h
    · have hδeq : δmin = 1 / 64 := by rw [hδmindef]; exact min_eq_left h
      rw [hδeq]
      have h64 : (1 / 64 : ℝ)⁻¹ = 64 := by norm_num
      rw [h64]
      linarith [abs_nonneg (Real.log r), hL1]
    · have hδeq : δmin = r / (64 * L) := by rw [hδmindef]; exact min_eq_right h
      rw [hδeq]
      have h6 : (r / (64 * L))⁻¹ = 64 * L / r := by rw [inv_div]
      rw [h6, Real.log_div (by positivity : (0 : ℝ) < 64 * L).ne' hr.ne',
        Real.log_mul (by norm_num) hLpos.ne']
      have h7 : -Real.log r ≤ |Real.log r| := neg_le_abs _
      have h8 : Real.log L ≤ L := by
        have := Real.log_le_sub_one_of_pos hLpos
        linarith
      linarith
  have hVexp : -V ≤ (1 / 4) *
      (|Real.log Clo| + 3 * (63 + L + |Real.log r|) + (L + 10)) := by
    have h1 : V = (1 / 4) * (Real.log Clo + 3 * Real.log δmin - Real.log (10 + L)) := by
      rw [hVdef]
      have h2 : Clo * δmin ^ 3 / (10 + L) = Clo * δmin ^ 3 * (10 + L)⁻¹ := by ring
      rw [h2, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
      push_cast
      ring
    have h2 : -Real.log Clo ≤ |Real.log Clo| := neg_le_abs _
    rw [h1]
    nlinarith [h2, hlogdelta, hlogDL]
  have hW : U - V + 1 ≤ K * (L + 1) := by
    rw [hUdef, hKdef]
    nlinarith [hVexp, le_max_left (Real.log Cup) 0, le_max_right (Real.log Cup) 0,
      abs_nonneg (Real.log Clo), abs_nonneg (Real.log r), hL1]
  have hRinv : 1 / R ≤ 4 + 2 * L / r := by
    rcases le_total (1 / 4 : ℝ) (r / (2 * L)) with h | h
    · have hR : R = 1 / 4 := by rw [hRdef]; exact min_eq_left h
      rw [hR]
      have h0 : (0 : ℝ) ≤ 2 * L / r := by positivity
      have hone : (1 : ℝ) / (1 / 4) = 4 := by norm_num
      rw [hone]
      linarith
    · have hR : R = r / (2 * L) := by rw [hRdef]; exact min_eq_right h
      rw [hR, one_div, inv_div]
      linarith [show (0 : ℝ) ≤ 2 * L / r by positivity]
  -- final numerical assembly
  have hkey : 8 * (U - V + 1) / R ≤ B * L ^ 2 := by
    rw [hBdef]
    have h5 : (0 : ℝ) ≤ 8 * (K * (L + 1)) := by positivity
    have h6 : (0 : ℝ) ≤ 1 / R := by positivity
    have step1 : 8 * (U - V + 1) / R = 8 * (U - V + 1) * (1 / R) := by ring
    rw [step1]
    have step2 : 8 * (U - V + 1) * (1 / R) ≤ 8 * (K * (L + 1)) * (4 + 2 * L / r) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hW (by norm_num)
      · exact hRinv
      · exact h6
      · exact h5
    have step3 : 8 * (K * (L + 1)) * (4 + 2 * L / r)
        ≤ 16 * K * (4 + 2 / r) * L ^ 2 := by
      have h6' : L + 1 ≤ 2 * L := by linarith
      have h7 : 4 + 2 * L / r ≤ (4 + 2 / r) * L := by
        have h8 : (4 + 2 / r) * L = 4 * L + 2 * L / r := by ring
        rw [h8]
        linarith
      have hstep : (L + 1) * (4 + 2 * L / r) ≤ (2 * L) * ((4 + 2 / r) * L) :=
        mul_le_mul h6' h7 (by positivity) (by positivity)
      have h8 : 8 * (K * (L + 1)) * (4 + 2 * L / r)
          = 8 * K * ((L + 1) * (4 + 2 * L / r)) := by ring
      rw [h8]
      have h9 : 8 * K * ((2 * L) * ((4 + 2 / r) * L))
          = 16 * K * (4 + 2 / r) * L ^ 2 := by ring
      rw [← h9]
      exact mul_le_mul_of_nonneg_left hstep (by linarith [hKpos] : (0 : ℝ) ≤ 8 * K)
    exact step2.trans step3
  -- the goal's exponent `A = 2` is a *real* exponent (`Real.rpow`); rewrite it to `^ 2`
  rw [Real.rpow_two]
  exact hmain.trans hkey

/-! ## 3. Discharging the separation from the sharp zero-free width -/

/-- **`LogDerivBound177` for `|Im s| ≥ 3`.**  The separation hypothesis of
`LogDerivBoundDist235` is discharged from the unconditional sharp width
`exists_sharpWidth173_unconditional219`: a zero `ρ` with `|Im ρ| ≥ 2` satisfies
`Re ρ < 1 - c₂/log(|Im ρ|+2)`, and a zero with `|Im ρ| < 2` is at distance
`≥ 1` from `s` (where `|Im s| ≥ 3`), so in both cases `r/log(|Im s|+2)` is below
the distance for a suitable constant `r > 0`.  The statement is the
`LogDerivBound177` quantifiers restricted to `3 ≤ |Im s|` (the restriction is
what the sharp width controls: below `|Im| = 2` zeros may sit on the strip). -/
theorem exists_logDerivBound177_largeIm :
    ∃ c A B : ℝ, 0 < c ∧ 0 < B ∧
      ∀ s : ℂ, 3 ≤ |s.im| → s ≠ 1 →
        1 - c / Real.log (|s.im| + 2) ≤ s.re → s.re ≤ 2 →
        riemannZeta s ≠ 0 →
        ‖deriv riemannZeta s / riemannZeta s‖
          ≤ B * (Real.log (|s.im| + 2)) ^ A := by
  obtain ⟨c2, hc2pos, hSW⟩ := exists_sharpWidth173_unconditional219
  -- normalise the width constant: `c2' = min c2 1 ≤ 1`
  set c2' : ℝ := min c2 1 with hc2'def
  have hc2'pos : 0 < c2' := lt_min hc2pos (by norm_num)
  have hc2'le1 : c2' ≤ 1 := min_le_right _ _
  have hc2'le : c2' ≤ c2 := min_le_left _ _
  -- separation radius `r = c2'/2`
  set r : ℝ := c2' / 2 with hrdef
  have hrpos : 0 < r := by rw [hrdef]; linarith
  obtain ⟨c, A, B, hcpos, hBpos, hbound⟩ := exists_logDerivBoundDist236 r hrpos
  -- shrink the strip width so that `c' ≤ c2'/4`
  set c' : ℝ := min c (c2' / 4) with hc'def
  have hc'pos : 0 < c' := lt_min hcpos (by linarith)
  have hc'le : c' ≤ c := min_le_left _ _
  have hc'c2 : c' ≤ c2' / 4 := min_le_right _ _
  refine ⟨c', A, B, hc'pos, hBpos, ?_⟩
  intro s hT hs1 hσlo hσhi hζs
  have hstrip : 1 - c / Real.log (|s.im| + 2) ≤ s.re := by
    have hL : 0 < Real.log (|s.im| + 2) := by
      have h := one_le_log_abs_add_two235 (by linarith : (2 : ℝ) ≤ |s.im|)
      linarith
    have hcle : c' / Real.log (|s.im| + 2) ≤ c / Real.log (|s.im| + 2) :=
      div_le_div_of_nonneg_right hc'le hL.le
    linarith
  apply hbound s (by linarith) hs1 hstrip hσhi hζs
  -- separation of `s` from every zero `ρ`
  intro ρ hρ
  set L : ℝ := Real.log (|s.im| + 2) with hLdef
  have hL1 : 1 ≤ L := one_le_log_abs_add_two235 (by linarith)
  have hLpos : 0 < L := by linarith
  by_cases hρ2 : |ρ.im| < 2
  · -- small height: distance at least `1 ≥ r/L`
    have h1 : (1 : ℝ) ≤ ‖s - ρ‖ := by
      have h2 : |s.im| - |ρ.im| ≤ |s.im - ρ.im| := by
        have h := abs_add_le (s.im - ρ.im) ρ.im
        have h' : (s.im - ρ.im) + ρ.im = s.im := by ring
        rw [h'] at h
        linarith
      have h3 : |s.im - ρ.im| ≤ ‖s - ρ‖ := by
        have h := Complex.abs_im_le_norm (s - ρ)
        rwa [Complex.sub_im] at h
      have h4 : 3 - |ρ.im| ≤ |s.im| - |ρ.im| := by linarith [abs_nonneg s.im]
      linarith
    have h2 : r / L ≤ 1 := by
      rw [div_le_one hLpos]
      have hr1 : r ≤ 1 / 2 := by rw [hrdef]; linarith
      linarith
    linarith
  · -- a genuine zero with `|Im ρ| ≥ 2`
    have hρ2' : 2 ≤ |ρ.im| := le_of_not_gt hρ2
    have hlogρ_pos : 0 < Real.log (|ρ.im| + 2) := by
      have h := one_le_log_abs_add_two235 hρ2'
      linarith
    -- the sharp width excludes `ρ` from the strip at its own height
    have hρre : ρ.re < 1 - c2 / Real.log (|ρ.im| + 2) := by
      by_contra hcon
      exact hSW.2 ρ hρ2' (le_of_not_gt hcon) hρ
    by_contra hcon
    have hnear : ‖s - ρ‖ < r / L := lt_of_not_ge hcon
    -- `|Im ρ|` is close to `|Im s|`
    have himρ : |ρ.im| + 2 ≤ (|s.im| + 2) + r / L := by
      have h1 : |ρ.im| ≤ |s.im| + ‖s - ρ‖ := by
        calc |ρ.im| = |s.im + (ρ.im - s.im)| := by congr 1; ring
          _ ≤ |s.im| + |ρ.im - s.im| := abs_add_le _ _
          _ = |s.im| + |s.im - ρ.im| := by rw [abs_sub_comm]
          _ ≤ |s.im| + ‖s - ρ‖ := by
              have h := Complex.abs_im_le_norm (s - ρ)
              rw [Complex.sub_im] at h
              linarith
      linarith
    -- hence `log(|Im ρ|+2) ≤ L + 1/10`
    have hlogρ : Real.log (|ρ.im| + 2) ≤ L + 1 / 10 := by
      have hM : (5 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
      have h1 : Real.log (|ρ.im| + 2) ≤ Real.log ((|s.im| + 2) + r / L) :=
        Real.log_le_log (by linarith [abs_nonneg ρ.im]) himρ
      have h2 : Real.log ((|s.im| + 2) + r / L) ≤ L + 1 / 10 := by
        have hr1 : r ≤ 1 / 2 := by rw [hrdef]; linarith
        have hx : r / L ≤ 1 / 2 := by
          rw [div_le_iff₀ hLpos]
          nlinarith
        have hstep1 : (|s.im| + 2) + r / L ≤ (|s.im| + 2) * (1 + 1 / 10) := by
          nlinarith
        have hstep2 : Real.log ((|s.im| + 2) * (1 + 1 / 10)) ≤ L + 1 / 10 := by
          rw [Real.log_mul (by linarith [abs_nonneg s.im]) (by norm_num), hLdef]
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 10 by norm_num)
          linarith
        exact (Real.log_le_log (by linarith [abs_nonneg s.im]) hstep1).trans hstep2
      linarith
    -- the real-part gap dominates: `r/L ≤ Re s - Re ρ`
    have hrediff : r / L ≤ s.re - ρ.re := by
      have h1 : c2 / (L + 1 / 10) ≤ c2 / Real.log (|ρ.im| + 2) :=
        div_le_div_of_nonneg_left hc2pos.le hlogρ_pos hlogρ
      have h2 : c' / L ≤ c2' / (4 * L) := by
        have h := div_le_div_of_nonneg_right hc'c2 hLpos.le
        have h3 : c2' / 4 / L = c2' / (4 * L) := by ring
        linarith
      have h3 : s.re - ρ.re > c2 / (L + 1 / 10) - c2' / (4 * L) := by
        linarith
      have h4 : c2 / (2 * L) ≤ c2 / (L + 1 / 10) - c2 / (4 * L) := by
        field_simp
        nlinarith
      have h5 : c2' / (4 * L) ≤ c2 / (4 * L) :=
        div_le_div_of_nonneg_right hc2'le (by positivity)
      have h6 : r / L ≤ c2 / (2 * L) := by
        rw [hrdef]
        have h : c2' / 2 / L = c2' / (2 * L) := by ring
        rw [h]
        exact div_le_div_of_nonneg_right hc2'le (by positivity)
      linarith
    have hdist : r / L ≤ ‖s - ρ‖ := by
      have h := Complex.abs_re_le_norm (s - ρ)
      rw [Complex.sub_re] at h
      have h' : s.re - ρ.re ≤ ‖s - ρ‖ := (abs_le.mp h).2
      linarith
    linarith

end

end ProofGen.Erdos479
