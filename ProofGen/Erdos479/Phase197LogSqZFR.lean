module

public import ProofGen.Erdos479.Phase196PrincipalPart
public import ProofGen.Erdos479.Phase177SharpWidth

/-!
# Phase 197: unconditional zero-free region of width `c/(log T)^2`

## What is proved

* `exists_neg_logDeriv_zeta_two_mul_le197`: the third 3-4-1 slot is `O(log²)`:
  there is `C ≥ 0` with `Re(-ζ'/ζ)(σ+2it) ≤ C·(log(|t|+2))²` for
  `1 < σ ≤ 3/2` and `|t| ≥ 2`.
* `exists_riemannZeta_ne_zero_log_sq197` (headline, tier A): there is `c > 0`
  with `ζ s ≠ 0` whenever `|Im s| ≥ 2` and
  `Re s ≥ 1 - c/(log(|Im s|+2))²`.

## The proof

**Third slot.** At `s = σ+2it` (`Re s > 1`, hence `ζ s ≠ 0`), Phase 195's
principal form gives
`ζ'/ζ s = a + Σ_ρ w(ρ)(1/(s-ρ)+1/ρ) - 1/s - 1/(s-1) - ψ(s/2)/2 + (log π)/2`.
Every zero summand has nonnegative real part (`0 < Re ρ < 1 < Re s`, Phase 196's
`zeroSummand_re196`), so the zero sum is dropped (`tsum_nonneg`); `|1/s|` and
`|1/(s-1)|` are at most `1` (both denominators have imaginary part `2t`,
`|t| ≥ 2`), `Re a ≥ -‖a‖`, `Re log π ≥ 0`, and `|ψ(s/2)| ≤ C_d·log(|t|+2)` by
Phase 196's digamma bound in the range `1/2 ≤ Re ≤ 1`. Hence
`Re(-ζ'/ζ)(σ+2it) ≤ (‖a‖+2+C_d)·log²`.

**Assembly.** Suppose `ζ(β+it) = 0`, `|t| ≥ 2`, `L = log(|t|+2)` and
`1-β ≤ c/L²`. Take `σ = 1 + 6c/L²` and apply the additive 3-4-1 inequality
(`additive_three_four_one`). The three slots are bounded by `3/(σ-1) + 3C₁`
(Phase 177), `-4/(σ-β) + 4K L²` (Phase 196's principal part) and `C L²`
(third-slot bound), so `4/(σ-β) ≤ 3/(σ-1) + (3C₁ + (4K+C)L²)`. With
`δ = 6c` and `δ₁ = (1-β)L² ≤ δ/6` this reads
`4L²/(δ+δ₁) ≤ 3L²/δ + (3C₁+(4K+C)L²)`, which is contradictory when
`c·(3C₁+4K+C) < 1/14`, by Phase 177's arithmetic core
`four_div_lt_three_div_add`. Taking `c = (1/14)/(4K+C+3C₁+2)` gives the
headline with width `c/(log T)²`.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped Topology

noncomputable section

/-! ## 1. The third 3-4-1 slot: `Re(-ζ'/ζ)(σ+2it) ≪ log²` -/

/-- **Third-slot bound (Phase 197, tier A).** There is `C ≥ 0` with
`Re(-ζ'/ζ)(σ+2it) ≤ C·(log(|t|+2))²` for `1 < σ ≤ 3/2` and `|t| ≥ 2`.

From Phase 195's principal form at `s = σ+2it`: the zero sum has nonnegative
real part, the elementary terms are bounded by `‖a‖ + 2`, and the digamma term
by `C_d·log(|t|+2)` (Phase 196). -/
theorem exists_neg_logDeriv_zeta_two_mul_le197 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, 1 < σ → σ ≤ 3 / 2 → 2 ≤ |t| →
      (-(deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))
        / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)))).re
      ≤ C * (Real.log (|t| + 2)) ^ 2 := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_digamma_le_log_of_half_le_re196
  refine ⟨‖a‖ + 2 + Cd, by positivity, fun σ t hσ1 hσ32 ht => ?_⟩
  set s : ℂ := (σ : ℂ) + 2 * Complex.I * (t : ℂ) with hs
  have hsre : s.re = σ := by rw [hs]; simp
  have hsim : s.im = 2 * t := by rw [hs]; simp
  have ht0 : t ≠ 0 := by
    intro h
    have h2 : (2 : ℝ) ≤ 0 := by
      have h3 : (2 : ℝ) ≤ |t| := ht
      rw [h] at h3
      simpa using h3
    linarith
  have hs0 : s ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [hsim] at h'
    simp only [Complex.zero_im] at h'
    rcases mul_eq_zero.mp h' with h2 | h2
    · norm_num at h2
    · exact ht0 h2
  have hs1 : s ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    rw [hsim] at h'
    simp only [Complex.one_im] at h'
    rcases mul_eq_zero.mp h' with h2 | h2
    · norm_num at h2
    · exact ht0 h2
  have hz : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; linarith)
  have hmain := logDeriv_riemannZeta_eq195 hab hs0 hs1 hz
  -- the zero sum has nonnegative real part and is dropped
  have hfsum : Summable (fun ρ : Zero190 =>
      (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))) :=
    summable_logDeriv_weight195 s
  have hrest : 0 ≤ (∑' ρ : Zero190,
      (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))).re := by
    rw [Complex.re_tsum hfsum]
    apply tsum_nonneg
    intro ρ
    rw [zeroSummand_re196]
    apply mul_nonneg (by positivity)
    have h1 : (ρ : ℂ).re < 1 := ρ.2.2.1
    have h0 : 0 < (ρ : ℂ).re := ρ.2.1
    have hpos1 : 0 ≤ (s.re - (ρ : ℂ).re) / ‖s - (ρ : ℂ)‖ ^ 2 :=
      div_nonneg (by linarith [hsre]) (by positivity)
    have hpos2 : 0 ≤ (ρ : ℂ).re / ‖(ρ : ℂ)‖ ^ 2 := div_nonneg h0.le (by positivity)
    linarith
  -- bounds on the elementary terms
  have hL : 1 ≤ Real.log (|t| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t])]
    linarith [Real.exp_one_lt_d9, abs_nonneg t]
  have hL0 : 0 ≤ Real.log (|t| + 2) := by linarith
  have hhalf_re : (s / 2).re = s.re / 2 := by
    rw [Complex.div_re]
    norm_num
    ring
  have hhalf_im : (s / 2).im = s.im / 2 := by
    rw [Complex.div_im]
    norm_num
    ring
  have hψ : ‖Complex.digamma (s / 2)‖ ≤ Cd * Real.log (|t| + 2) := by
    have hw1 : (1 : ℝ) / 2 ≤ (s / 2).re := by
      rw [hhalf_re, hsre]
      linarith
    have hw2 : (s / 2).re ≤ 1 := by
      rw [hhalf_re, hsre]
      linarith
    have hwim : 1 ≤ |(s / 2).im| := by
      rw [hhalf_im, hsim, abs_div]
      norm_num
      linarith
    have h := hCd (s / 2) hw1 hw2 hwim
    have h2 : |(s / 2).im| = |t| := by
      rw [hhalf_im, hsim, abs_div]
      norm_num
    rwa [h2] at h
  have hzInv : (1 / s).re ≤ 1 := by
    have h1 : (1 / s).re ≤ ‖1 / s‖ := Complex.re_le_norm _
    have h2 : ‖1 / s‖ = 1 / ‖s‖ := by rw [norm_div, norm_one]
    have h3 : (2 : ℝ) ≤ ‖s‖ := by
      have h2t : (2 : ℝ) ≤ |s.im| := by
        rw [hsim, abs_mul]
        norm_num
        linarith
      exact h2t.trans (Complex.abs_im_le_norm s)
    have h4 : 1 / ‖s‖ ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hz1Inv : (1 / (s - 1)).re ≤ 1 := by
    have h1 : (1 / (s - 1)).re ≤ ‖1 / (s - 1)‖ := Complex.re_le_norm _
    have h2 : ‖1 / (s - 1)‖ = 1 / ‖s - 1‖ := by rw [norm_div, norm_one]
    have h3 : (2 : ℝ) ≤ ‖s - 1‖ := by
      have h2t : (2 : ℝ) ≤ |(s - 1).im| := by
        rw [Complex.sub_im, Complex.one_im, sub_zero, hsim, abs_mul]
        norm_num
        linarith
      exact h2t.trans (Complex.abs_im_le_norm _)
    have h4 : 1 / ‖s - 1‖ ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have ha : -‖a‖ ≤ a.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm a)).1
    linarith
  have hπ : 0 ≤ (Complex.log (Real.pi : ℂ)).re := by
    rw [Complex.log_ofReal_re]
    exact Real.log_nonneg (by linarith [Real.pi_gt_three])
  -- expand the real part of the principal form
  have hdecomp : (logDeriv riemannZeta s).re
      = a.re + (∑' ρ : Zero190,
          (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))).re
        - (1 / s).re - (1 / (s - 1)).re
        - (1 / 2 : ℝ) * (Complex.digamma (s / 2)).re
        + (1 / 2 : ℝ) * (Complex.log (Real.pi : ℂ)).re := by
    rw [hmain]
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  -- final arithmetic
  have hψre : -(1 / 2 : ℝ) * (Complex.digamma (s / 2)).re
      ≥ -(1 / 2 : ℝ) * (Cd * Real.log (|t| + 2)) := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (Complex.digamma (s / 2)))).2
    nlinarith [h, hψ]
  have hπ2 : 0 ≤ (1 / 2 : ℝ) * (Complex.log (Real.pi : ℂ)).re :=
    mul_nonneg (by norm_num) hπ
  have hLsq : Real.log (|t| + 2) ≤ (Real.log (|t| + 2)) ^ 2 := by nlinarith
  have hCL2 : ‖a‖ + 2 + (1 / 2) * Cd * Real.log (|t| + 2)
      ≤ (‖a‖ + 2 + Cd) * (Real.log (|t| + 2)) ^ 2 := by
    have hL2' : (1 : ℝ) ≤ (Real.log (|t| + 2)) ^ 2 := by nlinarith
    have h1 : ‖a‖ ≤ ‖a‖ * (Real.log (|t| + 2)) ^ 2 := by
      calc ‖a‖ = ‖a‖ * 1 := (mul_one _).symm
        _ ≤ ‖a‖ * (Real.log (|t| + 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hL2' (norm_nonneg a)
    have h2 : (2 : ℝ) ≤ 2 * (Real.log (|t| + 2)) ^ 2 := by linarith
    have h3 : (1 / 2) * Cd * Real.log (|t| + 2)
        ≤ Cd * (Real.log (|t| + 2)) ^ 2 := by
      have h4 : Cd * Real.log (|t| + 2) ≤ Cd * (Real.log (|t| + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hLsq hCd0
      have h5 : (0 : ℝ) ≤ Cd * Real.log (|t| + 2) := mul_nonneg hCd0 hL0
      nlinarith
    nlinarith
  have hgoal : -((‖a‖ + 2 + Cd) * (Real.log (|t| + 2)) ^ 2)
      ≤ (logDeriv riemannZeta s).re := by
    rw [hdecomp]
    nlinarith [hrest, ha, hzInv, hz1Inv, hψre, hπ2, hCL2]
  rw [logDeriv_apply] at hgoal
  rw [Complex.neg_re]
  linarith

/-! ## 2. Assembly: unconditional zero-free region of width `c/(log T)²` -/

/-- **Zero-free region of width `c/(log T)²` (Phase 197, tier A, headline).**
There is `c > 0` such that `ζ s ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - c/(log(|Im s|+2))²`.

The constant is `c = (1/14)/(4K+C+3C₁+2)` with `K` from Phase 196's principal
part, `C` from the third-slot bound and `C₁` from Phase 177's `σ`-term bound. -/
theorem exists_riemannZeta_ne_zero_log_sq197 :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨K, hK0, hK⟩ := exists_zeroPrincipalPartHyp182Restricted196
  obtain ⟨C, hC0, hC⟩ := exists_neg_logDeriv_zeta_two_mul_le197
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_neg_logDeriv_zeta_le
  refine ⟨(1 / 14) / (4 * K + C + 3 * C₁ + 2), ?_, ?_⟩
  · apply div_pos (by norm_num)
    linarith
  intro s ht hreg
  rcases lt_or_ge s.re 1 with hlt | hge
  · intro hz
    set β : ℝ := s.re with hβdef
    set t : ℝ := s.im with htdef
    set L : ℝ := Real.log (|t| + 2) with hLdef
    set cc : ℝ := (1 / 14) / (4 * K + C + 3 * C₁ + 2) with hccdef
    have ht' : 2 ≤ |t| := ht
    have hβlt : β < 1 := hlt
    have hL1 : 1 ≤ L := by
      rw [hLdef]
      rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t])]
      linarith [Real.exp_one_lt_d9, abs_nonneg t]
    have hLpos : 0 < L := by linarith
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have hccpos : 0 < cc := by
      rw [hccdef]
      exact div_pos (by norm_num) (by linarith)
    have hcc_lt : cc * (4 * K + C + 3 * C₁) < 1 / 14 := by
      have hden : (0 : ℝ) < 4 * K + C + 3 * C₁ + 2 := by linarith
      have hfrac : (4 * K + C + 3 * C₁) / (4 * K + C + 3 * C₁ + 2) < 1 := by
        rw [div_lt_one hden]
        linarith
      calc cc * (4 * K + C + 3 * C₁)
          = (1 / 14) * ((4 * K + C + 3 * C₁) / (4 * K + C + 3 * C₁ + 2)) := by
            rw [hccdef]
            field_simp
        _ < (1 / 14) * 1 := mul_lt_mul_of_pos_left hfrac (by norm_num)
        _ = 1 / 14 := by norm_num
    have hcc_le : cc ≤ 1 / 28 := by
      have hden : (2 : ℝ) ≤ 4 * K + C + 3 * C₁ + 2 := by linarith
      calc cc = (1 / 14) / (4 * K + C + 3 * C₁ + 2) := hccdef
        _ ≤ (1 / 14) / 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ = 1 / 28 := by norm_num
    set δ : ℝ := 6 * cc with hδdef
    have hδpos : 0 < δ := by rw [hδdef]; linarith
    have hδhalf : δ ≤ 1 / 2 := by rw [hδdef]; nlinarith
    set σ : ℝ := 1 + δ / L ^ 2 with hσdef
    have hL2pos : (0 : ℝ) < L ^ 2 := by positivity
    have hσ1 : 1 < σ := by
      have h : 0 < δ / L ^ 2 := div_pos hδpos hL2pos
      rw [hσdef]
      linarith
    have hσ32 : σ ≤ 3 / 2 := by
      have hdiv : δ / L ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ hL2pos]
        nlinarith
      rw [hσdef]
      linarith
    have hσ2 : σ ≤ 2 := by linarith
    have hβσ : β < σ := by linarith
    have hzβ : riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 := by
      have hs_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by
        rw [hβdef, htdef, mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
        exact (Complex.re_add_im s).symm
      rw [← hs_eq]
      exact hz
    -- the three 3-4-1 slots at `σ`
    have hadd := additive_three_four_one hσ1 t
    have hA' : (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re
        ≤ 1 / (σ - 1) + C₁ := hC₁ σ hσ1 hσ32
    have hB' : (-(deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)))).re
        ≤ -(1 / (σ - β)) + K * L ^ 2 := by
      have hZ := hK β t σ ht' hzβ hβlt hβσ hσ1.le hσ2
      rw [← hLdef] at hZ
      have h1 : -(deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
          ≤ -(1 / (σ - β) - K * L ^ 2) := by linarith
      have h2 : -(1 / (σ - β) - K * L ^ 2) = -(1 / (σ - β)) + K * L ^ 2 := by ring
      rw [Complex.neg_re]
      linarith
    have hC' : (-(deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)))).re ≤ C * L ^ 2 := by
      have h := hC σ t hσ1 hσ32 ht'
      rwa [← hLdef] at h
    have hcomb : 4 * (1 / (σ - β))
        ≤ 3 * (1 / (σ - 1) + C₁) + 4 * (K * L ^ 2) + C * L ^ 2 := by
      nlinarith [hadd, hA', hB', hC']
    -- pass to `δ`-form
    have hσm1 : σ - 1 = δ / L ^ 2 := by rw [hσdef]; ring
    have hσmβ : σ - β = (δ + (1 - β) * L ^ 2) / L ^ 2 := by
      rw [hσdef]
      field_simp
      ring
    have hfinal : 4 * L ^ 2 / (δ + (1 - β) * L ^ 2)
        ≤ 3 * L ^ 2 / δ + (3 * C₁ + (4 * K + C) * L ^ 2) := by
      have h2 : 4 * (1 / (σ - β))
          ≤ 3 * (1 / (σ - 1)) + (3 * C₁ + 4 * K * L ^ 2 + C * L ^ 2) := by linarith
      rw [hσm1, hσmβ] at h2
      have e1 : (1 : ℝ) / ((δ + (1 - β) * L ^ 2) / L ^ 2)
          = L ^ 2 / (δ + (1 - β) * L ^ 2) := by field_simp
      have e2 : (1 : ℝ) / (δ / L ^ 2) = L ^ 2 / δ := by field_simp
      rw [e1, e2] at h2
      calc 4 * L ^ 2 / (δ + (1 - β) * L ^ 2)
          = 4 * (L ^ 2 / (δ + (1 - β) * L ^ 2)) := by ring
        _ ≤ 3 * (L ^ 2 / δ) + (3 * C₁ + 4 * K * L ^ 2 + C * L ^ 2) := h2
        _ = 3 * L ^ 2 / δ + (3 * C₁ + (4 * K + C) * L ^ 2) := by ring
    have hδ₁ : 0 ≤ (1 - β) * L ^ 2 :=
      mul_nonneg (by linarith) (by positivity)
    have hreg' : 1 - β ≤ cc / L ^ 2 := by linarith
    have h6 : 6 * ((1 - β) * L ^ 2) ≤ δ := by
      have h := mul_le_mul_of_nonneg_right hreg' (sq_nonneg L)
      have e : cc / L ^ 2 * L ^ 2 = cc := by field_simp
      rw [e] at h
      rw [hδdef]
      linarith
    have hCL : (3 * C₁ + (4 * K + C) * L ^ 2) * δ < (3 / 7) * L ^ 2 := by
      have h1 : (3 * C₁ + 4 * K + C) * δ < 3 / 7 := by
        have h := hcc_lt
        rw [hδdef]
        nlinarith
      have h2 : (3 * C₁ + 4 * K + C) * δ * L ^ 2 < (3 / 7) * L ^ 2 :=
        mul_lt_mul_of_pos_right h1 (by positivity)
      have h4 : 3 * C₁ * δ ≤ 3 * C₁ * δ * L ^ 2 := by
        calc 3 * C₁ * δ = 3 * C₁ * δ * 1 := (mul_one _).symm
          _ ≤ 3 * C₁ * δ * L ^ 2 :=
              mul_le_mul_of_nonneg_left hL2 (by positivity)
      have h3 : (3 * C₁ + (4 * K + C) * L ^ 2) * δ
          ≤ (3 * C₁ + 4 * K + C) * δ * L ^ 2 := by
        nlinarith [h4]
      linarith
    exact four_div_lt_three_div_add hδpos hδ₁ h6 hL2 hCL hfinal
  · exact riemannZeta_ne_zero_of_one_le_re hge

end

end ProofGen.Erdos479
