module

public import ProofGen.Erdos479.Phase197LogSqZFR

/-!
# Phase 200: the log-squared zero-free region down to `|Im s| ≥ 1/2`

Phase 197 proved the unconditional zero-free region
`ζ s ≠ 0` for `|Im s| ≥ 2` and `Re s ≥ 1 - c/(log(|Im s|+2))²`.
The height threshold `|Im s| ≥ 2` was used only through the auxiliary inputs,
each of which was stated for that range:

1. the digamma bound `‖ψ w‖ ≤ C log(|Im w| + 2)` for `1/2 ≤ Re w ≤ 1` and
   `1 ≤ |Im w|` (Phase 196) — at `w = z/2` this is `|Im z| ≥ 2`;
2. the restricted principal part `ZeroPrincipalPartHyp182Restricted196` at a
   zero `β+it` with `|t| ≥ 2`;
3. the third 3-4-1 slot at `s = σ+2it`, `|t| ≥ 2`.

This file re-derives all three down to `|Im s| ≥ 1/2` (`|t| ≥ 1/2`, so
`|Im(z/2)| ≥ 1/4` for the digamma input) and repeats the assembly. The only
new bookkeeping is that `log(|t|+2) ≥ log 2` is not `≥ 1` on the extended
range, so every estimate is carried with a factor `1/(log 2)` absorbed into
the constants (and the arithmetic core is re-proved with `0 < L` instead of
`1 ≤ L`).

## What is proved

* `exists_norm_digamma_le_log_of_half_le_re_quarter_im200`: the digamma log
  bound on `1/2 ≤ Re w ≤ 1`, `1/4 ≤ |Im w|`.
* `ZeroPrincipalPartHyp182Restricted200` and its unconditional existence:
  the principal part at zeros for `|t| ≥ 1/2`.
* `exists_neg_logDeriv_zeta_two_mul_le200`: the third 3-4-1 slot is `O(log²)`
  for `|t| ≥ 1/2`.
* `four_div_lt_three_div_add200`: the arithmetic core with `0 < L`.
* `exists_riemannZeta_ne_zero_log_sq_small_height200` (headline, tier A):
  there is `c > 0` with `ζ s ≠ 0` whenever `|Im s| ≥ 1/2` and
  `Re s ≥ 1 - c/(log(|Im s|+2))²`.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped Topology

noncomputable section

/-! ## 1. The digamma bound down to `|Im w| ≥ 1/4` -/

/-- **Digamma log bound for `1/2 ≤ Re w ≤ 1`, `1/4 ≤ |Im w|`:** there is `C ≥ 0`
with `‖ψ w‖ ≤ C·log(|Im w| + 2)`.

For `1 ≤ |Im w|` this is Phase 196. For `1/4 ≤ |Im w| ≤ 1` the region
`1/2 ≤ Re ≤ 1`, `1/4 ≤ |Im| ≤ 1` is compact and `ψ = Γ'/Γ` is continuous there
(`Γ` is analytic and nonzero for `Re > 0`, and `|Im| ≥ 1/4` keeps `w` off the
real axis, hence off the poles), so `‖ψ‖` is bounded by a constant `M`; since
`log(|Im w| + 2) ≥ log(9/4) > 0` on that region, `M ≤ (M/log(9/4))·log(|Im w|+2)`. -/
theorem exists_norm_digamma_le_log_of_half_le_re_quarter_im200 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 1 → 1 / 4 ≤ |w.im| →
      ‖Complex.digamma w‖ ≤ C * Real.log (|w.im| + 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_digamma_le_log_of_half_le_re196
  -- compactness of the region `1/2 ≤ Re ≤ 1`, `1/4 ≤ |Im| ≤ 2`
  have hKcompact : IsCompact {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ 1 / 4 ≤ |w.im| ∧ |w.im| ≤ 2} := by
    have hclosed : IsClosed {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ 1 / 4 ≤ |w.im| ∧ |w.im| ≤ 2} := by
      have h1 : IsClosed {w : ℂ | (1 / 2 : ℝ) ≤ w.re} :=
        isClosed_le continuous_const Complex.continuous_re
      have h2 : IsClosed {w : ℂ | w.re ≤ (1 : ℝ)} :=
        isClosed_le Complex.continuous_re continuous_const
      have h3 : IsClosed {w : ℂ | (1 / 4 : ℝ) ≤ |w.im|} :=
        isClosed_Ici.preimage (continuous_abs.comp Complex.continuous_im)
      have h4 : IsClosed {w : ℂ | |w.im| ≤ (2 : ℝ)} :=
        isClosed_Iic.preimage (continuous_abs.comp Complex.continuous_im)
      convert h1.inter (h2.inter (h3.inter h4)) using 1
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset hclosed ?_
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ 1 + 2 := by
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.re)]
          linarith
      _ = 3 := by norm_num
  -- continuity of `ψ` there: `ψ = (Γ')/Γ` with `Γ` analytic and nonzero for `Re > 0`
  have hKcont : ContinuousOn Complex.digamma
      {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ 1 / 4 ≤ |w.im| ∧ |w.im| ≤ 2} := by
    apply continuousOn_of_forall_continuousAt
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    have hw0 : 0 < w.re := by linarith
    have hne : ∀ m : ℕ, w ≠ -(m : ℂ) := by
      intro m hm
      have him := congrArg Complex.im hm
      simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at him
      rw [him] at h3
      norm_num at h3
    have hΓan : AnalyticAt ℂ Complex.Gamma w := by
      have hU : IsOpen {u : ℂ | 0 < u.re} :=
        isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_re
      have hdiff : DifferentiableOn ℂ Complex.Gamma {u : ℂ | 0 < u.re} := by
        intro u hu
        exact (Complex.differentiableAt_Gamma u (fun m => by
          intro h
          have hre := congrArg Complex.re h
          simp only [Complex.neg_re, Complex.natCast_re] at hre
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith [Set.mem_ofPred_eq.mp hu])).differentiableWithinAt
      exact hdiff.analyticOnNhd hU w hw0
    have hΓne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hne
    have hψan : AnalyticAt ℂ Complex.digamma w := by
      rw [Complex.digamma_def]
      exact hΓan.deriv.div hΓan hΓne
    exact hψan.continuousAt
  obtain ⟨M, hM⟩ := hKcompact.exists_bound_of_continuousOn hKcont
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (1 / 2 + Complex.I) (by
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.I_re, add_zero,
      Complex.add_im, Complex.I_im]
    norm_num))
  have hm : 0 < Real.log (9 / 4) := Real.log_pos (by norm_num)
  refine ⟨max C₁ (M / Real.log (9 / 4)) + 1, by
    have := le_max_left C₁ (M / Real.log (9 / 4))
    linarith, fun w hw1 hw2 hwim => ?_⟩
  have hlog0 : 0 ≤ Real.log (|w.im| + 2) := by
    apply Real.log_nonneg
    linarith [abs_nonneg w.im]
  have hmax : C₁ ≤ max C₁ (M / Real.log (9 / 4)) := le_max_left _ _
  have hmax' : M / Real.log (9 / 4) ≤ max C₁ (M / Real.log (9 / 4)) := le_max_right _ _
  have hC : max C₁ (M / Real.log (9 / 4)) ≤ max C₁ (M / Real.log (9 / 4)) + 1 := by
    linarith
  by_cases h1 : 1 ≤ |w.im|
  · have h := hC₁ w hw1 hw2 h1
    calc ‖Complex.digamma w‖ ≤ C₁ * Real.log (|w.im| + 2) := h
      _ ≤ (max C₁ (M / Real.log (9 / 4)) + 1) * Real.log (|w.im| + 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog0
  · have h2' : |w.im| ≤ 2 := by
      have := not_le.mp h1
      linarith
    have hmem : w ∈ {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ 1 / 4 ≤ |w.im| ∧ |w.im| ≤ 2} :=
      ⟨hw1, hw2, hwim, h2'⟩
    have h := hM w hmem
    have hlogm : Real.log (9 / 4) ≤ Real.log (|w.im| + 2) := by
      apply Real.log_le_log (by norm_num)
      linarith
    calc ‖Complex.digamma w‖ ≤ M := h
      _ = (M / Real.log (9 / 4)) * Real.log (9 / 4) := by
          rw [div_mul_cancel₀ M (ne_of_gt hm)]
      _ ≤ (M / Real.log (9 / 4)) * Real.log (|w.im| + 2) :=
          mul_le_mul_of_nonneg_left hlogm (by positivity)
      _ ≤ (max C₁ (M / Real.log (9 / 4)) + 1) * Real.log (|w.im| + 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog0

/-! ## Basic estimates on `log 2` -/

theorem log_two_pos200 : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log_two_le_one200 : Real.log 2 ≤ 1 := by
  have h := Real.log_two_lt_d9
  linarith

/-! ## 2. The restricted principal part for `|t| ≥ 1/2` -/

/-- **Restricted principal part, small height (Phase 200).** For every zero
`ρ = β+it` of `ζ` with `|t| ≥ 1/2`, `β < 1` and every `σ ∈ [1,2]` with `β < σ`,

`Re(ζ'/ζ)(σ+it) ≥ 1/(σ-β) - K·(log(|t|+2))²`.

Same statement as Phase 196's `ZeroPrincipalPartHyp182Restricted196` but with
`1/2 ≤ |t|` instead of `2 ≤ |t|`. -/
def ZeroPrincipalPartHyp182Restricted200 (K : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 1 / 2 ≤ |t| →
    riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 → β < 1 → β < σ →
    1 ≤ σ → σ ≤ 2 →
    (deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
      / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
      ≥ 1 / (σ - β) - K * (Real.log (|t| + 2)) ^ 2

/-- **Principal part from the Hadamard product, small height (Phase 200, tier A):**
there is `K ≥ 0` with `ZeroPrincipalPartHyp182Restricted200 K`, unconditionally.

Proof: as Phase 196, with the digamma bound of
`exists_norm_digamma_le_log_of_half_le_re_quarter_im200` at `|Im(z/2)| ≥ 1/4`
and `|1/z|, |1/(z-1)| ≤ 2` (instead of `≤ 1`) since `‖z‖ ≥ |Im z| = |t| ≥ 1/2`;
the constant is `(‖a‖ + 4 + Cd)/(log 2)²` because `log(|t|+2) ≥ log 2` is not
`≥ 1` on the extended range. -/
theorem exists_zeroPrincipalPartHyp182Restricted200 :
    ∃ K : ℝ, 0 ≤ K ∧ ZeroPrincipalPartHyp182Restricted200 K := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_digamma_le_log_of_half_le_re_quarter_im200
  have hm : 0 < Real.log 2 := log_two_pos200
  have hm1 : Real.log 2 ≤ 1 := log_two_le_one200
  refine ⟨(‖a‖ + 4 + Cd) / (Real.log 2) ^ 2, by positivity, ?_⟩
  intro β t σ ht hzero hβ1 hβσ hσ1 hσ2
  set ρ₀ : ℂ := (β : ℂ) + Complex.I * (t : ℂ) with hρ₀
  set z : ℂ := (σ : ℂ) + Complex.I * (t : ℂ) with hz
  have hρ₀re : ρ₀.re = β := by rw [hρ₀]; simp
  have hρ₀im : ρ₀.im = t := by rw [hρ₀]; simp
  have hzre : z.re = σ := by rw [hz]; simp
  have hzim : z.im = t := by rw [hz]; simp
  have ht0 : t ≠ 0 := by
    intro h
    have h2 : (1 / 2 : ℝ) ≤ 0 := by
      have h3 : (1 / 2 : ℝ) ≤ |t| := ht
      rw [h] at h3
      simpa using h3
    linarith
  -- the zero has positive real part: a zero with `Re ≤ 0` is a trivial zero on the
  -- real axis, contradicting `|t| ≥ 1/2`
  have hβ0 : 0 < β := by
    by_contra hle
    have hle' : ρ₀.re ≤ 0 := by rw [hρ₀re]; linarith
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hle').mp hzero
    have him : t = 0 := by
      have h := congrArg Complex.im hn
      simpa [hρ₀] using h
    exact ht0 him
  have hmem : NontrivialZero189 ρ₀ :=
    ⟨by rw [hρ₀re]; exact hβ0, by rw [hρ₀re]; exact hβ1, hzero⟩
  let ρ1 : Zero190 := ⟨ρ₀, hmem⟩
  have hρ1coe : (ρ1 : ℂ) = ρ₀ := rfl
  have hz0 : z ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hzre] at h'
    simp at h'
    linarith
  have hz1 : z ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    rw [hzim] at h'
    simp at h'
    exact ht0 h'
  have hzz : riemannZeta z ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; exact hσ1)
  have hmain := logDeriv_riemannZeta_eq_principal195 hab hz0 hz1 hzz ρ1
  -- the zero-summand function and its split at `ρ₁`
  set f : Zero190 → ℂ :=
    fun ρ => (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)) with hf
  have hfsum : Summable f := summable_logDeriv_weight195 z
  have hsingle : Summable (fun ρ : Zero190 => if ρ = ρ1 then f ρ else 0) := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional Zero190)
      (s := ({ρ1} : Finset Zero190))
      (f := fun ρ : Zero190 => if ρ = ρ1 then f ρ else 0) (fun b hb => by
        rw [Finset.mem_singleton] at hb
        exact ite_eq_right (by tauto))
    exact h.summable
  have hite : Summable (fun ρ : Zero190 => if ρ = ρ1 then 0 else f ρ) := by
    have h1 : Summable (fun ρ : Zero190 => f ρ - (if ρ = ρ1 then f ρ else 0)) :=
      hfsum.sub hsingle
    have h2 : (fun ρ : Zero190 => f ρ - (if ρ = ρ1 then f ρ else 0))
        = fun ρ => if ρ = ρ1 then 0 else f ρ := by
      funext ρ
      by_cases h : ρ = ρ1 <;> simp [h]
    rwa [h2] at h1
  have hsplit := hfsum.tsum_eq_add_tsum_ite ρ1
  -- the remaining zero sum has nonnegative real part
  have hrest : 0 ≤ (∑' ρ : Zero190, if ρ = ρ1 then 0 else f ρ).re := by
    rw [Complex.re_tsum hite]
    apply tsum_nonneg
    intro ρ
    by_cases hρ : ρ = ρ1
    · simp [hρ]
    · simp only [hρ, ↓reduceIte]
      rw [hf]
      simp only
      rw [zeroSummand_re196]
      apply mul_nonneg (by positivity)
      have h1 : (ρ : ℂ).re < 1 := ρ.2.2.1
      have h0 : 0 < (ρ : ℂ).re := ρ.2.1
      have hpos1 : 0 ≤ (σ - (ρ : ℂ).re) / ‖z - (ρ : ℂ)‖ ^ 2 :=
        div_nonneg (by linarith) (by positivity)
      have hpos2 : 0 ≤ (ρ : ℂ).re / ‖(ρ : ℂ)‖ ^ 2 := div_nonneg h0.le (by positivity)
      rw [hzre]
      linarith
  -- the principal term dominates `1/(σ-β)`
  have hprincipal : 1 / (σ - β) ≤ (f ρ1).re := by
    have hw1 : (1 : ℝ) ≤ (weight190 ρ1 : ℝ) := by
      exact_mod_cast one_le_weight190 ρ1
    have hre : (f ρ1).re = (weight190 ρ1 : ℝ) *
        ((z.re - (ρ1 : ℂ).re) / ‖z - (ρ1 : ℂ)‖ ^ 2 + (ρ1 : ℂ).re / ‖(ρ1 : ℂ)‖ ^ 2) := by
      rw [hf]
      simp only
      exact zeroSummand_re196 _
    rw [hre]
    have hzρre : z.re - (ρ1 : ℂ).re = σ - β := by rw [hzre, hρ1coe, hρ₀re]
    have hzρnorm : ‖z - (ρ1 : ℂ)‖ = σ - β := by
      have h : z - (ρ1 : ℂ) = ((σ - β : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [hzre, hρ1coe, hρ₀re]
        · simp [hzim, hρ1coe, hρ₀im]
      rw [h, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < σ - β)]
    have h1 : (z.re - (ρ1 : ℂ).re) / ‖z - (ρ1 : ℂ)‖ ^ 2 = 1 / (σ - β) := by
      rw [hzρre, hzρnorm]
      field_simp
    have h2 : 0 ≤ (ρ1 : ℂ).re / ‖(ρ1 : ℂ)‖ ^ 2 := by
      rw [hρ1coe, hρ₀re]
      exact div_nonneg hβ0.le (by positivity)
    have hpos : 0 ≤ 1 / (σ - β) := by
      apply div_nonneg zero_le_one
      linarith
    calc 1 / (σ - β) = 1 * (1 / (σ - β)) := (one_mul _).symm
      _ ≤ (weight190 ρ1 : ℝ) *
            ((z.re - (ρ1 : ℂ).re) / ‖z - (ρ1 : ℂ)‖ ^ 2 + (ρ1 : ℂ).re / ‖(ρ1 : ℂ)‖ ^ 2) := by
          apply mul_le_mul hw1 _ hpos (by positivity)
          linarith
  -- bounds on the elementary terms
  have hLm : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hL0 : 0 ≤ Real.log (|t| + 2) := le_trans hm.le hLm
  have hm2 : (Real.log 2) ^ 2 ≤ (Real.log (|t| + 2)) ^ 2 := by nlinarith
  have hhalf_re : (z / 2).re = z.re / 2 := by
    rw [Complex.div_re]
    norm_num
    ring
  have hhalf_im : (z / 2).im = z.im / 2 := by
    rw [Complex.div_im]
    norm_num
    ring
  have hψ : ‖Complex.digamma (z / 2)‖ ≤ Cd * Real.log (|t| + 2) := by
    have hw1 : (1 : ℝ) / 2 ≤ (z / 2).re := by
      rw [hhalf_re, hzre]
      linarith
    have hw2 : (z / 2).re ≤ 1 := by
      rw [hhalf_re, hzre]
      linarith
    have hwim : 1 / 4 ≤ |(z / 2).im| := by
      rw [hhalf_im, hzim, abs_div]
      norm_num
      linarith
    have h := hCd (z / 2) hw1 hw2 hwim
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ hCd0
    apply Real.log_le_log (by positivity)
    have h2 : |(z / 2).im| = |t| / 2 := by
      rw [hhalf_im, hzim, abs_div]
      norm_num
    rw [h2]
    linarith
  have hzInv : (1 / z).re ≤ 2 := by
    have h1 : (1 / z).re ≤ ‖1 / z‖ := Complex.re_le_norm _
    have h2 : ‖1 / z‖ = 1 / ‖z‖ := by rw [norm_div, norm_one]
    have h3 : (1 / 2 : ℝ) ≤ ‖z‖ := by
      calc (1 / 2 : ℝ) ≤ |t| := ht
        _ = |z.im| := by rw [hzim]
        _ ≤ ‖z‖ := Complex.abs_im_le_norm _
    have h4 : 1 / ‖z‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hz1Inv : (1 / (z - 1)).re ≤ 2 := by
    have h1 : (1 / (z - 1)).re ≤ ‖1 / (z - 1)‖ := Complex.re_le_norm _
    have h2 : ‖1 / (z - 1)‖ = 1 / ‖z - 1‖ := by rw [norm_div, norm_one]
    have h3 : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      calc (1 / 2 : ℝ) ≤ |t| := ht
        _ = |(z - 1).im| := by simp [hzim]
        _ ≤ ‖z - 1‖ := Complex.abs_im_le_norm _
    have h4 : 1 / ‖z - 1‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have ha : -‖a‖ ≤ a.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm a)).1
    linarith
  have hπ : 0 ≤ (Complex.log (Real.pi : ℂ)).re := by
    rw [Complex.log_ofReal_re]
    exact Real.log_nonneg (by linarith [Real.pi_gt_three])
  -- expand the real part of the principal form
  have hmain' : logDeriv riemannZeta z =
      f ρ1 + (a + (∑' ρ : Zero190, if ρ = ρ1 then 0 else f ρ)
        - 1 / z - 1 / (z - 1) - ((1 / 2 : ℝ) : ℂ) * Complex.digamma (z / 2)
        + ((1 / 2 : ℝ) : ℂ) * Complex.log (Real.pi : ℂ)) := by
    rw [hmain]
    push_cast
    ring
  have hdecomp : (logDeriv riemannZeta z).re
      = (f ρ1).re + (∑' ρ : Zero190, if ρ = ρ1 then 0 else f ρ).re + a.re
        - (1 / z).re - (1 / (z - 1)).re
        - (1 / 2 : ℝ) * (Complex.digamma (z / 2)).re
        + (1 / 2 : ℝ) * (Complex.log (Real.pi : ℂ)).re := by
    rw [hmain']
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  -- final arithmetic
  have hψre : -(1 / 2 : ℝ) * (Complex.digamma (z / 2)).re
      ≥ -(1 / 2 : ℝ) * (Cd * Real.log (|t| + 2)) := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (Complex.digamma (z / 2)))).2
    nlinarith
  have hπ2 : 0 ≤ (1 / 2 : ℝ) * (Complex.log (Real.pi : ℂ)).re :=
    mul_nonneg (by norm_num) hπ
  have hKL2 : ‖a‖ + 4 + (1 / 2) * Cd * Real.log (|t| + 2)
      ≤ ((‖a‖ + 4 + Cd) / (Real.log 2) ^ 2) * (Real.log (|t| + 2)) ^ 2 := by
    have hhalf : (1 / 2) * (Real.log 2) ^ 2 ≤ Real.log (|t| + 2) := by nlinarith
    have hkey : (‖a‖ + 4 + (1 / 2) * Cd * Real.log (|t| + 2)) * (Real.log 2) ^ 2
        ≤ (‖a‖ + 4 + Cd) * (Real.log (|t| + 2)) ^ 2 := by
      have h1 : (‖a‖ + 4) * (Real.log 2) ^ 2
          ≤ (‖a‖ + 4) * (Real.log (|t| + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hm2 (by positivity)
      have hm2L : (Real.log 2) ^ 2 ≤ 2 * Real.log (|t| + 2) := by linarith
      have h2 : (1 / 2) * Cd * Real.log (|t| + 2) * (Real.log 2) ^ 2
          ≤ Cd * (Real.log (|t| + 2)) ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_left hm2L (mul_nonneg hCd0 hL0)
        nlinarith
      nlinarith
    calc ‖a‖ + 4 + (1 / 2) * Cd * Real.log (|t| + 2)
        ≤ ((‖a‖ + 4 + Cd) * (Real.log (|t| + 2)) ^ 2) / (Real.log 2) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          linarith
      _ = ((‖a‖ + 4 + Cd) / (Real.log 2) ^ 2) * (Real.log (|t| + 2)) ^ 2 := by ring
  have hgoal : 1 / (σ - β) - ((‖a‖ + 4 + Cd) / (Real.log 2) ^ 2)
        * (Real.log (|t| + 2)) ^ 2
      ≤ (logDeriv riemannZeta z).re := by
    rw [hdecomp]
    linarith [hprincipal, hrest, ha, hzInv, hz1Inv, hψre, hπ2, hKL2]
  rwa [logDeriv_apply] at hgoal

/-! ## 3. The third 3-4-1 slot for `|t| ≥ 1/2` -/

/-- **Third-slot bound, small height (Phase 200, tier A).** There is `C ≥ 0` with
`Re(-ζ'/ζ)(σ+2it) ≤ C·(log(|t|+2))²` for `1 < σ ≤ 3/2` and `|t| ≥ 1/2`.

Same as Phase 197's `exists_neg_logDeriv_zeta_two_mul_le197` but the digamma
input is `exists_norm_digamma_le_log_of_half_le_re_quarter_im200` at
`w = (σ+2it)/2` (`|Im w| = |t| ≥ 1/2 ≥ 1/4`) and the constant carries
`1/(log 2)²` since `log(|t|+2) ≥ log 2` is not `≥ 1` here. The elementary terms
`1/s`, `1/(s-1)` keep the bound `1` because `|Im s| = 2|t| ≥ 1`. -/
theorem exists_neg_logDeriv_zeta_two_mul_le200 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, 1 < σ → σ ≤ 3 / 2 → 1 / 2 ≤ |t| →
      (-(deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))
        / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)))).re
      ≤ C * (Real.log (|t| + 2)) ^ 2 := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_digamma_le_log_of_half_le_re_quarter_im200
  have hm : 0 < Real.log 2 := log_two_pos200
  have hm1 : Real.log 2 ≤ 1 := log_two_le_one200
  refine ⟨(‖a‖ + 2 + Cd) / (Real.log 2) ^ 2, by positivity, fun σ t hσ1 hσ32 ht => ?_⟩
  set s : ℂ := (σ : ℂ) + 2 * Complex.I * (t : ℂ) with hs
  have hsre : s.re = σ := by rw [hs]; simp
  have hsim : s.im = 2 * t := by rw [hs]; simp
  have ht0 : t ≠ 0 := by
    intro h
    have h2 : (1 / 2 : ℝ) ≤ 0 := by
      have h3 : (1 / 2 : ℝ) ≤ |t| := ht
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
  -- log bookkeeping: `log(|t|+2) ≥ log 2 > 0`
  have hLm : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hL0 : 0 ≤ Real.log (|t| + 2) := le_trans hm.le hLm
  have hm2 : (Real.log 2) ^ 2 ≤ (Real.log (|t| + 2)) ^ 2 := by nlinarith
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
    have hwim : 1 / 4 ≤ |(s / 2).im| := by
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
    have h3 : (1 : ℝ) ≤ ‖s‖ := by
      calc (1 : ℝ) ≤ |s.im| := by
            rw [hsim, abs_mul]
            norm_num
            linarith
        _ ≤ ‖s‖ := Complex.abs_im_le_norm s
    have h4 : 1 / ‖s‖ ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hz1Inv : (1 / (s - 1)).re ≤ 1 := by
    have h1 : (1 / (s - 1)).re ≤ ‖1 / (s - 1)‖ := Complex.re_le_norm _
    have h2 : ‖1 / (s - 1)‖ = 1 / ‖s - 1‖ := by rw [norm_div, norm_one]
    have h3 : (1 : ℝ) ≤ ‖s - 1‖ := by
      calc (1 : ℝ) ≤ |(s - 1).im| := by
            rw [Complex.sub_im, Complex.one_im, sub_zero, hsim, abs_mul]
            norm_num
            linarith
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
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
  have hCL2 : ‖a‖ + 2 + (1 / 2) * Cd * Real.log (|t| + 2)
      ≤ ((‖a‖ + 2 + Cd) / (Real.log 2) ^ 2) * (Real.log (|t| + 2)) ^ 2 := by
    have hhalf : (1 / 2) * (Real.log 2) ^ 2 ≤ Real.log (|t| + 2) := by nlinarith
    have hkey : (‖a‖ + 2 + (1 / 2) * Cd * Real.log (|t| + 2)) * (Real.log 2) ^ 2
        ≤ (‖a‖ + 2 + Cd) * (Real.log (|t| + 2)) ^ 2 := by
      have h1 : (‖a‖ + 2) * (Real.log 2) ^ 2
          ≤ (‖a‖ + 2) * (Real.log (|t| + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hm2 (by positivity)
      have hm2L : (Real.log 2) ^ 2 ≤ 2 * Real.log (|t| + 2) := by linarith
      have h2 : (1 / 2) * Cd * Real.log (|t| + 2) * (Real.log 2) ^ 2
          ≤ Cd * (Real.log (|t| + 2)) ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_left hm2L (mul_nonneg hCd0 hL0)
        nlinarith
      nlinarith
    calc ‖a‖ + 2 + (1 / 2) * Cd * Real.log (|t| + 2)
        ≤ ((‖a‖ + 2 + Cd) * (Real.log (|t| + 2)) ^ 2) / (Real.log 2) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          linarith
      _ = ((‖a‖ + 2 + Cd) / (Real.log 2) ^ 2) * (Real.log (|t| + 2)) ^ 2 := by ring
  have hgoal : -(((‖a‖ + 2 + Cd) / (Real.log 2) ^ 2) * (Real.log (|t| + 2)) ^ 2)
      ≤ (logDeriv riemannZeta s).re := by
    rw [hdecomp]
    nlinarith [hrest, ha, hzInv, hz1Inv, hψre, hπ2, hCL2]
  rw [logDeriv_apply] at hgoal
  rw [Complex.neg_re]
  linarith

/-! ## 4. The arithmetic core with `0 < L` -/

/-- **Arithmetic core of the sharp width, small-height form (Phase 200).** Same as
Phase 177's `four_div_lt_three_div_add`, but with `0 < L` instead of `1 ≤ L`
(which the proof of Phase 177 never actually uses): if
`4L/(δ+δ₁) ≤ 3L/δ + C` with `0 < δ`, `0 ≤ δ₁`, `6δ₁ ≤ δ`, `0 < L` and
`C·δ < (3/7)L`, then `3L ≤ 7Cδ`: a contradiction. -/
theorem four_div_lt_three_div_add200 {δ δ₁ L C : ℝ} (hδ : 0 < δ) (hδ₁ : 0 ≤ δ₁)
    (h6 : 6 * δ₁ ≤ δ) (hL : 0 < L) (hCL : C * δ < (3 / 7) * L) :
    ¬ (4 * L / (δ + δ₁) ≤ 3 * L / δ + C) := by
  intro h
  have hLpos : (0 : ℝ) < L := hL
  have h7 : δ + δ₁ ≤ 7 * δ / 6 := by linarith
  have hden : (0 : ℝ) < δ + δ₁ := by linarith
  have hle1 : 4 * L / (7 * δ / 6) ≤ 4 * L / (δ + δ₁) := by
    apply div_le_div_of_nonneg_left (by positivity) hden
    linarith
  have h1 : 24 * L / (7 * δ) ≤ 3 * L / δ + C := by
    calc 24 * L / (7 * δ) = 4 * L / (7 * δ / 6) := by
          field_simp
          ring
      _ ≤ 4 * L / (δ + δ₁) := hle1
      _ ≤ 3 * L / δ + C := h
  have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 7 * δ)
  have h2 : 24 * L ≤ 21 * L + 7 * C * δ := by
    have e1 : (24 * L / (7 * δ)) * (7 * δ) = 24 * L := by
      field_simp
    have e2 : (3 * L / δ + C) * (7 * δ) = 21 * L + 7 * C * δ := by
      field_simp
      ring
    rwa [e1, e2] at hmul
  have h3 : 7 * (C * δ) < 3 * L := by
    nlinarith [hCL]
  nlinarith

/-! ## 5. Assembly: the log-squared zero-free region for `|Im s| ≥ 1/2` -/

/-- **Zero-free region of width `c/(log T)²` down to `|Im s| ≥ 1/2`
(Phase 200, tier A, headline).** There is `c > 0` such that `ζ s ≠ 0` for
`|Im s| ≥ 1/2` and `Re s ≥ 1 - c/(log(|Im s|+2))²`.

Assembly as in Phase 197 with the three inputs re-derived for `|t| ≥ 1/2`
(digamma, principal part, third slot); the constant is
`δ/6` where `δ` is chosen small enough that
`(3C₁/(log 2)² + 4K + C)·δ < 3/7` and `δ ≤ (log 2)²/2`. -/
theorem exists_riemannZeta_ne_zero_log_sq_small_height200 :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 / 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨K, hK0, hK⟩ := exists_zeroPrincipalPartHyp182Restricted200
  obtain ⟨C, hC0, hC⟩ := exists_neg_logDeriv_zeta_two_mul_le200
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_neg_logDeriv_zeta_le
  set m : ℝ := Real.log 2 with hmdef
  have hm : 0 < m := log_two_pos200
  set D : ℝ := 3 * C₁ / m ^ 2 + 4 * K + C with hDdef
  have hD0 : 0 ≤ D := by
    rw [hDdef]
    have h1 : 0 ≤ 3 * C₁ / m ^ 2 := div_nonneg (by linarith) (by positivity)
    linarith
  set δ : ℝ := min (1 / 2) (min (m ^ 2 / 2) ((3 / 7) / (D + 1))) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · have h2 : 0 < m ^ 2 := by positivity
      linarith
    · exact div_pos (by norm_num) (by linarith)
  have hδm : δ ≤ m ^ 2 / 2 := by
    rw [hδdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδD : δ ≤ (3 / 7) / (D + 1) := by
    rw [hδdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hδDlt : D * δ < 3 / 7 := by
    have hle : D * δ ≤ D * ((3 / 7) / (D + 1)) := mul_le_mul_of_nonneg_left hδD hD0
    have hD1 : (0 : ℝ) < D + 1 := by linarith
    have heq : D * ((3 / 7) / (D + 1)) = (3 / 7) * (D / (D + 1)) := by
      ring
    have hlt : (3 / 7) * (D / (D + 1)) < 3 / 7 := by
      have h1 : D / (D + 1) < 1 := by
        rw [div_lt_one hD1]
        linarith
      nlinarith
    linarith
  refine ⟨δ / 6, by positivity, ?_⟩
  intro s ht hreg
  rcases lt_or_ge s.re 1 with hlt | hge
  · intro hz
    set β : ℝ := s.re with hβdef
    set t : ℝ := s.im with htdef
    set L : ℝ := Real.log (|t| + 2) with hLdef
    have ht' : 1 / 2 ≤ |t| := by rw [htdef]; exact ht
    have hLm : m ≤ L := by
      rw [hLdef, hmdef]
      exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    have hLpos : 0 < L := lt_of_lt_of_le hm hLm
    have hm2L : m ^ 2 ≤ L ^ 2 := by nlinarith
    have hβlt : β < 1 := hlt
    have hreg' : 1 - β ≤ (δ / 6) / L ^ 2 := by linarith
    have hβσ : β < 1 + δ / L ^ 2 := by
      have h2 : 0 < δ / L ^ 2 := by positivity
      linarith
    set σ : ℝ := 1 + δ / L ^ 2 with hσdef
    have hσ1 : 1 < σ := by
      have h : 0 < δ / L ^ 2 := by positivity
      rw [hσdef]
      linarith
    have hσ32 : σ ≤ 3 / 2 := by
      have hdiv : δ / L ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      rw [hσdef]
      linarith
    have hσ2 : σ ≤ 2 := by linarith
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
    have h6 : 6 * ((1 - β) * L ^ 2) ≤ δ := by
      have h := mul_le_mul_of_nonneg_right hreg' (sq_nonneg L)
      have e : (δ / 6) / L ^ 2 * L ^ 2 = δ / 6 := by field_simp
      rw [e] at h
      linarith
    have hCL : (3 * C₁ + (4 * K + C) * L ^ 2) * δ < (3 / 7) * L ^ 2 := by
      have h2 : D * δ * L ^ 2 < (3 / 7) * L ^ 2 :=
        mul_lt_mul_of_pos_right hδDlt (by positivity)
      have h4 : 3 * C₁ * δ ≤ 3 * C₁ * δ * L ^ 2 / m ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have h5 : 3 * C₁ * δ * m ^ 2 ≤ 3 * C₁ * δ * L ^ 2 :=
          mul_le_mul_of_nonneg_left hm2L (by positivity)
        linarith
      have h3 : (3 * C₁ + (4 * K + C) * L ^ 2) * δ ≤ D * δ * L ^ 2 := by
        rw [hDdef]
        have hLHS : (3 * C₁ + (4 * K + C) * L ^ 2) * δ
            = 3 * C₁ * δ + (4 * K + C) * L ^ 2 * δ := by ring
        have hRHS : (3 * C₁ / m ^ 2 + 4 * K + C) * δ * L ^ 2
            = 3 * C₁ * δ * L ^ 2 / m ^ 2 + (4 * K + C) * L ^ 2 * δ := by
          field_simp
          ring
        rw [hLHS, hRHS]
        linarith [h4]
      linarith
    exact four_div_lt_three_div_add200 hδpos hδ₁ h6 (by positivity) hCL hfinal
  · exact riemannZeta_ne_zero_of_one_le_re hge

end

end ProofGen.Erdos479
