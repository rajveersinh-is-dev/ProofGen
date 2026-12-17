module

public import ProofGen.Erdos479.Phase195ZetaLogDeriv
public import ProofGen.Erdos479.Phase188DigammaLogBound
public import ProofGen.Erdos479.Phase182Isolation

/-!
# Wall 1 (Phase 196): the principal part of `ζ'/ζ` from the Hadamard product

## What is proved

* `exists_norm_digamma_le_log_of_half_le_re196`: the digamma log bound of Phase 188
  extended to the range `1/2 ≤ Re w ≤ 1`, `1 ≤ |Im w|` (the range of `w = z/2` for
  `z` in the strip `1 ≤ Re z ≤ 2`).
* `ZeroPrincipalPartHyp182Restricted196`: the principal-part lower bound
  `Re(ζ'/ζ)(σ+it) ≥ 1/(σ-β) - K·log²(|t|+2)` at a zero `ρ = β+it` of `ζ`, for
  `1 ≤ σ ≤ 2`.
* `exists_zeroPrincipalPartHyp182Restricted196`: there is such a `K ≥ 0`,
  **unconditionally** (tier A).
* `zeroPrincipalPartHyp182Restricted196_of182`: the full `ZeroPrincipalPartHyp182 K`
  implies the restricted form, so the restricted form is exactly what the sharp
  assembly (Phases 183/185, which evaluate at `σ = 1 + δ ≥ 1`) consumes.

## The proof

Let `Ξ = e^{az+b}·P_w` be the affine Hadamard factorization (Phase 194), let
`ρ₀ = β+it` be a zero with `|t| ≥ 2`, `β < 1`, and `z = σ+it` with `1 ≤ σ ≤ 2`.
Then `ζ z ≠ 0` (since `Re z ≥ 1`), `z ≠ 0, 1`, and the principal form of Phase 195
reads

`ζ'/ζ z = w(ρ₀)(1/(z-ρ₀) + 1/ρ₀) + [a + Σ_{ρ≠ρ₀} w(ρ)(1/(z-ρ) + 1/ρ) - 1/z - 1/(z-1) - ψ(z/2)/2 + (log π)/2]`.

For every other zero `ρ = β'+iγ` of the sum, `Re ρ ∈ (0,1)` and `1 ≤ σ` give

`Re(w(ρ)(1/(z-ρ) + 1/ρ)) = w(ρ)·[(σ-β')/‖z-ρ‖² + β'/‖ρ‖²] ≥ 0`,

so the whole zero sum `Σ_{ρ≠ρ₀}` is **dropped** (lower bound). The `ρ₀` term is
`≥ 1/(σ-β)` because `w(ρ₀) ≥ 1`, `z-ρ₀ = σ-β` is real, and `Re(1/ρ₀) = β/‖ρ₀‖² ≥ 0`.
The remaining terms are bounded by `‖a‖ + 1/2 + 1/2 + C·log + 0`:
`|1/z| ≤ 1/2`, `|1/(z-1)| ≤ 1/2` (both denominators have imaginary part `t`,
`|t| ≥ 2`), `Re a ≥ -‖a‖`, `(log π)/2 ≥ 0`, and `|ψ(z/2)| ≤ C·log(|t|+2)`.

## Why the full `ZeroPrincipalPartHyp182` is not stated

The definition quantifies over all `σ ∈ (β, 2]`, while the argument above only
needs `1 ≤ σ`. For `σ < 1` a second zero `ρ' = β'+it` with `σ < β' < 1` contributes
`Re(1/(z-ρ')) = (σ-β')/‖z-ρ'‖² = -1/(β'-σ) → -∞` as `σ → β'⁻`, which no `K·log²`
error can absorb. Since the distinct zeros of `ζ` are not known to have distinct
imaginary parts, the full statement is not currently provable; the missing input is
a quantitative isolation of zeros on a fixed horizontal line (the Phase 184
`LocalZeroCountHyp184` route, still unproved). The `σ ≥ 1` range proved here is
exactly the range used by the assembly.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped Topology

noncomputable section

/-! ## 1. The digamma bound at half the argument -/

/-- **Digamma log bound for `1/2 ≤ Re w ≤ 1`, `1 ≤ |Im w|`:** there is `C ≥ 0` with
`‖ψ w‖ ≤ C·log(|Im w| + 2)`.

For `|Im w| ≥ 2` this is Phase 188. For `1 ≤ |Im w| ≤ 2` the region is compact and
`ψ = (Γ')/Γ` is continuous there (`Γ` is analytic and nonzero for `Re > 0`), so
`‖ψ‖` is bounded by a constant, which is `≤ C'·log(|Im w| + 2)` since the logarithm
is `≥ 1` on this region. -/
theorem exists_norm_digamma_le_log_of_half_le_re196 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 1 → 1 ≤ |w.im| →
      ‖Complex.digamma w‖ ≤ C * Real.log (|w.im| + 2) := by
  -- compactness of the region `1/2 ≤ Re ≤ 1`, `1 ≤ |Im| ≤ 2`
  have hKcompact : IsCompact {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ 2} := by
    have hclosed : IsClosed {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ 2} := by
      have h1 : IsClosed {w : ℂ | (1 / 2 : ℝ) ≤ w.re} :=
        isClosed_le continuous_const Complex.continuous_re
      have h2 : IsClosed {w : ℂ | w.re ≤ (1 : ℝ)} :=
        isClosed_le Complex.continuous_re continuous_const
      have h3 : IsClosed {w : ℂ | (1 : ℝ) ≤ |w.im|} :=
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
  -- continuity of `ψ` on it: `ψ = (Γ')/Γ` with `Γ` analytic and nonzero for `Re > 0`
  have hKcont : ContinuousOn Complex.digamma
      {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ 2} := by
    apply continuousOn_of_forall_continuousAt
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    have hw0 : 0 < w.re := by linarith
    have hne : ∀ m : ℕ, w ≠ -(m : ℂ) := by
      intro m hm
      have hre := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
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
  -- Phase 188 covers `|Im| ≥ 2`
  obtain ⟨C, hC⟩ := exists_norm_gauss_le_log186
  refine ⟨max C M + 1, by linarith [le_max_right C M], fun w hw1 hw2 hwim => ?_⟩
  have hlog1 : 1 ≤ Real.log (|w.im| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg w.im])]
    linarith [Real.exp_one_lt_d9, abs_nonneg w.im]
  have hlog0 : 0 ≤ Real.log (|w.im| + 2) := by linarith
  have hne : ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hψeq : Complex.digamma w = gaussSeries186 w := by
    rw [gaussSeries186_eq_gaussSeries]
    exact digamma_eq_gaussSeries w hne
  by_cases h2 : 2 ≤ |w.im|
  · have h := hC w (by linarith) (by linarith) h2 hne
    rw [hψeq]
    calc ‖gaussSeries186 w‖ ≤ C * Real.log (|w.im| + 2) := h
      _ ≤ (max C M + 1) * Real.log (|w.im| + 2) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left C M]) hlog0
  · have h2' : |w.im| ≤ 2 := le_of_lt (not_le.mp h2)
    have hmem : w ∈ {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ 2} :=
      ⟨hw1, hw2, hwim, h2'⟩
    have h := hM w hmem
    calc ‖Complex.digamma w‖ ≤ M := h
      _ ≤ max C M + 1 := by linarith [le_max_right C M]
      _ = (max C M + 1) * 1 := (mul_one _).symm
      _ ≤ (max C M + 1) * Real.log (|w.im| + 2) := by
          apply mul_le_mul_of_nonneg_left hlog1
          linarith [le_max_right C M]

/-! ## 2. The real part of one zero summand -/

/-- Real part of a single summand `w·(1/(z-ρ) + 1/ρ)` of the zero sum:
`w·[(σ-β')/‖z-ρ‖² + β'/‖ρ‖²]` where `w : ℕ` is the multiplicity, `σ = Re z`,
`β' = Re ρ`. -/
theorem zeroSummand_re196 (w : ℕ) {z ρ : ℂ} :
    ((w : ℂ) * (1 / (z - ρ) + 1 / ρ)).re
      = (w : ℝ) * ((z.re - ρ.re) / ‖z - ρ‖ ^ 2 + ρ.re / ‖ρ‖ ^ 2) := by
  rw [show 1 / (z - ρ) + 1 / ρ = (z - ρ)⁻¹ + ρ⁻¹ by rw [one_div, one_div]]
  have h1 : ((z - ρ)⁻¹).re = (z.re - ρ.re) / ‖z - ρ‖ ^ 2 := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re]
  have h2 : (ρ⁻¹).re = ρ.re / ‖ρ‖ ^ 2 := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  rw [Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rw [Complex.add_re, h1, h2]

/-! ## 3. The restricted principal part -/

/-- **Restricted principal part (Phase 196).** `ZeroPrincipalPartHyp182 K` with the
range `σ ≥ 1` made explicit: for every zero `ρ = β+it` of `ζ` with `|t| ≥ 2`, `β < 1`
and every `σ ∈ [1,2]` with `β < σ`,

`Re(ζ'/ζ)(σ+it) ≥ 1/(σ-β) - K·(log(|t|+2))²`.

This is the range of `σ` used by the sharp assembly (`σ = 1 + δ`). -/
def ZeroPrincipalPartHyp182Restricted196 (K : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 2 ≤ |t| →
    riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 → β < 1 → β < σ →
    1 ≤ σ → σ ≤ 2 →
    (deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
      / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
      ≥ 1 / (σ - β) - K * (Real.log (|t| + 2)) ^ 2

/-- The full `ZeroPrincipalPartHyp182 K` implies the restricted form (trivially). -/
theorem zeroPrincipalPartHyp182Restricted196_of182 {K : ℝ}
    (h : ZeroPrincipalPartHyp182 K) : ZeroPrincipalPartHyp182Restricted196 K := by
  intro β t σ ht hzero hβ1 hβσ _hσ1 hσ2
  exact h β t σ ht hzero hβ1 hβσ hσ2

/-- **Principal part from the Hadamard product (Phase 196, tier A):** there is
`K ≥ 0` with `ZeroPrincipalPartHyp182Restricted196 K`, unconditionally.

Proof: Phase 195's principal form at `z = σ+it` splits off `ρ₀ = β+it`; every other
zero term has nonnegative real part (dropped), the `ρ₀` term is `≥ 1/(σ-β)`, and the
remaining terms are `O(log(|t|+2))`. -/
theorem exists_zeroPrincipalPartHyp182Restricted196 :
    ∃ K : ℝ, 0 ≤ K ∧ ZeroPrincipalPartHyp182Restricted196 K := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_digamma_le_log_of_half_le_re196
  refine ⟨‖a‖ + 2 + Cd, by positivity, ?_⟩
  intro β t σ ht hzero hβ1 hβσ hσ1 hσ2
  set ρ₀ : ℂ := (β : ℂ) + Complex.I * (t : ℂ) with hρ₀
  set z : ℂ := (σ : ℂ) + Complex.I * (t : ℂ) with hz
  have hρ₀re : ρ₀.re = β := by rw [hρ₀]; simp
  have hρ₀im : ρ₀.im = t := by rw [hρ₀]; simp
  have hzre : z.re = σ := by rw [hz]; simp
  have hzim : z.im = t := by rw [hz]; simp
  have ht0 : t ≠ 0 := by
    intro h
    have h2 : (2 : ℝ) ≤ 0 := by
      have h3 : (2 : ℝ) ≤ |t| := ht
      rw [h] at h3
      simpa using h3
    linarith
  -- the zero has positive real part: a zero with `Re ≤ 0` is a trivial zero on the
  -- real axis, contradicting `|t| ≥ 2`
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
  have hL : 1 ≤ Real.log (|t| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t])]
    linarith [Real.exp_one_lt_d9, abs_nonneg t]
  have hL0 : 0 ≤ Real.log (|t| + 2) := by linarith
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
    have hwim : 1 ≤ |(z / 2).im| := by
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
  have hzInv : (1 / z).re ≤ 1 := by
    have h1 : (1 / z).re ≤ ‖1 / z‖ := Complex.re_le_norm _
    have h2 : ‖1 / z‖ = 1 / ‖z‖ := by rw [norm_div, norm_one]
    have h3 : (2 : ℝ) ≤ ‖z‖ := by
      calc (2 : ℝ) ≤ |t| := ht
        _ = |z.im| := by rw [hzim]
        _ ≤ ‖z‖ := Complex.abs_im_le_norm _
    have h4 : 1 / ‖z‖ ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hz1Inv : (1 / (z - 1)).re ≤ 1 := by
    have h1 : (1 / (z - 1)).re ≤ ‖1 / (z - 1)‖ := Complex.re_le_norm _
    have h2 : ‖1 / (z - 1)‖ = 1 / ‖z - 1‖ := by rw [norm_div, norm_one]
    have h3 : (2 : ℝ) ≤ ‖z - 1‖ := by
      calc (2 : ℝ) ≤ |t| := ht
        _ = |(z - 1).im| := by simp [hzim]
        _ ≤ ‖z - 1‖ := Complex.abs_im_le_norm _
    have h4 : 1 / ‖z - 1‖ ≤ 1 := by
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
  have hLsq : Real.log (|t| + 2) ≤ (Real.log (|t| + 2)) ^ 2 := by nlinarith
  have hKL2 : ‖a‖ + 2 + (1 / 2) * Cd * Real.log (|t| + 2)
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
  have hgoal : 1 / (σ - β) - (‖a‖ + 2 + Cd) * (Real.log (|t| + 2)) ^ 2
      ≤ (logDeriv riemannZeta z).re := by
    rw [hdecomp]
    linarith [hprincipal, hrest, ha, hzInv, hz1Inv, hψre, hπ2, hKL2]
  rwa [logDeriv_apply] at hgoal

end

end ProofGen.Erdos479
