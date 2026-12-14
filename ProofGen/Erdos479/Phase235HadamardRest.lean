module

public import ProofGen.Erdos479.Phase234LChi3ZFR
public import ProofGen.Erdos479.Phase234XiChiAffine
public import ProofGen.Erdos479.Phase196PrincipalPart

/-!
# Erdős Problem 479: Phase 235 — `HadamardRest231` proved: unconditional
# `1/log` zero-free regions for `L(s, χ₃)` and `ζ_{ℚ(ω)}`

**Discovery class 2, problem difficulty 3.** (The idea is the Wave-1
`DISC_1_analytic` Idea 2 / `DISC_2_architecture` Idea 1 combination: it is a real
analytic advance but not a new concept.)

## What is proved

`HadamardRest231` (`Phase231LChi3Hadamard.lean:923`) is the single named input
of the Phase 234 `1/log` zero-free regions. By Phase 233b/234 the entire-log
factorisation of `Ξχ` and even the affine factorisation
`Ξχ z = exp(a + b z) · P_w z` are unconditional
(`xiChiAffineFactorization232_proved234`, `Phase234XiChiAffine.lean:1547`).
From them this file proves:

* **partial fractions** (§2–§3): for `s` off the zero set,
  `logDeriv Ξχ s = b + Σ'_ρ w(ρ)·(1/(s−ρ) + 1/ρ)`, the differentiated form of
  the affine product (Mathlib `logDeriv_tprod_eq_tsum`, already used for `ζ` in
  Phases 190/191);
* **the rest bound** (§4–§5): at `s = σ+it`, `1 < σ ≤ 2`, `|t| ≥ 2`, every
  non-distinguished zero summand has nonnegative real part by the Phase 196
  identity `zeroSummand_re196` (all zeros have `0 < Re ρ < 1 < σ`), so the zero
  sum is dropped; the remaining terms are `Re a ≥ −‖a‖`, the digamma term
  `O(log)` and `log π ≥ 0`, `log 3` a constant. This gives `HadamardRest231`
  with `Kc = ‖b‖ + (log 3)/2 + C_dig/2`;
* **consequences** (§6): `PrincipalPartChi230` for some `Kc ≥ 0`, and the
  `1/log` zero-free regions for `L(s, χ₃)` and the continued `ζ_{ℚ(ω)}` are
  now **unconditional** (`exists_Lchi3_zfr_log_width235`,
  `exists_zetaOmega_ne_zero_log_width235`).

No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped Topology

noncomputable section

/-! ## 1. Digamma bound at `(s+1)/2` for `1 < Re s ≤ 2`, `|Im s| ≥ 2`

The Phase 196 bound `exists_norm_digamma_le_log_of_half_le_re196` covers
`1/2 ≤ Re w ≤ 1`; for the odd character `χ₃` the digamma argument is
`w = (s+1)/2` with `Re w = (σ+1)/2 ∈ (1, 3/2]`, so we need the range up to
`3/2`. On `1 ≤ |Im w| ≤ 2` compactness gives a constant; for `|Im w| ≥ 2` the
Phase 188 bound applies (`−1 ≤ Re w ≤ 2`). -/

/-- **Digamma log bound for `1/2 ≤ Re w ≤ 3/2`, `1 ≤ |Im w|`:** there is `C ≥ 0`
with `‖ψ w‖ ≤ C·log(|Im w| + 2)`. -/
theorem exists_norm_digamma_le_log_of_half_le_re235 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 3 / 2 → 1 ≤ |w.im| →
      ‖Complex.digamma w‖ ≤ C * Real.log (|w.im| + 2) := by
  -- compactness of the region `1/2 ≤ Re ≤ 3/2`, `1 ≤ |Im| ≤ 2`
  have hKcompact : IsCompact {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 3 / 2 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ 2} := by
    have hclosed : IsClosed {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 3 / 2 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ 2} := by
      have h1 : IsClosed {w : ℂ | (1 / 2 : ℝ) ≤ w.re} :=
        isClosed_le continuous_const Complex.continuous_re
      have h2 : IsClosed {w : ℂ | w.re ≤ (3 / 2 : ℝ)} :=
        isClosed_le Complex.continuous_re continuous_const
      have h3 : IsClosed {w : ℂ | (1 : ℝ) ≤ |w.im|} :=
        isClosed_Ici.preimage (continuous_abs.comp Complex.continuous_im)
      have h4 : IsClosed {w : ℂ | |w.im| ≤ (2 : ℝ)} :=
        isClosed_Iic.preimage (continuous_abs.comp Complex.continuous_im)
      convert h1.inter (h2.inter (h3.inter h4)) using 1
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset hclosed ?_
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ 3 / 2 + 2 := by
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.re)]
          linarith
      _ ≤ 4 := by norm_num
  -- continuity of `ψ` on it: `ψ = (Γ')/Γ` with `Γ` analytic and nonzero for `Re > 0`
  have hKcont : ContinuousOn Complex.digamma
      {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 3 / 2 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ 2} := by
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
  obtain ⟨C, hC0, hC⟩ := exists_norm_digamma_le_log188
  refine ⟨max C M + 1, by linarith [le_max_right C M], fun w hw1 hw2 hwim => ?_⟩
  have hlog1 : 1 ≤ Real.log (|w.im| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg w.im])]
    linarith [Real.exp_one_lt_d9, abs_nonneg w.im]
  have hlog0 : 0 ≤ Real.log (|w.im| + 2) := by linarith
  by_cases h2 : 2 ≤ |w.im|
  · have h := hC w (by linarith) (by linarith) h2
    calc ‖Complex.digamma w‖ ≤ C * Real.log (|w.im| + 2) := h
      _ ≤ (max C M + 1) * Real.log (|w.im| + 2) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left C M]) hlog0
  · have h2' : |w.im| ≤ 2 := le_of_lt (not_le.mp h2)
    have hmem : w ∈ {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 3 / 2 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ 2} :=
      ⟨hw1, hw2, hwim, h2'⟩
    have h := hM w hmem
    calc ‖Complex.digamma w‖ ≤ M := h
      _ ≤ max C M + 1 := by linarith [le_max_right C M]
      _ = (max C M + 1) * 1 := (mul_one _).symm
      _ ≤ (max C M + 1) * Real.log (|w.im| + 2) := by
          apply mul_le_mul_of_nonneg_left hlog1
          linarith [le_max_right C M]

/-! ## 2. The zero sum over the strip zeros of `L₃`: summability

The summand is `w(ρ)·(1/(s−ρ) + 1/ρ)`; far out `‖1/(s−ρ) + 1/ρ‖ ≤ 2‖s‖/‖ρ‖²`, and
`Σ w(ρ)/‖ρ‖²` converges (`summable_weightDivNormSqChi232`, Phase 232). -/

/-- **Summability of the log-derivative zero sum** (unconditional): for every `s`,
`Σ_ρ w(ρ)·(1/(s−ρ) + 1/ρ)` is absolutely summable over the strip zeros of `L₃`. -/
theorem summable_zeroSummandChi232 (s : ℂ) :
    Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      (zeroWeightChi232 (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
  refine Summable.of_norm_bounded_eventually
    (g := fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      2 * ‖s‖ * ((zeroWeightChi232 (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) ?_ ?_
  · exact (summable_weightDivNormSqChi232 stripBoundL231_proved232).mul_left _
  · have hfin : ({ρ : {ρ : ℂ // NontrivialLZero232 ρ} | ‖(ρ : ℂ)‖ < 2 * ‖s‖}).Finite := by
      have hsub : Subtype.val '' {ρ : {ρ : ℂ // NontrivialLZero232 ρ} | ‖(ρ : ℂ)‖ < 2 * ‖s‖} ⊆
          (finite_zeroSet232 (2 * ‖s‖)).toFinset := by
        rintro w ⟨ρ, hρ, rfl⟩
        refine (finite_zeroSet232 (2 * ‖s‖)).mem_toFinset.mpr
          ⟨ρ.2.1, ρ.2.2.1, ?_, ρ.2.2.2⟩
        calc |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
          _ ≤ 2 * ‖s‖ := le_of_lt hρ
      exact Set.Finite.of_finite_image
        ((finite_zeroSet232 (2 * ‖s‖)).toFinset.finite_toSet.subset hsub)
        Subtype.val_injective.injOn
    have hev : ∀ᶠ ρ : {ρ : ℂ // NontrivialLZero232 ρ} in cofinite, 2 * ‖s‖ ≤ ‖(ρ : ℂ)‖ := by
      rw [Filter.eventually_cofinite]
      simpa only [not_le] using hfin
    filter_upwards [hev] with ρ hρ
    have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
    have hsρ : s ≠ (ρ : ℂ) := by
      intro h
      have hpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
      rw [h] at hρ
      linarith
    have hzρ0 : s - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hsρ
    have hgeom : ‖(ρ : ℂ)‖ / 2 ≤ ‖s - (ρ : ℂ)‖ := by
      have h := norm_sub_norm_le (ρ : ℂ) s
      rw [norm_sub_rev] at h
      linarith
    have hident : 1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ) = s / ((s - (ρ : ℂ)) * (ρ : ℂ)) := by
      field_simp [hzρ0, hρ0]
      ring
    have hden : (‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖ ≤ ‖s - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖ :=
      mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
    have hpos : 0 < (‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖ := by
      have h := norm_pos_iff.mpr hρ0
      positivity
    calc ‖(zeroWeightChi232 (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        = (zeroWeightChi232 (ρ : ℂ) : ℝ) * (‖s‖ / (‖s - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
          rw [hident, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
      _ ≤ (zeroWeightChi232 (ρ : ℂ) : ℝ) *
            (‖s‖ / ((‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖)) := by
          have hw : (0 : ℝ) ≤ (zeroWeightChi232 (ρ : ℂ) : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (norm_nonneg _) hpos hden) hw
      _ = 2 * ‖s‖ * ((zeroWeightChi232 (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
          have h : ‖(ρ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hρ0
          field_simp

/-! ## 3. Log-derivative of the weighted product

Differentiate the canonical factors of `weightedProductChi232` logarithmically
(Mathlib `logDeriv_tprod_eq_tsum`, the Phase 191 pattern with `Ξχ`-weights). -/

/-- The logarithmic derivative of one weighted canonical factor:
`logDeriv (((1 − z/ρ) exp (z/ρ)) ^ w) z = w·(1/(z−ρ) + 1/ρ)`. -/
theorem logDeriv_weightedFactorChi232 {ρ : {ρ : ℂ // NontrivialLZero232 ρ}} {z : ℂ}
    (hz : z ≠ (ρ : ℂ)) :
    logDeriv (fun w : ℂ => weightedFactorChi232 w ρ) z =
      (zeroWeightChi232 (ρ : ℂ) : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => canonicalFactorChi232 w ρ) z := by
    unfold canonicalFactorChi232
    fun_prop
  have h := logDeriv_fun_pow (f := fun w : ℂ => canonicalFactorChi232 w ρ) hdiff
    (zeroWeightChi232 (ρ : ℂ))
  have hbase : logDeriv (fun w : ℂ => canonicalFactorChi232 w ρ) z =
      1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ) := by
    have hlog := logDeriv_canonicalFactor190 (ρ := (ρ : ℂ)) (nontrivialLZero232_ne_zero ρ) hz
    unfold canonicalFactorChi232
    exact hlog
  rw [hbase] at h
  exact h

/-- **Log-derivative of the weighted product** (unconditional): off the zero set,
`logDeriv P_w z = Σ_ρ w(ρ)·(1/(z−ρ) + 1/ρ)`. -/
theorem logDeriv_weightedProductChi232 (z : ℂ)
    (hz : ∀ ρ : {ρ : ℂ // NontrivialLZero232 ρ}, z ≠ (ρ : ℂ)) :
    logDeriv weightedProductChi232 z =
      ∑' ρ : {ρ : ℂ // NontrivialLZero232 ρ},
        (zeroWeightChi232 (ρ : ℂ) : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
  have hf : ∀ ρ : {ρ : ℂ // NontrivialLZero232 ρ},
      (fun w : ℂ => weightedFactorChi232 w ρ) z ≠ 0 :=
    fun ρ => weightedFactorChi232_ne_zero (hz ρ)
  have hd : ∀ ρ : {ρ : ℂ // NontrivialLZero232 ρ},
      DifferentiableOn ℂ (fun w : ℂ => weightedFactorChi232 w ρ) Set.univ := by
    intro ρ
    exact (by
      unfold weightedFactorChi232 canonicalFactorChi232
      fun_prop : Differentiable ℂ (fun w : ℂ => weightedFactorChi232 w ρ)).differentiableOn
  have hm : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      logDeriv (fun w : ℂ => weightedFactorChi232 w ρ) z := by
    have hcongr : (fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
        logDeriv (fun w : ℂ => weightedFactorChi232 w ρ) z) =
        fun (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) =>
          (zeroWeightChi232 (ρ : ℂ) : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
      funext ρ
      exact logDeriv_weightedFactorChi232 (hz ρ)
    rw [hcongr]
    exact summable_zeroSummandChi232 z
  have htend : MultipliableLocallyUniformlyOn
      (fun (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) (w : ℂ) => weightedFactorChi232 w ρ)
      Set.univ :=
    multipliableLocallyUniformlyOn_weightedFactorChi232 stripBoundL231_proved232
  have hnez : (∏' ρ : {ρ : ℂ // NontrivialLZero232 ρ}, weightedFactorChi232 z ρ) ≠ 0 := by
    simpa only [weightedProductChi232, weightedFactorChi232, canonicalFactorChi232] using
      weightedProductChi232_ne_zero_off stripBoundL231_proved232 z hz
  have h := logDeriv_tprod_eq_tsum (s := Set.univ) isOpen_univ (Set.mem_univ z)
    hf hd hm htend hnez
  beta_reduce at h
  have hfunc : weightedProductChi232 = fun x =>
      ∏' ρ : {ρ : ℂ // NontrivialLZero232 ρ}, weightedFactorChi232 x ρ := rfl
  rw [hfunc, h]
  exact tsum_congr fun ρ => logDeriv_weightedFactorChi232 (hz ρ)

/-! ## 4. Partial fractions for `logDeriv Ξχ` from the affine factorisation -/

/-- **Partial fractions for `logDeriv Ξχ`** (unconditional): if
`Ξχ z = exp(A + B z)·P_w z`, then for `s` off the zero set
`logDeriv Ξχ s = B + Σ'_ρ w(ρ)·(1/(s−ρ) + 1/ρ)`. -/
theorem logDeriv_XiChi_eq235 {A B : ℂ}
    (hfact : ∀ z : ℂ, XiChi231 z = Complex.exp (A + B * z) * weightedProductChi232 z)
    {s : ℂ} (hs : ∀ ρ : {ρ : ℂ // NontrivialLZero232 ρ}, s ≠ (ρ : ℂ)) :
    logDeriv XiChi231 s =
      B + ∑' ρ : {ρ : ℂ // NontrivialLZero232 ρ},
        (zeroWeightChi232 (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
  have hP : weightedProductChi232 s ≠ 0 :=
    weightedProductChi232_ne_zero_off stripBoundL231_proved232 s hs
  have hfun : XiChi231 =
      fun z => Complex.exp (A + B * z) * weightedProductChi232 z := funext hfact
  rw [hfun,
    logDeriv_mul_lambda195 (f := fun z : ℂ => Complex.exp (A + B * z))
      (g := weightedProductChi232) (x := s) (Complex.exp_ne_zero _) hP (by fun_prop)
      (differentiable_weightedProductChi232 stripBoundL231_proved232 s)]
  have hA : (fun z : ℂ => Complex.exp (A + B * z)) =
      fun z => Complex.exp (B * z + A) := by
    funext z
    rw [add_comm]
  rw [hA, logDeriv_exp_affine195]
  rw [logDeriv_weightedProductChi232 s hs]

/-- **Nonnegativity of one zero summand at `Re z ≥ 1`**: for a zero `ρ` with
`0 < Re ρ < 1` and `1 ≤ Re z`, `Re(w·(1/(z−ρ) + 1/ρ)) ≥ 0` (Phase 196
`zeroSummand_re196` with both summands nonnegative). -/
theorem zeroSummand_re_nonneg235 (w : ℕ) {z ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hz : 1 ≤ z.re) :
    0 ≤ ((w : ℂ) * (1 / (z - ρ) + 1 / ρ)).re := by
  rw [zeroSummand_re196]
  refine mul_nonneg (by positivity) ?_
  have h1 : 0 ≤ (z.re - ρ.re) / ‖z - ρ‖ ^ 2 :=
    div_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ ρ.re / ‖ρ‖ ^ 2 := div_nonneg hρ0.le (by positivity)
  linarith

/-! ## 5. The rest inequality

At `s = σ+it`, `1 < σ ≤ 2`, `|t| ≥ 2`, with `ρ₀ = β+it` a zero: every other zero
summand has nonnegative real part (all zeros satisfy `0 < Re ρ < 1 < σ`), the
distinguished `w₀/ρ₀` term is `≥ 0` (`β > 0`), `Re a ≥ −‖a‖`, `log π ≥ 0`, and
the digamma term is `≥ −(1/2)·C_d·log(|t|+2)`. -/

/-- **The rest inequality for `Ξχ`** (unconditional): for any zero type `Ω`
mapping into the strip zeros of `L₃` with multiplicities `w`, the real part of the
distinguished-zero-free Hadamard rest expression is `≥ −Kc·log(|t|+2)` with
`Kc = ‖B‖ + (log 3)/2 + C_d/2`. -/
theorem rest_bound235 {Ω : Type} (ρ : Ω → ℂ) (w : Ω → ℕ) {B : ℂ} {Cd : ℝ}
    (hCd0 : 0 ≤ Cd)
    (hCd : ∀ u : ℂ, 1 / 2 ≤ u.re → u.re ≤ 3 / 2 → 1 ≤ |u.im| →
      ‖Complex.digamma u‖ ≤ Cd * Real.log (|u.im| + 2))
    (hzero : ∀ ω, NontrivialLZero232 (ρ ω))
    (β t σ : ℝ)
    (hsumm : Summable fun ω => (w ω : ℂ) *
      (1 / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ ω) + 1 / (ρ ω)))
    (ω0 : Ω)
    (ht2 : 2 ≤ |t|) (hρ0eq : ρ ω0 = (β : ℂ) + (t : ℂ) * Complex.I)
    (_hβσ : β < σ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    -(‖B‖ + (1 / 2) * Real.log 3 + (1 / 2) * Cd) * Real.log (|t| + 2) ≤
      (B + (w ω0 : ℂ) / (ρ ω0) +
        ∑' ω : Ω,
          (if ω = ω0 then 0 else
            (w ω : ℂ) *
              (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ ω) + 1 / (ρ ω)))
        - (1 / 2) * Complex.log (3 : ℂ) + (1 / 2) * Complex.log (Real.pi : ℂ)
        - (1 / 2) * Complex.digamma ((((σ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)).re := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hβpos : 0 < β := by
    have h := (hzero ω0).1
    rw [hρ0eq] at h
    simpa using h
  have hβlt1 : β < 1 := by
    have h := (hzero ω0).2.1
    rw [hρ0eq] at h
    simpa using h
  have hρ0re : (ρ ω0).re = β := by rw [hρ0eq]; simp
  -- the zero-summand function
  set f : Ω → ℂ := fun ω =>
    (w ω : ℂ) * (1 / (s - ρ ω) + 1 / (ρ ω)) with hf
  have hsumm' : Summable f := by
    rw [hf]
    rw [hsdef]
    exact hsumm
  have hsingle : Summable fun ω : Ω => if ω = ω0 then f ω else 0 := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
      (s := ({ω0} : Finset Ω))
      (f := fun ω : Ω => if ω = ω0 then f ω else 0)
      (fun b hb => by
        rw [Finset.mem_singleton] at hb
        exact ite_eq_right (by tauto))
    exact h.summable
  have hite : Summable fun ω : Ω => if ω = ω0 then 0 else f ω := by
    have h1 : Summable fun ω : Ω => f ω - (if ω = ω0 then f ω else 0) :=
      hsumm'.sub hsingle
    have h2 : (fun ω : Ω => f ω - (if ω = ω0 then f ω else 0)) =
        fun ω => if ω = ω0 then 0 else f ω := by
      funext ω
      by_cases h : ω = ω0 <;> simp [h]
    rwa [h2] at h1
  -- the non-distinguished zero sum has nonnegative real part
  have hrest_nonneg : 0 ≤ (∑' ω : Ω, if ω = ω0 then 0 else f ω).re := by
    rw [Complex.re_tsum hite]
    apply tsum_nonneg
    intro ω
    by_cases h : ω = ω0
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [hf]
      have hsre : s.re = σ := by rw [hsdef]; simp
      exact zeroSummand_re_nonneg235 _ (hzero ω).1 (hzero ω).2.1 (by rw [hsre]; exact hσ1.le)
  -- the distinguished `w₀/ρ₀` term is nonnegative
  have hw0term : 0 ≤ ((w ω0 : ℂ) / (ρ ω0)).re := by
    have hmain_re : ((w ω0 : ℂ) / (ρ ω0)).re =
        (w ω0 : ℝ) * β / ‖(ρ ω0)‖ ^ 2 := by
      rw [Complex.div_re]
      simp only [Complex.natCast_re, Complex.natCast_im, zero_mul,
        Complex.normSq_eq_norm_sq]
      rw [hρ0re]
      simp
    rw [hmain_re]
    exact div_nonneg (mul_nonneg (by positivity) hβpos.le) (by positivity)
  -- the digamma term
  have hψ : ‖Complex.digamma ((s + 1) / 2)‖ ≤ Cd * Real.log (|t| + 2) := by
    have hre : ((s + 1) / 2).re = (σ + 1) / 2 := by
      rw [hsdef, Complex.div_re]
      simp
      ring
    have him : ((s + 1) / 2).im = t / 2 := by
      rw [hsdef, Complex.div_im]
      simp
      ring
    have h := hCd ((s + 1) / 2) (by rw [hre]; linarith) (by rw [hre]; linarith) (by
      rw [him, abs_div]
      norm_num
      linarith [abs_nonneg t, ht2])
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ hCd0
    apply Real.log_le_log (by positivity)
    rw [him, abs_div]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2]
    linarith [abs_nonneg t]
  -- the elementary terms
  have ha : -‖B‖ ≤ B.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm B)).1
    linarith
  have hψre : -(1 / 2 : ℝ) * (Complex.digamma ((s + 1) / 2)).re ≥
      -(1 / 2 : ℝ) * (Cd * Real.log (|t| + 2)) := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (Complex.digamma ((s + 1) / 2)))).2
    nlinarith
  have hlog3 : (Complex.log (3 : ℂ)).re = Real.log 3 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.log_ofReal_re]
  have hπ : 0 ≤ (Complex.log (Real.pi : ℂ)).re := by
    rw [Complex.log_ofReal_re]
    exact Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hL1 : 1 ≤ Real.log (|t| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t])]
    linarith [Real.exp_one_lt_d9, abs_nonneg t]
  -- the real part of the whole expression
  have hdecomp :
      (B + (w ω0 : ℂ) / (ρ ω0) +
        ∑' ω : Ω,
          (if ω = ω0 then 0 else
            (w ω : ℂ) *
              (1 / (s - ρ ω) + 1 / (ρ ω)))
        - (1 / 2) * Complex.log (3 : ℂ) + (1 / 2) * Complex.log (Real.pi : ℂ)
        - (1 / 2) * Complex.digamma ((s + 1) / 2)).re =
      B.re + ((w ω0 : ℂ) / (ρ ω0)).re
        + (∑' ω : Ω, if ω = ω0 then 0 else f ω).re
        - (1 / 2) * (Complex.log (3 : ℂ)).re + (1 / 2) * (Complex.log (Real.pi : ℂ)).re
        - (1 / 2) * (Complex.digamma ((s + 1) / 2)).re := by
    rw [hf]
    have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    have hhalfim : ((1 / 2 : ℂ)).im = 0 := by norm_num
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, hhalf, hhalfim]
    ring
  rw [hdecomp]
  have hK : ‖B‖ + (1 / 2) * Real.log 3 + (1 / 2) * (Cd * Real.log (|t| + 2)) ≤
      (‖B‖ + (1 / 2) * Real.log 3 + (1 / 2) * Cd) * Real.log (|t| + 2) := by
    have h1 : ‖B‖ ≤ ‖B‖ * Real.log (|t| + 2) := by
      calc ‖B‖ = ‖B‖ * 1 := (mul_one _).symm
        _ ≤ ‖B‖ * Real.log (|t| + 2) :=
            mul_le_mul_of_nonneg_left hL1 (norm_nonneg B)
    have h2 : (1 / 2) * Real.log 3 ≤ (1 / 2) * Real.log 3 * Real.log (|t| + 2) := by
      calc (1 / 2) * Real.log 3 = (1 / 2) * Real.log 3 * 1 := (mul_one _).symm
        _ ≤ (1 / 2) * Real.log 3 * Real.log (|t| + 2) := by
            apply mul_le_mul_of_nonneg_left hL1
            have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
            linarith
    nlinarith
  linarith [ha, hw0term, hrest_nonneg, hψre, hlog3, hπ, hK]

/-! ## 6. `HadamardRest231` proved, and the unconditional zero-free regions -/

/-- **`HadamardRest231` proved** (Phase 235, unconditional): with
`Ω = {ρ // NontrivialLZero232 ρ}`, `ρ` the inclusion, `w` the `Ξχ`-multiplicity,
`a` the linear coefficient of the affine factorisation and
`Kc = ‖a‖ + (log 3)/2 + C_dig/2`. -/
theorem hadamardRest231_proved235 : HadamardRest231 := by
  obtain ⟨A, B, _hmult, hfact⟩ := xiChiAffineFactorization232_proved234
  obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_digamma_le_log_of_half_le_re235
  refine ⟨{ρ : ℂ // NontrivialLZero232 ρ}, Subtype.val,
    fun ω => zeroWeightChi232 (ω : ℂ), B,
    ‖B‖ + (1 / 2) * Real.log 3 + (1 / 2) * Cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hB : 0 ≤ ‖B‖ := norm_nonneg B
    linarith
  · intro ω
    exact (XiChi231_eq_zero_iff_nontrivialLZero232 _).mpr ω.2
  · intro ω
    exact one_le_zeroWeightChi232 ((XiChi231_eq_zero_iff_nontrivialLZero232 _).mpr ω.2)
  · intro s hs
    exact ⟨⟨s, (XiChi231_eq_zero_iff_nontrivialLZero232 s).mp hs⟩, rfl⟩
  · intro s hs
    exact logDeriv_XiChi_eq235 hfact hs
  · intro s
    exact summable_zeroSummandChi232 s
  · intro β t σ ω0 ht2 hρ0 hβσ hσ1 hσ2
    exact rest_bound235 (B := B) Subtype.val (fun ω => zeroWeightChi232 (ω : ℂ)) hCd0 hCd
      (fun ω => ω.2) β t σ
      (summable_zeroSummandChi232 ((σ : ℂ) + (t : ℂ) * Complex.I))
      ω0 ht2 hρ0 hβσ hσ1 hσ2

/-- **`HadamardXiChi231` proved** (Phase 235), as a consequence of the rest package. -/
theorem hadamardXiChi231_proved235 : HadamardXiChi231 :=
  hadamardXiChi231_of_hadamardRest231 hadamardRest231_proved235

/-- **The Phase 230 principal part is now unconditional** (Phase 235): there is
`Kc ≥ 0` with `PrincipalPartChi230 Kc`. -/
theorem exists_principalPartChi230_235 : ∃ Kc : ℝ, 0 ≤ Kc ∧ PrincipalPartChi230 Kc :=
  principalPartChi230_of_hadamard231 hadamardRest231_proved235

/-- **Unconditional `1/log` zero-free region for `L(s, χ₃)`** (Phase 235): there
is `c > 0` with `L(s,χ₃) ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 − c/log(|Im s|+2)`. -/
theorem exists_Lchi3_zfr_log_width235 :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0 :=
  exists_Lchi3_zfr_log_width234 hadamardRest231_proved235

/-- **Unconditional `1/log` zero-free region for the continued
`ζ_{ℚ(ω)}`** (Phase 235): there are `c > 0`, `κ > 0` with
`zetaExtension ℚ(ω) κ s ≠ 0` for `|Im s| ≥ 2` and `Re s ≥ 1 − c/log(|Im s|+2)`. -/
theorem exists_zetaOmega_ne_zero_log_width235 :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 :=
  exists_zetaOmega_ne_zero_log_width234 hadamardRest231_proved235

end

end ProofGen.Erdos479
