module

public import ProofGen.Erdos479.Phase77WienerIkehara

/-!
# Erdős Problem 479: Phase 78 — nonvanishing from continuation (3-4-1)

Phase 44 roadmap (iii): under `ZetaKContinuationHyp K`, prove
`ZetaKNonvanishingHyp K` by the classical 3-4-1 inequality for
`ζ_K(s) = exp(LSeries (Λ_K / log) s)` (`Re s > 1`, Phase 77), then
pass to the limit `σ → 1⁺` at a hypothetical zero `1 + it₀`, `t₀ ≠ 0`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology
open Filter

variable (K : Type*) [Field K] [NumberField K]

/-- **Uniqueness of right extensions**: any two extensions of
`(s−1)ζ_K` to `{Re s ≥ 1}` agree there.  They agree on `{Re s > 1}`
(both equal `(s−1)ζ_K`) and are continuous on `{Re s ≥ 1}`, whose
points are limits from `{Re s > 1}` (shift by `1/(n+1)`);
`Set.EqOn.of_subset_closure` closes the argument. -/
theorem eqOn_of_isZetaKRightExtension {H₁ H₂ : ℂ → ℂ} {κ₁ κ₂ : ℝ}
    (h₁ : IsZetaKRightExtension K H₁ κ₁) (h₂ : IsZetaKRightExtension K H₂ κ₂) :
    Set.EqOn H₁ H₂ {s | 1 ≤ s.re} := by
  obtain ⟨heq₁, hcont₁, -, -, -, -⟩ := h₁
  obtain ⟨heq₂, hcont₂, -, -, -, -⟩ := h₂
  have hEq : Set.EqOn H₁ H₂ {s : ℂ | 1 < s.re} := by
    intro s hs
    rw [heq₁ s hs, heq₂ s hs]
  have hst : {s : ℂ | 1 < s.re} ⊆ {s : ℂ | 1 ≤ s.re} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    exact hs.le
  have hts : {s : ℂ | 1 ≤ s.re} ⊆ closure {s : ℂ | 1 < s.re} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    have hlimℝ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlimℂ : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp hlimℝ
      simp only [Complex.ofReal_zero] at h
      exact h
    have htend : Tendsto (fun n : ℕ => s + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 s) := by
      simpa using tendsto_const_nhds.add hlimℂ
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun n => ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re]
    linarith
  exact hEq.of_subset_closure hcont₁ hcont₂ hst hts

/-- `LSeriesSummable` for `Λ_K / log` at `Re s > 1`, from the abscissa
computation of Phase 77 (`abscissaOfAbsConv_logMul` + `LambdaK` bound). -/
theorem lseriesSummable_LambdaKOverLog {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (LambdaKOverLog K) s := by
  have habs : LSeries.abscissaOfAbsConv (LambdaKOverLog K) < s.re := by
    have h1 : LSeries.abscissaOfAbsConv (LambdaKOverLog K) =
        LSeries.abscissaOfAbsConv (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ)) := by
      rw [← LSeries.abscissaOfAbsConv_logMul, logMul_LambdaKOverLog K]
    rw [h1]
    exact lt_of_le_of_lt (abscissaOfAbsConv_LambdaK_le_one K) (by exact_mod_cast hs)
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re habs

/-- For `n ≥ 2`, `Λ_K(n)/log n` is the cast of the real quotient
`(Λ_K n)/(log n)` (both sides `0` at `n = 0, 1`, but only `n ≥ 2` is
needed). -/
theorem LambdaKOverLog_eq_ofReal {n : ℕ} (hn : 2 ≤ n) :
    LambdaKOverLog K n = (((LambdaK K n / Real.log (n : ℝ)) : ℝ) : ℂ) := by
  have hlogcast : Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) := by
    rw [show ((n : ℕ) : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_log (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
  unfold LambdaKOverLog
  rw [hlogcast, Complex.ofReal_div]

/-- Real part of the `n`-th term of `LSeries (Λ_K/log)` at `s`, for
`n ≥ 2`:  `(Λ_K n / log n) · n^{-Re s} · cos((Im s)·log n)`. -/
theorem term_LambdaKOverLog_re {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    (LSeries.term (LambdaKOverLog K) s n).re =
      (LambdaK K n / Real.log (n : ℝ)) * ((n : ℝ) ^ (-s.re)) *
        Real.cos (s.im * Real.log (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) := by
    rw [show ((n : ℕ) : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_log (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
  have h1 : ((n : ℂ) ^ (-s)) =
      Complex.exp (((Real.log (n : ℝ)) : ℂ) * (-s)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0), hlog]
  rw [LSeries.term_of_ne_zero hn0, LambdaKOverLog_eq_ofReal K hn, div_eq_mul_inv,
    ← Complex.cpow_neg, h1]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.exp_re]
  have hre : (((Real.log (n : ℝ)) : ℂ) * (-s)).re = Real.log (n : ℝ) * (-s.re) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, sub_zero]
  have him : (((Real.log (n : ℝ)) : ℂ) * (-s)).im = -(Real.log (n : ℝ) * s.im) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, add_zero]
    ring
  rw [hre, him, Real.cos_neg, Real.rpow_def_of_pos hnR, mul_comm s.im (Real.log (n : ℝ))]
  ring

/-- Per-term 3-4-1 inequality: the `n`-th combined real-part term is
nonnegative, since for `n ≥ 2` it is
`c_n n^{-σ} (3 + 4cos θ + cos 2θ)` with `c_n ≥ 0` and
`3 + 4cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0`, and the `n = 0, 1` terms
vanish. -/
theorem three_four_one_term_nonneg {σ t : ℝ} (n : ℕ) :
    0 ≤ 3 * (LSeries.term (LambdaKOverLog K) (σ : ℂ) n).re +
      4 * (LSeries.term (LambdaKOverLog K) ((σ : ℂ) + (t : ℂ) * Complex.I) n).re +
      (LSeries.term (LambdaKOverLog K) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
  by_cases hn2 : 2 ≤ n
  · have hlognn : (0 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hA : 0 ≤ (LambdaK K n / Real.log (n : ℝ)) * ((n : ℝ) ^ (-σ)) :=
      mul_nonneg (div_nonneg (LambdaK_nonneg K n) hlognn)
        (Real.rpow_nonneg (by positivity) _)
    have hre0 : ((σ : ℂ)).re = σ := Complex.ofReal_re σ
    have hre1 : (((σ : ℂ) + (t : ℂ) * Complex.I)).re = σ := by simp
    have hre2 : (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re = σ := by simp
    have him0 : ((σ : ℂ)).im = 0 := Complex.ofReal_im σ
    have him1 : (((σ : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
    have him2 : (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).im = 2 * t := by simp
    rw [term_LambdaKOverLog_re K hn2 (σ : ℂ),
      term_LambdaKOverLog_re K hn2 ((σ : ℂ) + (t : ℂ) * Complex.I),
      term_LambdaKOverLog_re K hn2 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I),
      hre0, hre1, hre2, him0, him1, him2, zero_mul, Real.cos_zero]
    have htrig : 0 ≤ 3 + 4 * Real.cos (t * Real.log (n : ℝ)) +
        Real.cos (2 * t * Real.log (n : ℝ)) := by
      have hc2 : Real.cos (2 * (t * Real.log (n : ℝ))) =
          2 * (Real.cos (t * Real.log (n : ℝ))) ^ 2 - 1 := Real.cos_two_mul _
      have harg : 2 * t * Real.log (n : ℝ) = 2 * (t * Real.log (n : ℝ)) := by ring
      rw [harg, hc2]
      nlinarith [sq_nonneg (Real.cos (t * Real.log (n : ℝ)) + 1)]
    have heq : 3 * ((LambdaK K n / Real.log (n : ℝ)) * ((n : ℝ) ^ (-σ)) * 1) +
        4 * ((LambdaK K n / Real.log (n : ℝ)) * ((n : ℝ) ^ (-σ)) *
          Real.cos (t * Real.log (n : ℝ))) +
        ((LambdaK K n / Real.log (n : ℝ)) * ((n : ℝ) ^ (-σ)) *
          Real.cos (2 * t * Real.log (n : ℝ))) =
        ((LambdaK K n / Real.log (n : ℝ)) * ((n : ℝ) ^ (-σ))) *
          (3 + 4 * Real.cos (t * Real.log (n : ℝ)) +
            Real.cos (2 * t * Real.log (n : ℝ))) := by ring
    rw [heq]
    exact mul_nonneg hA htrig
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · simp
    · have hf1 : LambdaKOverLog K 1 = 0 := by
        simp [LambdaKOverLog, LambdaK_one K]
      simp [hf1]

/-- **The 3-4-1 inequality** (`Re s > 1`): for `σ > 1`,
`3·Re L(σ) + 4·Re L(σ+it) + Re L(σ+2it) ≥ 0` where
`L = LSeries (Λ_K/log)`.  Proved by combining the three absolutely
convergent real-part tsums (via `Complex.re_tsum` / `Complex.hasSum_re`)
into a single tsum of nonnegative terms. -/
theorem three_four_one_re_nonneg {σ t : ℝ} (hσ : 1 < σ) :
    0 ≤ 3 * (LSeries (LambdaKOverLog K) (σ : ℂ)).re +
      4 * (LSeries (LambdaKOverLog K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
      (LSeries (LambdaKOverLog K) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    have hre1 : (((σ : ℂ) + (t : ℂ) * Complex.I)).re = σ := by simp
    rw [hre1]; exact hσ
  have hs2 : 1 < (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re := by
    have hre2 : (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re = σ := by simp
    rw [hre2]; exact hσ
  have hsum0 := lseriesSummable_LambdaKOverLog K hs0
  have hsum1 := lseriesSummable_LambdaKOverLog K hs1
  have hsum2 := lseriesSummable_LambdaKOverLog K hs2
  have hre0 : Summable (fun n : ℕ =>
      (LSeries.term (LambdaKOverLog K) (σ : ℂ) n).re) :=
    (Complex.hasSum_re hsum0.hasSum).summable
  have hre1 : Summable (fun n : ℕ =>
      (LSeries.term (LambdaKOverLog K) ((σ : ℂ) + (t : ℂ) * Complex.I) n).re) :=
    (Complex.hasSum_re hsum1.hasSum).summable
  have hre2 : Summable (fun n : ℕ =>
      (LSeries.term (LambdaKOverLog K) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re) :=
    (Complex.hasSum_re hsum2.hasSum).summable
  have hcomb : 3 * (LSeries (LambdaKOverLog K) (σ : ℂ)).re +
        4 * (LSeries (LambdaKOverLog K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
        (LSeries (LambdaKOverLog K) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re =
      ∑' n : ℕ, (3 * (LSeries.term (LambdaKOverLog K) (σ : ℂ) n).re +
        4 * (LSeries.term (LambdaKOverLog K) ((σ : ℂ) + (t : ℂ) * Complex.I) n).re +
        (LSeries.term (LambdaKOverLog K)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re) := by
    have e0 : (LSeries (LambdaKOverLog K) (σ : ℂ)).re =
        ∑' n : ℕ, (LSeries.term (LambdaKOverLog K) (σ : ℂ) n).re := by
      unfold LSeries
      exact Complex.re_tsum hsum0
    have e1 : (LSeries (LambdaKOverLog K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
        ∑' n : ℕ, (LSeries.term (LambdaKOverLog K)
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re := by
      unfold LSeries
      exact Complex.re_tsum hsum1
    have e2 : (LSeries (LambdaKOverLog K)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re =
        ∑' n : ℕ, (LSeries.term (LambdaKOverLog K)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
      unfold LSeries
      exact Complex.re_tsum hsum2
    rw [e0, e1, e2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hre0.mul_left 3).tsum_add (hre1.mul_left 4),
      ← ((hre0.mul_left 3).add (hre1.mul_left 4)).tsum_add hre2]
  rw [hcomb]
  exact tsum_nonneg fun n => three_four_one_term_nonneg K n

/-- **Product form of 3-4-1**: for `σ > 1`,
`‖ζ_K(σ)‖³ ‖ζ_K(σ+it)‖⁴ ‖ζ_K(σ+2it)‖ ≥ 1`, by exponentiating the
3-4-1 inequality for `Re LSeries (Λ_K/log)` using
`ζ_K = exp(LSeries (Λ_K/log))` (Phase 77) and `Complex.norm_exp`. -/
theorem norm_dedekindZeta_product_ge_one {σ t : ℝ} (hσ : 1 < σ) :
    1 ≤ ‖NumberField.dedekindZeta K (σ : ℂ)‖ ^ 3 *
      ‖NumberField.dedekindZeta K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
      ‖NumberField.dedekindZeta K ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖ := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    have hre1 : (((σ : ℂ) + (t : ℂ) * Complex.I)).re = σ := by simp
    rw [hre1]; exact hσ
  have hs2 : 1 < (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re := by
    have hre2 : (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re = σ := by simp
    rw [hre2]; exact hσ
  have hz0 : ‖NumberField.dedekindZeta K (σ : ℂ)‖ =
      Real.exp ((LSeries (LambdaKOverLog K) (σ : ℂ)).re) := by
    rw [← exp_lseries_LambdaKOverLog_eq K hs0, Complex.norm_exp]
  have hz1 : ‖NumberField.dedekindZeta K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      Real.exp ((LSeries (LambdaKOverLog K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re) := by
    rw [← exp_lseries_LambdaKOverLog_eq K hs1, Complex.norm_exp]
  have hz2 : ‖NumberField.dedekindZeta K ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖ =
      Real.exp ((LSeries (LambdaKOverLog K)
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re) := by
    rw [← exp_lseries_LambdaKOverLog_eq K hs2, Complex.norm_exp]
  rw [hz0, hz1, hz2, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_add]
  refine Real.one_le_exp_iff.mpr ?_
  have h := three_four_one_re_nonneg K hσ (t := t)
  simpa only [Nat.cast_ofNat] using h

/-- **Nonvanishing for the continuation extension**: if `H` is a right
extension of `(s−1)ζ_K` (Phase 77) and `t₀ ≠ 0`, then
`H(1 + it₀) ≠ 0`.  Suppose `H(1 + it₀) = 0`.  For real `σ > 1` the
3-4-1 product `‖ζ_K(σ)‖³‖ζ_K(σ+it₀)‖⁴‖ζ_K(σ+2it₀)‖ ≥ 1`.  But
`ζ_K(s) = H(s)/(s−1)` on `Re s > 1`, and as `σ → 1⁺`:
`‖ζ_K(σ)‖ ≤ (κ+1)/(σ−1)` (continuity at `1`),
`‖ζ_K(σ+it₀)‖ ≤ (C/|t₀|)(σ−1)` (mean-value bound for `H` on the
compact convex set `closedBall(1+it₀,1) ∩ {Re ≥ 1}`, using
`H(1+it₀) = 0` and `‖(σ−1)+it₀‖ ≥ |t₀|`), and `‖ζ_K(σ+2it₀)‖` is
bounded (continuity at `1+2it₀`, denominator `≥ 2|t₀|`).  Hence the
product is `O(σ−1) → 0`, contradicting `≥ 1`. -/
theorem ne_zero_of_isZetaKRightExtension {H : ℂ → ℂ} {κ : ℝ}
    (hHext : IsZetaKRightExtension K H κ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    H (1 + (t₀ : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  obtain ⟨heq, -, hdiff, hderivcont, hH1, hκpos⟩ := hHext
  have ht₀abs : (0 : ℝ) < |t₀| := abs_pos.mpr ht₀
  set a : ℂ := 1 + (t₀ : ℂ) * Complex.I with ha_def
  set T : Set ℂ := Metric.closedBall a 1 ∩ {s | 1 ≤ s.re} with hT_def
  have haT : a ∈ T := by
    refine ⟨Metric.mem_closedBall_self (by norm_num), ?_⟩
    rw [ha_def]
    simp
  have hTcompact : IsCompact T :=
    (isCompact_closedBall a 1).inter_right
      (isClosed_le continuous_const Complex.continuous_re)
  have hTconvex : Convex ℝ T :=
    (convex_closedBall a 1).inter (convex_halfSpace_re_ge 1)
  obtain ⟨C, hC⟩ := hTcompact.exists_bound_of_continuousOn
    (hderivcont.mono Set.inter_subset_right)
  have hCnn : 0 ≤ C := le_trans (norm_nonneg _) (hC a haT)
  -- Mean-value bound `‖H(σ+it₀)‖ ≤ C(σ−1)` for `1 < σ ≤ 2`.
  have hMVT : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖H ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ≤ C * (σ - 1) := by
    intro σ hσ1 hσ2
    have hpa : ((σ : ℂ) + (t₀ : ℂ) * Complex.I) - a = ((σ - 1 : ℝ) : ℂ) := by
      rw [ha_def]
      push_cast
      ring
    have hpT : ((σ : ℂ) + (t₀ : ℂ) * Complex.I) ∈ T := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, hpa, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ - 1)]
        linarith
      · simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero,
          add_zero]
        exact hσ1.le
    have hdiffT : ∀ x ∈ T, DifferentiableAt ℂ H x := by
      intro x hx
      rw [hT_def] at hx
      exact hdiff x hx.2
    have hmvt := hTconvex.norm_image_sub_le_of_norm_deriv_le
      hdiffT (fun x hx => hC x hx) haT hpT
    rw [hzero, sub_zero, hpa, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ - 1)] at hmvt
    exact hmvt
  -- Continuity bounds along the real axis.
  have hcastlim : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    have h : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (((1 : ℝ)) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h
  have hid : Tendsto (fun σ : ℝ => σ) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hev0 : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), ‖H (σ : ℂ)‖ ≤ κ + 1 := by
    have hlim0 : Tendsto (fun σ : ℝ => H (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (κ : ℂ)) := by
      have hc := (hdiff 1 (by simp)).continuousAt.tendsto.comp hcastlim
      rwa [hH1] at hc
    have hlim0n : Tendsto (fun σ : ℝ => ‖H (σ : ℂ)‖) (𝓝[>] (1 : ℝ)) (𝓝 κ) := by
      have h := (continuous_norm.tendsto _).comp hlim0
      simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hκpos] at h
      exact h
    exact (hlim0n.eventually_lt_const (by linarith : κ < κ + 1)).mono fun σ hσ => hσ.le
  set b : ℂ := 1 + ((2 * t₀ : ℝ) : ℂ) * Complex.I with hb_def
  have hev2 : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ‖H ((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)‖ ≤ ‖H b‖ + 1 := by
    have hptlim : Tendsto (fun σ : ℝ => (σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)
        (𝓝[>] (1 : ℝ)) (𝓝 b) := by
      rw [hb_def]
      exact hcastlim.add_const _
    have hlim2 : Tendsto
        (fun σ : ℝ => H ((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I))
        (𝓝[>] (1 : ℝ)) (𝓝 (H b)) :=
      (hdiff b (by rw [hb_def]; simp)).continuousAt.tendsto.comp hptlim
    have hlim2n : Tendsto
        (fun σ : ℝ => ‖H ((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)‖)
        (𝓝[>] (1 : ℝ)) (𝓝 ‖H b‖) := by
      have h := (continuous_norm.tendsto _).comp hlim2
      simp only [Function.comp_def] at h
      exact h
    exact (hlim2n.eventually_lt_const (by linarith : ‖H b‖ < ‖H b‖ + 1)).mono
      fun σ hσ => hσ.le
  -- `ζ_K(s) = H(s)/(s−1)` in norm, for `Re s > 1`.
  have hz_eq : ∀ {s : ℂ}, 1 < s.re →
      ‖NumberField.dedekindZeta K s‖ = ‖H s‖ / ‖s - 1‖ := by
    intro s hs
    have hs1ne : s - 1 ≠ (0 : ℂ) := by
      intro hsub
      have hre : s.re = 1 := by
        have h := congrArg Complex.re hsub
        simp at h
        linarith
      linarith
    calc ‖NumberField.dedekindZeta K s‖
        = ‖(s - 1) * NumberField.dedekindZeta K s‖ / ‖s - 1‖ := by
          rw [norm_mul, mul_div_cancel_left₀ _
            (norm_ne_zero_iff.mpr hs1ne)]
      _ = ‖H s‖ / ‖s - 1‖ := by rw [← heq s hs]
  set Kc : ℝ := (κ + 1) ^ 3 * (C / |t₀|) ^ 4 * ((‖H b‖ + 1) / (2 * |t₀|)) with hKc_def
  have hbound_ev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ‖NumberField.dedekindZeta K (σ : ℂ)‖ ^ 3 *
        ‖NumberField.dedekindZeta K ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ^ 4 *
        ‖NumberField.dedekindZeta K ((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)‖ ≤
        Kc * (σ - 1) := by
    filter_upwards [self_mem_nhdsWithin, hev0, hev2,
      hid.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)] with
      σ hσmem hH0 hH2 hσ2
    have hσ1 : 1 < σ := hσmem
    have hσ1pos : (0 : ℝ) < σ - 1 := by linarith
    have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ1
    have hs1 : 1 < (((σ : ℂ) + (t₀ : ℂ) * Complex.I)).re := by
      have hre1 : (((σ : ℂ) + (t₀ : ℂ) * Complex.I)).re = σ := by simp
      rw [hre1]; exact hσ1
    have hs2 : 1 < (((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)).re := by
      have hre2 : (((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)).re = σ := by simp
      rw [hre2]; exact hσ1
    have hd0 : ‖((σ : ℂ) - 1)‖ = σ - 1 := by
      have hcast : ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ1pos.le]
    have hd1ge : |t₀| ≤ ‖((σ : ℂ) + (t₀ : ℂ) * Complex.I) - 1‖ := by
      have him : (((σ : ℂ) + (t₀ : ℂ) * Complex.I) - 1).im = t₀ := by simp
      calc |t₀| = |(((σ : ℂ) + (t₀ : ℂ) * Complex.I) - 1).im| := by rw [him]
        _ ≤ ‖((σ : ℂ) + (t₀ : ℂ) * Complex.I) - 1‖ := Complex.abs_im_le_norm _
    have hd2ge : 2 * |t₀| ≤ ‖((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I) - 1‖ := by
      have him : (((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I) - 1).im = 2 * t₀ := by simp
      calc 2 * |t₀| = |(((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I) - 1).im| := by
            rw [him, abs_mul]; norm_num
        _ ≤ ‖((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I) - 1‖ :=
            Complex.abs_im_le_norm _
    have hζ0 : ‖NumberField.dedekindZeta K (σ : ℂ)‖ ≤ (κ + 1) / (σ - 1) := by
      rw [hz_eq hs0, hd0]
      exact (div_le_div_iff_of_pos_right hσ1pos).mpr hH0
    have hζ1 : ‖NumberField.dedekindZeta K ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ≤
        (C / |t₀|) * (σ - 1) := by
      rw [hz_eq hs1, div_le_iff₀ (lt_of_lt_of_le ht₀abs hd1ge)]
      calc ‖H ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ≤ C * (σ - 1) :=
            hMVT σ hσ1 hσ2.le
        _ = ((C / |t₀|) * (σ - 1)) * |t₀| := by
            field_simp
        _ ≤ ((C / |t₀|) * (σ - 1)) *
            ‖((σ : ℂ) + (t₀ : ℂ) * Complex.I) - 1‖ :=
            mul_le_mul_of_nonneg_left hd1ge
              (mul_nonneg (div_nonneg hCnn ht₀abs.le) hσ1pos.le)
    have hζ2 : ‖NumberField.dedekindZeta K
          ((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)‖ ≤
        (‖H b‖ + 1) / (2 * |t₀|) := by
      rw [hz_eq hs2,
        div_le_iff₀ (lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * |t₀|) hd2ge)]
      calc ‖H ((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)‖ ≤ ‖H b‖ + 1 := hH2
        _ = ((‖H b‖ + 1) / (2 * |t₀|)) * (2 * |t₀|) := by
            field_simp
        _ ≤ ((‖H b‖ + 1) / (2 * |t₀|)) *
            ‖((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I) - 1‖ :=
            mul_le_mul_of_nonneg_left hd2ge
              (div_nonneg (by positivity) (by positivity))
    have hprod_le : ‖NumberField.dedekindZeta K (σ : ℂ)‖ ^ 3 *
          ‖NumberField.dedekindZeta K ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ^ 4 *
          ‖NumberField.dedekindZeta K ((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)‖ ≤
        ((κ + 1) / (σ - 1)) ^ 3 * ((C / |t₀|) * (σ - 1)) ^ 4 *
          ((‖H b‖ + 1) / (2 * |t₀|)) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact pow_le_pow_left₀ (norm_nonneg _) hζ0 3
        · exact pow_le_pow_left₀ (norm_nonneg _) hζ1 4
        · positivity
        · positivity
      · exact hζ2
      · exact norm_nonneg _
      · positivity
    have heqprod : ((κ + 1) / (σ - 1)) ^ 3 * ((C / |t₀|) * (σ - 1)) ^ 4 *
          ((‖H b‖ + 1) / (2 * |t₀|)) = Kc * (σ - 1) := by
      rw [hKc_def]
      field_simp
    rwa [heqprod] at hprod_le
  -- Squeeze: the product tends to `0` along `𝓝[>] 1`, contradicting `≥ 1`.
  have hg : Tendsto (fun σ : ℝ => Kc * (σ - 1)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hsub : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      simpa using hid.sub_const (1 : ℝ)
    simpa using hsub.const_mul Kc
  have hPlim : Tendsto (fun σ : ℝ =>
      ‖NumberField.dedekindZeta K (σ : ℂ)‖ ^ 3 *
        ‖NumberField.dedekindZeta K ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ^ 4 *
        ‖NumberField.dedekindZeta K ((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)‖)
      (𝓝[>] (1 : ℝ)) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun σ => by positivity) hbound_ev hg
  have hPlt : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ‖NumberField.dedekindZeta K (σ : ℂ)‖ ^ 3 *
        ‖NumberField.dedekindZeta K ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ^ 4 *
        ‖NumberField.dedekindZeta K ((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)‖ < 1 :=
    hPlim.eventually_lt_const one_pos
  have hPge : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      1 ≤ ‖NumberField.dedekindZeta K (σ : ℂ)‖ ^ 3 *
        ‖NumberField.dedekindZeta K ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ^ 4 *
        ‖NumberField.dedekindZeta K ((σ : ℂ) + ((2 * t₀ : ℝ) : ℂ) * Complex.I)‖ := by
    filter_upwards [self_mem_nhdsWithin] with σ hσmem
    exact norm_dedekindZeta_product_ge_one K hσmem (t := t₀)
  obtain ⟨σ, hσlt, hσge⟩ := (hPlt.and hPge).exists
  linarith

/-- **Nonvanishing from continuation** (Phase 44 (iii)): assuming a
right extension exists, every right extension is nonzero at
`1 + it`, `t ≠ 0`.  The given extension agrees with the continuation
extension by uniqueness (`eqOn_of_isZetaKRightExtension`), reducing
to `ne_zero_of_isZetaKRightExtension`. -/
theorem ZetaKNonvanishingHyp_of_continuation :
    ZetaKContinuationHyp K → ZetaKNonvanishingHyp K := by
  intro hcont H κ hHext t ht
  obtain ⟨H₀, κ₀, h₀⟩ := hcont
  have heqOn := eqOn_of_isZetaKRightExtension K h₀ hHext
  have hpt : (1 + (t : ℂ) * Complex.I) ∈ {s : ℂ | 1 ≤ s.re} := by simp
  rw [← heqOn hpt]
  exact ne_zero_of_isZetaKRightExtension K h₀ ht

/-- **PIT from continuation alone** (Phase 44 (ii)–(v)): the
nonvanishing hypothesis is discharged by 3-4-1, so only
`ZetaKContinuationHyp K` remains as the analytic input to
`PrimeIdealTheoremHyp K` (Phase 77 assembly). -/
theorem primeIdealTheoremHyp_of_continuation :
    ZetaKContinuationHyp K → PrimeIdealTheoremHyp K :=
  fun hcont => primeIdealTheoremHyp_of_continuation_nonvanishing K hcont
    (ZetaKNonvanishingHyp_of_continuation K hcont)

/-- KMN specialization of PIT from continuation, in the exact
`@PrimeIdealTheoremHyp` binder form consumed by Phases 74–76. -/
theorem primeIdealTheoremHyp_KMN_of_continuation
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (hcont : @ZetaKContinuationHyp (KMN m n k) _ (numberField_KMN hm hn hk)) :
    @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk) :=
  @primeIdealTheoremHyp_of_continuation (KMN m n k) _
    (numberField_KMN hm hn hk) hcont

end ProofGen.Erdos479
