module

public import ProofGen.Erdos479.Phase231LChi3Hadamard
public import ProofGen.Erdos479.Phase190RiemannProduct
public import ProofGen.Erdos479.Phase189ZeroSum
public import ProofGen.Erdos479.Phase182ZeroFn
public import ProofGen.Erdos479.Phase191WeightedProduct

/-!
# Erdős Problem 479: Phase 232 — Jensen zero count, zero sum and canonical
# product for `Ξχ` (conditional on the Phase 231 strip bound)

This file mirrors, for `XiChi231` (Phase 231), the first bricks of the
classical `ζ` Hadamard chain (Phases 180–194):

* **§1 (Phase 181 mirror):** the sphere bound from Phase 231's
  `exists_XiChi231_growth_of_strip231` and Mathlib's Jensen inequality
  `AnalyticOnNhd.sum_divisor_le` (centre `2`, `XiChi231 2 ≠ 0` from Phase 231)
  bound the divisor finsum of `Ξχ` on `closedBall 2 R` by `O(R log R)`.
  This is conditional on the named Phase 231 input `StripBoundL231`.
* **§2 (Phase 182 mirror):** the exact counting function `N_χ(T)` of zeros of
  `L(s, χ₃)` in the open strip with `|Im s| ≤ T` (without multiplicity)
  satisfies `N_χ(T) ≪ T log T`.  Finiteness uses that the zero set of the
  entire `Ξχ` is codiscrete (Mathlib
  `AnalyticOnNhd.preimage_zero_mem_codiscrete`, at the nonvanishing point
  `2`); each strip zero has `Ξχ`-divisor `≥ 1` because the analytic order of
  the entire `Ξχ` there is finite (transferred from `2`) and nonzero.
  §2 also proves that **every** zero of `Ξχ` is a strip zero of `L(s,χ₃)`:
  on `Re ≥ 1`, `Ξχ ≠ 0` (`L₃ ≠ 0` by Mathlib nonvanishing and the gamma
  factor is nonzero), and `Re ≤ 0` reflects by the symmetric FE of Phase 231.
* **§3 (Phase 189 mirror):** `Σ_ρ 1/‖ρ‖² < ∞` over the strip zeros of `L₃`,
  by the dyadic annulus argument fed by `N_χ(T) ≪ T log T`.
* **§4 (Phase 190 mirror):** the (unweighted) canonical product over the
  distinct strip zeros of `L₃`,
  `∏'_ρ (1 - z/ρ) exp (z/ρ)`, is multipliable for every `z`, entire, and
  vanishes exactly at the strip zeros of `L₃`.  The convergence theorems
  for an arbitrary index type are imported from Phase 190
  (`multipliable_canonicalProduct_gen`,
  `differentiable_tprod_canonicalProduct_gen`).
* **§5 (weighted product, Phase 191 mirror):** the multiplicity weight
  `zeroWeightChi232 ρ = analyticOrderNatAt Ξχ ρ` (which is `≥ 1` at zeros)
  and the weighted canonical product over the strip zeros (which by §2 are
  *all* zeros of `Ξχ`).  The weighted dyadic sum over discs (Phase 191
  pattern, fed by the §1 divisor count) gives
  `Σ_ρ weight ρ / ‖ρ‖² < ∞` and multipliability of the weighted factors,
  both conditional on `StripBoundL231` (§5.1–§5.2).  The remaining
  Phase 192/194 mirror steps are named as the OPEN props
  `XiChiEntireLogFactorization232` (entire logarithm of the quotient,
  Phases 190/192 pattern) and `XiChiAffineFactorization232`
  (affine exponent, Phase 194 pattern).  No proof of these two is claimed
  here; they are the inputs that would differentiate to Phase 231's
  `HadamardXiChi231`.

## Tiers

* **Tier A (conditional on `StripBoundL231`, proved):** §1 divisor bound,
  §2 `N_χ(T) ≪ T log T` and the global zero correspondence, §3 zero-sum
  convergence, §4 canonical product multipliable/entire/zero set,
  §5.1 weighted zero-sum convergence, §5.2 weighted product multipliable.
* **Tier B (named, OPEN):** §5 entire-log and affine factorisation; hence
  the Hadamard partial fractions `HadamardXiChi231` of Phase 231 remain
  open.

No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

set_option linter.style.setOption false
set_option linter.style.openClassical false

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped Topology

/-! ## 1. Sphere bound and Jensen divisor bound for `Ξχ` (Phase 181 mirror) -/

/-- **Growth of `Ξχ` on the sphere `‖z - 2‖ = R` (Phase 232, conditional on
`StripBoundL231`):** from Phase 231 `exists_XiChi231_growth_of_strip231`,
normalised so the constant is `≥ 1`. Mirror of Phase 181
`exists_riemannXi181_bound_on_sphere`. -/
theorem exists_XiChi231_bound_on_sphere232 (hstrip : StripBoundL231) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
      ∀ R : ℝ, 3 ≤ R → ∀ z : ℂ, ‖z - 2‖ = R →
        ‖XiChi231 z‖ ≤ Real.exp (A + B * (R + 4) * Real.log (R + 4)) := by
  obtain ⟨A0, B0, _hA0, _hB0, hAB⟩ := exists_XiChi231_growth_of_strip231 hstrip
  refine ⟨max A0 1, |B0|, le_max_right _ _, abs_nonneg _, fun R hR z hz => ?_⟩
  refine (hAB z).trans (Real.exp_le_exp.mpr ?_)
  have hnorm : ‖z‖ + 2 ≤ R + 4 := by
    have h := norm_sub_norm_le z 2
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  have hLpos : 0 ≤ Real.log (‖z‖ + 2) :=
    Real.log_nonneg (by linarith [norm_nonneg z])
  have hLmono : Real.log (‖z‖ + 2) ≤ Real.log (R + 4) :=
    Real.log_le_log (by positivity) hnorm
  have hmul : B0 * (‖z‖ + 2) * Real.log (‖z‖ + 2)
      ≤ |B0| * (R + 4) * Real.log (R + 4) := by
    calc B0 * (‖z‖ + 2) * Real.log (‖z‖ + 2)
        = B0 * ((‖z‖ + 2) * Real.log (‖z‖ + 2)) := by ring
      _ ≤ |B0| * ((R + 4) * Real.log (R + 4)) := by
          refine mul_le_mul (le_abs_self B0) ?_ ?_ (abs_nonneg _)
          · exact mul_le_mul hnorm hLmono hLpos (by positivity)
          · exact mul_nonneg (by linarith [norm_nonneg z]) hLpos
      _ = |B0| * (R + 4) * Real.log (R + 4) := by ring
  linarith [le_max_left A0 1, hmul]

/-- **Jensen zero count for `Ξχ` (Phase 232, conditional on
`StripBoundL231`):** the divisor finsum of `Ξχ` on `closedBall 2 R` is
`O(R log R)`. Mirror of Phase 181 `exists_sum_divisor_riemannXi181_le`,
with centre `2` and `XiChi231_two_ne_zero231`. -/
theorem exists_sum_divisor_XiChi231_le232 (hstrip : StripBoundL231) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 3 ≤ R →
      (∑ᶠ u, MeromorphicOn.divisor XiChi231 (Metric.closedBall 2 R) u)
        ≤ C * (2 * R + 4) * Real.log (2 * R + 4) := by
  obtain ⟨A, B, hA1, hB, hsphere⟩ := exists_XiChi231_bound_on_sphere232 hstrip
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  set A2 : ℝ := |Real.log ‖XiChi231 2‖| with hA2def
  refine ⟨max 2 (1 / Real.log 2) * (A + A2 + B + 1), by positivity, fun R hR => ?_⟩
  have hRpos : (0 : ℝ) < R := by linarith
  have h2R : (3 : ℝ) ≤ 2 * R := by linarith
  set P : ℝ := (2 * R + 4) * Real.log (2 * R + 4) with hPdef
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  set M : ℝ := Real.exp (A + B * P) with hMdef
  have hlogP1 : (1 : ℝ) ≤ Real.log (2 * R + 4) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hM1 : 1 ≤ M := by
    rw [hMdef, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hBP : 0 ≤ B * P := mul_nonneg hB hP0
    linarith [hA0, hBP]
  have hsphere' : ∀ z ∈ Metric.sphere (2 : ℂ) |2 * R|, ‖XiChi231 z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm, abs_of_pos (by linarith : (0 : ℝ) < 2 * R)] at hz
    have h := hsphere (2 * R) h2R z hz
    show ‖XiChi231 z‖ ≤ Real.exp (A + B * P)
    rw [hPdef]
    simpa only [mul_assoc] using h
  have hcount := AnalyticOnNhd.sum_divisor_le
    (c := (2 : ℂ)) (r := R) (R := 2 * R) (M := M)
    (by rw [abs_of_pos hRpos]; exact hRpos)
    (by rw [abs_of_pos hRpos, abs_of_pos (by linarith : (0 : ℝ) < 2 * R)]; linarith)
    hM1 (fun z _ => differentiable_XiChi231.analyticAt z) XiChi231_two_ne_zero231
    hsphere'
  have hcount' : (∑ᶠ u, MeromorphicOn.divisor XiChi231 (Metric.closedBall 2 R) u)
      ≤ Real.log (M / ‖XiChi231 2‖) / Real.log ((2 * R) / R) := by
    rw [abs_of_pos hRpos] at hcount
    exact hcount
  have hdiv : Real.log ((2 * R) / R) = Real.log 2 := by
    rw [show (2 * R) / R = 2 from by field_simp]
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM : Real.log M = A + B * P := by rw [hMdef, Real.log_exp]
  have hstep1 : Real.log (M / ‖XiChi231 2‖) ≤ (A + A2 + B) * P := by
    rw [Real.log_div (ne_of_gt (by rw [hMdef]; exact Real.exp_pos _))
      (norm_ne_zero_iff.mpr XiChi231_two_ne_zero231), hlogM]
    have hneg : -Real.log ‖XiChi231 2‖ ≤ A2 := by
      rw [hA2def]
      exact neg_le_abs _
    have hP1 : 1 ≤ P := by
      rw [hPdef]
      nlinarith [hlogP1]
    have hAA2 : A + A2 ≤ (A + A2) * P := by
      have h0 : (0 : ℝ) ≤ A + A2 := by linarith [abs_nonneg (Real.log ‖XiChi231 2‖)]
      have h := mul_le_mul_of_nonneg_left hP1 h0
      linarith [h]
    nlinarith [hneg, hAA2]
  calc (∑ᶠ u, MeromorphicOn.divisor XiChi231 (Metric.closedBall 2 R) u)
      ≤ Real.log (M / ‖XiChi231 2‖) / Real.log 2 := by rw [← hdiv]; exact hcount'
    _ ≤ ((A + A2 + B) * P) / Real.log 2 :=
        div_le_div_of_nonneg_right hstep1 hlog2pos.le
    _ = (A + A2 + B) * (1 / Real.log 2) * P := by rw [div_eq_mul_inv]; ring
    _ ≤ (max 2 (1 / Real.log 2) * (A + A2 + B + 1)) * P := by
        apply mul_le_mul_of_nonneg_right _ hP0
        have h1 : (1 / Real.log 2) ≤ max 2 (1 / Real.log 2) := le_max_right _ _
        have h2 : 0 ≤ 1 / Real.log 2 := le_of_lt (by positivity)
        have h3 : A + A2 + B ≤ A + A2 + B + 1 := by linarith
        calc (A + A2 + B) * (1 / Real.log 2)
            ≤ (A + A2 + B + 1) * (max 2 (1 / Real.log 2)) := by
              refine mul_le_mul h3 h1 h2 (by linarith [abs_nonneg (Real.log ‖XiChi231 2‖)])
          _ = max 2 (1 / Real.log 2) * (A + A2 + B + 1) := by ring
    _ = max 2 (1 / Real.log 2) * (A + A2 + B + 1) * (2 * R + 4) * Real.log (2 * R + 4) := by
        rw [hPdef]; ring

/-! ## 2. The exact zero-counting function `N_χ(T)` (Phase 182 mirror) -/

/-- A zero of `L(s, χ₃)` in the open strip (Phase 232; the Phase 189
`NontrivialZero189` analogue). -/
def NontrivialLZero232 (ρ : ℂ) : Prop :=
  0 < ρ.re ∧ ρ.re < 1 ∧ DirichletCharacter.LFunction chi3Dir226 ρ = 0

/-- **`Ξχ ≠ 0` on `Re ≥ 1` (Phase 232):** `Ξχ = 3^{s/2} · L₃(s) · Γℝ(s+1)`
with `L₃ ≠ 0` there (Mathlib nonvanishing, Phase 226) and `Γℝ(s+1) ≠ 0`
since `Re (s+1) > 0`. -/
theorem XiChi231_ne_zero_of_re_ge_one232 {z : ℂ} (hz : 1 ≤ z.re) :
    XiChi231 z ≠ 0 := by
  have hΓ : Complex.Gammaℝ (z + 1) ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith
  rw [XiChi231_eq231 hΓ]
  exact mul_ne_zero (mul_ne_zero (three_cpow_div_two_ne_zero231 z)
    (chi3Dir226_LFunction_ne_zero_of_one_le_re hz)) hΓ

/-- **Every zero of `Ξχ` is a strip zero of `L₃` (Phase 232):**
`XiChi231 s = 0 ↔ NontrivialLZero232 s`. For `Re s ≥ 1` use
`XiChi231_ne_zero_of_re_ge_one232`; for `Re s ≤ 0` reflect by the symmetric
FE `XiChi231_one_sub231` to `Re (1-s) ≥ 1`; in the strip use Phase 231
`XiChi231_eq_zero_iff231`. Mirror of Phase 192
`riemannXi181_eq_zero_iff_nontrivialZero189`. -/
theorem XiChi231_eq_zero_iff_nontrivialLZero232 (s : ℂ) :
    XiChi231 s = 0 ↔ NontrivialLZero232 s := by
  constructor
  · intro hs0
    have hnot1 : ¬ (1 : ℝ) ≤ s.re :=
      fun h => XiChi231_ne_zero_of_re_ge_one232 h hs0
    have hnot0 : ¬ s.re ≤ 0 := by
      intro hle
      have h1 : (1 : ℝ) ≤ (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have hne := XiChi231_ne_zero_of_re_ge_one232 h1
      rw [XiChi231_one_sub231 s] at hne
      exact hne hs0
    have hpos : 0 < s.re := not_le.mp hnot0
    have hlt1 : s.re < 1 := not_le.mp hnot1
    exact ⟨hpos, hlt1, (XiChi231_eq_zero_iff231 hpos hlt1).mp hs0⟩
  · intro h
    exact (XiChi231_eq_zero_iff231 h.1 h.2.1).mpr h.2.2

/-- The zeros of `L(s, χ₃)` in the open strip with `|Im| ≤ T`
(the classical `N_χ(T)` set, counted without multiplicity). -/
def zeroSet232 (T : ℝ) : Set ℂ :=
  {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧
    DirichletCharacter.LFunction chi3Dir226 s = 0}

/-- Every zero of `L₃` in the strip with `|Im| ≤ T` lies in
`closedBall 2 (T+3)`. Mirror of Phase 182 `zeroSet182_subset_closedBall`. -/
theorem zeroSet232_subset_closedBall (T : ℝ) :
    zeroSet232 T ⊆ Metric.closedBall (2 : ℂ) (T + 3) := by
  intro s hs
  obtain ⟨h1, h2, him, -⟩ := hs
  have hT : 0 ≤ T := le_trans (abs_nonneg s.im) him
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hre : |s.re| ≤ 1 := by
    rw [abs_of_pos h1]
    linarith
  have hnorm : ‖s‖ ≤ T + 1 := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 1 + T := by linarith
      _ = T + 1 := by ring
  have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  calc ‖s - 2‖ ≤ ‖s‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
    _ ≤ (T + 1) + 2 := by linarith
    _ = T + 3 := by ring

/-- The analytic order of `Ξχ` is finite everywhere (Phase 232): it is `0`
at the nonvanishing point `2`, hence finite at every point by
`AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected` on the connected
set `univ`. -/
theorem analyticOrderAt_XiChi231_ne_top232 (x : ℂ) :
    analyticOrderAt XiChi231 x ≠ ⊤ := by
  have hAn : AnalyticOnNhd ℂ XiChi231 Set.univ :=
    fun z _ => differentiable_XiChi231.analyticAt z
  have h2ord : analyticOrderAt XiChi231 (2 : ℂ) = 0 :=
    (differentiable_XiChi231.analyticAt 2).analyticOrderAt_eq_zero.mpr
      XiChi231_two_ne_zero231
  have h2ne : analyticOrderAt XiChi231 (2 : ℂ) ≠ ⊤ := by simp [h2ord]
  exact hAn.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 2) (Set.mem_univ x) h2ne

/-- At a zero of the entire `Ξχ`, the divisor is `≥ 1` (Phase 232): the
analytic order is finite (above) and nonzero (the value is `0`). Mirror of
Phase 182 `one_le_untop₀_meromorphicOrderAt_riemannZeta`, via
`MeromorphicOn.AnalyticOnNhd.divisor_apply`. -/
theorem one_le_divisor_XiChi231232 {U : Set ℂ} (hU : AnalyticOnNhd ℂ XiChi231 U)
    {x : ℂ} (hxU : x ∈ U) (hx : XiChi231 x = 0) :
    (1 : ℤ) ≤ MeromorphicOn.divisor XiChi231 U x := by
  have hzan : AnalyticAt ℂ XiChi231 x := differentiable_XiChi231.analyticAt x
  have hne : analyticOrderAt XiChi231 x ≠ ⊤ := analyticOrderAt_XiChi231_ne_top232 x
  have h1 : (1 : ℕ∞) ≤ analyticOrderAt XiChi231 x := by
    rw [Order.one_le_iff_ne_zero]
    exact analyticOrderAt_ne_zero.mpr ⟨hzan, hx⟩
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hU hxU]
  cases h : analyticOrderAt XiChi231 x with
  | top => exact (hne h).elim
  | coe n =>
      rw [h] at h1
      rw [ENat.map_natCast]
      have hn : (1 : ℕ) ≤ n := WithTop.coe_le_coe.mp h1
      have hnInt : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      simpa using hnInt

/-- The zero set of `Ξχ` is closed and discrete (Phase 232): its complement
is codiscrete by `AnalyticOnNhd.preimage_zero_mem_codiscrete` at `2`. -/
theorem XiChi231_zeroSet_isClosed_and_isDiscrete232 :
    IsClosed (XiChi231 ⁻¹' {0}) ∧ IsDiscrete (XiChi231 ⁻¹' {0}) := by
  have hAn : AnalyticOnNhd ℂ XiChi231 Set.univ :=
    fun z _ => differentiable_XiChi231.analyticAt z
  have hcod : XiChi231 ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ :=
    hAn.preimage_zero_mem_codiscrete XiChi231_two_ne_zero231
  rw [Set.preimage_compl] at hcod
  exact compl_mem_codiscrete_iff.mp hcod

/-- The `N_χ(T)` set is finite: it sits inside a compact disc intersected
with the discrete zero set of `Ξχ`. Mirror of Phase 182
`finite_zeroSet182`. -/
theorem finite_zeroSet232 (T : ℝ) : (zeroSet232 T).Finite := by
  have hfin : (Metric.closedBall (2 : ℂ) (T + 3) ∩ (XiChi231 ⁻¹' {0})).Finite := by
    apply ((isCompact_closedBall (2 : ℂ) (T + 3)).inter_right
      XiChi231_zeroSet_isClosed_and_isDiscrete232.1).finite
    exact XiChi231_zeroSet_isClosed_and_isDiscrete232.2.mono Set.inter_subset_right
  refine hfin.subset ?_
  intro s hs
  obtain ⟨h1, h2, him, hL⟩ := hs
  exact ⟨zeroSet232_subset_closedBall T ⟨h1, h2, him, hL⟩,
    (XiChi231_eq_zero_iff231 h1 h2).mpr hL⟩

/-- `N_χ(T)`: the number of zeros of `L(s, χ₃)` in the open strip with
`|Im| ≤ T`, counted without multiplicity. -/
noncomputable def zeroCount232 (T : ℝ) : ℕ := (finite_zeroSet232 T).toFinset.card

/-- `N_χ` is monotone in the window. -/
theorem zeroSet232_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : zeroSet232 T₁ ⊆ zeroSet232 T₂ := by
  intro s hs
  exact ⟨hs.1, hs.2.1, le_trans hs.2.2.1 h, hs.2.2.2⟩

/-- `N_χ(T)` is monotone in `T`. -/
theorem zeroCount232_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : zeroCount232 T₁ ≤ zeroCount232 T₂ :=
  Finset.card_le_card (Set.Finite.toFinset_mono (zeroSet232_mono h))

/-- **Zero count for `L₃` (Phase 232, conditional on `StripBoundL231`):**
there is `C ≥ 0` with `N_χ(T) ≤ C·(T+2)·log(T+2)` for all `T ≥ 1`.
Proof: each strip zero of `L₃` is a zero of `Ξχ` with divisor `≥ 1`
(Phase 231 `XiChi231_eq_zero_iff231` and `one_le_divisor_XiChi231232`), so
`N_χ(T)` is at most the divisor finsum on `closedBall 2 (T+3)`, bounded by
§1. Mirror of Phase 182 `exists_zeroCount182_le`, reusing its generic
`card_le_finsum_of_one_le`. -/
theorem exists_zeroCount232_le232 (hstrip : StripBoundL231) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      (zeroCount232 T : ℝ) ≤ C * (T + 2) * Real.log (T + 2) := by
  obtain ⟨C, hC, hcount⟩ := exists_sum_divisor_XiChi231_le232 hstrip
  refine ⟨5 * (Real.log 5 + 1) * C, by positivity, fun T hT => ?_⟩
  have hR : (3 : ℝ) ≤ T + 3 := by linarith
  have hsum := hcount (T + 3) hR
  have hXiAn : AnalyticOnNhd ℂ XiChi231 (Metric.closedBall (2 : ℂ) (T + 3)) :=
    fun z _ => differentiable_XiChi231.analyticAt z
  have hXiMero : MeromorphicOn XiChi231 (Metric.closedBall (2 : ℂ) (T + 3)) :=
    hXiAn.meromorphicOn
  have hd_nonneg :
      0 ≤ fun u => MeromorphicOn.divisor XiChi231 (Metric.closedBall (2 : ℂ) (T + 3)) u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hXiAn
  have hsupp :
      (fun u => MeromorphicOn.divisor XiChi231 (Metric.closedBall (2 : ℂ) (T + 3)) u).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport
      (MeromorphicOn.divisor XiChi231 (Metric.closedBall (2 : ℂ) (T + 3)))
      (isCompact_closedBall (2 : ℂ) (T + 3))
  have hd1 : ∀ x ∈ zeroSet232 T,
      (1 : ℤ) ≤ (fun u => MeromorphicOn.divisor XiChi231
        (Metric.closedBall (2 : ℂ) (T + 3)) u) x := by
    intro x hx
    obtain ⟨h1, h2, him, hL⟩ := hx
    have hxball : x ∈ Metric.closedBall (2 : ℂ) (T + 3) :=
      zeroSet232_subset_closedBall T ⟨h1, h2, him, hL⟩
    show (1 : ℤ) ≤ MeromorphicOn.divisor XiChi231 (Metric.closedBall (2 : ℂ) (T + 3)) x
    exact one_le_divisor_XiChi231232 hXiAn hxball
      ((XiChi231_eq_zero_iff231 h1 h2).mpr hL)
  have hcard_int : (zeroCount232 T : ℤ) ≤
      ∑ᶠ u, MeromorphicOn.divisor XiChi231 (Metric.closedBall (2 : ℂ) (T + 3)) u := by
    rw [zeroCount232]
    exact card_le_finsum_of_one_le hd_nonneg hsupp (finite_zeroSet232 T) hd1
  have hcard_real : (zeroCount232 T : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor XiChi231 (Metric.closedBall (2 : ℂ) (T + 3)) u : ℤ) : ℝ) := by
    exact_mod_cast hcard_int
  have hT2 : (0 : ℝ) < T + 2 := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le hT2]
    linarith [Real.exp_one_lt_d9]
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have harith : C * (2 * (T + 3) + 4) * Real.log (2 * (T + 3) + 4)
      ≤ 5 * (Real.log 5 + 1) * C * (T + 2) * Real.log (T + 2) := by
    have harg : 2 * (T + 3) + 4 = 2 * T + 10 := by ring
    rw [harg]
    have harg10 : (0 : ℝ) < 2 * T + 10 := by linarith
    have hlog10 : 0 ≤ Real.log (2 * T + 10) := Real.log_nonneg (by linarith)
    have hstep1 : 2 * T + 10 ≤ 5 * (T + 2) := by linarith
    have hstep2 : Real.log (2 * T + 10) ≤ (Real.log 5 + 1) * Real.log (T + 2) := by
      have h1 : Real.log (2 * T + 10) ≤ Real.log (5 * (T + 2)) :=
        Real.log_le_log harg10 hstep1
      have h2 : Real.log (5 * (T + 2)) = Real.log 5 + Real.log (T + 2) :=
        Real.log_mul (by norm_num) (by linarith)
      have h3 : Real.log 5 + Real.log (T + 2) ≤ (Real.log 5 + 1) * Real.log (T + 2) := by
        nlinarith
      linarith
    calc C * (2 * T + 10) * Real.log (2 * T + 10)
        ≤ C * (5 * (T + 2)) * ((Real.log 5 + 1) * Real.log (T + 2)) := by
          apply mul_le_mul _ hstep2 hlog10 (by positivity)
          exact mul_le_mul_of_nonneg_left hstep1 hC
      _ = 5 * (Real.log 5 + 1) * C * (T + 2) * Real.log (T + 2) := by ring
  linarith [hsum, hcard_real, harith]

/-! ## 3. Zero-sum convergence (Phase 189 mirror)

Conditional on `StripBoundL231`, with the constant extracted from §2. The
dyadic argument is Phase 189's verbatim, with `zeroSet232`/`zeroCount232`
in place of `zeroSet182`/`zeroCount182` and the generic Phase 189 summand
`zeroSummand189 ρ = 1/‖ρ‖²` and weight `zeroWeight189`. -/

/-- The constant `C ≥ 0` in `N_χ(T) ≤ C (T+2) log (T+2)` of §2. -/
noncomputable def zeroCountConst232 (hstrip : StripBoundL231) : ℝ :=
  (exists_zeroCount232_le232 hstrip).choose

theorem zeroCountConst232_nonneg (hstrip : StripBoundL231) :
    0 ≤ zeroCountConst232 hstrip := by
  rw [zeroCountConst232]
  exact (exists_zeroCount232_le232 hstrip).choose_spec.1

/-- The §2 zero-count estimate with the constant extracted. -/
theorem zeroCount232_le_const232 (hstrip : StripBoundL231) (T : ℝ) (hT : 1 ≤ T) :
    (zeroCount232 T : ℝ) ≤ zeroCountConst232 hstrip * (T + 2) * Real.log (T + 2) := by
  rw [zeroCountConst232]
  exact (exists_zeroCount232_le232 hstrip).choose_spec.2 T hT

/-- **Dyadic zero count:** `N_χ(2^{k+1}) ≤ 4C (k+2) 2^k`. -/
theorem zeroCount232_pow_two_le (hstrip : StripBoundL231) (k : ℕ) :
    (zeroCount232 ((2 : ℝ) ^ (k + 1)) : ℝ)
      ≤ 4 * zeroCountConst232 hstrip * ((k : ℝ) + 2) * (2 : ℝ) ^ k := by
  have hT : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    calc (1 : ℝ) = (2 : ℝ) ^ 0 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)
  refine (zeroCount232_le_const232 hstrip _ hT).trans ?_
  have hC : 0 ≤ zeroCountConst232 hstrip := zeroCountConst232_nonneg hstrip
  have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (k + 1) + 2 ≤ 4 * (2 : ℝ) ^ k := by
    have h : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    rw [h]
    linarith
  have hlog : Real.log ((2 : ℝ) ^ (k + 1) + 2) ≤ (k : ℝ) + 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) + 2 := by positivity
    have h2k1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      rw [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by rw [pow_succ]; ring]
      linarith
    have hle : (2 : ℝ) ^ (k + 1) + 2 ≤ (2 : ℝ) ^ (k + 2) := by
      have h : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
      rw [h]
      linarith
    calc Real.log ((2 : ℝ) ^ (k + 1) + 2)
        ≤ Real.log ((2 : ℝ) ^ (k + 2)) := Real.log_le_log hpos hle
      _ = ((k : ℝ) + 2) * Real.log 2 := by
          rw [Real.log_pow]
          push_cast
          ring
      _ ≤ ((k : ℝ) + 2) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [Real.log_two_lt_d9]
      _ = (k : ℝ) + 2 := by ring
  have hlog0 : 0 ≤ Real.log ((2 : ℝ) ^ (k + 1) + 2) :=
    Real.log_nonneg (by linarith)
  have h4 : (0 : ℝ) ≤ zeroCountConst232 hstrip * (4 * (2 : ℝ) ^ k) :=
    mul_nonneg hC (by positivity)
  calc zeroCountConst232 hstrip * ((2 : ℝ) ^ (k + 1) + 2) *
        Real.log ((2 : ℝ) ^ (k + 1) + 2)
      ≤ zeroCountConst232 hstrip * (4 * (2 : ℝ) ^ k) * ((k : ℝ) + 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hC) hlog hlog0 h4
    _ = 4 * zeroCountConst232 hstrip * ((k : ℝ) + 2) * (2 : ℝ) ^ k := by ring

/-- The partial zero sum `Σ_{ρ : |Im ρ| ≤ T} 1/‖ρ‖²` over the strip zeros
of `L₃`. -/
noncomputable def zeroPartialSum232 (T : ℝ) : ℝ :=
  ∑ ρ ∈ (finite_zeroSet232 T).toFinset, zeroSummand189 ρ

theorem zeroPartialSum232_nonneg (T : ℝ) : 0 ≤ zeroPartialSum232 T :=
  Finset.sum_nonneg fun ρ _ => zeroSummand189_nonneg ρ

/-- Enlarging the imaginary-part window only adds nonnegative terms. -/
theorem zeroPartialSum232_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    zeroPartialSum232 T₁ ≤ zeroPartialSum232 T₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_mono (zeroSet232_mono h))
    (fun ρ _ _ => zeroSummand189_nonneg ρ)

/-- **Dyadic tail bound:** for every `K`,
`Σ_{|Im ρ| ≤ 2^K} 1/‖ρ‖² ≤ Σ_{|Im ρ| ≤ 1} 1/‖ρ‖² + 4C Σ_{k<K} (k+2)/2^k`. -/
theorem zeroPartialSum232_pow_two_le (hstrip : StripBoundL231) (K : ℕ) :
    zeroPartialSum232 ((2 : ℝ) ^ K) ≤
      zeroPartialSum232 1 + 4 * zeroCountConst232 hstrip *
        ∑ k ∈ Finset.range K, zeroWeight189 k := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hsub : (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset ⊆
          (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset :=
        Set.Finite.toFinset_mono (zeroSet232_mono
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)))
      have hsplit : zeroPartialSum232 ((2 : ℝ) ^ (K + 1)) =
          zeroPartialSum232 ((2 : ℝ) ^ K) +
            ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, zeroSummand189 ρ := by
        have h := Finset.sum_sdiff (f := zeroSummand189) hsub
        simp only [zeroPartialSum232]
        rw [← h, add_comm]
      have hdiff :
          ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, zeroSummand189 ρ
            ≤ 4 * zeroCountConst232 hstrip * zeroWeight189 K := by
        have hcard : (((finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset).card : ℝ)
            ≤ 4 * zeroCountConst232 hstrip * ((K : ℝ) + 2) * (2 : ℝ) ^ K := by
          refine le_trans ?_ (zeroCount232_pow_two_le hstrip K)
          have hcard_nat : ((finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset).card
              ≤ zeroCount232 ((2 : ℝ) ^ (K + 1)) := by
            rw [zeroCount232]
            exact Finset.card_le_card Finset.sdiff_subset
          exact_mod_cast hcard_nat
        calc ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                  (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, zeroSummand189 ρ
            ≤ ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                  (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, (1 / 4 : ℝ) ^ K := by
              apply Finset.sum_le_sum
              intro ρ hρ
              obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hρ
              have hmem : ρ ∈ zeroSet232 ((2 : ℝ) ^ (K + 1)) :=
                (finite_zeroSet232 _).mem_toFinset.mp h1
              have him : (2 : ℝ) ^ K < |ρ.im| :=
                not_le.mp fun hle => h2 ((finite_zeroSet232 _).mem_toFinset.mpr
                  ⟨hmem.1, hmem.2.1, hle, hmem.2.2.2⟩)
              exact zeroSummand189_le_of_le_im him.le
          _ = (((finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                  (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset).card : ℝ) * (1 / 4 : ℝ) ^ K := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * zeroCountConst232 hstrip * ((K : ℝ) + 2) * (2 : ℝ) ^ K) *
                (1 / 4 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 4 * zeroCountConst232 hstrip * zeroWeight189 K := by
              unfold zeroWeight189
              rw [show 4 * zeroCountConst232 hstrip * ((K : ℝ) + 2) * (2 : ℝ) ^ K *
                    (1 / 4 : ℝ) ^ K
                  = 4 * zeroCountConst232 hstrip * ((K : ℝ) + 2) *
                    ((2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K) by ring]
              rw [show (2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K = (1 / 2 : ℝ) ^ K by
                rw [← mul_pow]
                norm_num]
              ring
      have h1 := add_le_add ih hdiff
      calc zeroPartialSum232 ((2 : ℝ) ^ (K + 1))
          = zeroPartialSum232 ((2 : ℝ) ^ K) +
              ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, zeroSummand189 ρ := hsplit
        _ ≤ (zeroPartialSum232 1 +
              4 * zeroCountConst232 hstrip * ∑ k ∈ Finset.range K, zeroWeight189 k) +
              4 * zeroCountConst232 hstrip * zeroWeight189 K := h1
        _ = zeroPartialSum232 1 +
              4 * zeroCountConst232 hstrip * ∑ k ∈ Finset.range (K + 1), zeroWeight189 k := by
            rw [Finset.sum_range_succ]
            ring

/-- The explicit constant bounding all partial zero sums. -/
noncomputable def zeroSumBound232 (hstrip : StripBoundL231) : ℝ :=
  zeroPartialSum232 1 + 4 * zeroCountConst232 hstrip * ∑' k : ℕ, zeroWeight189 k

theorem zeroSumBound232_nonneg (hstrip : StripBoundL231) :
    0 ≤ zeroSumBound232 hstrip := by
  unfold zeroSumBound232
  have h1 := zeroPartialSum232_nonneg 1
  have h2 : 0 ≤ ∑' k : ℕ, zeroWeight189 k := tsum_nonneg zeroWeight189_nonneg
  have h3 := zeroCountConst232_nonneg hstrip
  have h4 : 0 ≤ 4 * zeroCountConst232 hstrip * ∑' k : ℕ, zeroWeight189 k :=
    mul_nonneg (by linarith) h2
  linarith

/-- **Bounded partial sums:** for every `T`,
`Σ_{|Im ρ| ≤ T} 1/‖ρ‖² ≤ zeroSumBound232 hstrip`. -/
theorem zeroPartialSum232_le_zeroSumBound232 (hstrip : StripBoundL231) (T : ℝ) :
    zeroPartialSum232 T ≤ zeroSumBound232 hstrip := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  refine (zeroPartialSum232_mono hK.le).trans ?_
  refine (zeroPartialSum232_pow_two_le hstrip K).trans ?_
  unfold zeroSumBound232
  have hsum := summable_zeroWeight189.sum_le_tsum (Finset.range K)
    (fun i _ => zeroWeight189_nonneg i)
  have h4C : (0 : ℝ) ≤ 4 * zeroCountConst232 hstrip := by
    have h := zeroCountConst232_nonneg hstrip
    linarith
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum h4C)

/-- Every finite set of strip zeros of `L₃` has sum at most
`zeroSumBound232 hstrip`. -/
theorem zeroSum232_finset_sum_le (hstrip : StripBoundL231)
    (u : Finset {ρ : ℂ // NontrivialLZero232 ρ}) :
    ∑ x ∈ u, zeroSummand189 (x : ℂ) ≤ zeroSumBound232 hstrip := by
  let T : ℝ := max 1 (∑ x ∈ u, |(x : ℂ).im|)
  have hTval : T = max 1 (∑ x ∈ u, |(x : ℂ).im|) := rfl
  have hmem : ∀ x ∈ u, (x : ℂ) ∈ zeroSet232 T := by
    intro x hx
    have him : |(x : ℂ).im| ≤ T := by
      rw [hTval]
      have hsingle : |(x : ℂ).im| ≤ ∑ y ∈ u, |(y : ℂ).im| :=
        Finset.single_le_sum
          (f := fun y : {ρ : ℂ // NontrivialLZero232 ρ} => |(y : ℂ).im|)
          (fun y _ => abs_nonneg ((y : ℂ).im)) hx
      exact le_trans hsingle (le_max_right _ _)
    exact ⟨x.2.1, x.2.2.1, him, x.2.2.2⟩
  have hsub : u.image Subtype.val ⊆ (finite_zeroSet232 T).toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (finite_zeroSet232 T).mem_toFinset.mpr (hmem x hx)
  calc ∑ x ∈ u, zeroSummand189 (x : ℂ)
      = ∑ z ∈ u.image Subtype.val, zeroSummand189 z := by
        rw [Finset.sum_image (fun x _ y _ hxy => Subtype.ext hxy)]
    _ ≤ ∑ z ∈ (finite_zeroSet232 T).toFinset, zeroSummand189 z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => zeroSummand189_nonneg z)
    _ = zeroPartialSum232 T := by rw [zeroPartialSum232]
    _ ≤ zeroSumBound232 hstrip := zeroPartialSum232_le_zeroSumBound232 hstrip T

/-- **Zero-sum convergence (Phase 232, conditional on `StripBoundL231`):**
`Σ_ρ 1/‖ρ‖²` is summable over the strip zeros of `L₃`. -/
theorem summable_zeroSum232 (hstrip : StripBoundL231) :
    Summable (fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => zeroSummand189 (ρ : ℂ)) :=
  summable_of_sum_le (fun ρ => zeroSummand189_nonneg ρ) (zeroSum232_finset_sum_le hstrip)

/-- The value of the zero sum is bounded by `zeroSumBound232 hstrip`. -/
theorem tsum_zeroSum232_le (hstrip : StripBoundL231) :
    ∑' ρ : {ρ : ℂ // NontrivialLZero232 ρ}, zeroSummand189 (ρ : ℂ)
      ≤ zeroSumBound232 hstrip :=
  Real.tsum_le_of_sum_le (fun ρ => zeroSummand189_nonneg ρ) (zeroSum232_finset_sum_le hstrip)

/-- The zero sum in the form required by the canonical product theory:
`Σ ‖ρ‖⁻¹² < ∞` over the strip zeros of `L₃`. -/
theorem summable_zeroIndex232 (hstrip : StripBoundL231) :
    Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => ‖(ρ : ℂ)‖⁻¹ ^ 2 := by
  refine (summable_zeroSum232 hstrip).congr fun ρ => ?_
  rw [zeroSummand189, inv_pow, one_div]

/-! ## 4. The canonical product over the strip zeros of `L₃` (Phase 190 mirror) -/

/-- A strip zero of `L₃` is nonzero (it lies in the open strip). -/
theorem nontrivialLZero232_ne_zero (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    (ρ : ℂ) ≠ 0 := by
  intro h
  have h1 := ρ.2.1
  rw [h] at h1
  simp at h1

/-- **The canonical product over the distinct strip zeros of `L₃`** (each
once, without multiplicity):
`∏'_ρ (1 - z/ρ) exp (z/ρ)`. -/
noncomputable def canonicalProductChi232 (z : ℂ) : ℂ :=
  ∏' ρ : {ρ : ℂ // NontrivialLZero232 ρ},
    (1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))

/-- **Product convergence (Phase 232, conditional on `StripBoundL231`):**
the canonical factors over the strip zeros of `L₃` are multipliable at
every `z`, by §3 and Phase 190 `multipliable_canonicalProduct_gen`. -/
theorem multipliable_canonicalProductChi232 (hstrip : StripBoundL231) (z : ℂ) :
    Multipliable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      (1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ)) :=
  multipliable_canonicalProduct_gen (fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => (ρ : ℂ))
    (summable_zeroIndex232 hstrip) z

/-- **The canonical product over the strip zeros of `L₃` is entire**
(Phase 232, conditional on `StripBoundL231`), by §3 and Phase 190
`differentiable_tprod_canonicalProduct_gen`. -/
theorem differentiable_canonicalProductChi232 (hstrip : StripBoundL231) :
    Differentiable ℂ canonicalProductChi232 := by
  show Differentiable ℂ fun z => ∏' ρ : {ρ : ℂ // NontrivialLZero232 ρ},
    (1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))
  exact differentiable_tprod_canonicalProduct_gen
    (fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => (ρ : ℂ)) (summable_zeroIndex232 hstrip)

/-- **The canonical product is nonzero off its zero set** (Phase 232,
conditional on `StripBoundL231`). Mirror of Phase 190
`riemannProduct190_ne_zero_off`. -/
theorem canonicalProductChi232_ne_zero_off (hstrip : StripBoundL231) (z : ℂ)
    (hz : ∀ ρ : {ρ : ℂ // NontrivialLZero232 ρ}, z ≠ (ρ : ℂ)) :
    canonicalProductChi232 z ≠ 0 := by
  have hf : ∀ ρ : {ρ : ℂ // NontrivialLZero232 ρ},
      1 + ((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ)) - 1) ≠ 0 := by
    intro ρ
    have h := canonicalFactor190_ne_zero (nontrivialLZero232_ne_zero ρ) (hz ρ)
    simpa using h
  have hsum : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      ‖(1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ)) - 1‖ := by
    have hu : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
        ‖(-(z / (ρ : ℂ)) : ℂ)‖ ^ 2 := by
      have h : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
          ‖z‖ ^ 2 * (‖(ρ : ℂ)‖⁻¹ ^ 2) :=
        (summable_zeroIndex232 hstrip).mul_left _
      refine h.congr fun ρ => ?_
      rw [norm_neg, norm_div, div_eq_mul_inv, mul_pow]
    simpa only [neg_neg, sub_eq_add_neg] using
      summable_norm_one_add_mul_exp_neg_sub_one_gen hu
  have h := tprod_one_add_ne_zero_of_summable hf hsum
  simpa [canonicalProductChi232, add_sub_cancel] using h

/-- **The canonical product vanishes exactly at the strip zeros of `L₃`**
(Phase 232, conditional on `StripBoundL231`). -/
theorem canonicalProductChi232_eq_zero_iff_exists (hstrip : StripBoundL231) (z : ℂ) :
    canonicalProductChi232 z = 0 ↔
      ∃ ρ : {ρ : ℂ // NontrivialLZero232 ρ}, z = (ρ : ℂ) := by
  constructor
  · intro hzero
    by_contra h
    exact canonicalProductChi232_ne_zero_off hstrip z (fun ρ hz => h ⟨ρ, hz⟩) hzero
  · rintro ⟨ρ, rfl⟩
    have hfac : (1 - (ρ : ℂ) / (ρ : ℂ)) * Complex.exp ((ρ : ℂ) / (ρ : ℂ)) = 0 := by
      have hρ : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
      rw [div_self hρ, sub_self, zero_mul]
    have h : (∏' ρ' : {ρ : ℂ // NontrivialLZero232 ρ},
        (1 - (ρ : ℂ) / (ρ' : ℂ)) * Complex.exp ((ρ : ℂ) / (ρ' : ℂ))) = 0 :=
      tprod_of_exists_eq_zero ⟨ρ, hfac⟩
    show (∏' ρ' : {ρ : ℂ // NontrivialLZero232 ρ},
        (1 - (ρ : ℂ) / (ρ' : ℂ)) * Complex.exp ((ρ : ℂ) / (ρ' : ℂ))) = 0
    exact h

/-- **In the strip the canonical product vanishes exactly at the zeros of
`L₃`** (Phase 232, conditional on `StripBoundL231`). -/
theorem canonicalProductChi232_eq_zero_iff (hstrip : StripBoundL231) {z : ℂ}
    (h1 : 0 < z.re) (h2 : z.re < 1) :
    canonicalProductChi232 z = 0 ↔ DirichletCharacter.LFunction chi3Dir226 z = 0 := by
  rw [canonicalProductChi232_eq_zero_iff_exists hstrip]
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ρ.2.2.2
  · intro hL
    exact ⟨⟨z, h1, h2, hL⟩, rfl⟩

/-! ## 5. Multiplicity weights and the remaining factorisation steps (named)

By §2 every zero of `Ξχ` is a strip zero of `L₃`, so the weighted canonical
product over the subtype `{ρ // NontrivialLZero232 ρ}` (Phase 191 pattern,
with weight the analytic order of `Ξχ`) is the correct Hadamard product
for `Ξχ`. Its convergence is proved in §5.1–§5.2 (conditional on
`StripBoundL231`); the entire-log/affine quotient arguments (Phases
190EntireLog, 192, 194) are not reproved here and are named below as OPEN
props. -/

/-- The multiplicity of a (strip) zero of `Ξχ`: its analytic order. -/
noncomputable def zeroWeightChi232 (ρ : ℂ) : ℕ := analyticOrderNatAt XiChi231 ρ

/-- Every zero of `Ξχ` has weight `≥ 1` (Phase 232): the analytic order is
finite (§2 `analyticOrderAt_XiChi231_ne_top232`) and nonzero at a zero. -/
theorem one_le_zeroWeightChi232 {ρ : ℂ} (hρ : XiChi231 ρ = 0) :
    1 ≤ zeroWeightChi232 ρ := by
  unfold zeroWeightChi232
  have hzan : AnalyticAt ℂ XiChi231 ρ := differentiable_XiChi231.analyticAt ρ
  have hne : analyticOrderAt XiChi231 ρ ≠ ⊤ := analyticOrderAt_XiChi231_ne_top232 ρ
  have hcast : ((analyticOrderNatAt XiChi231 ρ : ℕ) : ℕ∞) =
      analyticOrderAt XiChi231 ρ := Nat.cast_analyticOrderNatAt hne
  have hpos : (1 : ℕ∞) ≤ analyticOrderAt XiChi231 ρ := by
    rw [Order.one_le_iff_ne_zero]
    exact analyticOrderAt_ne_zero.mpr ⟨hzan, hρ⟩
  rw [← hcast] at hpos
  exact_mod_cast hpos

/-! ### 5.1 Weighted summability (Phase 191 mirror)

The dyadic argument of Phase 191 §2–4, fed by the multiplicity-aware
divisor disc count of §1 (not the unweighted strip count of §2). -/

/-- The weight cast back to `ℤ` is the divisor of `Ξχ` on `univ`. -/
theorem zeroWeightChi232_cast_eq_divisor (ρ : ℂ) :
    (zeroWeightChi232 ρ : ℤ) = MeromorphicOn.divisor XiChi231 Set.univ ρ := by
  have hAn : AnalyticOnNhd ℂ XiChi231 Set.univ :=
    fun z _ => differentiable_XiChi231.analyticAt z
  have hne : analyticOrderAt XiChi231 ρ ≠ ⊤ := analyticOrderAt_XiChi231_ne_top232 ρ
  have hcast : ((analyticOrderNatAt XiChi231 ρ : ℕ) : ℕ∞) =
      analyticOrderAt XiChi231 ρ := Nat.cast_analyticOrderNatAt hne
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn (Set.mem_univ ρ), ← hcast,
    ENat.map_natCast]
  simp [zeroWeightChi232]

/-- The weighted summand `weight ρ / ‖ρ‖²`. -/
noncomputable def weightSummandChi232 (ρ : ℂ) : ℝ := (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ^ 2

theorem weightSummandChi232_nonneg (ρ : ℂ) : 0 ≤ weightSummandChi232 ρ := by
  unfold weightSummandChi232
  positivity

/-- On the dyadic annulus `2^k ≤ |Im ρ|` the weighted summand is at most
`weight ρ · 4^{-k}`. -/
theorem weightSummandChi232_le_of_le_im {k : ℕ} {ρ : ℂ} (h : (2 : ℝ) ^ k ≤ |ρ.im|) :
    weightSummandChi232 ρ ≤ (zeroWeightChi232 ρ : ℝ) * (1 / 4 : ℝ) ^ k := by
  have hw : (0 : ℝ) ≤ (zeroWeightChi232 ρ : ℝ) := by positivity
  have h1 : zeroSummand189 ρ ≤ (1 / 4 : ℝ) ^ k := zeroSummand189_le_of_le_im h
  calc weightSummandChi232 ρ = (zeroWeightChi232 ρ : ℝ) * zeroSummand189 ρ := by
        unfold weightSummandChi232 zeroSummand189
        ring
    _ ≤ (zeroWeightChi232 ρ : ℝ) * (1 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_left h1 hw

/-- The sum of the divisor of `Ξχ` over the disc `closedBall 2 R`
(with multiplicity). -/
noncomputable def divisorSumChi232 (R : ℝ) : ℤ :=
  ∑ᶠ u, MeromorphicOn.divisor XiChi231 (Metric.closedBall (2 : ℂ) R) u

/-- A finite set of strip zeros with `|Im| ≤ T` has total weight at most the
divisor sum on `closedBall 2 (T+3)`. Mirror of Phase 191
`sum_zeroWeight_le_divisorSum191_int`. -/
theorem sum_zeroWeightChi232_le_divisorSum232_int {T : ℝ} {U : Finset ℂ}
    (hU : ∀ z ∈ U, z ∈ zeroSet232 T) :
    ∑ z ∈ U, (zeroWeightChi232 z : ℤ) ≤ divisorSumChi232 (T + 3) := by
  have hXiAn : AnalyticOnNhd ℂ XiChi231 (Metric.closedBall (2 : ℂ) (T + 3)) :=
    fun z _ => differentiable_XiChi231.analyticAt z
  have hXiMero : MeromorphicOn XiChi231 (Metric.closedBall (2 : ℂ) (T + 3)) :=
    hXiAn.meromorphicOn
  have hXiAnUniv : AnalyticOnNhd ℂ XiChi231 Set.univ :=
    fun z _ => differentiable_XiChi231.analyticAt z
  have hXiMeroUniv : MeromorphicOn XiChi231 Set.univ := hXiAnUniv.meromorphicOn
  have hnonneg : 0 ≤ fun z => MeromorphicOn.divisor XiChi231
      (Metric.closedBall (2 : ℂ) (T + 3)) z :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hXiAn
  have hsupp : (fun z => MeromorphicOn.divisor XiChi231
      (Metric.closedBall (2 : ℂ) (T + 3)) z).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall _ _)
  have hmem : ∀ z ∈ U, z ∈ Metric.closedBall (2 : ℂ) (T + 3) := fun z hz =>
    zeroSet232_subset_closedBall T (hU z hz)
  have hdiv : ∀ z ∈ U, MeromorphicOn.divisor XiChi231
      (Metric.closedBall (2 : ℂ) (T + 3)) z = (zeroWeightChi232 z : ℤ) := by
    intro z hz
    rw [zeroWeightChi232_cast_eq_divisor,
      MeromorphicOn.divisor_apply hXiMero (hmem z hz),
      MeromorphicOn.divisor_apply hXiMeroUniv (Set.mem_univ z)]
  calc ∑ z ∈ U, (zeroWeightChi232 z : ℤ)
      = ∑ z ∈ U, MeromorphicOn.divisor XiChi231
          (Metric.closedBall (2 : ℂ) (T + 3)) z :=
        Finset.sum_congr rfl fun z hz => (hdiv z hz).symm
    _ ≤ divisorSumChi232 (T + 3) := by
        unfold divisorSumChi232
        rw [finsum_eq_sum_of_support_subset _
          (s := hsupp.toFinset) (fun x hx => hsupp.mem_toFinset.mpr hx)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro z hz
          rw [hsupp.mem_toFinset, Function.mem_support, hdiv z hz]
          have hz0 : z ∈ zeroSet232 T := hU z hz
          have hX0 : XiChi231 z = 0 :=
            (XiChi231_eq_zero_iff231 hz0.1 hz0.2.1).mpr hz0.2.2.2
          have h1 : 1 ≤ zeroWeightChi232 z := one_le_zeroWeightChi232 hX0
          omega
        · intro z _ _
          exact hnonneg z

/-- Real-valued form of `sum_zeroWeightChi232_le_divisorSum232_int`. -/
theorem sum_zeroWeightChi232_le_divisorSum232 {T : ℝ} {U : Finset ℂ}
    (hU : ∀ z ∈ U, z ∈ zeroSet232 T) :
    ∑ z ∈ U, (zeroWeightChi232 z : ℝ) ≤ (divisorSumChi232 (T + 3) : ℝ) := by
  have h := sum_zeroWeightChi232_le_divisorSum232_int hU
  exact_mod_cast h

/-- The constant `C ≥ 0` in the §1 divisor disc count. -/
noncomputable def divisorCountConstChi232 (hstrip : StripBoundL231) : ℝ :=
  (exists_sum_divisor_XiChi231_le232 hstrip).choose

theorem divisorCountConstChi232_nonneg (hstrip : StripBoundL231) :
    0 ≤ divisorCountConstChi232 hstrip := by
  rw [divisorCountConstChi232]
  exact (exists_sum_divisor_XiChi231_le232 hstrip).choose_spec.1

/-- The §1 disc count with the constant extracted. -/
theorem divisorSumChi232_le (hstrip : StripBoundL231) {R : ℝ} (hR : 3 ≤ R) :
    (divisorSumChi232 R : ℝ) ≤
      divisorCountConstChi232 hstrip * (2 * R + 4) * Real.log (2 * R + 4) := by
  unfold divisorSumChi232 divisorCountConstChi232
  exact (exists_sum_divisor_XiChi231_le232 hstrip).choose_spec.2 R hR

/-- The constant of the dyadic weighted divisor bound. -/
noncomputable def divisorWeightConstChi232 (hstrip : StripBoundL231) : ℝ :=
  14 * divisorCountConstChi232 hstrip * (Real.log 14 + Real.log 2)

theorem divisorWeightConstChi232_nonneg (hstrip : StripBoundL231) :
    0 ≤ divisorWeightConstChi232 hstrip := by
  unfold divisorWeightConstChi232
  have h1 := divisorCountConstChi232_nonneg hstrip
  have h2 : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

/-- **Dyadic weighted divisor count:** the divisor sum on the disc of radius
`2^{k+1} + 3` is at most `D (k+2) 2^k`. -/
theorem divisorSumChi232_pow_two_le (hstrip : StripBoundL231) (k : ℕ) :
    (divisorSumChi232 ((2 : ℝ) ^ (k + 1) + 3) : ℝ) ≤
      divisorWeightConstChi232 hstrip * ((k : ℝ) + 2) * (2 : ℝ) ^ k := by
  have hR : (3 : ℝ) ≤ (2 : ℝ) ^ (k + 1) + 3 := by
    have h : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
    linarith
  refine (divisorSumChi232_le hstrip hR).trans ?_
  have hC := divisorCountConstChi232_nonneg hstrip
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have harg : 2 * ((2 : ℝ) ^ (k + 1) + 3) + 4 = (2 : ℝ) ^ (k + 2) + 10 := by
    rw [show k + 2 = k + 1 + 1 by ring, pow_succ]
    ring
  rw [harg]
  have hargpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) + 10 := by positivity
  have harg_le : (2 : ℝ) ^ (k + 2) + 10 ≤ 14 * (2 : ℝ) ^ k := by
    have h4 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by
      rw [pow_add]
      ring
    rw [h4]
    linarith
  have hlog_le : Real.log ((2 : ℝ) ^ (k + 2) + 10) ≤
      (Real.log 14 + Real.log 2) * ((k : ℝ) + 2) := by
    calc Real.log ((2 : ℝ) ^ (k + 2) + 10)
        ≤ Real.log (14 * (2 : ℝ) ^ k) := Real.log_le_log hargpos harg_le
      _ = Real.log 14 + Real.log ((2 : ℝ) ^ k) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 14 + (k : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (Real.log 14 + Real.log 2) * ((k : ℝ) + 2) := by
          have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h14 : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
          nlinarith
  have hlog_nonneg : 0 ≤ Real.log ((2 : ℝ) ^ (k + 2) + 10) :=
    Real.log_nonneg (by linarith)
  calc divisorCountConstChi232 hstrip * ((2 : ℝ) ^ (k + 2) + 10) *
        Real.log ((2 : ℝ) ^ (k + 2) + 10)
      ≤ divisorCountConstChi232 hstrip * (14 * (2 : ℝ) ^ k) *
          ((Real.log 14 + Real.log 2) * ((k : ℝ) + 2)) := by
        have hb : 0 ≤ divisorCountConstChi232 hstrip * (14 * (2 : ℝ) ^ k) :=
          mul_nonneg hC (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left harg_le hC) hlog_le hlog_nonneg hb
    _ = divisorWeightConstChi232 hstrip * ((k : ℝ) + 2) * (2 : ℝ) ^ k := by
        unfold divisorWeightConstChi232
        ring

/-- The weighted partial zero sum `Σ_{ρ : |Im ρ| ≤ T} weight ρ / ‖ρ‖²`. -/
noncomputable def weightedPartialSumChi232 (T : ℝ) : ℝ :=
  ∑ ρ ∈ (finite_zeroSet232 T).toFinset, weightSummandChi232 ρ

theorem weightedPartialSumChi232_nonneg (T : ℝ) :
    0 ≤ weightedPartialSumChi232 T :=
  Finset.sum_nonneg fun ρ _ => weightSummandChi232_nonneg ρ

theorem weightedPartialSumChi232_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    weightedPartialSumChi232 T₁ ≤ weightedPartialSumChi232 T₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_mono (zeroSet232_mono h))
    (fun ρ _ _ => weightSummandChi232_nonneg ρ)

/-- **Dyadic tail bound for the weighted sum.** -/
theorem weightedPartialSumChi232_pow_two_le (hstrip : StripBoundL231) (K : ℕ) :
    weightedPartialSumChi232 ((2 : ℝ) ^ K) ≤
      weightedPartialSumChi232 1 +
        divisorWeightConstChi232 hstrip * ∑ k ∈ Finset.range K, zeroWeight189 k := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hsub : (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset ⊆
          (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset :=
        Set.Finite.toFinset_mono
          (zeroSet232_mono (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)))
      have hsplit : weightedPartialSumChi232 ((2 : ℝ) ^ (K + 1)) =
          weightedPartialSumChi232 ((2 : ℝ) ^ K) +
            ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, weightSummandChi232 ρ := by
        have h := Finset.sum_sdiff (f := weightSummandChi232) hsub
        simp only [weightedPartialSumChi232]
        rw [← h, add_comm]
      have hdiff :
          ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, weightSummandChi232 ρ
            ≤ divisorWeightConstChi232 hstrip * zeroWeight189 K := by
        have hsum_im : ∀ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, (2 : ℝ) ^ K ≤ |ρ.im| := by
          intro ρ hρ
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hρ
          have hmem : ρ ∈ zeroSet232 ((2 : ℝ) ^ (K + 1)) :=
            (finite_zeroSet232 _).mem_toFinset.mp h1
          exact le_of_lt (not_le.mp fun hle => h2 ((finite_zeroSet232 _).mem_toFinset.mpr
            ⟨hmem.1, hmem.2.1, hle, hmem.2.2.2⟩))
        have hlayer :
            ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, weightSummandChi232 ρ
              ≤ (∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                  (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset,
                    (zeroWeightChi232 ρ : ℝ)) * (1 / 4 : ℝ) ^ K := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ρ hρ => weightSummandChi232_le_of_le_im (hsum_im ρ hρ)
        have hweight :
            ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, (zeroWeightChi232 ρ : ℝ)
              ≤ (divisorSumChi232 ((2 : ℝ) ^ (K + 1) + 3) : ℝ) :=
          sum_zeroWeightChi232_le_divisorSum232 (T := (2 : ℝ) ^ (K + 1)) (U := _)
            (fun z hz => (finite_zeroSet232 _).mem_toFinset.mp (Finset.mem_sdiff.mp hz).1)
        calc ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                  (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, weightSummandChi232 ρ
            ≤ (∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                  (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset,
                    (zeroWeightChi232 ρ : ℝ)) * (1 / 4 : ℝ) ^ K := hlayer
          _ ≤ (divisorSumChi232 ((2 : ℝ) ^ (K + 1) + 3) : ℝ) * (1 / 4 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right hweight (by positivity)
          _ ≤ (divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) * (2 : ℝ) ^ K) *
                (1 / 4 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right (divisorSumChi232_pow_two_le hstrip K) (by positivity)
          _ = divisorWeightConstChi232 hstrip * zeroWeight189 K := by
              unfold zeroWeight189
              rw [show divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) * (2 : ℝ) ^ K *
                    (1 / 4 : ℝ) ^ K =
                  divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) *
                    ((2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K) by ring]
              rw [show (2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K = (1 / 2 : ℝ) ^ K by
                rw [← mul_pow]
                norm_num]
              ring
      have h1 := add_le_add ih hdiff
      calc weightedPartialSumChi232 ((2 : ℝ) ^ (K + 1))
          = weightedPartialSumChi232 ((2 : ℝ) ^ K) +
              ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, weightSummandChi232 ρ := hsplit
        _ ≤ (weightedPartialSumChi232 1 +
              divisorWeightConstChi232 hstrip * ∑ k ∈ Finset.range K, zeroWeight189 k) +
              divisorWeightConstChi232 hstrip * zeroWeight189 K := h1
        _ = weightedPartialSumChi232 1 +
              divisorWeightConstChi232 hstrip * ∑ k ∈ Finset.range (K + 1), zeroWeight189 k := by
            rw [Finset.sum_range_succ]
            ring

/-- The explicit constant bounding all weighted partial zero sums. -/
noncomputable def weightedSumBoundChi232 (hstrip : StripBoundL231) : ℝ :=
  weightedPartialSumChi232 1 +
    divisorWeightConstChi232 hstrip * ∑' k : ℕ, zeroWeight189 k

theorem weightedSumBoundChi232_nonneg (hstrip : StripBoundL231) :
    0 ≤ weightedSumBoundChi232 hstrip := by
  unfold weightedSumBoundChi232
  have h1 := weightedPartialSumChi232_nonneg 1
  have h2 : 0 ≤ ∑' k : ℕ, zeroWeight189 k := tsum_nonneg zeroWeight189_nonneg
  have h3 := divisorWeightConstChi232_nonneg hstrip
  have h4 : 0 ≤ divisorWeightConstChi232 hstrip * ∑' k : ℕ, zeroWeight189 k :=
    mul_nonneg h3 h2
  linarith

/-- **Bounded weighted partial sums** (conditional on `StripBoundL231`). -/
theorem weightedPartialSumChi232_le_bound232 (hstrip : StripBoundL231) (T : ℝ) :
    weightedPartialSumChi232 T ≤ weightedSumBoundChi232 hstrip := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  refine (weightedPartialSumChi232_mono hK.le).trans ?_
  refine (weightedPartialSumChi232_pow_two_le hstrip K).trans ?_
  unfold weightedSumBoundChi232
  have hsum := summable_zeroWeight189.sum_le_tsum (Finset.range K)
    (fun i _ => zeroWeight189_nonneg i)
  have hD : (0 : ℝ) ≤ divisorWeightConstChi232 hstrip :=
    divisorWeightConstChi232_nonneg hstrip
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hD)

/-- Every finite set of strip zeros of `L₃` has weighted sum at most
`weightedSumBoundChi232 hstrip`. -/
theorem weightSumChi232_finset_sum_le (hstrip : StripBoundL231)
    (u : Finset {ρ : ℂ // NontrivialLZero232 ρ}) :
    ∑ x ∈ u, weightSummandChi232 (x : ℂ) ≤ weightedSumBoundChi232 hstrip := by
  let T : ℝ := max 1 (∑ x ∈ u, |(x : ℂ).im|)
  have hTval : T = max 1 (∑ x ∈ u, |(x : ℂ).im|) := rfl
  have hmem : ∀ x ∈ u, (x : ℂ) ∈ zeroSet232 T := by
    intro x hx
    have him : |(x : ℂ).im| ≤ T := by
      rw [hTval]
      have hsingle : |(x : ℂ).im| ≤ ∑ y ∈ u, |(y : ℂ).im| :=
        Finset.single_le_sum (f := fun y : {ρ : ℂ // NontrivialLZero232 ρ} => |(y : ℂ).im|)
          (fun y _ => abs_nonneg ((y : ℂ).im)) hx
      exact le_trans hsingle (le_max_right _ _)
    exact ⟨x.2.1, x.2.2.1, him, x.2.2.2⟩
  have hsub : u.image Subtype.val ⊆ (finite_zeroSet232 T).toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (finite_zeroSet232 T).mem_toFinset.mpr (hmem x hx)
  calc ∑ x ∈ u, weightSummandChi232 (x : ℂ)
      = ∑ z ∈ u.image Subtype.val, weightSummandChi232 z := by
        rw [Finset.sum_image (fun x _ y _ hxy => Subtype.ext hxy)]
    _ ≤ ∑ z ∈ (finite_zeroSet232 T).toFinset, weightSummandChi232 z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => weightSummandChi232_nonneg z)
    _ = weightedPartialSumChi232 T := rfl
    _ ≤ weightedSumBoundChi232 hstrip := weightedPartialSumChi232_le_bound232 hstrip T

/-- **Weighted zero-sum convergence (Phase 232, conditional on
`StripBoundL231`):** `Σ_ρ weight ρ / ‖ρ‖²` is summable over the strip
zeros of `L₃`, with `Ξχ`-multiplicity weights. -/
theorem summable_weightSumChi232 (hstrip : StripBoundL231) :
    Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => weightSummandChi232 (ρ : ℂ) :=
  summable_of_sum_le (fun _ => weightSummandChi232_nonneg _) (weightSumChi232_finset_sum_le hstrip)

/-- The weighted zero sum in product-theory form. -/
theorem summable_weightDivNormSqChi232 (hstrip : StripBoundL231) :
    Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      (zeroWeightChi232 (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
  have h := summable_weightSumChi232 hstrip
  simpa [weightSummandChi232] using h

/-! ### 5.2 Weighted product convergence (Phase 191 §5 mirror)

Reusing Phase 191's generic power estimate
`summable_norm_pow_sub_one_of_summable_eventually`. -/

/-- The canonical factor `(1 - z/ρ) exp (z/ρ)` of a strip zero `ρ` of `L₃`. -/
noncomputable def canonicalFactorChi232 (z : ℂ) (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ :=
  (1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))

/-- The multiplicity-weighted canonical factor. -/
noncomputable def weightedFactorChi232 (z : ℂ) (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ :=
  canonicalFactorChi232 z ρ ^ zeroWeightChi232 (ρ : ℂ)

/-- `Σ_ρ ‖z/ρ‖²` is summable (from §3). -/
theorem summable_weightRatioSqChi232 (hstrip : StripBoundL231) (z : ℂ) :
    Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => ‖z / (ρ : ℂ)‖ ^ 2 := by
  have h : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      ‖z‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 :=
    (summable_zeroIndex232 hstrip).mul_left _
  exact h.congr fun ρ => by rw [norm_div, div_eq_mul_inv, mul_pow]

/-- `Σ_ρ weight ρ ‖z/ρ‖²` is summable (the weighted zero sum of §5.1). -/
theorem summable_weightMulRatioSqChi232 (hstrip : StripBoundL231) (z : ℂ) :
    Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      (zeroWeightChi232 (ρ : ℂ) : ℝ) * ‖z / (ρ : ℂ)‖ ^ 2 := by
  have h0 : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      (zeroWeightChi232 (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ 2 := by
    have h := summable_weightDivNormSqChi232 hstrip
    exact h.congr fun ρ => by rw [div_eq_mul_inv, inv_pow]
  have h : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      ‖z‖ ^ 2 * ((zeroWeightChi232 (ρ : ℂ) : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ 2) := h0.mul_left _
  refine h.congr fun ρ => ?_
  rw [norm_div, div_eq_mul_inv, mul_pow]
  ring

/-- The deviations of the weighted canonical factors from `1` are summable
(conditional on `StripBoundL231`). -/
theorem summable_norm_weightedFactorChi232_sub_one (hstrip : StripBoundL231) (z : ℂ) :
    Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      ‖weightedFactorChi232 z ρ - 1‖ := by
  have hratio : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      ‖z / (ρ : ℂ)‖ ^ 2 := summable_weightRatioSqChi232 hstrip z
  have hsmall : ∀ᶠ ρ : {ρ : ℂ // NontrivialLZero232 ρ} in cofinite,
      ‖z / (ρ : ℂ)‖ ≤ 1 / 2 := by
    have h := hratio.tendsto_cofinite_zero.eventually_le_const (u := (1 / 2) ^ 2) (by norm_num)
    filter_upwards [h] with ρ hρ
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hρ
  have hxv : ∀ᶠ ρ : {ρ : ℂ // NontrivialLZero232 ρ} in cofinite,
      ‖canonicalFactorChi232 z ρ - 1‖ ≤ (5 / 2) * ‖z / (ρ : ℂ)‖ ^ 2 := by
    filter_upwards [hsmall] with ρ hρ
    have h := norm_one_sub_div_mul_exp_sub_one_le hρ
    have h2 : ‖z / (ρ : ℂ)‖ ^ 2 = ‖z‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 := by
      rw [norm_div, div_eq_mul_inv, mul_pow, inv_pow]
    rw [h2]
    show ‖(1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ)) - 1‖ ≤
      (5 / 2) * (‖z‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2)
    calc ‖(1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ)) - 1‖
        ≤ (5 / 2) * ‖z‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 := h
      _ = (5 / 2) * (‖z‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2) := by ring
  have hc : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      (zeroWeightChi232 (ρ : ℂ) : ℝ) * ((5 / 2) * ‖z / (ρ : ℂ)‖ ^ 2) := by
    have h := summable_weightMulRatioSqChi232 hstrip z
    refine (h.mul_left (5 / 2)).congr fun ρ => ?_
    ring
  have h := summable_norm_pow_sub_one_of_summable_eventually
    (x := canonicalFactorChi232 z) (w := fun ρ => zeroWeightChi232 (ρ : ℂ))
    (v := fun ρ => (5 / 2) * ‖z / (ρ : ℂ)‖ ^ 2) (fun _ => by positivity) hxv hc
  simpa [weightedFactorChi232] using h

/-- **Weighted product convergence (Phase 232, conditional on
`StripBoundL231`):** the multiplicity-weighted canonical factors over the
strip zeros of `L₃` are multipliable at every `z`. -/
theorem multipliable_weightedFactorChi232 (hstrip : StripBoundL231) (z : ℂ) :
    Multipliable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => weightedFactorChi232 z ρ := by
  have hf : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      ‖weightedFactorChi232 z ρ - 1‖ :=
    summable_norm_weightedFactorChi232_sub_one hstrip z
  have h := multipliable_one_add_of_summable
    (f := fun ρ => weightedFactorChi232 z ρ - 1) hf
  simpa [add_sub_cancel] using h

/-- **The multiplicity-weighted canonical product over the strip zeros of
`L₃`** (Phase 232; multipliable by §5.2, Phase 191 pattern):
`∏'_ρ ((1 - z/ρ) exp (z/ρ)) ^ (weight ρ)`. -/
noncomputable def weightedProductChi232 (z : ℂ) : ℂ :=
  ∏' ρ : {ρ : ℂ // NontrivialLZero232 ρ},
    ((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ zeroWeightChi232 (ρ : ℂ)

/-- **Weighted product convergence (Phase 232, conditional on
`StripBoundL231`):** the weighted canonical product above is multipliable
at every `z` (§5.2 `multipliable_weightedFactorChi232`). -/
theorem multipliable_weightedProductChi232_of_strip232 (hstrip : StripBoundL231)
    (z : ℂ) :
    Multipliable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      ((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ zeroWeightChi232 (ρ : ℂ) :=
  multipliable_weightedFactorChi232 hstrip z

/-- **Weighted zero sum (Phase 232):** `Σ_ρ weight ρ / ‖ρ‖² < ∞` over the
strip zeros of `L₃`, where the weight is the `Ξχ`-multiplicity. For `ζ`
this is Phase 191 `summable_weightSum191`, proved by the dyadic argument
fed by the *divisor* (multiplicity-aware) disc count of §1 — not by the
unweighted strip count of §2, which does not see multiplicities. Proved
conditional on `StripBoundL231` in §5.1
(`summableWeightedZeroChi232_of_strip232` below). -/
def SummableWeightedZeroChi232 : Prop :=
  Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
    (zeroWeightChi232 (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2

/-- **Weighted zero-sum convergence (Phase 232, conditional on
`StripBoundL231`):** §5.1. -/
theorem summableWeightedZeroChi232_of_strip232 (hstrip : StripBoundL231) :
    SummableWeightedZeroChi232 :=
  summable_weightDivNormSqChi232 hstrip

/-- **Entire-log factorisation of `Ξχ` (Phase 232, Tier B, OPEN):**
`Ξχ = exp(g) · (weighted canonical product)` for some entire `g`. For `ζ`
this is assembled in Phases 190EntireLog/192 from the weighted product
(Phase 191), equality of meromorphic orders at each zero, and the entire
logarithm of the zero-free quotient. No proof is claimed. -/
def XiChiEntireLogFactorization232 : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ,
    XiChi231 z = Complex.exp (g z) * weightedProductChi232 z

/-- **Affine factorisation of `Ξχ` (Phase 232, Tier B, OPEN):** the exponent
in `XiChiEntireLogFactorization232` may be taken affine,
`Ξχ = exp(a + b·z) · (weighted canonical product)`, with the weighted
product multipliable at every `z`. For `ζ` this is Phase 194
`exists_affine_exp_mul_riemannProductWeighted194`, whose proof bounds the
exponent on circles using the order-1 growth (§1 here). No proof is
claimed. -/
def XiChiAffineFactorization232 : Prop :=
  ∃ a b : ℂ,
    (∀ z : ℂ, Multipliable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      ((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ zeroWeightChi232 (ρ : ℂ)) ∧
    (∀ z : ℂ, XiChi231 z = Complex.exp (a + b * z) * weightedProductChi232 z)

/-- The affine factorisation implies the entire-log factorisation
(Phase 232): take `g z = a + b·z`. -/
theorem entireLog_of_affine232 (h : XiChiAffineFactorization232) :
    XiChiEntireLogFactorization232 := by
  obtain ⟨a, b, _hmult, heq⟩ := h
  refine ⟨fun z => a + b * z, by fun_prop, fun z => ?_⟩
  rw [heq z]

end ProofGen.Erdos479
