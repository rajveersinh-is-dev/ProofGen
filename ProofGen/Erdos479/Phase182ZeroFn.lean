module

public import ProofGen.Erdos479.Phase181ZeroCount
public import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# Wall 1 layer-2 (Phase 182): the exact zero-counting function `N(T)` for ζ

Phase 181 bounds the divisor sum of the entire extension `riemannXi181` of `ξ` on discs,
giving `∑ᶠ u, divisor ξ (closedBall 2 R) u ≪ R log R`. This file packages that into the
classical zero-counting function

`N(T) = #{ρ : ζ ρ = 0, 0 < Re ρ < 1, |Im ρ| ≤ T}`

and proves `N(T) ≪ T log T`, the standard `N(T)` form of the zero-density estimate.

## Main results

* `meromorphicOrderAt_riemannXi181_eq_riemannZeta`: on the open strip `0 < Re s < 1`,
  the entire `ξ` and `ζ` have the same meromorphic order at `s`
  (`ξ = ((s(s-1))/2) * Γ_ℝ * ζ` there, and the non-ζ factor is analytic and nonzero).
* `MeromorphicOn.divisor_riemannXi181_eq_divisor_riemannZeta`: hence the same divisor on
  any set contained in the strip.
* `zeroSet182`, `zeroCount182`: the exact set/count of zeros of `ζ` in the strip with
  `|Im| ≤ T`.
* `exists_zeroCount182_le`: `∃ C ≥ 0, ∀ T ≥ 1, N(T) ≤ C * (T+2) * log (T+2)`.
* `zeroCount182_mono`: `N` is monotone.

Everything here is unconditional.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Complex
open scoped Topology

noncomputable section

/-! ## 1. Order transfer on the critical strip -/

/-- On the open strip `0 < Re s < 1` the entire extension `riemannXi181` of `ξ` and the
Riemann zeta function have the same meromorphic order at `s`.

Indeed near such `s` we have `ξ = ((s(s-1))/2) * (Γ_ℝ * ζ)`, and both `s(s-1)/2` and
`Γ_ℝ` are analytic and nonzero there, so they do not change the order
(`meromorphicOrderAt_mul_of_ne_zero`). -/
theorem meromorphicOrderAt_riemannXi181_eq_riemannZeta {s : ℂ}
    (h1 : 0 < s.re) (h2 : s.re < 1) :
    meromorphicOrderAt riemannXi181 s = meromorphicOrderAt riemannZeta s := by
  have h0 : s ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h2
    simp at h2
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h1
  -- near `s`, `riemannXi181` agrees with `xi180`
  have h1eq : riemannXi181 =ᶠ[𝓝[≠] s] xi180 := by
    have hopen : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite {0, 1}).isClosed.isOpen_compl
    have hmem : {0, 1}ᶜ ∈ 𝓝 s := IsOpen.mem_nhds hopen (by simp [h0, hs1])
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hmem] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact riemannXi181_eq_xi180_of_ne hz.1 hz.2
  -- near `s`, `xi180 = (s(s-1)/2) * (Γ_ℝ * ζ)`
  have h2eq : xi180 =ᶠ[𝓝[≠] s]
      fun z : ℂ => ((z * (z - 1)) / 2) * (Gammaℝ z * riemannZeta z) := by
    have hΓcont : ContinuousAt (fun z : ℂ => (Gammaℝ z)⁻¹) s :=
      differentiable_Gammaℝ_inv.continuous.continuousAt
    have hΓev : ∀ᶠ z in 𝓝 s, Gammaℝ z ≠ 0 := by
      filter_upwards [hΓcont.eventually_ne (inv_ne_zero hΓ)] with z hz
      intro h
      exact hz (by rw [h, inv_zero])
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hΓev,
      eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds h0)]
      with z hzΓ hz0
    rw [xi180, completedRiemannZeta_eq_Gammaℝ_mul_riemannZeta hz0 hzΓ]
  have hpoly_an : AnalyticAt ℂ (fun z : ℂ => (z * (z - 1)) / 2) s := by fun_prop
  have hpoly_ne : (s * (s - 1)) / 2 ≠ 0 := by
    refine div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr hs1)) (by norm_num)
  have hGamma_an : AnalyticAt ℂ Gammaℝ s := by
    have h := (differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero hΓ)
    refine h.congr ?_
    filter_upwards with z
    simp only [Pi.inv_apply, inv_inv]
  calc meromorphicOrderAt riemannXi181 s
      = meromorphicOrderAt xi180 s := meromorphicOrderAt_congr h1eq
    _ = meromorphicOrderAt
          (fun z : ℂ => ((z * (z - 1)) / 2) * (Gammaℝ z * riemannZeta z)) s :=
        meromorphicOrderAt_congr h2eq
    _ = meromorphicOrderAt (fun z : ℂ => Gammaℝ z * riemannZeta z) s :=
        meromorphicOrderAt_mul_of_ne_zero hpoly_an hpoly_ne
    _ = meromorphicOrderAt riemannZeta s :=
        meromorphicOrderAt_mul_of_ne_zero hGamma_an hΓ

/-! ## 2. Divisor equality on the strip -/

/-- On a set `S` contained in the open critical strip, the divisors of `ξ` and of `ζ`
agree pointwise: `MeromorphicOn.divisor ξ S s = MeromorphicOn.divisor ζ S s` for `s ∈ S`.
Immediate from the order transfer and `MeromorphicOn.divisor_apply`. -/
theorem MeromorphicOn.divisor_riemannXi181_eq_divisor_riemannZeta
    {S : Set ℂ} (hS : S ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1}) {s : ℂ} (hs : s ∈ S) :
    MeromorphicOn.divisor riemannXi181 S s = MeromorphicOn.divisor riemannZeta S s := by
  have hXi : MeromorphicOn riemannXi181 S :=
    fun z _ => (differentiable_riemannXi181.analyticAt z).meromorphicAt
  have hZeta : MeromorphicOn riemannZeta S := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      have := (hS hz).2
      rw [h] at this
      simp at this
    exact (analyticOn_riemannZeta z (by simpa using hz1)).meromorphicAt
  rw [MeromorphicOn.divisor_apply hXi hs, MeromorphicOn.divisor_apply hZeta hs,
    meromorphicOrderAt_riemannXi181_eq_riemannZeta (hS hs).1 (hS hs).2]

/-! ## 3. The exact zero-counting function `N(T)` -/

/-- The zeros of `ζ` in the open critical strip with `|Im| ≤ T`
(the classical `N(T)` set, counted without multiplicity). -/
def zeroSet182 (T : ℝ) : Set ℂ :=
  {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0}

/-- Every zero of `ζ` in the strip with `|Im| ≤ T` lies in `closedBall 2 (T+3)`:
`‖s‖ ≤ |Re s| + |Im s| < 1 + T` and `dist s 2 ≤ ‖s‖ + 2`. -/
theorem zeroSet182_subset_closedBall (T : ℝ) :
    zeroSet182 T ⊆ Metric.closedBall (2 : ℂ) (T + 3) := by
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

/-- The `N(T)` set is finite: it sits inside the compact disc `closedBall 2 (T+3)`
intersected with the (discrete) zero set of `ζ` (`IsCompact.inter_riemannZetaZeros_finite`). -/
theorem finite_zeroSet182 (T : ℝ) : (zeroSet182 T).Finite :=
  (IsCompact.inter_riemannZetaZeros_finite
      (isCompact_closedBall (2 : ℂ) (T + 3))).subset
    (by
      intro s hs
      exact ⟨zeroSet182_subset_closedBall T hs, hs.2.2.2⟩)

/-- `N(T)`: the number of zeros of `ζ` in the open critical strip with `|Im| ≤ T`,
counted without multiplicity. -/
def zeroCount182 (T : ℝ) : ℕ := (finite_zeroSet182 T).toFinset.card

/-- `N` is monotone: enlarging the imaginary-part window can only add zeros. -/
theorem zeroSet182_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : zeroSet182 T₁ ⊆ zeroSet182 T₂ := by
  intro s hs
  exact ⟨hs.1, hs.2.1, le_trans hs.2.2.1 h, hs.2.2.2⟩

/-- `N(T)` is monotone in `T`. -/
theorem zeroCount182_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : zeroCount182 T₁ ≤ zeroCount182 T₂ :=
  Finset.card_le_card (Set.Finite.toFinset_mono (zeroSet182_mono h))

/-- At a zero of `ζ`, the meromorphic order of `ζ` is a positive integer, i.e. its
`WithTop.untop₀` is at least `1`.

The zero set of `ζ` is discrete (`isDiscrete_riemannZetaZeros`), so `ζ` does not vanish
identically near `x` and the order is finite; the order is nonzero because `ζ` is
analytic at `x` with `ζ x = 0`. -/
theorem one_le_untop₀_meromorphicOrderAt_riemannZeta {x : ℂ} (hx : riemannZeta x = 0) :
    (1 : ℤ) ≤ (meromorphicOrderAt riemannZeta x).untop₀ := by
  have hx1 : x ≠ 1 := by
    intro h
    rw [h] at hx
    exact riemannZeta_one_ne_zero hx
  have hzan : AnalyticAt ℂ riemannZeta x := analyticOn_riemannZeta x (by simpa using hx1)
  -- discreteness of the zero set: `ζ` is eventually nonzero on a punctured neighbourhood
  have hxmem : x ∈ riemannZetaZeros := by
    rw [mem_riemannZetaZeros]
    exact hx
  obtain ⟨u, hu_open, hu⟩ :=
    (isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_riemannZetaZeros) x hxmem
  have hxu : x ∈ u := by
    have : x ∈ ({x} : Set ℂ) := rfl
    rw [← hu] at this
    exact this.1
  have hev : ∀ᶠ z in 𝓝[≠] x, riemannZeta z ≠ 0 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (IsOpen.mem_nhds hu_open hxu),
      self_mem_nhdsWithin] with z hzu hzx hz
    have hz' : z ∈ ({x} : Set ℂ) := by
      rw [← hu]
      exact ⟨hzu, hz⟩
    exact hzx (by simpa using hz')
  have hne : meromorphicOrderAt riemannZeta x ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hzan.meromorphicAt).mpr hev
  -- the order is `≥ 1` as an element of `WithTop ℤ`
  have h1 : (1 : ℕ∞) ≤ analyticOrderAt riemannZeta x := by
    rw [Order.one_le_iff_ne_zero]
    exact analyticOrderAt_ne_zero.mpr ⟨hzan, hx⟩
  have h2 : (1 : WithTop ℤ) ≤ meromorphicOrderAt riemannZeta x := by
    rw [hzan.meromorphicOrderAt_eq]
    cases h : analyticOrderAt riemannZeta x with
    | top => exact le_top
    | coe n =>
        rw [h] at h1
        rw [ENat.map_natCast]
        have hn : (1 : ℕ) ≤ n := WithTop.coe_le_coe.mp h1
        exact_mod_cast hn
  -- conclude with `untop₀`
  have h3 : (1 : WithTop ℤ) ≤ ↑(meromorphicOrderAt riemannZeta x).untop₀ := by
    rwa [WithTop.coe_untop₀_of_ne_top hne]
  exact WithTop.coe_le_coe.mp h3

/-- A nonnegative integer-valued function with finite support and value `≥ 1` on a finite
set `Z` dominates the cardinality of `Z`.

This is the combinatorial core of `N(T) ≪ T log T`: the divisor of `ξ` is nonnegative
(it is entire), has finite support in a compact disc, and is `≥ 1` at every zero of `ζ`. -/
theorem card_le_finsum_of_one_le {α : Type*} {d : α → ℤ} (hd : 0 ≤ d)
    (hsupp : d.support.Finite) {Z : Set α} (hZ : Z.Finite) (h1 : ∀ x ∈ Z, 1 ≤ d x) :
    (hZ.toFinset.card : ℤ) ≤ ∑ᶠ u, d u := by
  -- cardinality is the sum of `1` over `Z`
  have hcard : (hZ.toFinset.card : ℤ) = ∑ x ∈ hZ.toFinset, (1 : ℤ) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    rfl
  rw [hcard]
  -- `1 ≤ d` on `Z`
  have hsum1 : ∑ x ∈ hZ.toFinset, (1 : ℤ) ≤ ∑ x ∈ hZ.toFinset, d x :=
    Finset.sum_le_sum fun x hx => h1 x (hZ.mem_toFinset.mp hx)
  -- `Z ⊆ support d` and `d ≥ 0` outside, so the sum over `Z` is bounded by the finsum
  have hsum2 : ∑ x ∈ hZ.toFinset, d x ≤ ∑ᶠ u, d u := by
    rw [finsum_eq_sum_of_support_subset d (s := hsupp.toFinset)
      (fun x hx => hsupp.mem_toFinset.mpr hx)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro x hx
      exact hsupp.mem_toFinset.mpr (Function.mem_support.mpr
        (ne_of_gt (lt_of_lt_of_le zero_lt_one (h1 x (hZ.mem_toFinset.mp hx)))))
    · intro x _ _
      exact hd x
  exact hsum1.trans hsum2

/-! ### The `N(T) ≪ T log T` bound -/

/-- **Exact zero count (headline):** there is `C ≥ 0` with `N(T) ≤ C·(T+2)·log(T+2)`
for all `T ≥ 1`; classically `N(T) ~ (T/2π) log T`, so this is the `≪ T log T` estimate.

Proof: zeros of `ζ` in the strip are zeros of `ξ` with order `≥ 1`
(`meromorphicOrderAt_riemannXi181_eq_riemannZeta`), the divisor of `ξ` is nonnegative on
the disc `closedBall 2 (T+3)` and its finsum is `≪ R log R` (`exists_sum_divisor_riemannXi181_le`). -/
theorem exists_zeroCount182_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      (zeroCount182 T : ℝ) ≤ C * (T + 2) * Real.log (T + 2) := by
  obtain ⟨C, hC, hcount⟩ := exists_sum_divisor_riemannXi181_le
  refine ⟨5 * (Real.log 5 + 1) * C, by positivity, fun T hT => ?_⟩
  have hR : (3 : ℝ) ≤ T + 3 := by linarith
  have hsum := hcount (T + 3) hR
  have hXiAn : AnalyticOnNhd ℂ riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)) :=
    fun z _ => differentiable_riemannXi181.analyticAt z
  have hXiMero : MeromorphicOn riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)) :=
    hXiAn.meromorphicOn
  have hd_nonneg :
      0 ≤ fun u => MeromorphicOn.divisor riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)) u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hXiAn
  have hsupp :
      (fun u => MeromorphicOn.divisor riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)) u).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport
      (MeromorphicOn.divisor riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)))
      (isCompact_closedBall (2 : ℂ) (T + 3))
  -- each zero of `ζ` in the strip has divisor `≥ 1`
  have hd1 : ∀ x ∈ zeroSet182 T,
      (1 : ℤ) ≤ (fun u => MeromorphicOn.divisor riemannXi181
        (Metric.closedBall (2 : ℂ) (T + 3)) u) x := by
    intro x hx
    obtain ⟨h1, h2, him, hzero⟩ := hx
    have hxball : x ∈ Metric.closedBall (2 : ℂ) (T + 3) :=
      zeroSet182_subset_closedBall T ⟨h1, h2, him, hzero⟩
    have hdx : MeromorphicOn.divisor riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)) x
        = (meromorphicOrderAt riemannZeta x).untop₀ := by
      rw [MeromorphicOn.divisor_apply hXiMero hxball,
        meromorphicOrderAt_riemannXi181_eq_riemannZeta h1 h2]
    show (1 : ℤ) ≤ MeromorphicOn.divisor riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)) x
    rw [hdx]
    exact one_le_untop₀_meromorphicOrderAt_riemannZeta hzero
  -- `N(T)` is at most the finsum of the divisor
  have hcard_int : (zeroCount182 T : ℤ) ≤
      ∑ᶠ u, MeromorphicOn.divisor riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)) u := by
    rw [zeroCount182]
    exact card_le_finsum_of_one_le hd_nonneg hsupp (finite_zeroSet182 T) hd1
  have hcard_real : (zeroCount182 T : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)) u : ℤ) : ℝ) := by
    exact_mod_cast hcard_int
  -- arithmetic: `C · (2R+4) log(2R+4) ≤ C' · (T+2) log(T+2)` at `R = T+3`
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

end

end ProofGen.Erdos479
