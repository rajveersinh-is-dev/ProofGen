module

public import ProofGen.Erdos479.Phase232XiChiHadamard
public import ProofGen.Erdos479.Phase190EntireLog

/-!
# Erdős Problem 479: Phase 233 — entire-log factorisation of `Ξχ` (Phase 192 mirror)

This file proves, for `XiChi231` and the multiplicity-weighted canonical product
`weightedProductChi232` over the strip zeros of `L(s, χ₃)`, the Phase 192 statement

`Ξχ = exp(g) · ∏'_ρ ((1 - z/ρ) exp (z/ρ)) ^ (weight ρ)`

for some entire `g`, i.e. the named prop `XiChiEntireLogFactorization232` of Phase 232.
The whole argument is conditional on the Phase 231 strip bound `StripBoundL231`, which
is what makes the weighted product convergent in Phase 232.

## Strategy (mirror of Phase 192)

1. The weighted product is entire (§2, locally uniform convergence of the weighted
   factors, Phase 191 pattern with the weighted zero sum of Phase 232) and its zero
   set is exactly the strip zero set of `L₃` (§1).
2. At a strip zero `ρ₀`, the weighted product factors as
   `P z = (z - ρ₀)^(weight ρ₀) · U(z)` with `U` analytic and `U ρ₀ ≠ 0` (§3);
   the order of `Ξχ` at `ρ₀` is `weight ρ₀` by definition of the weight.
3. Hence the quotient `Ξχ / P` extends across each zero to an entire zero-free
   function (§4), and `Ξχ = H · P`.
4. `H = exp ∘ g` for entire `g` (Phase 190 `exists_entire_exp_eq_of_zeroFree`).

No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset
open scoped Topology

noncomputable section

/-! ## 1. The weighted product: factors and zero set -/

/-- The weighted product is the `tprod` of the weighted factors. -/
theorem weightedProductChi232_eq_tprod (z : ℂ) :
    weightedProductChi232 z =
      ∏' ρ : {ρ : ℂ // NontrivialLZero232 ρ}, weightedFactorChi232 z ρ := rfl

/-- The canonical factor `(1 - z/ρ) exp (z/ρ)` is nonzero away from its zero `ρ`. -/
theorem canonicalFactorChi232_ne_zero {ρ : {ρ : ℂ // NontrivialLZero232 ρ}} {z : ℂ}
    (hz : z ≠ (ρ : ℂ)) : canonicalFactorChi232 z ρ ≠ 0 := by
  unfold canonicalFactorChi232
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [sub_ne_zero]
  intro h
  exact hz ((div_eq_one_iff_eq (nontrivialLZero232_ne_zero ρ)).mp h.symm)

/-- The weighted canonical factor is nonzero away from its zero. -/
theorem weightedFactorChi232_ne_zero {z : ℂ} {ρ : {ρ : ℂ // NontrivialLZero232 ρ}}
    (hz : z ≠ (ρ : ℂ)) : weightedFactorChi232 z ρ ≠ 0 := by
  unfold weightedFactorChi232
  exact pow_ne_zero _ (canonicalFactorChi232_ne_zero hz)

/-- **The weighted product is nonzero off its zero set** (conditional on
`StripBoundL231` for the summability of the deviations). -/
theorem weightedProductChi232_ne_zero_off (hstrip : StripBoundL231) (z : ℂ)
    (hz : ∀ ρ : {ρ : ℂ // NontrivialLZero232 ρ}, z ≠ (ρ : ℂ)) :
    weightedProductChi232 z ≠ 0 := by
  have hf : ∀ ρ : {ρ : ℂ // NontrivialLZero232 ρ},
      1 + (weightedFactorChi232 z ρ - 1) ≠ 0 := by
    intro ρ
    have h := weightedFactorChi232_ne_zero (hz ρ)
    simpa using h
  have hsum : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      ‖weightedFactorChi232 z ρ - 1‖ :=
    summable_norm_weightedFactorChi232_sub_one hstrip z
  have h := tprod_one_add_ne_zero_of_summable hf hsum
  simpa [weightedProductChi232_eq_tprod, add_sub_cancel] using h

/-- **The zero set of the weighted product** is exactly the strip zero set of `L₃`
(conditional on `StripBoundL231`). -/
theorem weightedProductChi232_eq_zero_iff_exists (hstrip : StripBoundL231) (z : ℂ) :
    weightedProductChi232 z = 0 ↔
      ∃ ρ : {ρ : ℂ // NontrivialLZero232 ρ}, z = (ρ : ℂ) := by
  constructor
  · intro hzero
    by_contra h
    exact weightedProductChi232_ne_zero_off hstrip z (fun ρ hz => h ⟨ρ, hz⟩) hzero
  · rintro ⟨ρ, rfl⟩
    have hρ : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
    have hweight : 1 ≤ zeroWeightChi232 (ρ : ℂ) :=
      one_le_zeroWeightChi232 ((XiChi231_eq_zero_iff_nontrivialLZero232 _).mpr ρ.2)
    have hbase : canonicalFactorChi232 (ρ : ℂ) ρ = 0 := by
      unfold canonicalFactorChi232
      rw [div_self hρ, sub_self, zero_mul]
    have hfac : weightedFactorChi232 (ρ : ℂ) ρ = 0 := by
      unfold weightedFactorChi232
      rw [hbase]
      exact zero_pow (Nat.ne_of_gt hweight)
    have h : (∏' ρ' : {ρ : ℂ // NontrivialLZero232 ρ}, weightedFactorChi232 (ρ : ℂ) ρ') = 0 :=
      tprod_of_exists_eq_zero ⟨ρ, hfac⟩
    rw [weightedProductChi232_eq_tprod]
    exact h

/-- **In the strip the weighted product vanishes exactly at the zeros of `L₃`**
(conditional on `StripBoundL231`). -/
theorem weightedProductChi232_eq_zero_iff (hstrip : StripBoundL231) {z : ℂ}
    (h1 : 0 < z.re) (h2 : z.re < 1) :
    weightedProductChi232 z = 0 ↔ DirichletCharacter.LFunction chi3Dir226 z = 0 := by
  rw [weightedProductChi232_eq_zero_iff_exists hstrip]
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ρ.2.2.2
  · intro hL
    exact ⟨⟨z, h1, h2, hL⟩, rfl⟩

/-! ## 2. The weighted product is entire (Phase 191 §6 mirror)

The estimates are those of Phase 191, with the weighted zero sum
`Σ_ρ weight ρ / ‖ρ‖²` of Phase 232 (`summable_weightDivNormSqChi232`) and the
unweighted zero sum `Σ_ρ ‖ρ‖⁻¹²` (`summable_zeroIndex232`). -/

/-- The deviations of the weighted factors from `1` are uniformly bounded on a disc by a
summable sequence: `‖((1 - z/ρ) exp (z/ρ))^w - 1‖ ≤ exp S · w v` with `Σ w v < ∞`. -/
theorem norm_weightedFactorChi232_sub_one_le {z : ℂ}
    {ρ : {ρ : ℂ // NontrivialLZero232 ρ}} {v : ℝ}
    (hv : 0 ≤ v) (hxv : ‖canonicalFactorChi232 z ρ - 1‖ ≤ v) :
    ‖weightedFactorChi232 z ρ - 1‖ ≤
      Real.exp ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v) * ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v) := by
  have hw0 : (0 : ℝ) ≤ (zeroWeightChi232 (ρ : ℂ) : ℝ) := by positivity
  have h1 : (zeroWeightChi232 (ρ : ℂ) : ℝ) * ‖canonicalFactorChi232 z ρ - 1‖ ≤
      (zeroWeightChi232 (ρ : ℂ) : ℝ) * v :=
    mul_le_mul_of_nonneg_left hxv hw0
  have h2 : Real.exp ((zeroWeightChi232 (ρ : ℂ) : ℝ) * ‖canonicalFactorChi232 z ρ - 1‖) ≤
      Real.exp ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v) := Real.exp_le_exp.mpr h1
  calc ‖weightedFactorChi232 z ρ - 1‖
      ≤ (zeroWeightChi232 (ρ : ℂ) : ℝ) * ‖canonicalFactorChi232 z ρ - 1‖ *
          Real.exp ((zeroWeightChi232 (ρ : ℂ) : ℝ) * ‖canonicalFactorChi232 z ρ - 1‖) :=
        norm_pow_sub_one_le _ _
    _ ≤ (zeroWeightChi232 (ρ : ℂ) : ℝ) * v *
          Real.exp ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = Real.exp ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v) *
          ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v) := by ring

/-- **Uniform convergence of the weighted product on a disc.** -/
theorem multipliableUniformlyOn_weightedFactorChi232_closedBall (hstrip : StripBoundL231)
    (z0 : ℂ) :
    MultipliableUniformlyOn
      (fun (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) (w : ℂ) => weightedFactorChi232 w ρ)
      (Metric.closedBall z0 1) := by
  set R : ℝ := ‖z0‖ + 1 with hR
  have hRpos : 0 < R := by
    rw [hR]
    positivity
  set v : {ρ : ℂ // NontrivialLZero232 ρ} → ℝ :=
    fun ρ => (5 / 2) * R ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 with hvdef
  have hv : ∀ ρ, 0 ≤ v ρ := fun ρ => by
    rw [hvdef]
    positivity
  have hc : Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
      (zeroWeightChi232 (ρ : ℂ) : ℝ) * v ρ := by
    have h := (summable_weightDivNormSqChi232 hstrip).mul_left ((5 / 2) * R ^ 2)
    exact h.congr fun ρ => by
      rw [hvdef]
      ring
  set S : ℝ := ∑' ρ : {ρ : ℂ // NontrivialLZero232 ρ},
    (zeroWeightChi232 (ρ : ℂ) : ℝ) * v ρ with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun ρ => mul_nonneg (by positivity) (hv ρ)
  have hmain : MultipliableUniformlyOn
      (fun (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) (w : ℂ) =>
        1 + (weightedFactorChi232 w ρ - 1))
      (Metric.closedBall z0 1) := by
    refine Summable.multipliableUniformlyOn_one_add
      (K := Metric.closedBall z0 1) (isCompact_closedBall z0 1)
      (u := fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} =>
        Real.exp S * ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v ρ)) ?_ ?_ ?_
    · exact hc.mul_left _
    · have hsmallR : ∀ᶠ ρ : {ρ : ℂ // NontrivialLZero232 ρ} in cofinite,
          ‖(ρ : ℂ)‖⁻¹ ≤ 1 / (2 * R) := by
        have hsq : ∀ᶠ ρ : {ρ : ℂ // NontrivialLZero232 ρ} in cofinite,
            ‖(ρ : ℂ)‖⁻¹ ^ 2 ≤ (1 / (2 * R)) ^ 2 :=
          (summable_zeroIndex232 hstrip).tendsto_cofinite_zero.eventually_le_const
            (u := (1 / (2 * R)) ^ 2) (by positivity)
        filter_upwards [hsq] with ρ hρ
        exact (sq_le_sq₀ (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).mp hρ
      filter_upwards [hsmallR] with ρ hρ w hw
      have hwR : ‖w‖ ≤ R := by
        have hzdist : dist w z0 ≤ 1 := by
          simpa [Metric.mem_closedBall] using hw
        have hznorm : ‖w - z0‖ ≤ 1 := by
          simpa [dist_eq_norm] using hzdist
        calc ‖w‖ = ‖z0 + (w - z0)‖ := by rw [show z0 + (w - z0) = w by ring]
          _ ≤ ‖z0‖ + ‖w - z0‖ := norm_add_le _ _
          _ ≤ ‖z0‖ + 1 := by linarith
          _ = R := hR
      have hwsmall : ‖w / (ρ : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_div, div_eq_mul_inv]
        calc ‖w‖ * ‖(ρ : ℂ)‖⁻¹ ≤ R * (1 / (2 * R)) :=
              mul_le_mul hwR hρ (inv_nonneg.mpr (norm_nonneg _)) hRpos.le
          _ = 1 / 2 := by field_simp
      have hxv : ‖canonicalFactorChi232 w ρ - 1‖ ≤ v ρ := by
        have h1 : ‖canonicalFactorChi232 w ρ - 1‖ ≤ (5 / 2) * ‖w / (ρ : ℂ)‖ ^ 2 := by
          have h := norm_one_sub_div_mul_exp_sub_one_le hwsmall
          have h2 : ‖w / (ρ : ℂ)‖ ^ 2 = ‖w‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 := by
            rw [norm_div, div_eq_mul_inv, mul_pow]
          rw [h2]
          show ‖(1 - w / (ρ : ℂ)) * Complex.exp (w / (ρ : ℂ)) - 1‖ ≤
            (5 / 2) * (‖w‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2)
          calc ‖(1 - w / (ρ : ℂ)) * Complex.exp (w / (ρ : ℂ)) - 1‖
              ≤ (5 / 2) * ‖w‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 := h
            _ = (5 / 2) * (‖w‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2) := by ring
        have h2 : (5 / 2) * ‖w / (ρ : ℂ)‖ ^ 2 ≤ v ρ := by
          rw [hvdef]
          have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg w]
          have hinv : ‖(ρ : ℂ)‖⁻¹ ^ 2 ≤ (1 / (2 * R)) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hρ 2
          have hwv : ‖w / (ρ : ℂ)‖ ^ 2 = ‖w‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 := by
            rw [norm_div, div_eq_mul_inv, mul_pow]
          rw [hwv]
          nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖(ρ : ℂ)‖⁻¹, hRpos]
        exact h1.trans h2
      have h3 : (zeroWeightChi232 (ρ : ℂ) : ℝ) * v ρ ≤ S := by
        have h := hc.sum_le_tsum ({ρ} : Finset {ρ : ℂ // NontrivialLZero232 ρ})
          (fun j _ => mul_nonneg (by positivity) (hv j))
        simpa using h
      have h4 : Real.exp ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v ρ) ≤ Real.exp S :=
        Real.exp_le_exp.mpr h3
      calc ‖weightedFactorChi232 w ρ - 1‖
          ≤ Real.exp ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v ρ) *
              ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v ρ) :=
            norm_weightedFactorChi232_sub_one_le (hv ρ) hxv
        _ ≤ Real.exp S * ((zeroWeightChi232 (ρ : ℂ) : ℝ) * v ρ) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
    · intro ρ
      unfold weightedFactorChi232 canonicalFactorChi232
      fun_prop
  exact (hmain.hasProdUniformlyOn.congr (by
    filter_upwards with s
    intro w _
    exact Finset.prod_congr rfl fun n _ => by ring)).multipliableUniformlyOn

/-- **Local uniform convergence of the weighted product on `ℂ`.** -/
theorem multipliableLocallyUniformlyOn_weightedFactorChi232 (hstrip : StripBoundL231) :
    MultipliableLocallyUniformlyOn
      (fun (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) (w : ℂ) => weightedFactorChi232 w ρ) Set.univ := by
  apply multipliableLocallyUniformlyOn_of_of_forall_exists_nhds
  intro z _
  refine ⟨Metric.closedBall z 1, ?_,
    multipliableUniformlyOn_weightedFactorChi232_closedBall hstrip z⟩
  rw [nhdsWithin_univ]
  exact Metric.closedBall_mem_nhds z zero_lt_one

/-- **The multiplicity-weighted canonical product over the strip zeros of `L₃` is
entire** (conditional on `StripBoundL231`), being the locally uniform limit of its
holomorphic finite partial products. -/
theorem differentiable_weightedProductChi232 (hstrip : StripBoundL231) :
    Differentiable ℂ weightedProductChi232 := by
  rw [← differentiableOn_univ]
  have hlim := (multipliableLocallyUniformlyOn_weightedFactorChi232 hstrip)
    |>.hasProdLocallyUniformlyOn
  refine hlim.differentiableOn ?_ isOpen_univ
  filter_upwards with s
  have hfinite : Differentiable ℂ
      (fun z => ∏ n ∈ s, weightedFactorChi232 z n) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
        have hstep : (fun z => ∏ n ∈ insert x t, weightedFactorChi232 z n) =
            fun z => weightedFactorChi232 z x * ∏ n ∈ t, weightedFactorChi232 z n := by
          funext z
          rw [Finset.prod_insert hx]
        rw [hstep]
        have hfac : Differentiable ℂ (fun z : ℂ => weightedFactorChi232 z x) := by
          unfold weightedFactorChi232 canonicalFactorChi232
          fun_prop
        exact hfac.mul ih
  exact hfinite.differentiableOn

/-! ## 3. Local factorization of the weighted product at a zero (Phase 192 §3 mirror) -/

/-- The weighted canonical product over all strip zeros different from `ρ₀`. -/
noncomputable def tailProduct233 (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) : ℂ :=
  ∏' ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀},
    weightedFactorChi232 z (ρ : {ρ : ℂ // NontrivialLZero232 ρ})

/-- The family of weighted factors with the factor at `ρ₀` replaced by `1`. -/
noncomputable def tailFactor233 (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ)
    (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ :=
  if ρ = ρ₀ then 1 else weightedFactorChi232 z ρ

theorem tailFactor233_self (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) :
    tailFactor233 ρ₀ z ρ₀ = 1 := by
  rw [tailFactor233, ite_eq_left rfl]

theorem tailFactor233_of_ne {ρ₀ ρ : {ρ : ℂ // NontrivialLZero232 ρ}} (h : ρ ≠ ρ₀) (z : ℂ) :
    tailFactor233 ρ₀ z ρ = weightedFactorChi232 z ρ := by
  rw [tailFactor233, ite_eq_right h]

theorem tailFactor233_eq_update (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) :
    tailFactor233 ρ₀ z = Function.update (fun ρ => weightedFactorChi232 z ρ) ρ₀ 1 := by
  funext ρ
  rw [tailFactor233, Function.update_apply]

theorem norm_tailFactor233_sub_one_le (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ)
    (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    ‖tailFactor233 ρ₀ z ρ - 1‖ ≤ ‖weightedFactorChi232 z ρ - 1‖ := by
  rw [tailFactor233]
  by_cases h : ρ = ρ₀
  · rw [ite_eq_left h]
    simp
  · rw [ite_eq_right h]

theorem summable_norm_tailFactor233_sub_one (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) :
    Summable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => ‖tailFactor233 ρ₀ z ρ - 1‖ :=
  (summable_norm_weightedFactorChi232_sub_one hstrip z).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun ρ => norm_tailFactor233_sub_one_le ρ₀ z ρ)

theorem multipliable_tailFactor233 (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) :
    Multipliable fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => tailFactor233 ρ₀ z ρ := by
  have h := multipliable_one_add_of_summable
    (f := fun ρ => tailFactor233 ρ₀ z ρ - 1)
    (summable_norm_tailFactor233_sub_one hstrip ρ₀ z)
  simpa [add_sub_cancel] using h

/-- **Splitting off the factor at `ρ₀`:** `P = factor(ρ₀) · ∏_{ρ ≠ ρ₀} factor(ρ)`. -/
theorem weightedProductChi232_eq_weightedFactor_mul_tailFactor (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) :
    weightedProductChi232 z = weightedFactorChi232 z ρ₀ * ∏' ρ, tailFactor233 ρ₀ z ρ := by
  have hf : Multipliable
      (Function.update (fun ρ => weightedFactorChi232 z ρ) ρ₀ 1) := by
    rw [← tailFactor233_eq_update]
    exact multipliable_tailFactor233 hstrip ρ₀ z
  have h := Multipliable.tprod_eq_mul_tprod_ite'
    (f := fun ρ => weightedFactorChi232 z ρ) ρ₀ hf
  simpa [tailFactor233, weightedProductChi232_eq_tprod] using h

/-- The tail `ite`-family product equals the product over `{ρ // ρ ≠ ρ₀}`. -/
theorem tprod_tailFactor233_eq_tailProduct (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) :
    (∏' ρ : {ρ : ℂ // NontrivialLZero232 ρ}, tailFactor233 ρ₀ z ρ) = tailProduct233 ρ₀ z := by
  calc (∏' ρ : {ρ : ℂ // NontrivialLZero232 ρ}, tailFactor233 ρ₀ z ρ)
      = ∏' ρ : {ρ : ℂ // NontrivialLZero232 ρ},
          ({ρ₀}ᶜ : Set {ρ : ℂ // NontrivialLZero232 ρ}).mulIndicator
            (fun ρ => weightedFactorChi232 z ρ) ρ := by
        apply tprod_congr
        intro ρ
        rw [Set.mulIndicator_apply, tailFactor233]
        by_cases h : ρ = ρ₀
        · rw [ite_eq_left h, ite_eq_right (by simp [h])]
        · rw [ite_eq_right h, ite_eq_left (by simp [h])]
    _ = ∏' ρ : ({ρ₀}ᶜ : Set {ρ : ℂ // NontrivialLZero232 ρ}), weightedFactorChi232 z ρ :=
        (_root_.tprod_subtype _ _).symm
    _ = tailProduct233 ρ₀ z := tprod_congr_subtype _ (fun ρ => by simp)

theorem weightedProductChi232_eq_weightedFactor_mul_tailProduct (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) :
    weightedProductChi232 z = weightedFactorChi232 z ρ₀ * tailProduct233 ρ₀ z := by
  rw [weightedProductChi232_eq_weightedFactor_mul_tailFactor hstrip,
    tprod_tailFactor233_eq_tailProduct]

/-- **The factor at `ρ₀` in normal form:**
`((1 - z/ρ₀) e^{z/ρ₀})^w = (z - ρ₀)^w · (-(1/ρ₀) e^{z/ρ₀})^w`. -/
theorem weightedFactorChi232_eq_pow_mul (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) :
    weightedFactorChi232 z ρ₀ =
      (z - (ρ₀ : ℂ)) ^ zeroWeightChi232 (ρ₀ : ℂ) *
        (-(1 / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ))) ^ zeroWeightChi232 (ρ₀ : ℂ) := by
  have hρ : (ρ₀ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ₀
  unfold weightedFactorChi232 canonicalFactorChi232
  rw [show (1 - z / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ)) =
      (z - (ρ₀ : ℂ)) * (-(1 / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ))) by
    field_simp
    ring]
  rw [mul_pow]

/-- The unit factor `U` in the local factorization `P = (z - ρ₀)^w · U`. -/
noncomputable def localUnit233 (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) : ℂ :=
  (-(1 / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ))) ^ zeroWeightChi232 (ρ₀ : ℂ) *
    tailProduct233 ρ₀ z

/-- **Local factorization of the weighted product at `ρ₀`:**
`P = (z - ρ₀)^(weight ρ₀) · U` with `U` the explicit unit above. -/
theorem weightedProductChi232_eq_pow_mul_localUnit (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z : ℂ) :
    weightedProductChi232 z =
      (z - (ρ₀ : ℂ)) ^ zeroWeightChi232 (ρ₀ : ℂ) * localUnit233 ρ₀ z := by
  rw [weightedProductChi232_eq_weightedFactor_mul_tailProduct hstrip,
    weightedFactorChi232_eq_pow_mul]
  unfold localUnit233
  ring

/-- The tail product is nonzero at `ρ₀`: all its factors are nonzero there. -/
theorem tailProduct233_ne_zero (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) : tailProduct233 ρ₀ (ρ₀ : ℂ) ≠ 0 := by
  have hf : ∀ ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀},
      1 + (weightedFactorChi232 (ρ₀ : ℂ)
        (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) - 1) ≠ 0 := by
    intro ρ
    have hne : (ρ₀ : ℂ) ≠ ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) := by
      intro h
      exact ρ.2 (Subtype.ext h.symm)
    simpa using weightedFactorChi232_ne_zero hne
  have hsum : Summable fun ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀} =>
      ‖weightedFactorChi232 (ρ₀ : ℂ) (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) - 1‖ :=
    (summable_norm_weightedFactorChi232_sub_one hstrip (ρ₀ : ℂ)).comp_injective
      Subtype.coe_injective
  have h := tprod_one_add_ne_zero_of_summable hf hsum
  simpa [tailProduct233, add_sub_cancel] using h

theorem localUnit233_ne_zero (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) : localUnit233 ρ₀ (ρ₀ : ℂ) ≠ 0 := by
  unfold localUnit233
  refine mul_ne_zero (pow_ne_zero _ ?_) (tailProduct233_ne_zero hstrip ρ₀)
  have hρ : (ρ₀ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ₀
  exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hρ)) (Complex.exp_ne_zero _)

/-- **Uniform convergence of the tail family on a disc** (same estimates as the
full weighted product, restricted to `{ρ // ρ ≠ ρ₀}`). -/
theorem multipliableUniformlyOn_tailProduct233_closedBall (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) (z0 : ℂ) :
    MultipliableUniformlyOn
      (fun (ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀}) (w : ℂ) =>
        weightedFactorChi232 w (ρ : {ρ : ℂ // NontrivialLZero232 ρ}))
      (Metric.closedBall z0 1) := by
  set R : ℝ := ‖z0‖ + 1 with hR
  have hRpos : 0 < R := by
    rw [hR]
    positivity
  set v : {ρ : ℂ // NontrivialLZero232 ρ} → ℝ :=
    fun ρ => (5 / 2) * R ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 with hvdef
  have hv : ∀ ρ, 0 ≤ v ρ := fun ρ => by
    rw [hvdef]
    positivity
  have hc : Summable fun ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀} =>
      (zeroWeightChi232 ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) : ℝ) *
        v (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) := by
    have h := (summable_weightDivNormSqChi232 hstrip).comp_injective
      (Subtype.coe_injective (p := fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => ρ ≠ ρ₀))
    refine (h.mul_left ((5 / 2) * R ^ 2)).congr fun ρ => ?_
    change (5 / 2) * R ^ 2 *
      ((zeroWeightChi232 ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) : ℝ) /
        ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖ ^ 2) =
      (zeroWeightChi232 ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) : ℝ) *
        v (ρ : {ρ : ℂ // NontrivialLZero232 ρ})
    rw [hvdef]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  set S : ℝ := ∑' ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀},
    (zeroWeightChi232 ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) : ℝ) *
      v (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun ρ => mul_nonneg (by positivity) (hv _)
  have hmain : MultipliableUniformlyOn
      (fun (ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀}) (w : ℂ) =>
        1 + (weightedFactorChi232 w (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) - 1))
      (Metric.closedBall z0 1) := by
    refine Summable.multipliableUniformlyOn_one_add
      (K := Metric.closedBall z0 1) (isCompact_closedBall z0 1)
      (u := fun ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀} =>
        Real.exp S * ((zeroWeightChi232 ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) : ℝ) *
          v (ρ : {ρ : ℂ // NontrivialLZero232 ρ}))) ?_ ?_ ?_
    · exact hc.mul_left _
    · have hsmallR : ∀ᶠ ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀} in cofinite,
          ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖⁻¹ ≤ 1 / (2 * R) := by
        have hsq : ∀ᶠ ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀} in cofinite,
            ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖⁻¹ ^ 2 ≤ (1 / (2 * R)) ^ 2 :=
          ((summable_zeroIndex232 hstrip).comp_injective
            (Subtype.coe_injective (p := fun ρ : {ρ : ℂ // NontrivialLZero232 ρ} => ρ ≠ ρ₀))
            ).tendsto_cofinite_zero
            |>.eventually_le_const (u := (1 / (2 * R)) ^ 2) (by positivity)
        filter_upwards [hsq] with ρ hρ
        exact (sq_le_sq₀ (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).mp hρ
      filter_upwards [hsmallR] with ρ hρ w hw
      have hwR : ‖w‖ ≤ R := by
        have hzdist : dist w z0 ≤ 1 := by
          simpa [Metric.mem_closedBall] using hw
        have hznorm : ‖w - z0‖ ≤ 1 := by
          simpa [dist_eq_norm] using hzdist
        calc ‖w‖ = ‖z0 + (w - z0)‖ := by rw [show z0 + (w - z0) = w by ring]
          _ ≤ ‖z0‖ + ‖w - z0‖ := norm_add_le _ _
          _ ≤ ‖z0‖ + 1 := by linarith
          _ = R := hR
      have hwsmall : ‖w / ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_div, div_eq_mul_inv]
        calc ‖w‖ * ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖⁻¹ ≤ R * (1 / (2 * R)) :=
              mul_le_mul hwR hρ (inv_nonneg.mpr (norm_nonneg _)) hRpos.le
          _ = 1 / 2 := by field_simp
      have hxv : ‖canonicalFactorChi232 w (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) - 1‖ ≤
          v (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) := by
        have h1 : ‖canonicalFactorChi232 w (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) - 1‖ ≤
            (5 / 2) * ‖w / ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖ ^ 2 := by
          have h := norm_one_sub_div_mul_exp_sub_one_le hwsmall
          have h2 : ‖w / ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖ ^ 2 =
              ‖w‖ ^ 2 * ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖⁻¹ ^ 2 := by
            rw [norm_div, div_eq_mul_inv, mul_pow]
          rw [h2]
          show ‖(1 - w / ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)) *
              Complex.exp (w / ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)) - 1‖ ≤
            (5 / 2) * (‖w‖ ^ 2 * ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖⁻¹ ^ 2)
          calc ‖(1 - w / ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)) *
                Complex.exp (w / ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)) - 1‖
              ≤ (5 / 2) * ‖w‖ ^ 2 * ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖⁻¹ ^ 2 := h
            _ = (5 / 2) * (‖w‖ ^ 2 * ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖⁻¹ ^ 2) := by
                ring
        have h2 : (5 / 2) * ‖w / ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖ ^ 2 ≤
            v (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) := by
          rw [hvdef]
          have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg w]
          have hinv : ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖⁻¹ ^ 2 ≤ (1 / (2 * R)) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hρ 2
          have hwv : ‖w / ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖ ^ 2 =
              ‖w‖ ^ 2 * ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖⁻¹ ^ 2 := by
            rw [norm_div, div_eq_mul_inv, mul_pow]
          rw [hwv]
          nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ)‖⁻¹,
            hRpos]
        exact h1.trans h2
      have h3 : (zeroWeightChi232 ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) : ℝ) *
          v (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) ≤ S := by
        have h := hc.sum_le_tsum
          ({ρ} : Finset {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀})
          (fun j _ => mul_nonneg (by positivity) (hv _))
        simpa using h
      have h4 : Real.exp ((zeroWeightChi232 ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) : ℝ) *
          v (ρ : {ρ : ℂ // NontrivialLZero232 ρ})) ≤ Real.exp S :=
        Real.exp_le_exp.mpr h3
      calc ‖weightedFactorChi232 w (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) - 1‖
          ≤ Real.exp ((zeroWeightChi232 ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) : ℝ) *
              v (ρ : {ρ : ℂ // NontrivialLZero232 ρ})) *
              ((zeroWeightChi232 ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) : ℝ) *
                v (ρ : {ρ : ℂ // NontrivialLZero232 ρ})) :=
            norm_weightedFactorChi232_sub_one_le (hv _) hxv
        _ ≤ Real.exp S * ((zeroWeightChi232 ((ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ℂ) : ℝ) *
              v (ρ : {ρ : ℂ // NontrivialLZero232 ρ})) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
    · intro ρ
      unfold weightedFactorChi232 canonicalFactorChi232
      fun_prop
  exact (hmain.hasProdUniformlyOn.congr (by
    filter_upwards with s
    intro w _
    exact Finset.prod_congr rfl fun n _ => by ring)).multipliableUniformlyOn

theorem multipliableLocallyUniformlyOn_tailProduct233 (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    MultipliableLocallyUniformlyOn
      (fun (ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀}) (w : ℂ) =>
        weightedFactorChi232 w (ρ : {ρ : ℂ // NontrivialLZero232 ρ})) Set.univ := by
  apply multipliableLocallyUniformlyOn_of_of_forall_exists_nhds
  intro z _
  refine ⟨Metric.closedBall z 1, ?_,
    multipliableUniformlyOn_tailProduct233_closedBall hstrip ρ₀ z⟩
  rw [nhdsWithin_univ]
  exact Metric.closedBall_mem_nhds z zero_lt_one

/-- **The tail product is entire**, being the locally uniform limit of its holomorphic
finite partial products. -/
theorem differentiable_tailProduct233 (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) : Differentiable ℂ (tailProduct233 ρ₀) := by
  rw [← differentiableOn_univ]
  have hlim := (multipliableLocallyUniformlyOn_tailProduct233 hstrip ρ₀).hasProdLocallyUniformlyOn
  have hdiff : DifferentiableOn ℂ
      (fun z => ∏' ρ : {ρ : {ρ : ℂ // NontrivialLZero232 ρ} // ρ ≠ ρ₀},
        weightedFactorChi232 z (ρ : {ρ : ℂ // NontrivialLZero232 ρ})) Set.univ := by
    refine hlim.differentiableOn ?_ isOpen_univ
    filter_upwards with s
    have hfinite : Differentiable ℂ
        (fun z => ∏ n ∈ s,
          weightedFactorChi232 z (n : {ρ : ℂ // NontrivialLZero232 ρ})) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x t hx ih =>
          have hstep : (fun z => ∏ n ∈ insert x t,
              weightedFactorChi232 z (n : {ρ : ℂ // NontrivialLZero232 ρ})) =
              fun z => weightedFactorChi232 z (x : {ρ : ℂ // NontrivialLZero232 ρ}) *
                ∏ n ∈ t, weightedFactorChi232 z (n : {ρ : ℂ // NontrivialLZero232 ρ}) := by
            funext z
            rw [Finset.prod_insert hx]
          rw [hstep]
          exact (by
            unfold weightedFactorChi232 canonicalFactorChi232
            fun_prop : Differentiable ℂ
              (fun z : ℂ => weightedFactorChi232 z (x : {ρ : ℂ // NontrivialLZero232 ρ}))).mul ih
    exact hfinite.differentiableOn
  exact hdiff

theorem analyticAt_localUnit233 (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    AnalyticAt ℂ (localUnit233 ρ₀) (ρ₀ : ℂ) := by
  unfold localUnit233
  refine AnalyticAt.mul (by fun_prop) ?_
  exact ((differentiable_tailProduct233 hstrip ρ₀).differentiableOn.analyticOn isOpen_univ)
    |>.analyticAt (Filter.univ_mem)

/-- **The order of the weighted product at `ρ₀` is `weight ρ₀`.** -/
theorem analyticOrderAt_weightedProductChi232 (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    analyticOrderAt weightedProductChi232 (ρ₀ : ℂ) = zeroWeightChi232 (ρ₀ : ℂ) := by
  have hfun : weightedProductChi232 =
      (fun z : ℂ => (z - (ρ₀ : ℂ)) ^ zeroWeightChi232 (ρ₀ : ℂ)) * localUnit233 ρ₀ := by
    funext z
    exact weightedProductChi232_eq_pow_mul_localUnit hstrip ρ₀ z
  rw [hfun, analyticOrderAt_mul (by fun_prop) (analyticAt_localUnit233 hstrip ρ₀)]
  have h1 : analyticOrderAt
      (fun z : ℂ => (z - (ρ₀ : ℂ)) ^ zeroWeightChi232 (ρ₀ : ℂ)) (ρ₀ : ℂ) =
      (zeroWeightChi232 (ρ₀ : ℂ) : ℕ∞) :=
    analyticOrderAt_centeredMonomial (z₀ := (ρ₀ : ℂ)) (n := zeroWeightChi232 (ρ₀ : ℂ))
  have h2 : analyticOrderAt (localUnit233 ρ₀) (ρ₀ : ℂ) = 0 :=
    (analyticAt_localUnit233 hstrip ρ₀).analyticOrderAt_eq_zero.mpr
      (localUnit233_ne_zero hstrip ρ₀)
  rw [h1, h2, add_zero]

/-- **The meromorphic order of the weighted product at `ρ₀` is `weight ρ₀`.** -/
theorem meromorphicOrderAt_weightedProductChi232 (hstrip : StripBoundL231)
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    meromorphicOrderAt weightedProductChi232 (ρ₀ : ℂ) =
      (zeroWeightChi232 (ρ₀ : ℂ) : WithTop ℤ) := by
  have han : AnalyticAt ℂ weightedProductChi232 (ρ₀ : ℂ) :=
    ((differentiable_weightedProductChi232 hstrip).differentiableOn.analyticOn isOpen_univ)
      |>.analyticAt (Filter.univ_mem)
  rw [han.meromorphicOrderAt_eq, analyticOrderAt_weightedProductChi232 hstrip]
  exact ENat.map_natCast Nat.cast _

/-- **The meromorphic order of `Ξχ` at a strip zero is its weight** (the weight is by
definition the analytic order). -/
theorem meromorphicOrderAt_XiChi231_eq_zeroWeight
    (ρ₀ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    meromorphicOrderAt XiChi231 (ρ₀ : ℂ) = (zeroWeightChi232 (ρ₀ : ℂ) : WithTop ℤ) := by
  have han : AnalyticAt ℂ XiChi231 (ρ₀ : ℂ) := differentiable_XiChi231.analyticAt _
  have hord : analyticOrderAt XiChi231 (ρ₀ : ℂ) = (zeroWeightChi232 (ρ₀ : ℂ) : ℕ∞) := by
    rw [← Nat.cast_analyticOrderNatAt (analyticOrderAt_XiChi231_ne_top232 (ρ₀ : ℂ))]
    rfl
  rw [han.meromorphicOrderAt_eq, hord]
  exact ENat.map_natCast Nat.cast _

/-! ## 4. The quotient `Ξχ / P_w` extends to an entire zero-free function
(Phase 192 §4 mirror) -/

/-- Isolation of a zero of `Ξχ` from the rest of its zero set. -/
theorem exists_isOpen_zeroSet_XiChi231 (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    ∃ V : Set ℂ, IsOpen V ∧ V ∩ {z : ℂ | XiChi231 z = 0} = {(ρ : ℂ)} := by
  have hρmem : (ρ : ℂ) ∈ XiChi231 ⁻¹' {0} :=
    (XiChi231_eq_zero_iff_nontrivialLZero232 _).mpr ρ.2
  obtain ⟨u, hu_open, hu⟩ :=
    (isDiscrete_iff_forall_mem_exists_isOpen.mp
      XiChi231_zeroSet_isClosed_and_isDiscrete232.2) (ρ : ℂ) hρmem
  refine ⟨u, hu_open, ?_⟩
  ext z
  constructor
  · rintro ⟨hzu, hz0⟩
    have hzsing : z ∈ ({(ρ : ℂ)} : Set ℂ) := by
      rw [← hu]
      exact ⟨hzu, hz0⟩
    simpa using hzsing
  · rintro rfl
    have hρu : (ρ : ℂ) ∈ u := by
      have h : (ρ : ℂ) ∈ ({(ρ : ℂ)} : Set ℂ) := rfl
      rw [← hu] at h
      exact h.1
    exact ⟨hρu, hρmem⟩

/-- **Isolation of a strip zero from the zero set of the weighted product.** -/
theorem exists_isOpen_zeroSet_weightedProductChi232 (hstrip : StripBoundL231)
    (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    ∃ V : Set ℂ, IsOpen V ∧ (ρ : ℂ) ∈ V ∧
      ∀ z ∈ V, weightedProductChi232 z = 0 → z = (ρ : ℂ) := by
  obtain ⟨V, hVopen, hV⟩ := exists_isOpen_zeroSet_XiChi231 ρ
  refine ⟨V, hVopen, ?_, ?_⟩
  · have h : (ρ : ℂ) ∈ ({(ρ : ℂ)} : Set ℂ) := rfl
    rw [← hV] at h
    exact h.1
  · intro z hzV hzP
    obtain ⟨ρ', rfl⟩ := (weightedProductChi232_eq_zero_iff_exists hstrip z).mp hzP
    have hΞ : XiChi231 (ρ' : ℂ) = 0 := (XiChi231_eq_zero_iff_nontrivialLZero232 _).mpr ρ'.2
    have hz : (ρ' : ℂ) ∈ ({(ρ : ℂ)} : Set ℂ) := by
      rw [← hV]
      exact ⟨hzV, hΞ⟩
    simpa using hz

/-- The raw quotient `Ξχ/P_w` (junk value `0` at the zeros of `P_w`). -/
noncomputable def quotientRaw233 (z : ℂ) : ℂ :=
  XiChi231 z / weightedProductChi232 z

/-- The quotient `Ξχ/P_w`, extended across the zeros of `P_w` by its limit there. -/
noncomputable def quotient233 (z : ℂ) : ℂ :=
  if _h : weightedProductChi232 z = 0 then limUnder (𝓝[≠] z) quotientRaw233
  else quotientRaw233 z

theorem quotient233_of_ne {z : ℂ} (hz : weightedProductChi232 z ≠ 0) :
    quotient233 z = XiChi231 z / weightedProductChi232 z := by
  rw [quotient233, dite_eq_right hz]
  rfl

theorem quotient233_of_zero {z : ℂ} (hz : weightedProductChi232 z = 0) :
    quotient233 z = limUnder (𝓝[≠] z) quotientRaw233 := by
  rw [quotient233, dite_eq_left hz]

/-- **The raw quotient has a finite nonzero limit at every strip zero**: near `ρ`,
`Ξχ = (z-ρ)^w·A` and `P_w = (z-ρ)^w·U` with `A`, `U` analytic and nonzero at `ρ`. -/
theorem exists_tendsto_quotientRaw233 (hstrip : StripBoundL231)
    (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto quotientRaw233 (𝓝[≠] (ρ : ℂ)) (𝓝 L) := by
  have hneΞ : meromorphicOrderAt XiChi231 (ρ : ℂ) ≠ ⊤ := by
    rw [meromorphicOrderAt_XiChi231_eq_zeroWeight ρ]
    exact WithTop.coe_ne_top
  obtain ⟨A, hAan, hAne, hAfac⟩ :=
    (meromorphicOrderAt_ne_top_iff
      (differentiable_XiChi231.analyticAt (ρ : ℂ)).meromorphicAt).mp hneΞ
  have hun : (meromorphicOrderAt XiChi231 (ρ : ℂ)).untop₀ = (zeroWeightChi232 (ρ : ℂ) : ℤ) := by
    rw [meromorphicOrderAt_XiChi231_eq_zeroWeight ρ]
    exact WithTop.untop₀_coe _
  rw [hun] at hAfac
  refine ⟨A ρ / localUnit233 ρ (ρ : ℂ), ?_, ?_⟩
  · exact div_ne_zero hAne (localUnit233_ne_zero hstrip ρ)
  · have hlim : Tendsto (fun z : ℂ => A z / localUnit233 ρ z) (𝓝[≠] (ρ : ℂ))
        (𝓝 (A ρ / localUnit233 ρ (ρ : ℂ))) :=
      ((hAan.continuousAt.div (analyticAt_localUnit233 hstrip ρ).continuousAt
        (localUnit233_ne_zero hstrip ρ))).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [hAfac,
      eventually_nhdsWithin_of_eventually_nhds
        ((analyticAt_localUnit233 hstrip ρ).continuousAt.eventually_ne
          (localUnit233_ne_zero hstrip ρ)),
      self_mem_nhdsWithin] with z hz hUz hzρ
    rw [quotientRaw233]
    have hP : weightedProductChi232 z =
        (z - (ρ : ℂ)) ^ zeroWeightChi232 (ρ : ℂ) * localUnit233 ρ z :=
      weightedProductChi232_eq_pow_mul_localUnit hstrip ρ z
    rw [hz, hP, ← zpow_natCast]
    simp only [smul_eq_mul]
    exact (mul_div_mul_left _ _ (zpow_ne_zero _ (sub_ne_zero.mpr hzρ))).symm

/-- The `limUnder` value of the raw quotient at a strip zero is nonzero. -/
theorem limUnder_quotientRaw233_ne_zero (hstrip : StripBoundL231)
    (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    limUnder (𝓝[≠] (ρ : ℂ)) quotientRaw233 ≠ 0 := by
  obtain ⟨L, hLne, hL⟩ := exists_tendsto_quotientRaw233 hstrip ρ
  rwa [hL.limUnder_eq]

/-- **Continuity of the extended quotient at a strip zero.** -/
theorem continuousAt_quotient233 (hstrip : StripBoundL231)
    (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) : ContinuousAt quotient233 (ρ : ℂ) := by
  obtain ⟨L, hLne, hL⟩ := exists_tendsto_quotientRaw233 hstrip ρ
  have hlim : limUnder (𝓝[≠] (ρ : ℂ)) quotientRaw233 = L := hL.limUnder_eq
  have hcont : ContinuousAt
      (Function.update quotientRaw233 (ρ : ℂ) (limUnder (𝓝[≠] (ρ : ℂ)) quotientRaw233))
      (ρ : ℂ) := by
    rw [continuousAt_update_same, hlim]
    exact hL
  refine hcont.congr ?_
  obtain ⟨V, hVopen, hρV, hV⟩ := exists_isOpen_zeroSet_weightedProductChi232 hstrip ρ
  filter_upwards [IsOpen.mem_nhds hVopen hρV] with z hzV
  by_cases hzρ : z = (ρ : ℂ)
  · subst hzρ
    rw [Function.update_self, quotient233,
      dite_eq_left ((weightedProductChi232_eq_zero_iff_exists hstrip _).mpr ⟨ρ, rfl⟩)]
  · rw [Function.update_of_ne hzρ, quotient233, dite_eq_right]
    exact fun h => hzρ (hV z hzV h)

/-- Off the zeros of `P_w`, the extended quotient agrees locally with the raw
quotient and is differentiable. -/
theorem differentiableAt_quotient233_of_ne (hstrip : StripBoundL231) {z : ℂ}
    (hz : weightedProductChi232 z ≠ 0) : DifferentiableAt ℂ quotient233 z := by
  have hev : quotient233 =ᶠ[𝓝 z] quotientRaw233 := by
    filter_upwards
      [((differentiable_weightedProductChi232 hstrip z).continuousAt).eventually_ne hz]
      with w hw
    rw [quotient233, dite_eq_right hw]
  exact ((differentiable_XiChi231 z).div (differentiable_weightedProductChi232 hstrip z) hz)
    |>.congr_of_eventuallyEq hev

/-- **The extended quotient is differentiable at every strip zero:** it is continuous
there and differentiable on a punctured neighbourhood. -/
theorem differentiableAt_quotient233 (hstrip : StripBoundL231)
    (ρ : {ρ : ℂ // NontrivialLZero232 ρ}) :
    DifferentiableAt ℂ quotient233 (ρ : ℂ) := by
  have hcont : ContinuousAt quotient233 (ρ : ℂ) := continuousAt_quotient233 hstrip ρ
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ?_ hcont).differentiableAt
  obtain ⟨V, hVopen, hρV, hV⟩ := exists_isOpen_zeroSet_weightedProductChi232 hstrip ρ
  have hVev : ∀ᶠ z in 𝓝[≠] (ρ : ℂ), z ∈ V :=
    eventually_nhdsWithin_of_eventually_nhds (IsOpen.mem_nhds hVopen hρV)
  have hraw : ∀ᶠ z in 𝓝[≠] (ρ : ℂ), DifferentiableAt ℂ quotientRaw233 z := by
    filter_upwards [hVev, self_mem_nhdsWithin] with z hzV hzρ
    have hP : weightedProductChi232 z ≠ 0 := fun h => hzρ (hV z hzV h)
    exact (differentiable_XiChi231 z).div (differentiable_weightedProductChi232 hstrip z) hP
  filter_upwards [hraw, hVev, self_mem_nhdsWithin] with z hzd hzV hzρ
  exact hzd.congr_of_eventuallyEq (by
    have hP : weightedProductChi232 z ≠ 0 := fun h => hzρ (hV z hzV h)
    filter_upwards
      [((differentiable_weightedProductChi232 hstrip z).continuousAt).eventually_ne hP]
      with w hw
    rw [quotient233, dite_eq_right hw])

/-- **The extended quotient is entire** (conditional on `StripBoundL231`). -/
theorem differentiable_quotient233 (hstrip : StripBoundL231) :
    Differentiable ℂ quotient233 := by
  intro z
  by_cases hz : weightedProductChi232 z = 0
  · obtain ⟨ρ, rfl⟩ := (weightedProductChi232_eq_zero_iff_exists hstrip z).mp hz
    exact differentiableAt_quotient233 hstrip ρ
  · exact differentiableAt_quotient233_of_ne hstrip hz

/-- **The extended quotient is zero-free** (conditional on `StripBoundL231`). -/
theorem quotient233_ne_zero (hstrip : StripBoundL231) (z : ℂ) : quotient233 z ≠ 0 := by
  by_cases hz : weightedProductChi232 z = 0
  · obtain ⟨ρ, rfl⟩ := (weightedProductChi232_eq_zero_iff_exists hstrip z).mp hz
    rw [quotient233,
      dite_eq_left ((weightedProductChi232_eq_zero_iff_exists hstrip _).mpr ⟨ρ, rfl⟩)]
    exact limUnder_quotientRaw233_ne_zero hstrip ρ
  · rw [quotient233, dite_eq_right hz]
    refine div_ne_zero ?_ hz
    intro h
    exact hz (weightedProductChi232_eq_zero_iff_exists hstrip z |>.mpr
      ⟨⟨z, (XiChi231_eq_zero_iff_nontrivialLZero232 z).mp h⟩, rfl⟩)

/-- **The quotient times the weighted product is `Ξχ`.** -/
theorem quotient233_mul_weightedProductChi232 (hstrip : StripBoundL231) (z : ℂ) :
    quotient233 z * weightedProductChi232 z = XiChi231 z := by
  by_cases hz : weightedProductChi232 z = 0
  · have hΞ : XiChi231 z = 0 := by
      obtain ⟨ρ, rfl⟩ := (weightedProductChi232_eq_zero_iff_exists hstrip z).mp hz
      exact (XiChi231_eq_zero_iff_nontrivialLZero232 _).mpr ρ.2
    rw [hΞ, hz, mul_zero]
  · rw [quotient233, dite_eq_right hz]
    exact div_mul_cancel₀ _ hz

/-- **Entire-log factorisation of `Ξχ`** (Phase 192 mirror, conditional on
`StripBoundL231`): `Ξχ = exp(g) · P_w` for some entire `g`. -/
theorem exists_exp_mul_weightedProductChi232_of_strip232 (hstrip : StripBoundL231) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z : ℂ, XiChi231 z = Complex.exp (g z) * weightedProductChi232 z := by
  obtain ⟨g, hg, hge⟩ :=
    exists_entire_exp_eq_of_zeroFree (differentiable_quotient233 hstrip)
      (quotient233_ne_zero hstrip)
  refine ⟨g, hg, fun z => ?_⟩
  rw [hge z]
  exact (quotient233_mul_weightedProductChi232 hstrip z).symm

/-- **The named prop `XiChiEntireLogFactorization232` of Phase 232, proved**
(conditional on the Phase 231 strip bound `StripBoundL231`). -/
theorem xiChiEntireLogFactorization232_of_strip232 (hstrip : StripBoundL231) :
    XiChiEntireLogFactorization232 :=
  exists_exp_mul_weightedProductChi232_of_strip232 hstrip

/-! ## 5. Brick for the affine step: growth of `Ξχ` on circles around the origin
(Phase 194 §1 mirror)

The sphere bound `exists_XiChi231_bound_on_sphere232` is centred at `2`; a point with
`‖z‖ = r` lies in the ball of radius `r + 3` around `2`, so the maximum modulus
principle transfers the bound to the circle `‖z‖ = r`. -/

/-- **Circle growth of `Ξχ`** (conditional on `StripBoundL231`): `Ξχ` is bounded by
`exp (A + B (r+7) log (r+7))` on the circle `‖z‖ = r` for `r ≥ 3`. -/
theorem exists_XiChi231_bound_on_circle233 (hstrip : StripBoundL231) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧ ∀ r : ℝ, 3 ≤ r → ∀ z : ℂ, ‖z‖ = r →
      ‖XiChi231 z‖ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)) := by
  obtain ⟨A, B, hA, hB, hsphere⟩ := exists_XiChi231_bound_on_sphere232 hstrip
  refine ⟨A, B, hA, hB, fun r hr z hz => ?_⟩
  have hRpos : (0 : ℝ) < r + 3 := by linarith
  have hfrontier : ∀ u ∈ frontier (Metric.ball (2 : ℂ) (r + 3)),
      ‖XiChi231 u‖ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)) := by
    intro u hu
    rw [frontier_ball (2 : ℂ) hRpos.ne'] at hu
    have hu' : ‖u - 2‖ = r + 3 := by simpa [Metric.mem_sphere] using hu
    have h := hsphere (r + 3) (by linarith) u hu'
    rwa [show r + 3 + 4 = r + 7 by ring] at h
  have hzball : z ∈ Metric.ball (2 : ℂ) (r + 3) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h := norm_sub_le z 2
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2, hz] at h
    linarith
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (f := XiChi231)
    Metric.isBounded_ball differentiable_XiChi231.diffContOnCl hfrontier (subset_closure hzball)

end

end ProofGen.Erdos479
