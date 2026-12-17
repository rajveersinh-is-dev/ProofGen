module

public import ProofGen.Erdos479.Phase191WeightedProduct
public import ProofGen.Erdos479.Phase190EntireLog

/-!
# Wall 1 (Phase 192): `Ξ = e^g · P_w`

The Hadamard factorization of the entire extension `Ξ = riemannXi181` of `ξ` into an
exponential factor times the multiplicity-weighted canonical product `P_w =
riemannProductWeighted191` over the nontrivial zeros of `ζ`.

## Strategy

1. The zeros of `Ξ` are exactly the nontrivial zeros of `ζ` (and they form a discrete
   set), so the zeros of `P_w` (Phase 191) are exactly the zeros of `Ξ`.
2. At a nontrivial zero `ρ₀`, the weighted product factors as
   `P_w z = (z - ρ₀)^(weight ρ₀) · U(z)` with `U` analytic and `U ρ₀ ≠ 0`: split off the
   factor at `ρ₀` and use that the tail product is analytic and nonzero at `ρ₀`.
   The order of `Ξ` at `ρ₀` is `weight ρ₀` by definition of the weight (Phase 191).
3. Hence the quotient `Ξ / P_w` extends across each zero (same order in numerator and
   denominator) to an entire zero-free function `H`, and `Ξ = H · P_w`.
4. `H = exp ∘ g` for entire `g` (`exists_entire_exp_eq_of_zeroFree`, Phase 190).

Everything here is unconditional.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Filter Finset
open scoped Topology

noncomputable section

/-! ## 1. The zero set of `Ξ` -/

/-- The entire extension `Ξ` of `ξ` takes the value `1/2` at `0` (classical `ξ(0) = 1/2`). -/
theorem riemannXi181_zero : riemannXi181 0 = 1 / 2 := by
  unfold riemannXi181
  norm_num

/-- The entire extension `Ξ` of `ξ` takes the value `1/2` at `1` (classical `ξ(1) = 1/2`). -/
theorem riemannXi181_one : riemannXi181 1 = 1 / 2 := by
  unfold riemannXi181
  norm_num

/-- `xi180` does not vanish in the half-plane `Re z ≥ 1` away from `z = 1`.
Indeed `xi180 z = ((z(z-1))/2)·Γ_ℝ z·ζ z` there, and all three factors are nonzero. -/
theorem xi180_ne_zero_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) (hz1 : z ≠ 1) : xi180 z ≠ 0 := by
  intro hz0
  have h0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  have hΓ : Complex.Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re hz
  rw [xi180, completedRiemannZeta_eq_Gammaℝ_mul_riemannZeta h0 hΓ] at hz0
  have hpoly : ((z * (z - 1)) / 2) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero h0 ?_) (by norm_num)
    exact sub_ne_zero.mpr hz1
  have hne : ((z * (z - 1)) / 2) * Complex.Gammaℝ z * riemannZeta z ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpoly hΓ) hζ
  apply hne
  rw [mul_assoc]
  exact hz0

/-- **The zeros of `Ξ` are exactly the nontrivial zeros of `ζ`.** -/
theorem riemannXi181_eq_zero_iff_nontrivialZero189 (z : ℂ) :
    riemannXi181 z = 0 ↔ NontrivialZero189 z := by
  constructor
  · intro hz
    have h0 : z ≠ 0 := by
      intro h
      rw [h, riemannXi181_zero] at hz
      norm_num at hz
    have h1 : z ≠ 1 := by
      intro h
      rw [h, riemannXi181_one] at hz
      norm_num at hz
    have hz' : xi180 z = 0 := by
      rwa [riemannXi181_eq_xi180_of_ne h0 h1] at hz
    rcases lt_or_ge z.re 1 with hlt | hge
    · rcases le_or_gt z.re 0 with hle | hpos
      · -- symmetry: `xi180 z = xi180 (1-z)` and `Re (1-z) ≥ 1`
        have h1z0 : (1 - z) ≠ 0 := by
          intro h
          apply h1
          linear_combination -h
        have h1z1 : (1 - z) ≠ 1 := by
          intro h
          apply h0
          linear_combination -h
        have hre : (1 : ℝ) ≤ (1 - z).re := by
          rw [Complex.sub_re, Complex.one_re]
          linarith
        have hz'' : xi180 (1 - z) = 0 := by
          rw [xi180_one_sub]
          exact hz'
        exact absurd hz'' (xi180_ne_zero_of_one_le_re hre h1z1)
      · exact ⟨hpos, hlt, (riemannXi181_zero_iff hpos hlt).mp hz⟩
    · exact absurd hz' (xi180_ne_zero_of_one_le_re hge h1)
  · rintro ⟨h1, h2, hζ⟩
    exact (riemannXi181_zero_iff h1 h2).mpr hζ

/-- **The zero set of `Ξ` is discrete:** at every nontrivial zero `ρ` there is an open
neighbourhood meeting the zero set of `Ξ` only in `ρ`. -/
theorem exists_isOpen_zeroSet_riemannXi181 (ρ : Zero191) :
    ∃ V : Set ℂ, IsOpen V ∧ V ∩ {z : ℂ | riemannXi181 z = 0} = {(ρ : ℂ)} := by
  have hρmem : (ρ : ℂ) ∈ riemannZetaZeros := by
    rw [mem_riemannZetaZeros]
    exact ρ.2.2.2
  obtain ⟨u, hu_open, hu⟩ :=
    (isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_riemannZetaZeros) (ρ : ℂ) hρmem
  refine ⟨u, hu_open, ?_⟩
  ext z
  constructor
  · rintro ⟨hzu, hz0⟩
    obtain ⟨-, -, hζ⟩ := (riemannXi181_eq_zero_iff_nontrivialZero189 z).mp hz0
    have hzmem : z ∈ riemannZetaZeros := by
      rwa [mem_riemannZetaZeros]
    have hzsing : z ∈ ({(ρ : ℂ)} : Set ℂ) := by
      rw [← hu]
      exact ⟨hzu, hzmem⟩
    simpa using hzsing
  · rintro rfl
    have hρu : (ρ : ℂ) ∈ u := by
      have h : (ρ : ℂ) ∈ ({(ρ : ℂ)} : Set ℂ) := rfl
      rw [← hu] at h
      exact h.1
    exact ⟨hρu, (riemannXi181_eq_zero_iff_nontrivialZero189 _).mpr ρ.2⟩

/-! ## 2. The order of `Ξ` at a nontrivial zero is the weight -/

/-- **The meromorphic order of `Ξ` at a nontrivial zero `ρ` is its multiplicity weight**
`weight190 ρ` (by definition of the weight as the divisor of `Ξ`, Phase 191). -/
theorem meromorphicOrderAt_riemannXi181_eq_weight190 (ρ : Zero191) :
    meromorphicOrderAt riemannXi181 (ρ : ℂ) = (weight190 ρ : WithTop ℤ) := by
  have hne : meromorphicOrderAt riemannXi181 (ρ : ℂ) ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (differentiable_riemannXi181.analyticAt _).meromorphicAt]
    obtain ⟨V, hVopen, hV⟩ := exists_isOpen_zeroSet_riemannXi181 ρ
    have hρV : (ρ : ℂ) ∈ V := by
      have h : (ρ : ℂ) ∈ ({(ρ : ℂ)} : Set ℂ) := rfl
      rw [← hV] at h
      exact h.1
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (IsOpen.mem_nhds hVopen hρV)]
      with z hz hzV hz0
    have hmem : z ∈ V ∩ {z : ℂ | riemannXi181 z = 0} := ⟨hzV, hz0⟩
    rw [hV] at hmem
    exact hz (by simpa using hmem)
  have hdiv := weight190_cast_eq_divisor ρ
  rw [MeromorphicOn.divisor_apply
    (fun z _ => (differentiable_riemannXi181.analyticAt z).meromorphicAt)
    (Set.mem_univ _)] at hdiv
  have hun : (meromorphicOrderAt riemannXi181 (ρ : ℂ)).untop₀ = (weight190 ρ : ℤ) :=
    hdiv.symm
  rw [← WithTop.coe_untop₀_of_ne_top hne, hun]
  norm_num

/-! ## 3. Local factorization of the weighted product at a zero -/

/-- The weighted canonical product over all nontrivial zeros different from `ρ₀`. -/
noncomputable def tailProduct192 (ρ₀ : Zero191) (z : ℂ) : ℂ :=
  ∏' ρ : {ρ : Zero191 // ρ ≠ ρ₀}, weightedFactor191 z ρ

/-- The family of weighted factors with the factor at `ρ₀` replaced by `1`. -/
noncomputable def tailFactor192 (ρ₀ : Zero191) (z : ℂ) (ρ : Zero191) : ℂ :=
  if ρ = ρ₀ then 1 else weightedFactor191 z ρ

theorem tailFactor192_self (ρ₀ : Zero191) (z : ℂ) : tailFactor192 ρ₀ z ρ₀ = 1 := by
  rw [tailFactor192, ite_eq_left rfl]

theorem tailFactor192_of_ne {ρ₀ ρ : Zero191} (h : ρ ≠ ρ₀) (z : ℂ) :
    tailFactor192 ρ₀ z ρ = weightedFactor191 z ρ := by
  rw [tailFactor192, ite_eq_right h]

theorem tailFactor192_eq_update (ρ₀ : Zero191) (z : ℂ) :
    tailFactor192 ρ₀ z = Function.update (fun ρ => weightedFactor191 z ρ) ρ₀ 1 := by
  funext ρ
  rw [tailFactor192, Function.update_apply]

theorem norm_tailFactor192_sub_one_le (ρ₀ : Zero191) (z : ℂ) (ρ : Zero191) :
    ‖tailFactor192 ρ₀ z ρ - 1‖ ≤ ‖weightedFactor191 z ρ - 1‖ := by
  rw [tailFactor192]
  by_cases h : ρ = ρ₀
  · rw [ite_eq_left h]
    simp
  · rw [ite_eq_right h]

theorem summable_norm_tailFactor192_sub_one (ρ₀ : Zero191) (z : ℂ) :
    Summable fun ρ : Zero191 => ‖tailFactor192 ρ₀ z ρ - 1‖ :=
  (summable_norm_weightedFactor191_sub_one z).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun ρ => norm_tailFactor192_sub_one_le ρ₀ z ρ)

theorem multipliable_tailFactor192 (ρ₀ : Zero191) (z : ℂ) :
    Multipliable fun ρ => tailFactor192 ρ₀ z ρ := by
  have h := multipliable_one_add_of_summable
    (f := fun ρ => tailFactor192 ρ₀ z ρ - 1) (summable_norm_tailFactor192_sub_one ρ₀ z)
  simpa [add_sub_cancel] using h

/-- **Splitting off the factor at `ρ₀`:** `P_w = factor(ρ₀) · ∏_{ρ ≠ ρ₀} factor(ρ)`. -/
theorem riemannProductWeighted191_eq_weightedFactor_mul_tailFactor (ρ₀ : Zero191) (z : ℂ) :
    riemannProductWeighted191 z = weightedFactor191 z ρ₀ * ∏' ρ, tailFactor192 ρ₀ z ρ := by
  have hf : Multipliable (Function.update (fun ρ => weightedFactor191 z ρ) ρ₀ 1) := by
    rw [← tailFactor192_eq_update]
    exact multipliable_tailFactor192 ρ₀ z
  have h := Multipliable.tprod_eq_mul_tprod_ite'
    (f := fun ρ => weightedFactor191 z ρ) ρ₀ hf
  simpa [tailFactor192, riemannProductWeighted191] using h

/-- The tail product over `{ρ // ρ ≠ ρ₀}` equals the `ite`-family product over all zeros. -/
theorem tprod_tailFactor192_eq_tailProduct (ρ₀ : Zero191) (z : ℂ) :
    (∏' ρ : Zero191, tailFactor192 ρ₀ z ρ) = tailProduct192 ρ₀ z := by
  calc (∏' ρ : Zero191, tailFactor192 ρ₀ z ρ)
      = ∏' ρ : Zero191,
          ({ρ₀}ᶜ : Set Zero191).mulIndicator (fun ρ => weightedFactor191 z ρ) ρ := by
        apply tprod_congr
        intro ρ
        rw [Set.mulIndicator_apply, tailFactor192]
        by_cases h : ρ = ρ₀
        · rw [ite_eq_left h, ite_eq_right (by simp [h])]
        · rw [ite_eq_right h, ite_eq_left (by simp [h])]
    _ = ∏' ρ : ({ρ₀}ᶜ : Set Zero191), weightedFactor191 z ρ :=
        (_root_.tprod_subtype _ _).symm
    _ = tailProduct192 ρ₀ z := tprod_congr_subtype _ (fun ρ => by simp)

theorem riemannProductWeighted191_eq_weightedFactor_mul_tailProduct (ρ₀ : Zero191) (z : ℂ) :
    riemannProductWeighted191 z = weightedFactor191 z ρ₀ * tailProduct192 ρ₀ z := by
  rw [riemannProductWeighted191_eq_weightedFactor_mul_tailFactor,
    tprod_tailFactor192_eq_tailProduct]

/-- **The factor at `ρ₀` in normal form:** `((1 - z/ρ₀) e^{z/ρ₀})^w = (z - ρ₀)^w · c^w`. -/
theorem weightedFactor191_eq_pow_mul (ρ₀ : Zero191) (z : ℂ) :
    weightedFactor191 z ρ₀ =
      (z - (ρ₀ : ℂ)) ^ weight190 ρ₀ *
        (-(1 / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ))) ^ weight190 ρ₀ := by
  have hρ : (ρ₀ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ₀
  unfold weightedFactor191 canonicalFactor191
  rw [show (1 - z / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ)) =
      (z - (ρ₀ : ℂ)) * (-(1 / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ))) by
    field_simp
    ring]
  rw [mul_pow]

/-- The unit factor `U` in the local factorization `P_w = (z - ρ₀)^w · U`. -/
noncomputable def localUnit192 (ρ₀ : Zero191) (z : ℂ) : ℂ :=
  (-(1 / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ))) ^ weight190 ρ₀ * tailProduct192 ρ₀ z

/-- **Local factorization of the weighted product at `ρ₀`:**
`P_w = (z - ρ₀)^(weight ρ₀) · U` with `U` analytic and nonzero at `ρ₀`. -/
theorem riemannProductWeighted191_eq_pow_mul_localUnit (ρ₀ : Zero191) (z : ℂ) :
    riemannProductWeighted191 z =
      (z - (ρ₀ : ℂ)) ^ weight190 ρ₀ * localUnit192 ρ₀ z := by
  rw [riemannProductWeighted191_eq_weightedFactor_mul_tailProduct, weightedFactor191_eq_pow_mul]
  unfold localUnit192
  ring

/-- The tail product is nonzero at `ρ₀`: all its factors are nonzero there. -/
theorem tailProduct192_ne_zero (ρ₀ : Zero191) : tailProduct192 ρ₀ (ρ₀ : ℂ) ≠ 0 := by
  have hf : ∀ ρ : {ρ : Zero191 // ρ ≠ ρ₀},
      1 + (weightedFactor191 (ρ₀ : ℂ) (ρ : Zero191) - 1) ≠ 0 := by
    intro ρ
    have hne : (ρ₀ : ℂ) ≠ (((ρ : Zero191)) : ℂ) := by
      intro h
      exact ρ.2 (Subtype.ext h.symm)
    simpa using weightedFactor191_ne_zero hne
  have hsum : Summable fun ρ : {ρ : Zero191 // ρ ≠ ρ₀} =>
      ‖weightedFactor191 (ρ₀ : ℂ) (ρ : Zero191) - 1‖ :=
    (summable_norm_weightedFactor191_sub_one (ρ₀ : ℂ)).comp_injective Subtype.coe_injective
  have h := tprod_one_add_ne_zero_of_summable hf hsum
  simpa [tailProduct192, add_sub_cancel] using h

theorem localUnit192_ne_zero (ρ₀ : Zero191) : localUnit192 ρ₀ (ρ₀ : ℂ) ≠ 0 := by
  unfold localUnit192
  refine mul_ne_zero (pow_ne_zero _ ?_) (tailProduct192_ne_zero ρ₀)
  have hρ : (ρ₀ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ₀
  exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hρ)) (Complex.exp_ne_zero _)

set_option maxHeartbeats 1000000 in
/-- **Uniform convergence of the tail family on a disc** (same estimates as Phase 191). -/
theorem multipliableUniformlyOn_tailProduct192_closedBall (ρ₀ : Zero191) (z0 : ℂ) :
    MultipliableUniformlyOn (fun (ρ : {ρ : Zero191 // ρ ≠ ρ₀}) (w : ℂ) => weightedFactor191 w ρ)
      (Metric.closedBall z0 1) := by
  set R : ℝ := ‖z0‖ + 1 with hR
  have hRpos : 0 < R := by
    rw [hR]
    positivity
  set v : Zero191 → ℝ := fun ρ => (5 / 2) * R ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 with hvdef
  have hv : ∀ ρ, 0 ≤ v ρ := fun ρ => by
    rw [hvdef]
    positivity
  have hc : Summable fun ρ : {ρ : Zero191 // ρ ≠ ρ₀} =>
      (weight190 (ρ : Zero191) : ℝ) * v (ρ : Zero191) := by
    refine ((summable_weightDivNormSq.comp_injective Subtype.coe_injective).mul_left
      ((5 / 2) * R ^ 2)).congr fun ρ => ?_
    simp only [Function.comp_apply, hvdef]
    rw [div_eq_mul_inv, inv_pow]
    ring
  set S : ℝ := ∑' ρ : {ρ : Zero191 // ρ ≠ ρ₀},
    (weight190 (ρ : Zero191) : ℝ) * v (ρ : Zero191) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun ρ => mul_nonneg (by positivity) (hv _)
  have hmain : MultipliableUniformlyOn
      (fun (ρ : {ρ : Zero191 // ρ ≠ ρ₀}) (w : ℂ) => 1 + (weightedFactor191 w ρ - 1))
      (Metric.closedBall z0 1) := by
    refine Summable.multipliableUniformlyOn_one_add
      (K := Metric.closedBall z0 1) (isCompact_closedBall z0 1)
      (f := fun (ρ : {ρ : Zero191 // ρ ≠ ρ₀}) (w : ℂ) => weightedFactor191 w ρ - 1)
      (u := fun (ρ : {ρ : Zero191 // ρ ≠ ρ₀}) =>
        Real.exp S * ((weight190 (ρ : Zero191) : ℝ) * v (ρ : Zero191)))
      (hc.mul_left (Real.exp S)) ?_ ?_
    · have hsmallR : ∀ᶠ ρ : {ρ : Zero191 // ρ ≠ ρ₀} in cofinite,
          ‖((ρ : Zero191) : ℂ)‖⁻¹ ≤ 1 / (2 * R) := by
        have hsq : ∀ᶠ ρ : {ρ : Zero191 // ρ ≠ ρ₀} in cofinite,
            ‖((ρ : Zero191) : ℂ)‖⁻¹ ^ 2 ≤ (1 / (2 * R)) ^ 2 :=
          (summable_invNormSq191.comp_injective Subtype.coe_injective).tendsto_cofinite_zero.eventually_le_const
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
      have hwsmall : ‖w / (((ρ : Zero191)) : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_div, div_eq_mul_inv]
        calc ‖w‖ * ‖(((ρ : Zero191)) : ℂ)‖⁻¹ ≤ R * (1 / (2 * R)) :=
              mul_le_mul hwR hρ (inv_nonneg.mpr (norm_nonneg _)) hRpos.le
          _ = 1 / 2 := by field_simp
      have hxv : ‖canonicalFactor191 w ρ - 1‖ ≤ v (ρ : Zero191) := by
        have h1 : ‖canonicalFactor191 w ρ - 1‖ ≤
            (5 / 2) * ‖w / (((ρ : Zero191)) : ℂ)‖ ^ 2 := by
          have h := norm_one_sub_div_mul_exp_sub_one_le hwsmall
          have h2 : ‖w / (((ρ : Zero191)) : ℂ)‖ ^ 2 =
              ‖w‖ ^ 2 * ‖(((ρ : Zero191)) : ℂ)‖⁻¹ ^ 2 := by
            rw [norm_div, div_eq_mul_inv, mul_pow]
          rw [h2]
          show ‖(1 - w / (((ρ : Zero191)) : ℂ)) * Complex.exp (w / (((ρ : Zero191)) : ℂ)) - 1‖ ≤
            (5 / 2) * (‖w‖ ^ 2 * ‖(((ρ : Zero191)) : ℂ)‖⁻¹ ^ 2)
          calc ‖(1 - w / (((ρ : Zero191)) : ℂ)) * Complex.exp (w / (((ρ : Zero191)) : ℂ)) - 1‖
              ≤ (5 / 2) * ‖w‖ ^ 2 * ‖(((ρ : Zero191)) : ℂ)‖⁻¹ ^ 2 := h
            _ = (5 / 2) * (‖w‖ ^ 2 * ‖(((ρ : Zero191)) : ℂ)‖⁻¹ ^ 2) := by ring
        have h2 : (5 / 2) * ‖w / (((ρ : Zero191)) : ℂ)‖ ^ 2 ≤ v (ρ : Zero191) := by
          rw [hvdef]
          have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg w]
          have hinv : ‖(((ρ : Zero191)) : ℂ)‖⁻¹ ^ 2 ≤ (1 / (2 * R)) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hρ 2
          have hwv : ‖w / (((ρ : Zero191)) : ℂ)‖ ^ 2 =
              ‖w‖ ^ 2 * ‖(((ρ : Zero191)) : ℂ)‖⁻¹ ^ 2 := by
            rw [norm_div, div_eq_mul_inv, mul_pow]
          rw [hwv]
          nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖(((ρ : Zero191)) : ℂ)‖⁻¹, hRpos]
        exact h1.trans h2
      have h3 : (weight190 (ρ : Zero191) : ℝ) * v (ρ : Zero191) ≤ S := by
        have h := hc.sum_le_tsum ({ρ} : Finset {ρ : Zero191 // ρ ≠ ρ₀})
          (fun j _ => mul_nonneg (by positivity) (hv _))
        simpa using h
      have h4 : Real.exp ((weight190 (ρ : Zero191) : ℝ) * v (ρ : Zero191)) ≤ Real.exp S :=
        Real.exp_le_exp.mpr h3
      calc ‖weightedFactor191 w ρ - 1‖
          ≤ Real.exp ((weight190 (ρ : Zero191) : ℝ) * v (ρ : Zero191)) *
              ((weight190 (ρ : Zero191) : ℝ) * v (ρ : Zero191)) :=
            norm_weightedFactor191_sub_one_le (hv _) hxv
        _ ≤ Real.exp S * ((weight190 (ρ : Zero191) : ℝ) * v (ρ : Zero191)) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
    · intro ρ
      exact ((by
        unfold weightedFactor191 canonicalFactor191
        fun_prop : Continuous fun w : ℂ => weightedFactor191 w (ρ : Zero191))).continuousOn.sub
        continuousOn_const
  simpa [add_sub_cancel] using hmain

theorem multipliableLocallyUniformlyOn_tailProduct192 (ρ₀ : Zero191) :
    MultipliableLocallyUniformlyOn
      (fun (ρ : {ρ : Zero191 // ρ ≠ ρ₀}) (w : ℂ) => weightedFactor191 w ρ) Set.univ := by
  apply multipliableLocallyUniformlyOn_of_of_forall_exists_nhds
  intro z _
  refine ⟨Metric.closedBall z 1, ?_, multipliableUniformlyOn_tailProduct192_closedBall ρ₀ z⟩
  rw [nhdsWithin_univ]
  exact Metric.closedBall_mem_nhds z zero_lt_one

/-- **The tail product is entire**, being the locally uniform limit of its holomorphic
finite partial products. -/
theorem differentiable_tailProduct192 (ρ₀ : Zero191) : Differentiable ℂ (tailProduct192 ρ₀) := by
  rw [← differentiableOn_univ]
  have hlim := (multipliableLocallyUniformlyOn_tailProduct192 ρ₀).hasProdLocallyUniformlyOn
  have hdiff : DifferentiableOn ℂ
      (fun z => ∏' ρ : {ρ : Zero191 // ρ ≠ ρ₀}, weightedFactor191 z ρ) Set.univ := by
    refine hlim.differentiableOn ?_ isOpen_univ
    filter_upwards with s
    have hfinite : Differentiable ℂ
        (fun z => ∏ n ∈ s, weightedFactor191 z (n : Zero191)) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x t hx ih =>
          have hstep : (fun z => ∏ n ∈ insert x t, weightedFactor191 z (n : Zero191)) =
              fun z => weightedFactor191 z (x : Zero191) *
                ∏ n ∈ t, weightedFactor191 z (n : Zero191) := by
            funext z
            rw [Finset.prod_insert hx]
          rw [hstep]
          exact Differentiable.mul (by
            unfold weightedFactor191 canonicalFactor191
            fun_prop) ih
    exact hfinite.differentiableOn
  exact hdiff

theorem analyticAt_localUnit192 (ρ₀ : Zero191) :
    AnalyticAt ℂ (localUnit192 ρ₀) (ρ₀ : ℂ) := by
  unfold localUnit192
  refine AnalyticAt.mul (by fun_prop) ?_
  exact ((differentiable_tailProduct192 ρ₀).differentiableOn.analyticOn isOpen_univ).analyticAt
    (Filter.univ_mem)

/-- **The order of the weighted product at `ρ₀` is `weight ρ₀`.** -/
theorem analyticOrderAt_riemannProductWeighted191 (ρ₀ : Zero191) :
    analyticOrderAt riemannProductWeighted191 (ρ₀ : ℂ) = weight190 ρ₀ := by
  have hfun : riemannProductWeighted191 =
      (fun z : ℂ => (z - (ρ₀ : ℂ)) ^ weight190 ρ₀) * localUnit192 ρ₀ := by
    funext z
    exact riemannProductWeighted191_eq_pow_mul_localUnit ρ₀ z
  rw [hfun]
  rw [analyticOrderAt_mul (by fun_prop) (analyticAt_localUnit192 ρ₀)]
  have h1 : analyticOrderAt (fun z : ℂ => (z - (ρ₀ : ℂ)) ^ weight190 ρ₀) (ρ₀ : ℂ) =
      (weight190 ρ₀ : ℕ∞) :=
    analyticOrderAt_centeredMonomial (z₀ := (ρ₀ : ℂ)) (n := weight190 ρ₀)
  have h2 : analyticOrderAt (localUnit192 ρ₀) (ρ₀ : ℂ) = 0 :=
    (analyticAt_localUnit192 ρ₀).analyticOrderAt_eq_zero.mpr (localUnit192_ne_zero ρ₀)
  rw [h1, h2, add_zero]

/-- **The meromorphic order of the weighted product at `ρ₀` is `weight ρ₀`.** -/
theorem meromorphicOrderAt_riemannProductWeighted191 (ρ₀ : Zero191) :
    meromorphicOrderAt riemannProductWeighted191 (ρ₀ : ℂ) = (weight190 ρ₀ : WithTop ℤ) := by
  have han : AnalyticAt ℂ riemannProductWeighted191 (ρ₀ : ℂ) :=
    ((differentiable_riemannProductWeighted191).differentiableOn.analyticOn isOpen_univ).analyticAt
      (Filter.univ_mem)
  rw [han.meromorphicOrderAt_eq, analyticOrderAt_riemannProductWeighted191]
  simp

/-! ## 4. The quotient `Ξ / P_w` extends to an entire zero-free function -/

/-- The raw quotient `Ξ/P_w` (junk value `0` at the zeros of `P_w`). -/
noncomputable def quotientRaw192 (z : ℂ) : ℂ :=
  riemannXi181 z / riemannProductWeighted191 z

/-- The quotient `Ξ/P_w`, extended across the zeros of `P_w` by its limit there. -/
noncomputable def quotient192 (z : ℂ) : ℂ :=
  if _h : riemannProductWeighted191 z = 0 then limUnder (𝓝[≠] z) quotientRaw192
  else quotientRaw192 z

theorem quotient192_of_ne {z : ℂ} (hz : riemannProductWeighted191 z ≠ 0) :
    quotient192 z = riemannXi181 z / riemannProductWeighted191 z := by
  rw [quotient192, dite_eq_right hz]
  rfl

theorem quotient192_of_zero {z : ℂ} (hz : riemannProductWeighted191 z = 0) :
    quotient192 z = limUnder (𝓝[≠] z) quotientRaw192 := by
  rw [quotient192, dite_eq_left hz]

/-- **The raw quotient has a finite nonzero limit at every nontrivial zero**: near `ρ`,
`Ξ = (z-ρ)^w·A` and `P_w = (z-ρ)^w·U` with `A`, `U` analytic and nonzero at `ρ`, so the
quotient tends to `A ρ / U ρ ≠ 0`. -/
theorem exists_tendsto_quotientRaw192 (ρ : Zero191) :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto quotientRaw192 (𝓝[≠] (ρ : ℂ)) (𝓝 L) := by
  have hneΞ : meromorphicOrderAt riemannXi181 (ρ : ℂ) ≠ ⊤ := by
    rw [meromorphicOrderAt_riemannXi181_eq_weight190 ρ]
    exact WithTop.coe_ne_top
  obtain ⟨A, hAan, hAne, hAfac⟩ :=
    (meromorphicOrderAt_ne_top_iff
      (differentiable_riemannXi181.analyticAt ρ).meromorphicAt).mp hneΞ
  have hun : (meromorphicOrderAt riemannXi181 (ρ : ℂ)).untop₀ = (weight190 ρ : ℤ) := by
    rw [meromorphicOrderAt_riemannXi181_eq_weight190 ρ]
    exact WithTop.untop₀_coe _
  rw [hun] at hAfac
  refine ⟨A ρ / localUnit192 ρ (ρ : ℂ), ?_, ?_⟩
  · exact div_ne_zero hAne (localUnit192_ne_zero ρ)
  · have hlim : Tendsto (fun z : ℂ => A z / localUnit192 ρ z) (𝓝[≠] (ρ : ℂ))
        (𝓝 (A ρ / localUnit192 ρ (ρ : ℂ))) :=
      ((hAan.continuousAt.div (analyticAt_localUnit192 ρ).continuousAt
        (localUnit192_ne_zero ρ))).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [hAfac,
      eventually_nhdsWithin_of_eventually_nhds
        ((analyticAt_localUnit192 ρ).continuousAt.eventually_ne (localUnit192_ne_zero ρ)),
      self_mem_nhdsWithin] with z hz hUz hzρ
    rw [quotientRaw192]
    have hP : riemannProductWeighted191 z =
        (z - (ρ : ℂ)) ^ weight190 ρ * localUnit192 ρ z :=
      riemannProductWeighted191_eq_pow_mul_localUnit ρ z
    rw [hz, hP, ← zpow_natCast]
    simp only [smul_eq_mul]
    exact (mul_div_mul_left _ _ (zpow_ne_zero _ (sub_ne_zero.mpr hzρ))).symm

/-- The `limUnder` value of the raw quotient at a nontrivial zero is nonzero. -/
theorem limUnder_quotientRaw192_ne_zero (ρ : Zero191) :
    limUnder (𝓝[≠] (ρ : ℂ)) quotientRaw192 ≠ 0 := by
  obtain ⟨L, hLne, hL⟩ := exists_tendsto_quotientRaw192 ρ
  rwa [hL.limUnder_eq]

/-- **Isolation of a nontrivial zero from the zero set of `P_w`:** there is an open
neighbourhood of `ρ` on which `P_w` vanishes only at `ρ`. -/
theorem exists_isOpen_zeroSet_riemannProductWeighted191 (ρ : Zero191) :
    ∃ V : Set ℂ, IsOpen V ∧ (ρ : ℂ) ∈ V ∧
      ∀ z ∈ V, riemannProductWeighted191 z = 0 → z = (ρ : ℂ) := by
  obtain ⟨V, hVopen, hV⟩ := exists_isOpen_zeroSet_riemannXi181 ρ
  refine ⟨V, hVopen, ?_, ?_⟩
  · have h : (ρ : ℂ) ∈ ({(ρ : ℂ)} : Set ℂ) := rfl
    rw [← hV] at h
    exact h.1
  · intro z hzV hzP
    obtain ⟨ρ', rfl⟩ := (riemannProductWeighted191_eq_zero_iff_exists z).mp hzP
    have hΞ : riemannXi181 (ρ' : ℂ) = 0 :=
      (riemannXi181_eq_zero_iff_nontrivialZero189 _).mpr ρ'.2
    have hz : (ρ' : ℂ) ∈ ({(ρ : ℂ)} : Set ℂ) := by
      rw [← hV]
      exact ⟨hzV, hΞ⟩
    simpa using hz

/-- **Continuity of the extended quotient at a nontrivial zero:** the quotient has a
finite limit there, so updating its value at the zero makes it continuous. -/
theorem continuousAt_quotient192 (ρ : Zero191) : ContinuousAt quotient192 (ρ : ℂ) := by
  obtain ⟨L, hLne, hL⟩ := exists_tendsto_quotientRaw192 ρ
  have hlim : limUnder (𝓝[≠] (ρ : ℂ)) quotientRaw192 = L := hL.limUnder_eq
  have hcont : ContinuousAt
      (Function.update quotientRaw192 (ρ : ℂ) (limUnder (𝓝[≠] (ρ : ℂ)) quotientRaw192))
      (ρ : ℂ) := by
    rw [continuousAt_update_same, hlim]
    exact hL
  refine hcont.congr ?_
  obtain ⟨V, hVopen, hρV, hV⟩ := exists_isOpen_zeroSet_riemannProductWeighted191 ρ
  filter_upwards [IsOpen.mem_nhds hVopen hρV] with z hzV
  by_cases hzρ : z = (ρ : ℂ)
  · subst hzρ
    rw [Function.update_self, quotient192,
      dite_eq_left ((riemannProductWeighted191_eq_zero_iff_exists _).mpr ⟨ρ, rfl⟩)]
  · rw [Function.update_of_ne hzρ, quotient192, dite_eq_right]
    exact fun h => hzρ (hV z hzV h)

/-- Off the zeros of `P_w`, the extended quotient agrees locally with the raw quotient
and is differentiable. -/
theorem differentiableAt_quotient192_of_ne {z : ℂ}
    (hz : riemannProductWeighted191 z ≠ 0) : DifferentiableAt ℂ quotient192 z := by
  have hev : quotient192 =ᶠ[𝓝 z] quotientRaw192 := by
    filter_upwards [((differentiable_riemannProductWeighted191 z).continuousAt).eventually_ne hz]
      with w hw
    rw [quotient192, dite_eq_right hw]
  exact ((differentiable_riemannXi181 z).div (differentiable_riemannProductWeighted191 z)
    hz).congr_of_eventuallyEq hev

/-- **The extended quotient is differentiable at every nontrivial zero:** it is
continuous there and differentiable on a punctured neighbourhood. -/
theorem differentiableAt_quotient192 (ρ : Zero191) : DifferentiableAt ℂ quotient192 (ρ : ℂ) := by
  have hcont : ContinuousAt quotient192 (ρ : ℂ) := continuousAt_quotient192 ρ
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ?_ hcont).differentiableAt
  obtain ⟨V, hVopen, hρV, hV⟩ := exists_isOpen_zeroSet_riemannProductWeighted191 ρ
  have hVev : ∀ᶠ z in 𝓝[≠] (ρ : ℂ), z ∈ V :=
    eventually_nhdsWithin_of_eventually_nhds (IsOpen.mem_nhds hVopen hρV)
  have hraw : ∀ᶠ z in 𝓝[≠] (ρ : ℂ), DifferentiableAt ℂ quotientRaw192 z := by
    filter_upwards [hVev, self_mem_nhdsWithin] with z hzV hzρ
    have hP : riemannProductWeighted191 z ≠ 0 := fun h => hzρ (hV z hzV h)
    exact (differentiable_riemannXi181 z).div (differentiable_riemannProductWeighted191 z) hP
  filter_upwards [hraw, hVev, self_mem_nhdsWithin] with z hzd hzV hzρ
  exact hzd.congr_of_eventuallyEq (by
    have hP : riemannProductWeighted191 z ≠ 0 := fun h => hzρ (hV z hzV h)
    filter_upwards [((differentiable_riemannProductWeighted191 z).continuousAt).eventually_ne hP]
      with w hw
    rw [quotient192, dite_eq_right hw])

/-- **The extended quotient is entire.** -/
theorem differentiable_quotient192 : Differentiable ℂ quotient192 := by
  intro z
  by_cases hz : riemannProductWeighted191 z = 0
  · obtain ⟨ρ, rfl⟩ := (riemannProductWeighted191_eq_zero_iff_exists z).mp hz
    exact differentiableAt_quotient192 ρ
  · exact differentiableAt_quotient192_of_ne hz

/-- **The extended quotient is zero-free.** -/
theorem quotient192_ne_zero (z : ℂ) : quotient192 z ≠ 0 := by
  by_cases hz : riemannProductWeighted191 z = 0
  · obtain ⟨ρ, rfl⟩ := (riemannProductWeighted191_eq_zero_iff_exists z).mp hz
    rw [quotient192, dite_eq_left (riemannProductWeighted191_eq_zero_iff_exists _ |>.mpr ⟨ρ, rfl⟩)]
    exact limUnder_quotientRaw192_ne_zero ρ
  · rw [quotient192, dite_eq_right hz]
    refine div_ne_zero ?_ hz
    intro h
    exact hz (riemannProductWeighted191_eq_zero_iff_exists z |>.mpr
      ⟨⟨z, (riemannXi181_eq_zero_iff_nontrivialZero189 z).mp h⟩, rfl⟩)

/-- **The quotient times the weighted product is `Ξ`.** -/
theorem quotient192_mul_riemannProductWeighted191 (z : ℂ) :
    quotient192 z * riemannProductWeighted191 z = riemannXi181 z := by
  by_cases hz : riemannProductWeighted191 z = 0
  · have hΞ : riemannXi181 z = 0 := by
      obtain ⟨ρ, rfl⟩ := (riemannProductWeighted191_eq_zero_iff_exists z).mp hz
      exact (riemannXi181_eq_zero_iff_nontrivialZero189 _).mpr ρ.2
    rw [hΞ, hz, mul_zero]
  · rw [quotient192, dite_eq_right hz]
    exact div_mul_cancel₀ _ hz

/-- **Hadamard factorization of `Ξ` (Wall 1, headline):**
`Ξ = e^g · P_w` with `g` entire, where `P_w` is the multiplicity-weighted canonical
product over the nontrivial zeros of `ζ` (Phase 191). -/
theorem exists_exp_mul_riemannProductWeighted192 :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z, riemannXi181 z = Complex.exp (g z) * riemannProductWeighted191 z := by
  obtain ⟨g, hg, hge⟩ :=
    exists_entire_exp_eq_of_zeroFree differentiable_quotient192 quotient192_ne_zero
  refine ⟨g, hg, fun z => ?_⟩
  rw [hge z]
  exact (quotient192_mul_riemannProductWeighted191 z).symm

end

end ProofGen.Erdos479
