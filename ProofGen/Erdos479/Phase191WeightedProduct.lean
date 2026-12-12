module

public import ProofGen.Erdos479.Phase190RiemannProduct
public import ProofGen.Erdos479.Phase181ZeroCount

/-!
# Wall 1 (Phase 191): the multiplicity-weighted canonical product

The Hadamard product over the nontrivial zeros of `ζ` must count each zero `ρ` with its
multiplicity `m(ρ)`, i.e. with the power `((1 - z/ρ) exp (z/ρ)) ^ m(ρ)`. This file

* defines the multiplicity weight `weight190 ρ` from the divisor of `ξ`;
* proves `Σ_ρ weight ρ / ‖ρ‖² < ∞` by the dyadic annulus argument of Phase 189, using the
  multiplicity-aware disc count `exists_sum_divisor_riemannXi181_le`;
* defines the weighted canonical product `riemannProductWeighted191` and proves it is
  multipliable for every `z`.

Everything here is unconditional.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Filter Finset
open scoped Topology

noncomputable section

/-! ## 1. The multiplicity weight of a nontrivial zero -/

/-- The nontrivial zeros of `ζ` as an index type (definitionally equal to `Zero190` of
Phase 190). -/
abbrev Zero191 : Type := {ρ : ℂ // NontrivialZero189 ρ}

/-- The multiplicity of a zero of `ξ`, read off the divisor of the entire extension
`riemannXi181` of `ξ`; it is `0` off the zero set. -/
noncomputable def zeroWeight191 (ρ : ℂ) : ℕ :=
  (MeromorphicOn.divisor riemannXi181 Set.univ ρ).toNat

/-- The multiplicity weight of a nontrivial zero of `ζ`. -/
noncomputable def weight190 (ρ : Zero191) : ℕ := zeroWeight191 (ρ : ℂ)

/-- The divisor of `ξ` at a point is its meromorphic order `untop₀`; since `ξ` is entire the
divisor is nonnegative, so the weight cast back to `ℤ` is that divisor. -/
theorem zeroWeight191_cast_eq_divisor (ρ : ℂ) :
    (zeroWeight191 ρ : ℤ) = MeromorphicOn.divisor riemannXi181 Set.univ ρ := by
  unfold zeroWeight191
  exact Int.toNat_of_nonneg
    (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (fun z _ => differentiable_riemannXi181.analyticAt z) ρ)

theorem weight190_cast_eq_divisor (ρ : Zero191) :
    (weight190 ρ : ℤ) = MeromorphicOn.divisor riemannXi181 Set.univ (ρ : ℂ) :=
  zeroWeight191_cast_eq_divisor (ρ : ℂ)

/-- The weight is the order of vanishing of `ζ` at `ρ` (order transfer, Phase 182). -/
theorem weight190_cast_eq_order (ρ : Zero191) :
    (weight190 ρ : ℤ) = (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ := by
  rw [weight190_cast_eq_divisor]
  rw [MeromorphicOn.divisor_apply
      (fun z _ => (differentiable_riemannXi181.analyticAt z).meromorphicAt)
      (Set.mem_univ _),
    meromorphicOrderAt_riemannXi181_eq_riemannZeta ρ.2.1 ρ.2.2.1]

/-- Every nontrivial zero has multiplicity at least one. -/
theorem one_le_weight190 (ρ : Zero191) : 1 ≤ weight190 ρ := by
  have h1 : (1 : ℤ) ≤ (weight190 ρ : ℤ) := by
    rw [weight190_cast_eq_order]
    exact one_le_untop₀_meromorphicOrderAt_riemannZeta ρ.2.2.2
  exact_mod_cast h1

/-! ## 2. Summability of `Σ weight ρ / ‖ρ‖²` -/

/-- The summand `weight ρ / ‖ρ‖²` of the multiplicity-weighted zero sum. -/
def weightSummand191 (ρ : ℂ) : ℝ := (zeroWeight191 ρ : ℝ) / ‖ρ‖ ^ 2

theorem weightSummand191_nonneg (ρ : ℂ) : 0 ≤ weightSummand191 ρ := by
  unfold weightSummand191
  positivity

/-- On the dyadic annulus `2^k ≤ |Im ρ|` the weighted summand is at most
`weight ρ · 4^{-k}` (since `‖ρ‖ ≥ |Im ρ|`). -/
theorem weightSummand191_le_of_le_im {k : ℕ} {ρ : ℂ} (h : (2 : ℝ) ^ k ≤ |ρ.im|) :
    weightSummand191 ρ ≤ (zeroWeight191 ρ : ℝ) * (1 / 4 : ℝ) ^ k := by
  have hw : (0 : ℝ) ≤ (zeroWeight191 ρ : ℝ) := by positivity
  have h1 : zeroSummand189 ρ ≤ (1 / 4 : ℝ) ^ k := zeroSummand189_le_of_le_im h
  calc weightSummand191 ρ = (zeroWeight191 ρ : ℝ) * zeroSummand189 ρ := by
        unfold weightSummand191 zeroSummand189
        ring
    _ ≤ (zeroWeight191 ρ : ℝ) * (1 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_left h1 hw

/-- The sum of the divisor of `ξ` over the disc `closedBall 2 R` (with multiplicity). -/
noncomputable def divisorSum191 (R : ℝ) : ℤ :=
  ∑ᶠ u, MeromorphicOn.divisor riemannXi181 (Metric.closedBall (2 : ℂ) R) u

/-- A finite set of zeros with `|Im| ≤ T` has total weight at most the divisor sum on the disc
`closedBall 2 (T+3)`: the divisor is nonnegative and dominates the weight at every zero. -/
theorem sum_zeroWeight_le_divisorSum191_int {T : ℝ} {U : Finset ℂ}
    (hU : ∀ z ∈ U, z ∈ zeroSet182 T) :
    ∑ z ∈ U, (zeroWeight191 z : ℤ) ≤ divisorSum191 (T + 3) := by
  have hXiAn : AnalyticOnNhd ℂ riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)) :=
    fun z _ => differentiable_riemannXi181.analyticAt z
  have hXiMero : MeromorphicOn riemannXi181 (Metric.closedBall (2 : ℂ) (T + 3)) :=
    hXiAn.meromorphicOn
  have hnonneg : 0 ≤ fun z => MeromorphicOn.divisor riemannXi181
      (Metric.closedBall (2 : ℂ) (T + 3)) z :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hXiAn
  have hsupp : (fun z => MeromorphicOn.divisor riemannXi181
      (Metric.closedBall (2 : ℂ) (T + 3)) z).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall _ _)
  have hmem : ∀ z ∈ U, z ∈ Metric.closedBall (2 : ℂ) (T + 3) := fun z hz =>
    zeroSet182_subset_closedBall T (hU z hz)
  have hdiv : ∀ z ∈ U, MeromorphicOn.divisor riemannXi181
      (Metric.closedBall (2 : ℂ) (T + 3)) z = (zeroWeight191 z : ℤ) := by
    intro z hz
    have hz0 : z ∈ zeroSet182 T := hU z hz
    rw [MeromorphicOn.divisor_apply hXiMero (hmem z hz),
      meromorphicOrderAt_riemannXi181_eq_riemannZeta hz0.1 hz0.2.1,
      ← weight190_cast_eq_order ⟨z, hz0.1, hz0.2.1, hz0.2.2.2⟩]
    rfl
  calc ∑ z ∈ U, (zeroWeight191 z : ℤ)
      = ∑ z ∈ U, MeromorphicOn.divisor riemannXi181
          (Metric.closedBall (2 : ℂ) (T + 3)) z :=
        Finset.sum_congr rfl fun z hz => (hdiv z hz).symm
    _ ≤ divisorSum191 (T + 3) := by
        unfold divisorSum191
        rw [finsum_eq_sum_of_support_subset _
          (s := hsupp.toFinset) (fun x hx => hsupp.mem_toFinset.mpr hx)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro z hz
          rw [hsupp.mem_toFinset, Function.mem_support, hdiv z hz]
          have h1 : 1 ≤ zeroWeight191 z := by
            have h := one_le_weight190 ⟨z, (hU z hz).1, (hU z hz).2.1, (hU z hz).2.2.2⟩
            simpa [weight190] using h
          omega
        · intro z _ _
          exact hnonneg z

/-- Real-valued form of `sum_zeroWeight_le_divisorSum191_int`. -/
theorem sum_zeroWeight_le_divisorSum191 {T : ℝ} {U : Finset ℂ}
    (hU : ∀ z ∈ U, z ∈ zeroSet182 T) :
    ∑ z ∈ U, (zeroWeight191 z : ℝ) ≤ (divisorSum191 (T + 3) : ℝ) := by
  have h := sum_zeroWeight_le_divisorSum191_int hU
  exact_mod_cast h

/-- The constant `C ≥ 0` in the multiplicity-aware disc count of Phase 181. -/
noncomputable def divisorCountConst191 : ℝ := (exists_sum_divisor_riemannXi181_le).choose

theorem divisorCountConst191_nonneg : 0 ≤ divisorCountConst191 :=
  (exists_sum_divisor_riemannXi181_le).choose_spec.1

/-- The Phase 181 disc count with the constant extracted. -/
theorem divisorSum191_le {R : ℝ} (hR : 3 ≤ R) :
    (divisorSum191 R : ℝ) ≤
      divisorCountConst191 * (2 * R + 4) * Real.log (2 * R + 4) := by
  unfold divisorSum191 divisorCountConst191
  exact (exists_sum_divisor_riemannXi181_le).choose_spec.2 R hR

/-- The constant of the dyadic weighted divisor bound. -/
def divisorWeightConst191 : ℝ :=
  14 * divisorCountConst191 * (Real.log 14 + Real.log 2)

theorem divisorWeightConst191_nonneg : 0 ≤ divisorWeightConst191 := by
  unfold divisorWeightConst191
  have h1 := divisorCountConst191_nonneg
  have h2 : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

/-- **Dyadic weighted divisor count:** the divisor sum on the disc of radius
`2^{k+1} + 3` is at most `D (k+2) 2^k`. -/
theorem divisorSum191_pow_two_le (k : ℕ) :
    (divisorSum191 ((2 : ℝ) ^ (k + 1) + 3) : ℝ) ≤
      divisorWeightConst191 * ((k : ℝ) + 2) * (2 : ℝ) ^ k := by
  have hR : (3 : ℝ) ≤ (2 : ℝ) ^ (k + 1) + 3 := by
    have h : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
    linarith
  refine (divisorSum191_le hR).trans ?_
  have hC := divisorCountConst191_nonneg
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
  calc divisorCountConst191 * ((2 : ℝ) ^ (k + 2) + 10) *
        Real.log ((2 : ℝ) ^ (k + 2) + 10)
      ≤ divisorCountConst191 * (14 * (2 : ℝ) ^ k) *
          ((Real.log 14 + Real.log 2) * ((k : ℝ) + 2)) := by
        have hb : 0 ≤ divisorCountConst191 * (14 * (2 : ℝ) ^ k) :=
          mul_nonneg hC (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left harg_le hC) hlog_le hlog_nonneg hb
    _ = divisorWeightConst191 * ((k : ℝ) + 2) * (2 : ℝ) ^ k := by
        unfold divisorWeightConst191
        ring

/-! ## 3. Partial sums over the zeros with `|Im| ≤ T` -/

/-- The weighted partial zero sum `Σ_{ρ : |Im ρ| ≤ T} weight ρ / ‖ρ‖²`. -/
noncomputable def weightedPartialSum191 (T : ℝ) : ℝ :=
  ∑ ρ ∈ (finite_zeroSet182 T).toFinset, weightSummand191 ρ

theorem weightedPartialSum191_nonneg (T : ℝ) : 0 ≤ weightedPartialSum191 T :=
  Finset.sum_nonneg fun ρ _ => weightSummand191_nonneg ρ

theorem weightedPartialSum191_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    weightedPartialSum191 T₁ ≤ weightedPartialSum191 T₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_mono (zeroSet182_mono h))
    (fun ρ _ _ => weightSummand191_nonneg ρ)

/-- **Dyadic tail bound for the weighted sum:** telescoping the weighted partial sums and
bounding the `k`-th annulus by `D (k+2) 2^{-k}`. -/
theorem weightedPartialSum191_pow_two_le (K : ℕ) :
    weightedPartialSum191 ((2 : ℝ) ^ K) ≤
      weightedPartialSum191 1 +
        divisorWeightConst191 * ∑ k ∈ Finset.range K, zeroWeight189 k := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hsub : (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset ⊆
          (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset :=
        Set.Finite.toFinset_mono
          (zeroSet182_mono (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)))
      have hsplit : weightedPartialSum191 ((2 : ℝ) ^ (K + 1)) =
          weightedPartialSum191 ((2 : ℝ) ^ K) +
            ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, weightSummand191 ρ := by
        have h := Finset.sum_sdiff (f := weightSummand191) hsub
        simp only [weightedPartialSum191]
        rw [← h, add_comm]
      have hdiff :
          ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, weightSummand191 ρ
            ≤ divisorWeightConst191 * zeroWeight189 K := by
        have hsum_im : ∀ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (2 : ℝ) ^ K ≤ |ρ.im| := by
          intro ρ hρ
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hρ
          have hmem : ρ ∈ zeroSet182 ((2 : ℝ) ^ (K + 1)) :=
            (finite_zeroSet182 _).mem_toFinset.mp h1
          exact le_of_lt (not_le.mp fun hle => h2 ((finite_zeroSet182 _).mem_toFinset.mpr
            ⟨hmem.1, hmem.2.1, hle, hmem.2.2.2⟩))
        have hlayer :
            ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, weightSummand191 ρ
              ≤ (∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                  (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset,
                    (zeroWeight191 ρ : ℝ)) * (1 / 4 : ℝ) ^ K := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ρ hρ => weightSummand191_le_of_le_im (hsum_im ρ hρ)
        have hweight :
            ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 ρ : ℝ)
              ≤ (divisorSum191 ((2 : ℝ) ^ (K + 1) + 3) : ℝ) :=
          sum_zeroWeight_le_divisorSum191 (T := (2 : ℝ) ^ (K + 1)) (U := _)
            (fun z hz => (finite_zeroSet182 _).mem_toFinset.mp (Finset.mem_sdiff.mp hz).1)
        calc ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, weightSummand191 ρ
            ≤ (∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset,
                  (zeroWeight191 ρ : ℝ)) * (1 / 4 : ℝ) ^ K := hlayer
          _ ≤ (divisorSum191 ((2 : ℝ) ^ (K + 1) + 3) : ℝ) * (1 / 4 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right hweight (by positivity)
          _ ≤ (divisorWeightConst191 * ((K : ℝ) + 2) * (2 : ℝ) ^ K) *
                (1 / 4 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right (divisorSum191_pow_two_le K) (by positivity)
          _ = divisorWeightConst191 * zeroWeight189 K := by
              unfold zeroWeight189
              rw [show divisorWeightConst191 * ((K : ℝ) + 2) * (2 : ℝ) ^ K *
                    (1 / 4 : ℝ) ^ K =
                  divisorWeightConst191 * ((K : ℝ) + 2) *
                    ((2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K) by ring]
              rw [show (2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K = (1 / 2 : ℝ) ^ K by
                rw [← mul_pow]
                norm_num]
              ring
      have h1 := add_le_add ih hdiff
      calc weightedPartialSum191 ((2 : ℝ) ^ (K + 1))
          = weightedPartialSum191 ((2 : ℝ) ^ K) +
              ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, weightSummand191 ρ := hsplit
        _ ≤ (weightedPartialSum191 1 +
              divisorWeightConst191 * ∑ k ∈ Finset.range K, zeroWeight189 k) +
              divisorWeightConst191 * zeroWeight189 K := h1
        _ = weightedPartialSum191 1 +
              divisorWeightConst191 * ∑ k ∈ Finset.range (K + 1), zeroWeight189 k := by
            rw [Finset.sum_range_succ]
            ring

/-! ## 4. Uniform bound and summability -/

/-- The explicit constant bounding all weighted partial zero sums. -/
noncomputable def weightedSumBound191 : ℝ :=
  weightedPartialSum191 1 + divisorWeightConst191 * ∑' k : ℕ, zeroWeight189 k

theorem weightedSumBound191_nonneg : 0 ≤ weightedSumBound191 := by
  unfold weightedSumBound191
  have h1 := weightedPartialSum191_nonneg 1
  have h2 : 0 ≤ ∑' k : ℕ, zeroWeight189 k := tsum_nonneg zeroWeight189_nonneg
  have h3 := divisorWeightConst191_nonneg
  have h4 : 0 ≤ divisorWeightConst191 * ∑' k : ℕ, zeroWeight189 k := mul_nonneg h3 h2
  linarith

/-- **Bounded weighted partial sums:** for every `T`,
`Σ_{|Im ρ| ≤ T} weight ρ / ‖ρ‖² ≤ weightedSumBound191`. -/
theorem weightedPartialSum191_le_bound191 (T : ℝ) :
    weightedPartialSum191 T ≤ weightedSumBound191 := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  refine (weightedPartialSum191_mono hK.le).trans ?_
  refine (weightedPartialSum191_pow_two_le K).trans ?_
  unfold weightedSumBound191
  have hsum := summable_zeroWeight189.sum_le_tsum (Finset.range K)
    (fun i _ => zeroWeight189_nonneg i)
  have hD : (0 : ℝ) ≤ divisorWeightConst191 := divisorWeightConst191_nonneg
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hD)

/-- Every finite set of nontrivial zeros has weighted sum at most `weightedSumBound191`. -/
theorem weightSum191_finset_sum_le (u : Finset Zero191) :
    ∑ x ∈ u, weightSummand191 (x : ℂ) ≤ weightedSumBound191 := by
  let T : ℝ := max 1 (∑ x ∈ u, |(x : ℂ).im|)
  have hTval : T = max 1 (∑ x ∈ u, |(x : ℂ).im|) := rfl
  have hmem : ∀ x ∈ u, (x : ℂ) ∈ zeroSet182 T := by
    intro x hx
    have him : |(x : ℂ).im| ≤ T := by
      rw [hTval]
      have hsingle : |(x : ℂ).im| ≤ ∑ y ∈ u, |(y : ℂ).im| :=
        Finset.single_le_sum (f := fun y : Zero191 => |(y : ℂ).im|)
          (fun y _ => abs_nonneg ((y : ℂ).im)) hx
      exact le_trans hsingle (le_max_right _ _)
    exact ⟨x.2.1, x.2.2.1, him, x.2.2.2⟩
  have hsub : u.image Subtype.val ⊆ (finite_zeroSet182 T).toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (finite_zeroSet182 T).mem_toFinset.mpr (hmem x hx)
  calc ∑ x ∈ u, weightSummand191 (x : ℂ)
      = ∑ z ∈ u.image Subtype.val, weightSummand191 z := by
        rw [Finset.sum_image (fun x _ y _ hxy => Subtype.ext hxy)]
    _ ≤ ∑ z ∈ (finite_zeroSet182 T).toFinset, weightSummand191 z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => weightSummand191_nonneg z)
    _ = weightedPartialSum191 T := rfl
    _ ≤ weightedSumBound191 := weightedPartialSum191_le_bound191 T

/-- **Convergence with multiplicity:** `Σ_ρ weight ρ / ‖ρ‖²` is summable over the
nontrivial zeros of `ζ`. -/
theorem summable_weightSum191 : Summable fun ρ : Zero191 => weightSummand191 (ρ : ℂ) :=
  summable_of_sum_le (fun _ => weightSummand191_nonneg _) weightSum191_finset_sum_le

/-- The weighted zero sum in the form used by the product theory:
`Σ_ρ weight ρ / ‖ρ‖² < ∞`. -/
theorem summable_weightDivNormSq :
    Summable fun ρ : Zero191 => (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
  have h := summable_weightSum191
  simpa [weightSummand191, weight190] using h

/-! ## 5. Powers of canonical factors and the weighted product -/

/-- The canonical factor `(1 - z/ρ) exp (z/ρ)` of the zero `ρ`. -/
def canonicalFactor191 (z : ℂ) (ρ : Zero191) : ℂ :=
  (1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))

/-- The multiplicity-weighted canonical factor `((1 - z/ρ) exp (z/ρ)) ^ weight ρ`. -/
def weightedFactor191 (z : ℂ) (ρ : Zero191) : ℂ := canonicalFactor191 z ρ ^ weight190 ρ

/-- The multiplicity-weighted canonical product
`∏'_ρ ((1 - z/ρ) exp (z/ρ)) ^ weight ρ`. -/
noncomputable def riemannProductWeighted191 (z : ℂ) : ℂ :=
  ∏' ρ : Zero191, weightedFactor191 z ρ

/-- For every complex `x` and `w : ℕ`,
`‖x ^ w - 1‖ ≤ w ‖x - 1‖ exp (w ‖x - 1‖)`.

Indeed `x ^ w - 1 = (∑_{j<w} x ^ j)(x - 1)`, and `‖x‖ ≤ exp ‖x - 1‖`, so the
geometric sum is at most `w exp (w ‖x - 1‖)`. -/
theorem norm_pow_sub_one_le (x : ℂ) (w : ℕ) :
    ‖x ^ w - 1‖ ≤ (w : ℝ) * ‖x - 1‖ * Real.exp ((w : ℝ) * ‖x - 1‖) := by
  have hgeom : x ^ w - 1 = (∑ j ∈ Finset.range w, x ^ j) * (x - 1) := by
    rw [geom_sum_mul]
  rcases w with _ | w
  · simp
  have hx : ‖x‖ ≤ Real.exp ‖x - 1‖ := by
    calc ‖x‖ = ‖(x - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖x - 1‖ + 1 := by norm_num
      _ ≤ Real.exp ‖x - 1‖ := by
          simpa [add_comm] using Real.add_one_le_exp ‖x - 1‖
  have hterm : ∀ j ∈ Finset.range (w + 1),
      ‖x‖ ^ j ≤ Real.exp (((w : ℝ) + 1) * ‖x - 1‖) := by
    intro j hj
    have hjw : (j : ℝ) ≤ (w : ℝ) + 1 := by
      have h : j ≤ w + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
      exact_mod_cast h
    calc ‖x‖ ^ j ≤ (Real.exp ‖x - 1‖) ^ j := pow_le_pow_left₀ (norm_nonneg _) hx j
      _ = Real.exp ((j : ℝ) * ‖x - 1‖) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (((w : ℝ) + 1) * ‖x - 1‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hjw (norm_nonneg _))
  have hsum : ‖∑ j ∈ Finset.range (w + 1), x ^ j‖ ≤
      ((w : ℝ) + 1) * Real.exp (((w : ℝ) + 1) * ‖x - 1‖) := by
    calc ‖∑ j ∈ Finset.range (w + 1), x ^ j‖
        ≤ ∑ j ∈ Finset.range (w + 1), ‖x‖ ^ j := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_pow]
      _ ≤ ∑ j ∈ Finset.range (w + 1), Real.exp (((w : ℝ) + 1) * ‖x - 1‖) :=
          Finset.sum_le_sum hterm
      _ = ((w : ℝ) + 1) * Real.exp (((w : ℝ) + 1) * ‖x - 1‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  calc ‖x ^ (w + 1) - 1‖ = ‖∑ j ∈ Finset.range (w + 1), x ^ j‖ * ‖x - 1‖ := by
        rw [hgeom, norm_mul]
    _ ≤ (((w : ℝ) + 1) * Real.exp (((w : ℝ) + 1) * ‖x - 1‖)) * ‖x - 1‖ :=
        mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    _ = ↑(w + 1) * ‖x - 1‖ * Real.exp (↑(w + 1) * ‖x - 1‖) := by
        rw [show ((w + 1 : ℕ) : ℝ) = (w : ℝ) + 1 by push_cast; ring]
        ring

/-- If `‖x i - 1‖ ≤ v i` eventually and `Σ (w i) * v i` converges, then the deviations
`‖x i ^ w i - 1‖` are summable.  The point is `‖x ^ w - 1‖ ≤ w v exp (w v)` with
`w v` summable, so `exp (w v)` is bounded by `exp (Σ w v)`. -/
theorem summable_norm_pow_sub_one_of_summable_eventually {ι : Type*} {x : ι → ℂ}
    {w : ι → ℕ} {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hxv : ∀ᶠ i in cofinite, ‖x i - 1‖ ≤ v i)
    (hc : Summable fun i => (w i : ℝ) * v i) :
    Summable fun i => ‖x i ^ w i - 1‖ := by
  set S : ℝ := ∑' i, (w i : ℝ) * v i with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun i => mul_nonneg (by positivity) (hv i)
  refine Summable.of_norm_bounded_eventually
    (g := fun i => Real.exp S * ((w i : ℝ) * v i)) ?_ ?_
  · exact hc.mul_left _
  · filter_upwards [hxv] with i hi
    have hw0 : (0 : ℝ) ≤ (w i : ℝ) := by positivity
    have h1 : (w i : ℝ) * ‖x i - 1‖ ≤ (w i : ℝ) * v i :=
      mul_le_mul_of_nonneg_left hi hw0
    have h2 : Real.exp ((w i : ℝ) * ‖x i - 1‖) ≤ Real.exp ((w i : ℝ) * v i) :=
      Real.exp_le_exp.mpr h1
    have h3 : (w i : ℝ) * v i ≤ S := by
      have h := hc.sum_le_tsum ({i} : Finset ι) (fun j _ => mul_nonneg (by positivity) (hv j))
      simpa using h
    have h4 : Real.exp ((w i : ℝ) * v i) ≤ Real.exp S := Real.exp_le_exp.mpr h3
    calc ‖‖x i ^ w i - 1‖‖ = ‖x i ^ w i - 1‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      _ ≤ (w i : ℝ) * ‖x i - 1‖ * Real.exp ((w i : ℝ) * ‖x i - 1‖) :=
          norm_pow_sub_one_le (x i) (w i)
      _ ≤ (w i : ℝ) * v i * Real.exp ((w i : ℝ) * v i) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg hw0 (hv i))
      _ ≤ (w i : ℝ) * v i * Real.exp S :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hw0 (hv i))
      _ = Real.exp S * ((w i : ℝ) * v i) := by ring

/-- `Σ_ρ ‖ρ‖⁻¹²` is summable over the nontrivial zeros. -/
theorem summable_invNormSq191 : Summable fun ρ : Zero191 => ‖(ρ : ℂ)‖⁻¹ ^ 2 := by
  have h := summable_zeroSum189
  exact h.congr fun ρ => by rw [zeroSummand189, inv_pow, one_div]

/-- `Σ_ρ ‖z/ρ‖²` is summable. -/
theorem summable_weightRatioSq191 (z : ℂ) :
    Summable fun ρ : Zero191 => ‖z / (ρ : ℂ)‖ ^ 2 := by
  have h : Summable fun ρ : Zero191 => ‖z‖ ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 :=
    summable_invNormSq191.mul_left _
  exact h.congr fun ρ => by rw [norm_div, div_eq_mul_inv, mul_pow]

/-- `Σ_ρ weight ρ ‖z/ρ‖²` is summable (the multiplicity-weighted zero sum). -/
theorem summable_weightMulRatioSq191 (z : ℂ) :
    Summable fun ρ : Zero191 => (weight190 ρ : ℝ) * ‖z / (ρ : ℂ)‖ ^ 2 := by
  have h0 : Summable fun ρ : Zero191 => (weight190 ρ : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ 2 := by
    have h := summable_weightDivNormSq
    exact h.congr fun ρ => by rw [div_eq_mul_inv, inv_pow]
  have h : Summable fun ρ : Zero191 =>
      ‖z‖ ^ 2 * ((weight190 ρ : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ 2) := h0.mul_left _
  refine h.congr fun ρ => ?_
  rw [norm_div, div_eq_mul_inv, mul_pow]
  ring

/-- The deviations of the weighted canonical factors from `1` are summable. -/
theorem summable_norm_weightedFactor191_sub_one (z : ℂ) :
    Summable fun ρ : Zero191 => ‖weightedFactor191 z ρ - 1‖ := by
  have hratio : Summable fun ρ : Zero191 => ‖z / (ρ : ℂ)‖ ^ 2 := summable_weightRatioSq191 z
  have hsmall : ∀ᶠ ρ : Zero191 in cofinite, ‖z / (ρ : ℂ)‖ ≤ 1 / 2 := by
    have h := hratio.tendsto_cofinite_zero.eventually_le_const (u := (1 / 2) ^ 2) (by norm_num)
    filter_upwards [h] with ρ hρ
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hρ
  have hxv : ∀ᶠ ρ : Zero191 in cofinite,
      ‖canonicalFactor191 z ρ - 1‖ ≤ (5 / 2) * ‖z / (ρ : ℂ)‖ ^ 2 := by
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
  have hc : Summable fun ρ : Zero191 =>
      (weight190 ρ : ℝ) * ((5 / 2) * ‖z / (ρ : ℂ)‖ ^ 2) := by
    have h := summable_weightMulRatioSq191 z
    refine (h.mul_left (5 / 2)).congr fun ρ => ?_
    ring
  have h := summable_norm_pow_sub_one_of_summable_eventually
    (x := canonicalFactor191 z) (w := weight190)
    (v := fun ρ => (5 / 2) * ‖z / (ρ : ℂ)‖ ^ 2) (fun _ => by positivity) hxv hc
  simpa [weightedFactor191] using h

/-- The multiplicity-weighted canonical factors are multipliable for every `z`. -/
theorem multipliable_weightedFactor191 (z : ℂ) :
    Multipliable fun ρ : Zero191 => weightedFactor191 z ρ := by
  have hf : Summable fun ρ : Zero191 => ‖weightedFactor191 z ρ - 1‖ :=
    summable_norm_weightedFactor191_sub_one z
  have h := multipliable_one_add_of_summable
    (f := fun ρ => weightedFactor191 z ρ - 1) hf
  simpa [add_sub_cancel] using h

/-! ## 6. The zero set and the logarithmic derivative -/

/-- The canonical factor is nonzero away from its zero. -/
theorem canonicalFactor191_ne_zero {ρ : Zero191} {z : ℂ} (hz : z ≠ (ρ : ℂ)) :
    canonicalFactor191 z ρ ≠ 0 := by
  unfold canonicalFactor191
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [sub_ne_zero]
  intro h
  exact hz ((div_eq_one_iff_eq (nontrivialZero189_ne_zero ρ)).mp h.symm)

/-- The weighted canonical factor is nonzero away from its zero (its weight is `≥ 1`). -/
theorem weightedFactor191_ne_zero {z : ℂ} {ρ : Zero191} (hz : z ≠ (ρ : ℂ)) :
    weightedFactor191 z ρ ≠ 0 := by
  unfold weightedFactor191
  exact pow_ne_zero _ (canonicalFactor191_ne_zero hz)

/-- **The weighted canonical product is nonzero off its zero set.** -/
theorem riemannProductWeighted191_ne_zero_off (z : ℂ)
    (hz : ∀ ρ : Zero191, z ≠ (ρ : ℂ)) :
    riemannProductWeighted191 z ≠ 0 := by
  have hf : ∀ ρ : Zero191, 1 + (weightedFactor191 z ρ - 1) ≠ 0 := by
    intro ρ
    have h := weightedFactor191_ne_zero (hz ρ)
    simpa using h
  have hsum : Summable fun ρ : Zero191 => ‖weightedFactor191 z ρ - 1‖ :=
    summable_norm_weightedFactor191_sub_one z
  have h := tprod_one_add_ne_zero_of_summable hf hsum
  simpa [riemannProductWeighted191, add_sub_cancel] using h

/-- **The zero set of the weighted canonical product** is exactly the nontrivial zero
set (each weighted factor `((1 - z/ρ) exp (z/ρ)) ^ weight ρ` vanishes only at `z = ρ`,
where `weight ρ ≥ 1`). -/
theorem riemannProductWeighted191_eq_zero_iff_exists (z : ℂ) :
    riemannProductWeighted191 z = 0 ↔ ∃ ρ : Zero191, z = (ρ : ℂ) := by
  constructor
  · intro hzero
    by_contra h
    exact riemannProductWeighted191_ne_zero_off z (fun ρ hz => h ⟨ρ, hz⟩) hzero
  · rintro ⟨ρ, rfl⟩
    have hρ : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
    have hbase : canonicalFactor191 (ρ : ℂ) ρ = 0 := by
      unfold canonicalFactor191
      rw [div_self hρ, sub_self, zero_mul]
    have hfac : weightedFactor191 (ρ : ℂ) ρ = 0 := by
      unfold weightedFactor191
      rw [hbase]
      exact zero_pow (Nat.ne_of_gt (one_le_weight190 ρ))
    have h : (∏' ρ' : Zero191, weightedFactor191 (ρ : ℂ) ρ') = 0 :=
      tprod_of_exists_eq_zero ⟨ρ, hfac⟩
    show (∏' ρ' : Zero191, weightedFactor191 (ρ : ℂ) ρ') = 0
    exact h

/-- **In the critical strip the weighted product vanishes exactly at the zeros of `ζ`.** -/
theorem riemannProductWeighted191_eq_zero_iff {z : ℂ} (h1 : 0 < z.re) (h2 : z.re < 1) :
    riemannProductWeighted191 z = 0 ↔ riemannZeta z = 0 := by
  rw [riemannProductWeighted191_eq_zero_iff_exists]
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ρ.2.2.2
  · intro hζ
    exact ⟨⟨z, h1, h2, hζ⟩, rfl⟩

/-- The logarithmic derivative of a weighted canonical factor:
`logDeriv (((1 - z/ρ) exp (z/ρ)) ^ w) z = w (1/(z-ρ) + 1/ρ)`. -/
theorem logDeriv_weightedFactor191 {ρ : Zero191} {z : ℂ} (hz : z ≠ (ρ : ℂ)) :
    logDeriv (fun w : ℂ => weightedFactor191 w ρ) z =
      (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => canonicalFactor191 w ρ) z := by
    unfold canonicalFactor191
    fun_prop
  have h := logDeriv_fun_pow (f := fun w : ℂ => canonicalFactor191 w ρ) hdiff (weight190 ρ)
  have hbase : logDeriv (fun w : ℂ => canonicalFactor191 w ρ) z =
      1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ) := by
    have hlog := logDeriv_canonicalFactor190 (ρ := (ρ : ℂ))
      (nontrivialZero189_ne_zero ρ) hz
    unfold canonicalFactor191
    exact hlog
  rw [hbase] at h
  exact h

/-- The deviations of the weighted factors from `1` are uniformly bounded on a disc by a
summable sequence: `‖((1 - z/ρ) exp (z/ρ))^w - 1‖ ≤ exp S · w v` with `Σ w v < ∞`. -/
theorem norm_weightedFactor191_sub_one_le {z : ℂ} {ρ : Zero191} {v : ℝ}
    (hv : 0 ≤ v) (hxv : ‖canonicalFactor191 z ρ - 1‖ ≤ v) :
    ‖weightedFactor191 z ρ - 1‖ ≤
      Real.exp ((weight190 ρ : ℝ) * v) * ((weight190 ρ : ℝ) * v) := by
  have hw0 : (0 : ℝ) ≤ (weight190 ρ : ℝ) := by positivity
  have h1 : (weight190 ρ : ℝ) * ‖canonicalFactor191 z ρ - 1‖ ≤ (weight190 ρ : ℝ) * v :=
    mul_le_mul_of_nonneg_left hxv hw0
  have h2 : Real.exp ((weight190 ρ : ℝ) * ‖canonicalFactor191 z ρ - 1‖) ≤
      Real.exp ((weight190 ρ : ℝ) * v) := Real.exp_le_exp.mpr h1
  calc ‖weightedFactor191 z ρ - 1‖
      ≤ (weight190 ρ : ℝ) * ‖canonicalFactor191 z ρ - 1‖ *
          Real.exp ((weight190 ρ : ℝ) * ‖canonicalFactor191 z ρ - 1‖) :=
        norm_pow_sub_one_le _ _
    _ ≤ (weight190 ρ : ℝ) * v * Real.exp ((weight190 ρ : ℝ) * v) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = Real.exp ((weight190 ρ : ℝ) * v) * ((weight190 ρ : ℝ) * v) := by ring

/-- **Uniform convergence of the weighted product on a disc.** -/
theorem multipliableUniformlyOn_weightedFactor191_closedBall (z0 : ℂ) :
    MultipliableUniformlyOn (fun (ρ : Zero191) (w : ℂ) => weightedFactor191 w ρ)
      (Metric.closedBall z0 1) := by
  set R : ℝ := ‖z0‖ + 1 with hR
  have hRpos : 0 < R := by
    rw [hR]
    positivity
  set v : Zero191 → ℝ := fun ρ => (5 / 2) * R ^ 2 * ‖(ρ : ℂ)‖⁻¹ ^ 2 with hvdef
  have hv : ∀ ρ, 0 ≤ v ρ := fun ρ => by
    rw [hvdef]
    positivity
  have hc : Summable fun ρ : Zero191 => (weight190 ρ : ℝ) * v ρ := by
    have h := summable_weightDivNormSq.mul_left ((5 / 2) * R ^ 2)
    exact h.congr fun ρ => by
      rw [hvdef]
      ring
  set S : ℝ := ∑' ρ : Zero191, (weight190 ρ : ℝ) * v ρ with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun ρ => mul_nonneg (by positivity) (hv ρ)
  have hmain : MultipliableUniformlyOn
      (fun (ρ : Zero191) (w : ℂ) => 1 + (weightedFactor191 w ρ - 1))
      (Metric.closedBall z0 1) := by
    refine Summable.multipliableUniformlyOn_one_add
      (K := Metric.closedBall z0 1) (isCompact_closedBall z0 1)
      (u := fun ρ => Real.exp S * ((weight190 ρ : ℝ) * v ρ)) ?_ ?_ ?_
    · exact hc.mul_left _
    · have hsmallR : ∀ᶠ ρ : Zero191 in cofinite, ‖(ρ : ℂ)‖⁻¹ ≤ 1 / (2 * R) := by
        have hsq : ∀ᶠ ρ : Zero191 in cofinite,
            ‖(ρ : ℂ)‖⁻¹ ^ 2 ≤ (1 / (2 * R)) ^ 2 :=
          summable_invNormSq191.tendsto_cofinite_zero.eventually_le_const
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
      have hxv : ‖canonicalFactor191 w ρ - 1‖ ≤ v ρ := by
        have h1 : ‖canonicalFactor191 w ρ - 1‖ ≤ (5 / 2) * ‖w / (ρ : ℂ)‖ ^ 2 := by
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
      have h3 : (weight190 ρ : ℝ) * v ρ ≤ S := by
        have h := hc.sum_le_tsum ({ρ} : Finset Zero191)
          (fun j _ => mul_nonneg (by positivity) (hv j))
        simpa using h
      have h4 : Real.exp ((weight190 ρ : ℝ) * v ρ) ≤ Real.exp S :=
        Real.exp_le_exp.mpr h3
      calc ‖weightedFactor191 w ρ - 1‖
          ≤ Real.exp ((weight190 ρ : ℝ) * v ρ) * ((weight190 ρ : ℝ) * v ρ) :=
            norm_weightedFactor191_sub_one_le (hv ρ) hxv
        _ ≤ Real.exp S * ((weight190 ρ : ℝ) * v ρ) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
    · intro ρ
      unfold weightedFactor191 canonicalFactor191
      fun_prop
  exact (hmain.hasProdUniformlyOn.congr (by
    filter_upwards with s
    intro w _
    exact Finset.prod_congr rfl fun n _ => by ring)).multipliableUniformlyOn

/-- **Local uniform convergence of the weighted product on `ℂ`.** -/
theorem multipliableLocallyUniformlyOn_weightedFactor191 :
    MultipliableLocallyUniformlyOn (fun (ρ : Zero191) (w : ℂ) => weightedFactor191 w ρ)
      Set.univ := by
  apply multipliableLocallyUniformlyOn_of_of_forall_exists_nhds
  intro z _
  refine ⟨Metric.closedBall z 1, ?_,
    multipliableUniformlyOn_weightedFactor191_closedBall z⟩
  rw [nhdsWithin_univ]
  exact Metric.closedBall_mem_nhds z zero_lt_one

/-- **The multiplicity-weighted canonical product is entire**, being the locally uniform
limit of its holomorphic finite partial products. -/
theorem differentiable_riemannProductWeighted191 : Differentiable ℂ riemannProductWeighted191 := by
  rw [← differentiableOn_univ]
  have hlim := multipliableLocallyUniformlyOn_weightedFactor191.hasProdLocallyUniformlyOn
  refine hlim.differentiableOn ?_ isOpen_univ
  filter_upwards with s
  have hfinite : Differentiable ℂ
      (fun z => ∏ n ∈ s, weightedFactor191 z n) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
        have hstep : (fun z => ∏ n ∈ insert x t, weightedFactor191 z n) =
            fun z => weightedFactor191 z x * ∏ n ∈ t, weightedFactor191 z n := by
          funext z
          rw [Finset.prod_insert hx]
        rw [hstep]
        have hfac : Differentiable ℂ (fun z : ℂ => weightedFactor191 z x) := by
          unfold weightedFactor191 canonicalFactor191
          fun_prop
        exact hfac.mul ih
  exact hfinite.differentiableOn

/-- **The logarithmic derivative of the weighted canonical product** is
`Σ_ρ weight ρ (1/(z-ρ) + 1/ρ)`, off the zero set. -/
theorem logDeriv_riemannProductWeighted191 (z : ℂ)
    (hz : ∀ ρ : Zero191, z ≠ (ρ : ℂ)) :
    logDeriv riemannProductWeighted191 z =
      ∑' ρ : Zero191,
        (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
  have hf : ∀ ρ : Zero191, (fun w : ℂ => weightedFactor191 w ρ) z ≠ 0 :=
    fun ρ => weightedFactor191_ne_zero (hz ρ)
  have hd : ∀ ρ : Zero191, DifferentiableOn ℂ
      (fun w : ℂ => weightedFactor191 w ρ) Set.univ := by
    intro ρ
    exact (by
      unfold weightedFactor191 canonicalFactor191
      fun_prop : Differentiable ℂ (fun w : ℂ => weightedFactor191 w ρ)).differentiableOn
  have hm : Summable fun ρ : Zero191 =>
      logDeriv (fun w : ℂ => weightedFactor191 w ρ) z := by
    have hcongr : (fun ρ : Zero191 =>
        logDeriv (fun w : ℂ => weightedFactor191 w ρ) z) =
        fun ρ => (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
      funext ρ
      exact logDeriv_weightedFactor191 (hz ρ)
    rw [hcongr]
    refine Summable.of_norm_bounded_eventually
      (g := fun ρ : Zero191 => 2 * ‖z‖ * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) ?_ ?_
    · exact summable_weightDivNormSq.mul_left _
    · have hfin : ({ρ : Zero191 | ‖(ρ : ℂ)‖ < 2 * ‖z‖}).Finite := by
        have hsub : (fun ρ : Zero191 => (ρ : ℂ)) '' {ρ : Zero191 | ‖(ρ : ℂ)‖ < 2 * ‖z‖} ⊆
            (finite_zeroSet182 (2 * ‖z‖)).toFinset := by
          rintro w ⟨ρ, hρ, rfl⟩
          refine (finite_zeroSet182 (2 * ‖z‖)).mem_toFinset.mpr
            ⟨ρ.2.1, ρ.2.2.1, ?_, ρ.2.2.2⟩
          calc |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
            _ ≤ 2 * ‖z‖ := le_of_lt hρ
        exact Set.Finite.of_finite_image
          ((finite_zeroSet182 (2 * ‖z‖)).toFinset.finite_toSet.subset hsub)
          Subtype.val_injective.injOn
      have hev : ∀ᶠ ρ : Zero191 in cofinite, 2 * ‖z‖ ≤ ‖(ρ : ℂ)‖ := by
        rw [Filter.eventually_cofinite]
        simpa only [not_le] using hfin
      filter_upwards [hev] with ρ hρ
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
      have hzρ0 : z - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr (hz ρ)
      have hgeom : ‖(ρ : ℂ)‖ / 2 ≤ ‖z - (ρ : ℂ)‖ := by
        have h := norm_sub_norm_le (ρ : ℂ) z
        rw [norm_sub_rev] at h
        linarith
      have hident : 1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ) =
          z / ((z - (ρ : ℂ)) * (ρ : ℂ)) := by
        field_simp [hzρ0, hρ0]
        ring
      have hden : (‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖ ≤ ‖z - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖ :=
        mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
      have hpos : 0 < (‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖ := by
        have h := norm_pos_iff.mpr hρ0
        positivity
      calc ‖(weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
          = (weight190 ρ : ℝ) * (‖z‖ / (‖z - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
            rw [hident, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
        _ ≤ (weight190 ρ : ℝ) * (‖z‖ / ((‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖)) := by
            have hw : (0 : ℝ) ≤ (weight190 ρ : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (norm_nonneg _) hpos hden) hw
        _ = 2 * ‖z‖ * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
            have h : ‖(ρ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hρ0
            field_simp
  have htend : MultipliableLocallyUniformlyOn
      (fun (ρ : Zero191) (w : ℂ) => weightedFactor191 w ρ) Set.univ :=
    multipliableLocallyUniformlyOn_weightedFactor191
  have hnez : (∏' ρ : Zero191, weightedFactor191 z ρ) ≠ 0 := by
    simpa only [riemannProductWeighted191] using riemannProductWeighted191_ne_zero_off z hz
  have h := logDeriv_tprod_eq_tsum (s := Set.univ) isOpen_univ (Set.mem_univ z)
    hf hd hm htend hnez
  beta_reduce at h
  have hfunc : riemannProductWeighted191 = fun x =>
      ∏' ρ : Zero191, weightedFactor191 x ρ := rfl
  rw [hfunc, h]
  exact tsum_congr fun ρ => logDeriv_weightedFactor191 (hz ρ)

end

end ProofGen.Erdos479
