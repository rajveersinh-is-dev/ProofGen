module

public import ProofGen.Erdos479.Phase192XiFactor
public import ProofGen.Erdos479.Phase193TailBound
public import ProofGen.Erdos479.Phase193DistFactor
public import ProofGen.Erdos479.Phase193OrderPolyLogSq

/-!
# Wall 1 (Phase 194): the exponential factor of the Hadamard product is affine

Phase 192 produced an entire `g` with `Ξ = exp ∘ g · P_w`, where `P_w` is the
multiplicity-weighted canonical product over the nontrivial zeros of `ζ`.
Phase 193 (order theory) shows that a one-sided bound
`Re g (R e^{iθ}) ≤ A + B R log² (R+2)` forces `g` to be affine.
This file supplies that bound from the analytic estimates of Phases 181, 191, 193:

* `Ξ` grows at most like `exp (A + B r log r)` on the circle `‖z‖ = r`
  (`exists_riemannXi181_bound_on_circle`, from the sphere bound of Phase 181
  by the maximum modulus principle);
* `P_w` is bounded below on a well-chosen circle by `exp (-C r log² r)`:
  the tail beyond `2r` by the sharp Phase 193 tail bound, the finite middle
  by the distance-factor bound of Phase 193 together with a dyadic estimate
  `Σ_ρ weight ρ / ‖ρ‖ = O (log² r)` for the exponential factors.

Since `quotient = Ξ / P_w = exp ∘ g` is entire, the maximum modulus principle
transfers the circle bound to the disc, which yields the hypothesis of
`exists_affine_of_re_le_mul_log_sq193`.

Everything here is unconditional.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Filter Finset
open scoped Topology

noncomputable section

/-! ## 1. Growth of `Ξ` on circles around the origin -/

/-- **Circle growth of `Ξ`.** `Ξ` is bounded by `exp (A + B (r+7) log (r+7))` on
the circle `‖z‖ = r` for `r ≥ 3`.  The Phase 181 sphere bound is stated around the
centre `2`; a point with `‖z‖ = r` lies in the ball of radius `r + 3` around `2`,
so the maximum modulus principle applies. -/
theorem exists_riemannXi181_bound_on_circle :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧ ∀ r : ℝ, 3 ≤ r → ∀ z : ℂ, ‖z‖ = r →
      ‖riemannXi181 z‖ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)) := by
  obtain ⟨A, B, hA, hB, hsphere⟩ := exists_riemannXi181_bound_on_sphere
  refine ⟨A, B, hA, hB, fun r hr z hz => ?_⟩
  have hRpos : (0 : ℝ) < r + 3 := by linarith
  have hfrontier : ∀ u ∈ frontier (Metric.ball (2 : ℂ) (r + 3)),
      ‖riemannXi181 u‖ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)) := by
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
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (f := riemannXi181)
    Metric.isBounded_ball differentiable_riemannXi181.diffContOnCl hfrontier
    (subset_closure hzball)

/-! ## 2. The first-moment zero sum `Σ weight ρ / ‖ρ‖` is `O (log²)` -/

/-- The weighted partial sum in `1/‖ρ‖` grows at most quadratically in the dyadic
parameter: on the `k`-th annulus `‖ρ‖ ≈ 2^k` the term `weight ρ / ‖ρ‖` is at most
`2^{k+2}` times `weight ρ / ‖ρ‖²`, whose layer sum is `≪ (k+2) 2^{-k}` (Phase 193). -/
theorem weightedPartialSum_one_div_norm_le (K : ℕ) :
    ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 ρ : ℝ) / ‖ρ‖ ≤
      2 * weightedSumBound191 +
        4 * divisorWeightConst191 * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) := by
  induction K with
  | zero =>
      rw [Finset.sum_range_zero, mul_zero, add_zero]
      have hZ : (finite_zeroSet182 ((2 : ℝ) ^ 0)).toFinset = (finite_zeroSet182 1).toFinset := by
        norm_num
      rw [hZ]
      have hle : ∑ ρ ∈ (finite_zeroSet182 1).toFinset, (zeroWeight191 ρ : ℝ) / ‖ρ‖ ≤
          2 * ∑ ρ ∈ (finite_zeroSet182 1).toFinset, (zeroWeight191 ρ : ℝ) / ‖ρ‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro ρ hρ
        have hmem : ρ ∈ zeroSet182 1 := (finite_zeroSet182 1).mem_toFinset.mp hρ
        have hnorm : ‖ρ‖ ≤ 2 := by
          have h1 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
          have h2 : |ρ.re| ≤ 1 := by
            rw [abs_of_pos hmem.1]
            exact le_of_lt hmem.2.1
          have h3 : |ρ.im| ≤ 1 := hmem.2.2.1
          linarith
        have hn : (0 : ℝ) < ‖ρ‖ := by
          rw [norm_pos_iff]
          intro h0
          have h := hmem.1
          rw [h0] at h
          simp at h
        calc (zeroWeight191 ρ : ℝ) / ‖ρ‖
            = (zeroWeight191 ρ : ℝ) / ‖ρ‖ ^ 2 * ‖ρ‖ := by field_simp
          _ ≤ (zeroWeight191 ρ : ℝ) / ‖ρ‖ ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = 2 * ((zeroWeight191 ρ : ℝ) / ‖ρ‖ ^ 2) := by ring
      refine hle.trans ?_
      have hW : ∑ ρ ∈ (finite_zeroSet182 1).toFinset, (zeroWeight191 ρ : ℝ) / ‖ρ‖ ^ 2 =
          weightedPartialSum191 1 := rfl
      rw [hW]
      exact mul_le_mul_of_nonneg_left (weightedPartialSum191_le_bound191 1) (by norm_num)
  | succ K ih =>
      have hsub : (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset ⊆
          (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset :=
        Set.Finite.toFinset_mono
          (zeroSet182_mono (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)))
      have hsplit : ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset,
            (zeroWeight191 ρ : ℝ) / ‖ρ‖ =
          ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 ρ : ℝ) / ‖ρ‖ +
          ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 ρ : ℝ) / ‖ρ‖ := by
        have h := Finset.sum_sdiff (f := fun ρ : ℂ => (zeroWeight191 ρ : ℝ) / ‖ρ‖) hsub
        rw [← h]
        ring
      rw [hsplit]
      have hlayer : ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 ρ : ℝ) / ‖ρ‖ ≤
          4 * divisorWeightConst191 * ((K : ℝ) + 2) := by
        have h1 : ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 ρ : ℝ) / ‖ρ‖ ≤
            (2 : ℝ) ^ (K + 2) * ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, weightSummand191 ρ := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro ρ hρ
          have hmem : ρ ∈ zeroSet182 ((2 : ℝ) ^ (K + 1)) :=
            (finite_zeroSet182 _).mem_toFinset.mp (Finset.mem_sdiff.mp hρ).1
          have hnorm : ‖ρ‖ ≤ (2 : ℝ) ^ (K + 2) := by
            have h1 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
            have h2 : |ρ.re| ≤ 1 := by
              rw [abs_of_pos hmem.1]
              exact le_of_lt hmem.2.1
            have h3 : |ρ.im| ≤ (2 : ℝ) ^ (K + 1) := hmem.2.2.1
            have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (K + 1) := one_le_pow₀ (by norm_num)
            have h5 : (2 : ℝ) ^ (K + 2) = ((2 : ℝ) ^ (K + 1)) * 2 := by
              rw [show K + 2 = K + 1 + 1 by ring, pow_succ]
            nlinarith
          have hstep : (zeroWeight191 ρ : ℝ) / ‖ρ‖ = ‖ρ‖ * weightSummand191 ρ := by
            have hws : weightSummand191 ρ = (zeroWeight191 ρ : ℝ) / ‖ρ‖ ^ 2 := rfl
            rw [hws]
            have hn : (0 : ℝ) < ‖ρ‖ := by
              rw [norm_pos_iff]
              intro h0
              have h := hmem.1
              rw [h0] at h
              simp at h
            field_simp
          rw [hstep]
          exact mul_le_mul_of_nonneg_right hnorm (weightSummand191_nonneg _)
        refine h1.trans ?_
        have h2 := weightLayer191_le K
        have h3 : (2 : ℝ) ^ (K + 2) *
              ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, weightSummand191 ρ ≤
            (2 : ℝ) ^ (K + 2) * (divisorWeightConst191 * zeroWeight189 K) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        refine h3.trans (le_of_eq ?_)
        unfold zeroWeight189
        have hpow : (2 : ℝ) ^ (K + 2) = 4 * (2 : ℝ) ^ K := by
          rw [show K + 2 = K + 1 + 1 by ring, pow_succ, pow_succ]
          ring
        rw [hpow]
        have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
        have hhalf : (1 / 2 : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ := by
          rw [one_div, inv_pow]
        rw [hhalf]
        field_simp
      have hstep : (2 * weightedSumBound191 +
            4 * divisorWeightConst191 * ∑ k ∈ Finset.range K, ((k : ℝ) + 2)) +
            4 * divisorWeightConst191 * ((K : ℝ) + 2) =
          2 * weightedSumBound191 +
            4 * divisorWeightConst191 * ∑ k ∈ Finset.range (K + 1), ((k : ℝ) + 2) := by
        rw [Finset.sum_range_succ]
        ring
      exact (add_le_add ih hlayer).trans_eq hstep

/-- `Σ_{k < K} (k + 2) ≤ (K + 2)²`. -/
theorem sum_range_add_two_le_sq (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ≤ ((K : ℝ) + 2) ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have hK : (0 : ℝ) ≤ (K : ℝ) := by positivity
      push_cast
      nlinarith [ih]

/-- A finite set of zeros inside the disc of radius `2 ^ K` has first-moment sum at
most `2 Σ weight/‖ρ‖² + 4 D (K+2)²`. -/
theorem finset_weight_div_norm_le {K : ℕ} {u : Finset Zero190}
    (hu : ∀ ρ ∈ u, ‖(ρ : ℂ)‖ ≤ (2 : ℝ) ^ K) :
    ∑ ρ ∈ u, (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ≤
      2 * weightedSumBound191 + 4 * divisorWeightConst191 * ((K : ℝ) + 2) ^ 2 := by
  have hsub : u.image (fun ρ : Zero190 => (ρ : ℂ)) ⊆
      (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    exact (finite_zeroSet182 _).mem_toFinset.mpr
      ⟨ρ.2.1, ρ.2.2.1, le_trans (Complex.abs_im_le_norm _) (hu ρ hρ), ρ.2.2.2⟩
  have hsum : ∑ z ∈ u.image (fun ρ : Zero190 => (ρ : ℂ)), (zeroWeight191 z : ℝ) / ‖z‖ =
      ∑ ρ ∈ u, (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ :=
    Finset.sum_image (fun x _ y _ hxy => Subtype.ext hxy)
  rw [← hsum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => by positivity)).trans ?_
  refine (weightedPartialSum_one_div_norm_le K).trans ?_
  have hD := divisorWeightConst191_nonneg
  have hs := sum_range_add_two_le_sq K
  nlinarith

/-- The explicit constant of the first-moment bound. -/
def firstMomentConst194 : ℝ := 2 * weightedSumBound191 + 144 * divisorWeightConst191

theorem firstMomentConst194_nonneg : 0 ≤ firstMomentConst194 := by
  unfold firstMomentConst194
  have h1 := weightedSumBound191_nonneg
  have h2 := divisorWeightConst191_nonneg
  positivity

/-- **First-moment bound over the middle disc:** for `r ≥ 3`,
`Σ_{‖ρ‖ ≤ 2r} weight ρ / ‖ρ‖ ≤ C log² (r+2)`. -/
theorem middle_weight_div_norm_le {r : ℝ} (hr : 3 ≤ r) :
    ∑ ρ ∈ middleSet193 r, (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ≤
      firstMomentConst194 * (Real.log (r + 2)) ^ 2 := by
  have hfloor6 : 6 ≤ ⌊2 * r⌋₊ :=
    (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * r)).mpr (by push_cast; linarith)
  have hfloor0 : ⌊2 * r⌋₊ ≠ 0 := by omega
  have hKpow : 2 * r ≤ (2 : ℝ) ^ (Nat.log 2 ⌊2 * r⌋₊ + 1) := by
    have h1 : ⌊2 * r⌋₊ < 2 ^ (Nat.log 2 ⌊2 * r⌋₊ + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) ⌊2 * r⌋₊
    have h2 : 2 * r < (⌊2 * r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * r)
    have h3 : ((2 ^ (Nat.log 2 ⌊2 * r⌋₊ + 1) : ℕ) : ℝ) =
        (2 : ℝ) ^ (Nat.log 2 ⌊2 * r⌋₊ + 1) := by
      push_cast
      ring
    have h4 : (⌊2 * r⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 ⌊2 * r⌋₊ + 1) := by
      rw [← h3]
      exact_mod_cast Nat.succ_le_of_lt h1
    linarith
  have hmain := finset_weight_div_norm_le (K := Nat.log 2 ⌊2 * r⌋₊ + 1) (u := middleSet193 r)
    (fun ρ hρ => le_trans (mem_middleSet193.mp hρ) hKpow)
  refine hmain.trans ?_
  have hL1 : (1 : ℝ) ≤ Real.log (r + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < r + 2)]
    linarith [Real.exp_one_lt_three]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hKle : ((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) + 2 ≤ 6 * Real.log (r + 2) := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 ⌊2 * r⌋₊ + 1) ≤ 4 * r := by
      have h2 : (2 : ℝ) ^ (Nat.log 2 ⌊2 * r⌋₊ + 1) = 2 * (2 : ℝ) ^ Nat.log 2 ⌊2 * r⌋₊ := by
        rw [pow_succ]
        ring
      have h3 : (2 : ℝ) ^ Nat.log 2 ⌊2 * r⌋₊ ≤ (⌊2 * r⌋₊ : ℝ) := by
        have h := Nat.pow_log_le_self 2 hfloor0
        exact_mod_cast h
      have h4 : (⌊2 * r⌋₊ : ℝ) ≤ 2 * r := Nat.floor_le (by linarith)
      rw [h2]
      linarith
    have h2 : ((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (4 * (r + 2)) := by
      have h3 : Real.log ((2 : ℝ) ^ (Nat.log 2 ⌊2 * r⌋₊ + 1)) ≤ Real.log (4 * (r + 2)) :=
        Real.log_le_log (by positivity) (by linarith)
      rwa [Real.log_pow] at h3
    have h4 : Real.log (4 * (r + 2)) = 2 * Real.log 2 + Real.log (r + 2) := by
      rw [Real.log_mul (by norm_num) (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]
      push_cast
      ring
    rw [h4] at h2
    have h5 : ((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) ≤ 2 + Real.log (r + 2) / Real.log 2 := by
      have h2' : ((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 ≤
          2 * Real.log 2 + Real.log (r + 2) := h2
      have hgoal : (2 + Real.log (r + 2) / Real.log 2) * Real.log 2 =
          2 * Real.log 2 + Real.log (r + 2) := by
        field_simp
      calc ((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ)
          = ((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 / Real.log 2 := by field_simp
        _ ≤ (2 * Real.log 2 + Real.log (r + 2)) / Real.log 2 :=
            div_le_div_of_nonneg_right h2' hlog2.le
        _ = 2 + Real.log (r + 2) / Real.log 2 := by rw [← hgoal]; field_simp
    have h6 : Real.log (r + 2) / Real.log 2 ≤ 2 * Real.log (r + 2) := by
      rw [div_le_iff₀ hlog2]
      have h7 : (0 : ℝ) ≤ Real.log (r + 2) := by linarith
      have h8 : (1 : ℝ) ≤ 2 * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
      nlinarith
    linarith
  have hsq : (((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
      36 * (Real.log (r + 2)) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) + 2 := by positivity
    calc (((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) + 2) ^ 2
        ≤ (6 * Real.log (r + 2)) ^ 2 := pow_le_pow_left₀ h0 hKle 2
      _ = 36 * (Real.log (r + 2)) ^ 2 := by ring
  have hD := divisorWeightConst191_nonneg
  have hW := weightedSumBound191_nonneg
  have hfin : 2 * weightedSumBound191 +
        4 * divisorWeightConst191 * (((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
      firstMomentConst194 * (Real.log (r + 2)) ^ 2 := by
    have hL2 : (1 : ℝ) ≤ (Real.log (r + 2)) ^ 2 := by nlinarith
    have h1 : 4 * divisorWeightConst191 * (((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
        4 * divisorWeightConst191 * (36 * (Real.log (r + 2)) ^ 2) := by
      nlinarith [hsq, hD]
    have h2 : 2 * weightedSumBound191 ≤
        2 * weightedSumBound191 * (Real.log (r + 2)) ^ 2 := by
      nlinarith [hW, hL2]
    calc 2 * weightedSumBound191 +
          4 * divisorWeightConst191 * (((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) + 2) ^ 2
        ≤ 2 * weightedSumBound191 * (Real.log (r + 2)) ^ 2 +
            4 * divisorWeightConst191 * (36 * (Real.log (r + 2)) ^ 2) := by linarith
      _ = firstMomentConst194 * (Real.log (r + 2)) ^ 2 := by
          unfold firstMomentConst194
          ring
  exact hfin

/-! ## 3. The middle product of weighted factors -/

/-- The norm of a weighted canonical factor in exponential form:
`‖((1 - z/ρ) exp (z/ρ)) ^ w‖ = (‖z - ρ‖/‖ρ‖)^w * exp (w * Re (z/ρ))`. -/
theorem norm_weightedFactor191_eq_exp (z : ℂ) (ρ : Zero191) :
    ‖weightedFactor191 z ρ‖ =
      (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ weight190 ρ *
        Real.exp ((weight190 ρ : ℝ) * (z / (ρ : ℂ)).re) := by
  unfold weightedFactor191 canonicalFactor191
  rw [norm_pow]
  have h : ‖(1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))‖ =
      ‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ * Real.exp (z / (ρ : ℂ)).re := by
    rw [norm_mul, Complex.norm_exp]
    congr 1
    have hρ : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
    rw [show 1 - z / (ρ : ℂ) = ((ρ : ℂ) - z) / (ρ : ℂ) by field_simp]
    rw [norm_div, norm_sub_rev]
  rw [h, mul_pow, ← Real.exp_nat_mul]

/-- **Middle product lower bound.** On the circle `‖z‖ = r` (`r ≥ 3`) avoiding all
zeros by `epsilon191 r`, the product of the moduli of the weighted factors over the
zeros with `‖ρ‖ ≤ 2r` is at least `exp (-(C (r+2) log² (r+2)))`: the distance factors
are the Phase 193 bound, the exponential factors cost at most
`r Σ_{middle} weight/‖ρ‖ ≤ r C' log²`. -/
theorem middle_norm_weightedFactor_lower194 {r : ℝ} (hr : 3 ≤ r) {z : ℂ} (hz : ‖z‖ = r)
    (havoid : ∀ ρ : Zero190, epsilon191 r ≤ ‖z - (ρ : ℂ)‖) :
    Real.exp (-((distFactorConst193 + firstMomentConst194) * (r + 2) *
        Real.log (r + 2) * Real.log (r + 2))) ≤
      ∏ ρ ∈ middleSet193 r, ‖weightedFactor191 z ρ‖ := by
  have hL0 : (0 : ℝ) ≤ Real.log (r + 2) := by
    have := one_le_log_add_two193 hr
    linarith
  have hdist := middle_dist_prod_lower193 r hr z hz havoid
  -- the product in exponential form
  have hprod_eq : ∏ ρ ∈ middleSet193 r, ‖weightedFactor191 z ρ‖ =
      (∏ ρ ∈ middleSet193 r, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ weight190 ρ) *
        Real.exp (∑ ρ ∈ middleSet193 r, (weight190 ρ : ℝ) * (z / (ρ : ℂ)).re) := by
    rw [Finset.prod_congr rfl (fun ρ _ => norm_weightedFactor191_eq_exp z ρ),
      Finset.prod_mul_distrib, ← Real.exp_sum]
  -- the exponential factors cost at most `r Σ weight/‖ρ‖`
  have hsum_lower : -r * ∑ ρ ∈ middleSet193 r, (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ≤
      ∑ ρ ∈ middleSet193 r, (weight190 ρ : ℝ) * (z / (ρ : ℂ)).re := by
    have hterm : ∀ ρ ∈ middleSet193 r,
        -((weight190 ρ : ℝ) * (r / ‖(ρ : ℂ)‖)) ≤ (weight190 ρ : ℝ) * (z / (ρ : ℂ)).re := by
      intro ρ _
      have hw : (0 : ℝ) ≤ (weight190 ρ : ℝ) := by positivity
      have h1 : -(‖z / (ρ : ℂ)‖) ≤ (z / (ρ : ℂ)).re := by
        have h := (abs_le.mp (Complex.abs_re_le_norm (z / (ρ : ℂ)))).1
        linarith
      have h2 : ‖z / (ρ : ℂ)‖ = r / ‖(ρ : ℂ)‖ := by rw [norm_div, hz]
      rw [h2] at h1
      calc -((weight190 ρ : ℝ) * (r / ‖(ρ : ℂ)‖)) = (weight190 ρ : ℝ) * -(r / ‖(ρ : ℂ)‖) := by
            ring
        _ ≤ (weight190 ρ : ℝ) * (z / (ρ : ℂ)).re := mul_le_mul_of_nonneg_left h1 hw
    have h := Finset.sum_le_sum hterm
    have hneg : ∑ ρ ∈ middleSet193 r, -((weight190 ρ : ℝ) * (r / ‖(ρ : ℂ)‖)) =
        -r * ∑ ρ ∈ middleSet193 r, (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ _
      ring
    rwa [hneg] at h
  have hexp_lower : Real.exp (-(r * (firstMomentConst194 * (Real.log (r + 2)) ^ 2))) ≤
      Real.exp (∑ ρ ∈ middleSet193 r, (weight190 ρ : ℝ) * (z / (ρ : ℂ)).re) := by
    apply Real.exp_le_exp.mpr
    have hS := middle_weight_div_norm_le hr
    nlinarith [hsum_lower, hS]
  -- combine
  have hmiddle0 : (0 : ℝ) ≤ ∏ ρ ∈ middleSet193 r,
      (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ weight190 ρ := by positivity
  have hcomb := mul_le_mul hdist hexp_lower (Real.exp_pos _).le hmiddle0
  rw [hprod_eq]
  refine le_trans ?_ hcomb
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hD := distFactorConst193_nonneg
  have hF := firstMomentConst194_nonneg
  have hr2 : r ≤ r + 2 := by linarith
  nlinarith

/-! ## 4. The weighted product on the selected circle -/

/-- The constant of the sharp Phase 193 tail bound, extracted. -/
noncomputable def tailExpConst194 : ℝ := (exists_tail_lower_bound193).choose

theorem tailExpConst194_nonneg : 0 ≤ tailExpConst194 :=
  (exists_tail_lower_bound193).choose_spec.1

/-- The sharp tail bound with the extracted constant. -/
theorem exp_neg_tailExpConst194_le (z : ℂ) (s : Finset Zero190) (R : ℝ) (hz : ‖z‖ ≤ R)
    (hs : ∀ ρ ∈ s, ‖(ρ : ℂ)‖ ≤ 2 * R) (hc : ∀ ρ ∉ s, 2 * R ≤ ‖(ρ : ℂ)‖) :
    Real.exp (-(tailExpConst194 * (R + 2) * Real.log (R + 2))) ≤
      ∏' ρ : Zero190,
        if ρ ∈ s then 1 else
          ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖ :=
  (exists_tail_lower_bound193).choose_spec.2 z s R hz hs hc

/-- Exponent comparison for the product lower bound: for `D, F, C ≥ 0` and `L ≥ 1`,
`exp (-(D+F+C)(r+2)L²) ≤ exp (-(D+F)(r+2)L²) * exp (-C(r+2)L)`. -/
theorem exp_neg_add_le_mul_exp_neg {D F C r L : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hL : 1 ≤ L) :
    Real.exp (-((D + F + C) * (r + 2) * L * L)) ≤
      Real.exp (-((D + F) * (r + 2) * L * L)) * Real.exp (-(C * (r + 2) * L)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hr2 : (0 : ℝ) ≤ r + 2 := by linarith
  have hkey : C * (r + 2) * L ≤ C * (r + 2) * L * L := by
    have h : C * (r + 2) * L * 1 ≤ C * (r + 2) * L * L :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    linarith
  nlinarith

/-- **Splitting the weighted product at the middle set:** on a circle avoiding all
zeros, the modulus of `P_w` is the finite middle product times the tail `if`-product. -/
theorem norm_riemannProductWeighted191_split194 {r : ℝ} (hr : 3 ≤ r) {z : ℂ}
    (havoid : ∀ ρ : Zero190, epsilon191 r ≤ ‖z - (ρ : ℂ)‖) :
    ‖riemannProductWeighted191 z‖ =
      (∏ ρ ∈ middleSet193 r, ‖weightedFactor191 z ρ‖) *
        ∏' ρ : Zero190, if ρ ∈ middleSet193 r then 1 else ‖weightedFactor191 z ρ‖ := by
  have hmult : Multipliable (L := SummationFilter.unconditional Zero190)
      (fun ρ : Zero190 => ‖weightedFactor191 z ρ‖) :=
    (multipliable_weightedFactor191 z).norm
  have hu : Multipliable (L := SummationFilter.unconditional Zero190)
      (fun ρ : Zero190 => if ρ ∈ middleSet193 r then ‖weightedFactor191 z ρ‖ else 1) :=
    (hasProd_prod_of_ne_finset_one (s := middleSet193 r)
      (fun ρ hρ => by rw [ite_eq_right hρ])).multipliable
  have hw : Multipliable (L := SummationFilter.unconditional Zero190)
      (fun ρ : Zero190 => if ρ ∈ middleSet193 r then (‖weightedFactor191 z ρ‖)⁻¹ else 1) :=
    (hasProd_prod_of_ne_finset_one (s := middleSet193 r)
      (fun ρ hρ => by rw [ite_eq_right hρ])).multipliable
  have hv : Multipliable (L := SummationFilter.unconditional Zero190)
      (fun ρ : Zero190 => if ρ ∈ middleSet193 r then 1 else ‖weightedFactor191 z ρ‖) := by
    refine (hmult.mul hw).congr ?_
    intro ρ
    by_cases hρ : ρ ∈ middleSet193 r
    · rw [ite_eq_left hρ, ite_eq_left hρ]
      refine mul_inv_cancel₀ (norm_ne_zero_iff.mpr (weightedFactor191_ne_zero ?_))
      intro h
      have hε := havoid ρ
      rw [h, sub_self, norm_zero] at hε
      exact absurd hε (not_le.mpr (epsilon191_pos (by linarith)))
    · rw [ite_eq_right hρ, ite_eq_right hρ, mul_one]
  have hmul := hu.tprod_mul hv
  have hprod_u : (∏' ρ : Zero190,
        if ρ ∈ middleSet193 r then ‖weightedFactor191 z ρ‖ else 1) =
      ∏ ρ ∈ middleSet193 r, ‖weightedFactor191 z ρ‖ := by
    rw [tprod_eq_prod (s := middleSet193 r)]
    · exact Finset.prod_congr rfl fun ρ hρ => by rw [ite_eq_left hρ]
    · intro ρ hρ
      rw [ite_eq_right hρ]
  have hnorm : ‖riemannProductWeighted191 z‖ =
      ∏' ρ : Zero190, ‖weightedFactor191 z ρ‖ := by
    rw [riemannProductWeighted191]
    exact (multipliable_weightedFactor191 z).norm_tprod
  calc ‖riemannProductWeighted191 z‖ = ∏' ρ : Zero190, ‖weightedFactor191 z ρ‖ := hnorm
    _ = ∏' ρ : Zero190, ((if ρ ∈ middleSet193 r then ‖weightedFactor191 z ρ‖ else 1) *
          (if ρ ∈ middleSet193 r then 1 else ‖weightedFactor191 z ρ‖)) := by
        apply tprod_congr
        intro ρ
        by_cases h : ρ ∈ middleSet193 r <;> simp [h]
    _ = (∏' ρ : Zero190, if ρ ∈ middleSet193 r then ‖weightedFactor191 z ρ‖ else 1) *
          ∏' ρ : Zero190, if ρ ∈ middleSet193 r then 1 else ‖weightedFactor191 z ρ‖ := hmul
    _ = (∏ ρ ∈ middleSet193 r, ‖weightedFactor191 z ρ‖) *
          ∏' ρ : Zero190, if ρ ∈ middleSet193 r then 1 else ‖weightedFactor191 z ρ‖ := by
        rw [hprod_u]

/-- The tail `if`-product agrees with the weighted canonical factors. -/
theorem tprod_ite_weightedFactor_eq (z : ℂ) (r : ℝ) :
    (∏' ρ : Zero190, if ρ ∈ middleSet193 r then 1 else
        ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖) =
      ∏' ρ : Zero190, if ρ ∈ middleSet193 r then 1 else ‖weightedFactor191 z ρ‖ := by
  apply tprod_congr
  intro ρ
  by_cases h : ρ ∈ middleSet193 r
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    rw [weightedFactor191, canonicalFactor191, norm_pow]

/-- **Weighted product lower bound on a zero-avoiding circle.** On `‖z‖ = r` with
`r ≥ 3` and every zero at distance at least `epsilon191 r`, the weighted Hadamard
product is bounded below by `exp (-(C (r+2) log² (r+2)))`. -/
theorem norm_riemannProductWeighted191_lower194 {r : ℝ} (hr : 3 ≤ r) {z : ℂ} (hz : ‖z‖ = r)
    (havoid : ∀ ρ : Zero190, epsilon191 r ≤ ‖z - (ρ : ℂ)‖) :
    Real.exp (-((distFactorConst193 + firstMomentConst194 + tailExpConst194) * (r + 2) *
        Real.log (r + 2) * Real.log (r + 2))) ≤ ‖riemannProductWeighted191 z‖ := by
  have hmid := middle_norm_weightedFactor_lower194 hr hz havoid
  have htail := exp_neg_tailExpConst194_le z (middleSet193 r) r hz.le
    (fun ρ hρ => mem_middleSet193.mp hρ)
    (fun ρ hρ => le_of_lt (not_le.mp fun h => hρ (mem_middleSet193.mpr h)))
  rw [tprod_ite_weightedFactor_eq] at htail
  rw [norm_riemannProductWeighted191_split194 hr havoid]
  have hcomb := mul_le_mul hmid htail (Real.exp_pos _).le (by positivity)
  refine le_trans ?_ hcomb
  have hL1 : (1 : ℝ) ≤ Real.log (r + 2) := one_le_log_add_two193 hr
  exact exp_neg_add_le_mul_exp_neg tailExpConst194_nonneg (by linarith) hL1

/-! ## 5. The quotient on the circle -/

/-- **Circle bound for the quotient** `Ξ/P_w` on a zero-avoiding circle of radius `r`. -/
theorem norm_quotient192_le_on_circle {r A B : ℝ} (hr : 3 ≤ r)
    (hXi : ∀ u : ℂ, ‖u‖ = r →
      ‖riemannXi181 u‖ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)))
    {z : ℂ} (hz : ‖z‖ = r) (havoid : ∀ ρ : Zero190, epsilon191 r ≤ ‖z - (ρ : ℂ)‖) :
    ‖quotient192 z‖ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7) +
      (distFactorConst193 + firstMomentConst194 + tailExpConst194) * (r + 2) *
        Real.log (r + 2) * Real.log (r + 2)) := by
  have hP := norm_riemannProductWeighted191_lower194 hr hz havoid
  have hPpos : 0 < ‖riemannProductWeighted191 z‖ := lt_of_lt_of_le (Real.exp_pos _) hP
  have hPne : riemannProductWeighted191 z ≠ 0 := norm_ne_zero_iff.mp hPpos.ne'
  rw [quotient192_of_ne hPne, norm_div, div_le_iff₀ hPpos]
  have hY : Real.exp ((distFactorConst193 + firstMomentConst194 + tailExpConst194) *
        (r + 2) * Real.log (r + 2) * Real.log (r + 2)) *
      Real.exp (-((distFactorConst193 + firstMomentConst194 + tailExpConst194) *
        (r + 2) * Real.log (r + 2) * Real.log (r + 2))) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  calc ‖riemannXi181 z‖ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)) := hXi z hz
    _ = Real.exp (A + B * (r + 7) * Real.log (r + 7)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)) *
          (Real.exp ((distFactorConst193 + firstMomentConst194 + tailExpConst194) *
              (r + 2) * Real.log (r + 2) * Real.log (r + 2)) *
            ‖riemannProductWeighted191 z‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← hY]
        exact mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
    _ = Real.exp (A + B * (r + 7) * Real.log (r + 7) +
          (distFactorConst193 + firstMomentConst194 + tailExpConst194) * (r + 2) *
            Real.log (r + 2) * Real.log (r + 2)) * ‖riemannProductWeighted191 z‖ := by
        rw [← mul_assoc, ← Real.exp_add]

/-! ## 6. `Re g = O (R log² R)` and the affine conclusion -/

/-- **Subquadratic growth of `Re g`.** If `exp ∘ g = Ξ / P_w` is the entire zero-free
quotient, then `Re g` is `O (R log² R)` on circles of radius `R`. -/
theorem exists_re_g_le_mul_log_sq194 {g : ℂ → ℂ}
    (hge : ∀ z, Complex.exp (g z) = quotient192 z) :
    ∃ C R0 : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R0 ≤ R → ∀ θ : ℝ,
      (g (R * Complex.exp (θ * Complex.I))).re ≤ C * R * (Real.log (R + 2)) ^ 2 := by
  obtain ⟨A, B, hA, hB, hXi⟩ := exists_riemannXi181_bound_on_circle
  obtain ⟨R0a, hR0a⟩ := exists_circle_avoiding_zeros_dist191
  refine ⟨A + 15 * B + 36 * (distFactorConst193 + firstMomentConst194 + tailExpConst194),
    max R0a 3, ?_, fun R hR θ => ?_⟩
  · have h1 := distFactorConst193_nonneg
    have h2 := firstMomentConst194_nonneg
    have h3 := tailExpConst194_nonneg
    have h4 : (1 : ℝ) ≤ A := hA
    nlinarith [mul_nonneg hB (by norm_num : (0 : ℝ) ≤ 15)]
  have hR3 : 3 ≤ R := le_trans (le_max_right _ _) hR
  have hRa : R0a ≤ R := le_trans (le_max_left _ _) hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log (R + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < R + 2)]
    linarith [Real.exp_one_lt_three]
  -- a zero-avoiding circle of radius `r ≥ R + 1`
  obtain ⟨r, hr, hdist⟩ := hR0a (R + 1) (by linarith)
  have hr1 : R + 1 ≤ r := hr.1
  have hr2 : r ≤ 2 * (R + 1) := hr.2
  have hr3 : 3 ≤ r := by linarith
  have hrpos : (0 : ℝ) < r := by linarith
  have harg : ∀ z : ℂ, ‖z‖ = r → ∀ ρ : Zero190, epsilon191 r ≤ ‖z - (ρ : ℂ)‖ := by
    intro z hz ρ
    exact (epsilon191_antitone193 (by linarith : 2 ≤ R + 1) hr1).trans (hdist z ρ hz)
  -- the quotient is bounded by `exp X` on the circle and hence in the disc
  have hcirc : ∀ z : ℂ, ‖z‖ = r → ‖quotient192 z‖ ≤
      Real.exp (A + B * (r + 7) * Real.log (r + 7) +
        (distFactorConst193 + firstMomentConst194 + tailExpConst194) * (r + 2) *
          Real.log (r + 2) * Real.log (r + 2)) :=
    fun z hz => norm_quotient192_le_on_circle hr3 (fun u hu => hXi r hr3 u hu) hz (harg z hz)
  have hwnorm : ‖(R : ℂ) * Complex.exp (θ * Complex.I)‖ = R := by
    have hexp : ‖Complex.exp (θ * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
  have hlt : ‖(R : ℂ) * Complex.exp (θ * Complex.I)‖ < r := by
    rw [hwnorm]
    linarith
  have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) r), ‖quotient192 z‖ ≤
      Real.exp (A + B * (r + 7) * Real.log (r + 7) +
        (distFactorConst193 + firstMomentConst194 + tailExpConst194) * (r + 2) *
          Real.log (r + 2) * Real.log (r + 2)) := by
    intro z hz
    rw [frontier_ball (0 : ℂ) hrpos.ne'] at hz
    exact hcirc z (by simpa [Metric.mem_sphere] using hz)
  have hdisc : ‖quotient192 ((R : ℂ) * Complex.exp (θ * Complex.I))‖ ≤
      Real.exp (A + B * (r + 7) * Real.log (r + 7) +
        (distFactorConst193 + firstMomentConst194 + tailExpConst194) * (r + 2) *
          Real.log (r + 2) * Real.log (r + 2)) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le (f := quotient192)
      Metric.isBounded_ball differentiable_quotient192.diffContOnCl hfront
      (subset_closure (by rw [Metric.mem_ball, dist_zero_right]; exact hlt))
  have hlog : (g ((R : ℂ) * Complex.exp (θ * Complex.I))).re =
      Real.log ‖quotient192 ((R : ℂ) * Complex.exp (θ * Complex.I))‖ := by
    rw [← hge, Complex.norm_exp, Real.log_exp]
  rw [hlog]
  refine (Real.log_le_log (norm_pos_iff.mpr (quotient192_ne_zero _)) hdisc).trans ?_
  rw [Real.log_exp]
  -- arithmetic: absorb `r ≤ 4R` into the constant
  have hr7 : r + 7 ≤ 5 * R := by linarith
  have hr2 : r + 2 ≤ 4 * R := by linarith
  have hlogr : Real.log (r + 7) ≤ 3 * Real.log (R + 2) := by
    have h1 : Real.log (r + 7) ≤ Real.log (5 * R) :=
      Real.log_le_log (by linarith) hr7
    have h2 : Real.log (5 * R) ≤ Real.log (5 * (R + 2)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h3 : Real.log (5 * (R + 2)) = Real.log 5 + Real.log (R + 2) :=
      Real.log_mul (by norm_num) (by linarith)
    have h4 : Real.log 5 ≤ 2 * Real.log (R + 2) := by
      have h5 : Real.log 5 ≤ Real.log (R + 2) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    linarith
  have hlogr2 : Real.log (r + 2) ≤ 3 * Real.log (R + 2) := by
    have h1 : Real.log (r + 2) ≤ Real.log (4 * R) := Real.log_le_log (by linarith) hr2
    have h2 : Real.log (4 * R) ≤ Real.log (4 * (R + 2)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h3 : Real.log (4 * (R + 2)) = Real.log 4 + Real.log (R + 2) :=
      Real.log_mul (by norm_num) (by linarith)
    have h4 : Real.log 4 ≤ 2 * Real.log (R + 2) := by
      have h5 : Real.log 4 ≤ Real.log (R + 2) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    linarith
  have hprod1 : B * (r + 7) * Real.log (r + 7) ≤ B * (15 * R * Real.log (R + 2)) := by
    have h1 : (r + 7) * Real.log (r + 7) ≤ (5 * R) * (3 * Real.log (R + 2)) :=
      mul_le_mul hr7 hlogr (Real.log_nonneg (by linarith)) (by linarith)
    calc B * (r + 7) * Real.log (r + 7) = B * ((r + 7) * Real.log (r + 7)) := by ring
      _ ≤ B * ((5 * R) * (3 * Real.log (R + 2))) := mul_le_mul_of_nonneg_left h1 hB
      _ = B * (15 * R * Real.log (R + 2)) := by ring
  have hprod2 : (distFactorConst193 + firstMomentConst194 + tailExpConst194) * (r + 2) *
        Real.log (r + 2) * Real.log (r + 2) ≤
      (distFactorConst193 + firstMomentConst194 + tailExpConst194) *
        (36 * R * (Real.log (R + 2)) ^ 2) := by
    have hK : (0 : ℝ) ≤ distFactorConst193 + firstMomentConst194 + tailExpConst194 := by
      have h1 := distFactorConst193_nonneg
      have h2 := firstMomentConst194_nonneg
      have h3 := tailExpConst194_nonneg
      linarith
    have h1 : (r + 2) * Real.log (r + 2) * Real.log (r + 2) ≤
        (4 * R) * (3 * Real.log (R + 2)) * (3 * Real.log (R + 2)) := by
      refine mul_le_mul (mul_le_mul hr2 hlogr2 (Real.log_nonneg (by linarith)) (by linarith))
        hlogr2 (Real.log_nonneg (by linarith)) (by nlinarith [hRpos, hL1])
    calc (distFactorConst193 + firstMomentConst194 + tailExpConst194) * (r + 2) *
          Real.log (r + 2) * Real.log (r + 2)
        = (distFactorConst193 + firstMomentConst194 + tailExpConst194) *
            ((r + 2) * Real.log (r + 2) * Real.log (r + 2)) := by ring
      _ ≤ (distFactorConst193 + firstMomentConst194 + tailExpConst194) *
            ((4 * R) * (3 * Real.log (R + 2)) * (3 * Real.log (R + 2))) :=
          mul_le_mul_of_nonneg_left h1 hK
      _ = (distFactorConst193 + firstMomentConst194 + tailExpConst194) *
            (36 * R * (Real.log (R + 2)) ^ 2) := by ring
  have hA' : A ≤ A * (R * (Real.log (R + 2)) ^ 2) := by
    have h1 : (1 : ℝ) ≤ R * (Real.log (R + 2)) ^ 2 := by nlinarith
    nlinarith [hA]
  have hstep1 : 15 * B * R * Real.log (R + 2) ≤
      15 * B * R * (Real.log (R + 2)) ^ 2 := by
    have hBR : (0 : ℝ) ≤ 15 * B * R := by
      have h1 : (0 : ℝ) ≤ 15 * B := by nlinarith [hB]
      exact mul_nonneg h1 hRpos.le
    exact mul_le_mul_of_nonneg_left (by nlinarith) hBR
  linarith [hprod1, hprod2, hA', hstep1]

/-- **The exponential factor of the Hadamard product is affine (Wall 1 headline):**
there are `a b : ℂ` with `Ξ z = exp (a z + b) · P_w z` for all `z`. -/
theorem exists_affine_exp_mul_riemannProductWeighted194 :
    ∃ a b : ℂ, ∀ z, riemannXi181 z = Complex.exp (a * z + b) * riemannProductWeighted191 z := by
  obtain ⟨g, hg, hge⟩ :=
    exists_entire_exp_eq_of_zeroFree differentiable_quotient192 quotient192_ne_zero
  obtain ⟨C, R0, hC, hbound⟩ := exists_re_g_le_mul_log_sq194 hge
  obtain ⟨a, b, hab⟩ := exists_affine_of_re_le_mul_log_sq193 hg
    ⟨0, C, R0, fun R hR θ => by
      simpa using hbound R hR θ⟩
  refine ⟨a, b, fun z => ?_⟩
  rw [← quotient192_mul_riemannProductWeighted191 z, ← hge z, hab z]

end

end ProofGen.Erdos479
