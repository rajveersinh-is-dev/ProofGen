module

public import ProofGen.Erdos479.Phase233XiChiEntireLog
public import ProofGen.Erdos479.Phase194XiAffine
public import ProofGen.Erdos479.Phase232StripL

/-!
# Erdős Problem 479: Phase 234 — affine factorisation of `Ξχ` (Phase 194 mirror)

This file proves `XiChiAffineFactorization232` (Phase 232 §5), the `L(s, χ₃)`
analogue of Phase 194 `exists_affine_exp_mul_riemannProductWeighted194`:

`Ξχ z = exp (a + b z) · ∏'_ρ ((1 - z/ρ) exp (z/ρ)) ^ (weight ρ)`

for some `a b : ℂ`, where the product runs over the strip zeros of `L₃` with
`Ξχ`-multiplicity weights.  The proof is the Phase 191/193/194 argument
transported to `XiChi231`:

* distance-factor lower bound for the middle product (Phase 193 mirror, using
  the multiplicity count of Phase 232 §5.1);
* first-moment bound `Σ weight ρ / ‖ρ‖ = O (log²)` (Phase 194 §2 mirror);
* sharp tail lower bound (Phase 193 mirror, fed by the weighted zero sum
  `Σ weight ρ / ‖ρ‖² < ∞` of Phase 232 §5.1);
* circle selection avoiding the zeros (Phase 191 mirror, fed by
  `N_χ(T) ≪ T log T` of Phase 232 §2);
* maximum modulus and `exists_affine_of_re_le_mul_log_sq193`.

Everything is conditional on the Phase 231 strip bound `StripBoundL231`; since
`stripBoundL231_proved232` (Phase 232StripL) discharges it, the capstone
`xiChiAffineFactorization232_proved234` is unconditional.
-/

set_option linter.style.setOption false
set_option linter.style.openClassical false

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset MeasureTheory
open scoped Topology

noncomputable section

/-! ## 1. The L-zero type, weights and the middle set -/

/-- The type of zeros of `L(s, χ₃)` in the open strip (the `Zero190` analogue). -/
abbrev ZeroChi234 : Type := {ρ : ℂ // NontrivialLZero232 ρ}

/-- The multiplicity of a strip zero: the analytic order of `Ξχ`. -/
noncomputable def weightChi234 (ρ : ZeroChi234) : ℕ := zeroWeightChi232 (ρ : ℂ)

theorem weightChi234_nonneg (ρ : ZeroChi234) : (0 : ℝ) ≤ (weightChi234 ρ : ℝ) := by
  positivity

/-- Every strip zero has weight at least one (Phase 232
`one_le_zeroWeightChi232`). -/
theorem one_le_weightChi234 (ρ : ZeroChi234) : 1 ≤ weightChi234 ρ :=
  one_le_zeroWeightChi232 ((XiChi231_eq_zero_iff_nontrivialLZero232 _).mpr ρ.2)

theorem zero234_norm_pos (ρ : ZeroChi234) : 0 < ‖(ρ : ℂ)‖ :=
  norm_pos_iff.mpr (nontrivialLZero232_ne_zero ρ)

/-- The strip zeros of `L₃` with `‖ρ‖ ≤ T` are finite: they sit inside the
compact window `zeroSet232 T` and the zero set of `Ξχ` is discrete. -/
theorem finite_norm_le234 (T : ℝ) : {ρ : ZeroChi234 | ‖(ρ : ℂ)‖ ≤ T}.Finite := by
  have himage : ((fun ρ : ZeroChi234 => (ρ : ℂ)) '' {ρ : ZeroChi234 | ‖(ρ : ℂ)‖ ≤ T}) ⊆
      zeroSet232 T := by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact ⟨ρ.2.1, ρ.2.2.1, le_trans (Complex.abs_im_le_norm _) hρ, ρ.2.2.2⟩
  exact Set.Finite.of_finite_image ((finite_zeroSet232 T).subset himage)
    Subtype.coe_injective.injOn

/-- The finite set of strip zeros with `‖ρ‖ ≤ 2 r`. -/
noncomputable def middleSetChi234 (r : ℝ) : Finset ZeroChi234 :=
  (finite_norm_le234 (2 * r)).toFinset

theorem mem_middleSetChi234 {r : ℝ} {ρ : ZeroChi234} :
    ρ ∈ middleSetChi234 r ↔ ‖(ρ : ℂ)‖ ≤ 2 * r :=
  Set.Finite.mem_toFinset ..

/-- The middle set sits in the zero-count window of radius `2 r`. -/
theorem middleSetChi234_subset_zeroSet (r : ℝ) :
    ∀ z ∈ (middleSetChi234 r).image (Subtype.val : ZeroChi234 → ℂ), z ∈ zeroSet232 (2 * r) := by
  intro z hz
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨ρ.2.1, ρ.2.2.1, le_trans (Complex.abs_im_le_norm _) (mem_middleSetChi234.mp hρ),
    ρ.2.2.2⟩

/-- **Multiplicity count for `L₃`-zeros:** the total weight of the zeros with
`‖ρ‖ ≤ 2 r` is at most `D (r+2) log (r+2)` (Phase 193 mirror via Phase 232
`sum_zeroWeightChi232_le_divisorSum232`). -/
theorem middle_weight_sum_le234 (hstrip : StripBoundL231) (r : ℝ) (hr : 3 ≤ r) :
    ∑ ρ ∈ middleSetChi234 r, (weightChi234 ρ : ℝ) ≤
      7 * (Real.log 7 + 1) * divisorCountConstChi232 hstrip * (r + 2) * Real.log (r + 2) := by
  have h1 : ∑ ρ ∈ middleSetChi234 r, (weightChi234 ρ : ℝ) ≤ (divisorSumChi232 (2 * r + 3) : ℝ) := by
    have h := sum_zeroWeightChi232_le_divisorSum232 (T := 2 * r)
      (U := (middleSetChi234 r).image (Subtype.val : ZeroChi234 → ℂ))
      (middleSetChi234_subset_zeroSet r)
    rwa [Finset.sum_image (fun x _ y _ hxy => Subtype.ext hxy)] at h
  have h2 : (divisorSumChi232 (2 * r + 3) : ℝ) ≤
      divisorCountConstChi232 hstrip * (4 * r + 10) * Real.log (4 * r + 10) := by
    have h := divisorSumChi232_le hstrip (R := 2 * r + 3) (by linarith)
    rwa [show 2 * (2 * r + 3) + 4 = 4 * r + 10 by ring] at h
  refine h1.trans (h2.trans ?_)
  have hD := divisorCountConstChi232_nonneg hstrip
  have hL1 : 1 ≤ Real.log (r + 2) := one_le_log_add_two193 hr
  have hpos : (0 : ℝ) < 4 * r + 10 := by linarith
  have hle : 4 * r + 10 ≤ 7 * (r + 2) := by linarith
  have hlog1 : (0 : ℝ) ≤ Real.log (4 * r + 10) := Real.log_nonneg (by linarith)
  have hlog2 : Real.log (4 * r + 10) ≤ (Real.log 7 + 1) * Real.log (r + 2) := by
    calc Real.log (4 * r + 10) ≤ Real.log (7 * (r + 2)) := Real.log_le_log hpos hle
      _ = Real.log 7 + Real.log (r + 2) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ (Real.log 7 + 1) * Real.log (r + 2) := by
          have hlog7 : (0 : ℝ) ≤ Real.log 7 := Real.log_nonneg (by norm_num)
          nlinarith [mul_nonneg hlog7 (by linarith : (0 : ℝ) ≤ Real.log (r + 2) - 1)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hle hD) hlog2 hlog1 ?_).trans (le_of_eq ?_)
  · positivity
  · ring

/-! ## 2. The dyadic layer and the first-moment bound `Σ weight / ‖ρ‖ = O (log²)` -/

/-- **The `k`-th dyadic layer of the weighted zero sum** is at most `D (k+2) 2^{-k}`
(the Phase 232 layer estimate, extracted). -/
theorem weightLayerChi234_le (hstrip : StripBoundL231) (k : ℕ) :
    ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (k + 1))).toFinset \
        (finite_zeroSet232 ((2 : ℝ) ^ k)).toFinset, weightSummandChi232 ρ
      ≤ divisorWeightConstChi232 hstrip * zeroWeight189 k := by
  have hsum_im : ∀ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (k + 1))).toFinset \
        (finite_zeroSet232 ((2 : ℝ) ^ k)).toFinset, (2 : ℝ) ^ k ≤ |ρ.im| := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hρ
    have hmem : ρ ∈ zeroSet232 ((2 : ℝ) ^ (k + 1)) :=
      (finite_zeroSet232 _).mem_toFinset.mp h1
    exact le_of_lt (not_le.mp fun hle => h2 ((finite_zeroSet232 _).mem_toFinset.mpr
      ⟨hmem.1, hmem.2.1, hle, hmem.2.2.2⟩))
  have hlayer :
      ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (k + 1))).toFinset \
          (finite_zeroSet232 ((2 : ℝ) ^ k)).toFinset, weightSummandChi232 ρ
        ≤ (∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (k + 1))).toFinset \
            (finite_zeroSet232 ((2 : ℝ) ^ k)).toFinset,
              (zeroWeightChi232 ρ : ℝ)) * (1 / 4 : ℝ) ^ k := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ρ hρ => weightSummandChi232_le_of_le_im (hsum_im ρ hρ)
  have hweight :
      ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (k + 1))).toFinset \
          (finite_zeroSet232 ((2 : ℝ) ^ k)).toFinset, (zeroWeightChi232 ρ : ℝ)
        ≤ (divisorSumChi232 ((2 : ℝ) ^ (k + 1) + 3) : ℝ) :=
    sum_zeroWeightChi232_le_divisorSum232 (T := (2 : ℝ) ^ (k + 1)) (U := _)
      (fun z hz => (finite_zeroSet232 _).mem_toFinset.mp (Finset.mem_sdiff.mp hz).1)
  calc ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (k + 1))).toFinset \
          (finite_zeroSet232 ((2 : ℝ) ^ k)).toFinset, weightSummandChi232 ρ
      ≤ (∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (k + 1))).toFinset \
          (finite_zeroSet232 ((2 : ℝ) ^ k)).toFinset, (zeroWeightChi232 ρ : ℝ)) *
          (1 / 4 : ℝ) ^ k := hlayer
    _ ≤ (divisorSumChi232 ((2 : ℝ) ^ (k + 1) + 3) : ℝ) * (1 / 4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hweight (by positivity)
    _ ≤ (divisorWeightConstChi232 hstrip * ((k : ℝ) + 2) * (2 : ℝ) ^ k) *
          (1 / 4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (divisorSumChi232_pow_two_le hstrip k) (by positivity)
    _ = divisorWeightConstChi232 hstrip * zeroWeight189 k := by
        unfold zeroWeight189
        rw [show divisorWeightConstChi232 hstrip * ((k : ℝ) + 2) * (2 : ℝ) ^ k *
              (1 / 4 : ℝ) ^ k =
            divisorWeightConstChi232 hstrip * ((k : ℝ) + 2) *
              ((2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) by ring]
        rw [show (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k by
          rw [← mul_pow]
          norm_num]
        ring

/-- The weighted partial sum increases by at most `D (k+2) 2^{-k}` between
`2^k` and `2^{k+1}`. -/
theorem weightedPartialSumChi232_succ_sub (hstrip : StripBoundL231) (k : ℕ) :
    weightedPartialSumChi232 ((2 : ℝ) ^ (k + 1)) - weightedPartialSumChi232 ((2 : ℝ) ^ k)
      ≤ divisorWeightConstChi232 hstrip * zeroWeight189 k := by
  have hsub : (finite_zeroSet232 ((2 : ℝ) ^ k)).toFinset ⊆
      (finite_zeroSet232 ((2 : ℝ) ^ (k + 1))).toFinset :=
    Set.Finite.toFinset_mono
      (zeroSet232_mono (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
  have hsplit : weightedPartialSumChi232 ((2 : ℝ) ^ (k + 1)) =
      weightedPartialSumChi232 ((2 : ℝ) ^ k) +
        ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (k + 1))).toFinset \
          (finite_zeroSet232 ((2 : ℝ) ^ k)).toFinset, weightSummandChi232 ρ := by
    have h := Finset.sum_sdiff (f := weightSummandChi232) hsub
    simp only [weightedPartialSumChi232]
    rw [← h, add_comm]
  linarith [hsplit, weightLayerChi234_le hstrip k]

/-- **Two-index dyadic telescoping:** for `K ≤ L`, the weighted partial sum grows by
at most `D Σ_{k ∈ [K,L)} (k+2) 2^{-k}` between `2^K` and `2^L`. -/
theorem weightedPartialSumChi232_pow_two_sub_le (hstrip : StripBoundL231) {K L : ℕ}
    (hKL : K ≤ L) :
    weightedPartialSumChi232 ((2 : ℝ) ^ L) - weightedPartialSumChi232 ((2 : ℝ) ^ K) ≤
      divisorWeightConstChi232 hstrip * ∑ k ∈ Finset.Ico K L, zeroWeight189 k := by
  induction L with
  | zero =>
      have hK : K = 0 := Nat.le_zero.mp hKL
      subst hK
      simp
  | succ L ih =>
      rcases Nat.eq_or_lt_of_le hKL with h | h
      · subst h
        simp
      · have hKL' : K ≤ L := Nat.le_of_lt_succ h
        have hstep := weightedPartialSumChi232_succ_sub hstrip L
        have hprev := ih hKL'
        have hsum := Finset.sum_Ico_succ_top hKL' (f := zeroWeight189)
        have hgroup : weightedPartialSumChi232 ((2 : ℝ) ^ (L + 1)) -
              weightedPartialSumChi232 ((2 : ℝ) ^ K) =
            (weightedPartialSumChi232 ((2 : ℝ) ^ (L + 1)) -
              weightedPartialSumChi232 ((2 : ℝ) ^ L)) +
            (weightedPartialSumChi232 ((2 : ℝ) ^ L) -
              weightedPartialSumChi232 ((2 : ℝ) ^ K)) := by ring
        rw [hgroup, hsum]
        have h := add_le_add hstep hprev
        calc (weightedPartialSumChi232 ((2 : ℝ) ^ (L + 1)) -
                weightedPartialSumChi232 ((2 : ℝ) ^ L)) +
              (weightedPartialSumChi232 ((2 : ℝ) ^ L) -
                weightedPartialSumChi232 ((2 : ℝ) ^ K))
            ≤ divisorWeightConstChi232 hstrip * zeroWeight189 L +
                divisorWeightConstChi232 hstrip * ∑ k ∈ Finset.Ico K L, zeroWeight189 k := h
          _ = divisorWeightConstChi232 hstrip *
                (∑ k ∈ Finset.Ico K L, zeroWeight189 k + zeroWeight189 L) := by ring

/-- **First moment of the weighted zero sum, dyadic form:**
`Σ_{ρ : |Im ρ| ≤ 2^K} weight ρ / ‖ρ‖ ≤ 2 W + 4 D Σ_{k<K} (k+2)`. -/
theorem weightedPartialSum_one_div_norm_le234 (hstrip : StripBoundL231) (K : ℕ) :
    ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ≤
      2 * weightedSumBoundChi232 hstrip +
        4 * divisorWeightConstChi232 hstrip * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) := by
  induction K with
  | zero =>
      rw [Finset.sum_range_zero, mul_zero, add_zero]
      have hZ : (finite_zeroSet232 ((2 : ℝ) ^ 0)).toFinset = (finite_zeroSet232 1).toFinset := by
        norm_num
      rw [hZ]
      have hle : ∑ ρ ∈ (finite_zeroSet232 1).toFinset, (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ≤
          2 * ∑ ρ ∈ (finite_zeroSet232 1).toFinset, (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro ρ hρ
        have hmem : ρ ∈ zeroSet232 1 := (finite_zeroSet232 1).mem_toFinset.mp hρ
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
        calc (zeroWeightChi232 ρ : ℝ) / ‖ρ‖
            = (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ^ 2 * ‖ρ‖ := by field_simp
          _ ≤ (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = 2 * ((zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ^ 2) := by ring
      refine hle.trans ?_
      have hW : ∑ ρ ∈ (finite_zeroSet232 1).toFinset, (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ^ 2 =
          weightedPartialSumChi232 1 := rfl
      rw [hW]
      have hb := weightedPartialSumChi232_le_bound232 hstrip 1
      linarith
  | succ K ih =>
      have hsub : (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset ⊆
          (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset :=
        Set.Finite.toFinset_mono
          (zeroSet232_mono (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)))
      have hsplit : ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset,
            (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ =
          ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ +
          ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
            (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ := by
        have h := Finset.sum_sdiff (f := fun ρ : ℂ => (zeroWeightChi232 ρ : ℝ) / ‖ρ‖) hsub
        rw [← h]
        ring
      rw [hsplit]
      have hlayer : ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
            (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ≤
          4 * divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) := by
        have h1 : ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ≤
            (2 : ℝ) ^ (K + 2) * ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, weightSummandChi232 ρ := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro ρ hρ
          have hmem : ρ ∈ zeroSet232 ((2 : ℝ) ^ (K + 1)) :=
            (finite_zeroSet232 _).mem_toFinset.mp (Finset.mem_sdiff.mp hρ).1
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
          have hstep : (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ = ‖ρ‖ * weightSummandChi232 ρ := by
            have hws : weightSummandChi232 ρ = (zeroWeightChi232 ρ : ℝ) / ‖ρ‖ ^ 2 := rfl
            rw [hws]
            have hn : (0 : ℝ) < ‖ρ‖ := by
              rw [norm_pos_iff]
              intro h0
              have h := hmem.1
              rw [h0] at h
              simp at h
            field_simp
          rw [hstep]
          exact mul_le_mul_of_nonneg_right hnorm (weightSummandChi232_nonneg _)
        refine h1.trans ?_
        have h2 := weightLayerChi234_le hstrip K
        have h3 : (2 : ℝ) ^ (K + 2) *
              ∑ ρ ∈ (finite_zeroSet232 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset, weightSummandChi232 ρ ≤
            (2 : ℝ) ^ (K + 2) * (divisorWeightConstChi232 hstrip * zeroWeight189 K) :=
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
      have hstep : (2 * weightedSumBoundChi232 hstrip +
            4 * divisorWeightConstChi232 hstrip * ∑ k ∈ Finset.range K, ((k : ℝ) + 2)) +
            4 * divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) =
          2 * weightedSumBoundChi232 hstrip +
            4 * divisorWeightConstChi232 hstrip * ∑ k ∈ Finset.range (K + 1), ((k : ℝ) + 2) := by
        rw [Finset.sum_range_succ]
        ring
      exact (add_le_add ih hlayer).trans_eq hstep

/-- **First-moment bound for a finite set of zeros inside the disc of radius `2^K`:**
`Σ weight ρ / ‖ρ‖ ≤ 2 W + 4 D (K+2)²`. -/
theorem finset_weight_div_norm_le234 (hstrip : StripBoundL231) {K : ℕ} {u : Finset ZeroChi234}
    (hu : ∀ ρ ∈ u, ‖(ρ : ℂ)‖ ≤ (2 : ℝ) ^ K) :
    ∑ ρ ∈ u, (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ≤
      2 * weightedSumBoundChi232 hstrip +
        4 * divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) ^ 2 := by
  have hsub : u.image (fun ρ : ZeroChi234 => (ρ : ℂ)) ⊆
      (finite_zeroSet232 ((2 : ℝ) ^ K)).toFinset := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    exact (finite_zeroSet232 _).mem_toFinset.mpr
      ⟨ρ.2.1, ρ.2.2.1, le_trans (Complex.abs_im_le_norm _) (hu ρ hρ), ρ.2.2.2⟩
  have hsum : ∑ z ∈ u.image (fun ρ : ZeroChi234 => (ρ : ℂ)), (zeroWeightChi232 z : ℝ) / ‖z‖ =
      ∑ ρ ∈ u, (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ :=
    Finset.sum_image (fun x _ y _ hxy => Subtype.ext hxy)
  rw [← hsum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => by positivity)).trans ?_
  refine (weightedPartialSum_one_div_norm_le234 hstrip K).trans ?_
  have hD := divisorWeightConstChi232_nonneg hstrip
  have hs := sum_range_add_two_le_sq K
  nlinarith

/-- The explicit constant of the first-moment bound. -/
noncomputable def firstMomentConst234 (hstrip : StripBoundL231) : ℝ :=
  2 * weightedSumBoundChi232 hstrip + 144 * divisorWeightConstChi232 hstrip

theorem firstMomentConst234_nonneg (hstrip : StripBoundL231) : 0 ≤ firstMomentConst234 hstrip := by
  unfold firstMomentConst234
  have h1 := weightedSumBoundChi232_nonneg hstrip
  have h2 := divisorWeightConstChi232_nonneg hstrip
  positivity

/-- **First-moment bound over the middle disc:** for `r ≥ 3`,
`Σ_{‖ρ‖ ≤ 2r} weight ρ / ‖ρ‖ ≤ C log² (r+2)`. -/
theorem middle_weight_div_norm_le234 (hstrip : StripBoundL231) {r : ℝ} (hr : 3 ≤ r) :
    ∑ ρ ∈ middleSetChi234 r, (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ≤
      firstMomentConst234 hstrip * (Real.log (r + 2)) ^ 2 := by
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
  have hmain := finset_weight_div_norm_le234 hstrip (K := Nat.log 2 ⌊2 * r⌋₊ + 1)
    (u := middleSetChi234 r)
    (fun ρ hρ => le_trans (mem_middleSetChi234.mp hρ) hKpow)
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
  have hD := divisorWeightConstChi232_nonneg hstrip
  have hW := weightedSumBoundChi232_nonneg hstrip
  have hfin : 2 * weightedSumBoundChi232 hstrip +
        4 * divisorWeightConstChi232 hstrip *
          (((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
      firstMomentConst234 hstrip * (Real.log (r + 2)) ^ 2 := by
    have hL2 : (1 : ℝ) ≤ (Real.log (r + 2)) ^ 2 := by nlinarith
    have h1 : 4 * divisorWeightConstChi232 hstrip *
          (((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
        4 * divisorWeightConstChi232 hstrip * (36 * (Real.log (r + 2)) ^ 2) := by
      nlinarith [hsq, hD]
    have h2 : 2 * weightedSumBoundChi232 hstrip ≤
        2 * weightedSumBoundChi232 hstrip * (Real.log (r + 2)) ^ 2 := by
      nlinarith [hW, hL2]
    calc 2 * weightedSumBoundChi232 hstrip +
          4 * divisorWeightConstChi232 hstrip *
            (((Nat.log 2 ⌊2 * r⌋₊ + 1 : ℕ) : ℝ) + 2) ^ 2
        ≤ 2 * weightedSumBoundChi232 hstrip * (Real.log (r + 2)) ^ 2 +
            4 * divisorWeightConstChi232 hstrip * (36 * (Real.log (r + 2)) ^ 2) := by linarith
      _ = firstMomentConst234 hstrip * (Real.log (r + 2)) ^ 2 := by
          unfold firstMomentConst234
          ring
  exact hfin

/-! ## 3. The distance-factor product lower bound (Phase 193 mirror) -/

/-- The constant `D₁ = 7 (log 7 + 1) D` in the multiplicity bound. -/
noncomputable def weightBoundConst234 (hstrip : StripBoundL231) : ℝ :=
  7 * (Real.log 7 + 1) * divisorCountConstChi232 hstrip

theorem weightBoundConst234_nonneg (hstrip : StripBoundL231) :
    0 ≤ weightBoundConst234 hstrip := by
  unfold weightBoundConst234
  have h1 := divisorCountConstChi232_nonneg hstrip
  have h2 : (0 : ℝ) ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  positivity

/-- The final constant `C = 19 D₁` of the distance-factor bound. -/
noncomputable def distFactorConst234 (hstrip : StripBoundL231) : ℝ :=
  19 * weightBoundConst234 hstrip

theorem distFactorConst234_nonneg (hstrip : StripBoundL231) :
    0 ≤ distFactorConst234 hstrip := by
  unfold distFactorConst234
  exact mul_nonneg (by norm_num) (weightBoundConst234_nonneg hstrip)

/-- **Distance-factor product bound for the middle L-zeros.** On the circle
`‖z‖ = r` (`r ≥ 3`) where every zero is at distance at least `ε = epsilon191 r`,
the weighted product of distance factors over the zeros with `‖ρ‖ ≤ 2r` is at least
`exp (-(C (r+2) log (r+2) log (r+2)))` (Phase 193 `middle_dist_prod_lower193` with
`middle_weight_sum_le234`). -/
theorem middle_dist_prod_lower234 (hstrip : StripBoundL231) (r : ℝ) (hr : 3 ≤ r)
    (z : ℂ) (_hz : ‖z‖ = r)
    (havoid : ∀ ρ : ZeroChi234, epsilon191 r ≤ ‖z - (ρ : ℂ)‖) :
    Real.exp (-(distFactorConst234 hstrip * (r + 2) * Real.log (r + 2) *
        Real.log (r + 2))) ≤
      ∏ ρ ∈ middleSetChi234 r, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ (weightChi234 ρ : ℕ) := by
  have hr0 : 0 < r := by linarith
  have hL1 : 1 ≤ Real.log (r + 2) := one_le_log_add_two193 hr
  have hε0 : 0 < epsilon191 r := epsilon191_pos (by linarith)
  have hε1 : epsilon191 r ≤ 1 := epsilon191_le_one (by linarith)
  have hb0 : 0 < epsilon191 r / (2 * r) := by positivity
  have hb1 : epsilon191 r / (2 * r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hfac : ∀ ρ : ZeroChi234, ‖(ρ : ℂ)‖ ≤ 2 * r →
      (epsilon191 r / (2 * r)) ^ weightChi234 ρ ≤
        (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ weightChi234 ρ := by
    intro ρ hρn
    have hρpos : 0 < ‖(ρ : ℂ)‖ := zero234_norm_pos ρ
    have hratio : epsilon191 r / (2 * r) ≤ ‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ :=
      (div_le_div_of_nonneg_right (havoid ρ) (by positivity)).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) hρpos hρn)
    exact pow_le_pow_left₀ hb0.le hratio _
  have hprod_gen : ∀ s : Finset ZeroChi234, (∀ ρ ∈ s, ‖(ρ : ℂ)‖ ≤ 2 * r) →
      (epsilon191 r / (2 * r)) ^ (∑ ρ ∈ s, weightChi234 ρ) ≤
        ∏ ρ ∈ s, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ (weightChi234 ρ : ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert x s hx ih =>
        intro hs
        rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add]
        exact mul_le_mul (hfac x (hs x (Finset.mem_insert_self x s)))
          (ih fun ρ hρ => hs ρ (Finset.mem_insert_of_mem hρ))
          (by positivity) (by positivity)
  have hprod := hprod_gen (middleSetChi234 r) fun ρ hρ => mem_middleSetChi234.mp hρ
  have hsum_cast : ((∑ ρ ∈ middleSetChi234 r, weightChi234 ρ : ℕ) : ℝ) =
      ∑ ρ ∈ middleSetChi234 r, (weightChi234 ρ : ℝ) := by
    push_cast
    rfl
  have hW : ((∑ ρ ∈ middleSetChi234 r, weightChi234 ρ : ℕ) : ℝ) ≤
      weightBoundConst234 hstrip * (r + 2) * Real.log (r + 2) := by
    rw [hsum_cast]
    have h := middle_weight_sum_le234 hstrip r hr
    simpa only [weightBoundConst234] using h
  have hW0 : 0 ≤ weightBoundConst234 hstrip * (r + 2) * Real.log (r + 2) := by
    have h := weightBoundConst234_nonneg hstrip
    have hL : 0 ≤ Real.log (r + 2) := by linarith
    positivity
  have hlogb : -(19 * Real.log (r + 2)) ≤ Real.log (epsilon191 r / (2 * r)) :=
    log_epsilon_div_two_mul_ge193 r hr
  have hlogb0 : Real.log (epsilon191 r / (2 * r)) ≤ 0 := Real.log_nonpos hb0.le hb1
  have hexp : (epsilon191 r / (2 * r)) ^ (∑ ρ ∈ middleSetChi234 r, weightChi234 ρ) =
      Real.exp (((∑ ρ ∈ middleSetChi234 r, weightChi234 ρ : ℕ) : ℝ) *
        Real.log (epsilon191 r / (2 * r))) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hb0 _)]
  have hexp_lower :
      Real.exp (-(distFactorConst234 hstrip * (r + 2) * Real.log (r + 2) *
          Real.log (r + 2))) ≤
        Real.exp (((∑ ρ ∈ middleSetChi234 r, weightChi234 ρ : ℕ) : ℝ) *
          Real.log (epsilon191 r / (2 * r))) := by
    apply Real.exp_le_exp.mpr
    have h1 : (weightBoundConst234 hstrip * (r + 2) * Real.log (r + 2)) *
          Real.log (epsilon191 r / (2 * r)) ≤
        ((∑ ρ ∈ middleSetChi234 r, weightChi234 ρ : ℕ) : ℝ) *
          Real.log (epsilon191 r / (2 * r)) :=
      mul_le_mul_of_nonpos_right hW hlogb0
    have h2 : (weightBoundConst234 hstrip * (r + 2) * Real.log (r + 2)) *
          (-(19 * Real.log (r + 2))) ≤
        (weightBoundConst234 hstrip * (r + 2) * Real.log (r + 2)) *
          Real.log (epsilon191 r / (2 * r)) :=
      mul_le_mul_of_nonneg_left hlogb hW0
    have h3 : -(distFactorConst234 hstrip * (r + 2) * Real.log (r + 2) *
          Real.log (r + 2)) =
        (weightBoundConst234 hstrip * (r + 2) * Real.log (r + 2)) *
          (-(19 * Real.log (r + 2))) := by
      unfold distFactorConst234
      ring
    linarith
  calc Real.exp (-(distFactorConst234 hstrip * (r + 2) * Real.log (r + 2) *
        Real.log (r + 2)))
      ≤ Real.exp (((∑ ρ ∈ middleSetChi234 r, weightChi234 ρ : ℕ) : ℝ) *
          Real.log (epsilon191 r / (2 * r))) := hexp_lower
    _ = (epsilon191 r / (2 * r)) ^ (∑ ρ ∈ middleSetChi234 r, weightChi234 ρ) := hexp.symm
    _ ≤ ∏ ρ ∈ middleSetChi234 r, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ (weightChi234 ρ : ℕ) := hprod

/-- The norm of a weighted canonical factor in exponential form:
`‖((1 - z/ρ) exp (z/ρ)) ^ w‖ = (‖z - ρ‖/‖ρ‖)^w * exp (w * Re (z/ρ))`. -/
theorem norm_weightedFactorChi232_eq_exp (z : ℂ) (ρ : ZeroChi234) :
    ‖weightedFactorChi232 z ρ‖ =
      (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ weightChi234 ρ *
        Real.exp ((weightChi234 ρ : ℝ) * (z / (ρ : ℂ)).re) := by
  unfold weightedFactorChi232 canonicalFactorChi232 weightChi234
  rw [norm_pow]
  have h : ‖(1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))‖ =
      ‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ * Real.exp (z / (ρ : ℂ)).re := by
    rw [norm_mul, Complex.norm_exp]
    congr 1
    have hρ : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
    rw [show 1 - z / (ρ : ℂ) = ((ρ : ℂ) - z) / (ρ : ℂ) by field_simp]
    rw [norm_div, norm_sub_rev]
  rw [h, mul_pow, ← Real.exp_nat_mul]

/-- **Middle product lower bound for the weighted factors.** On the circle
`‖z‖ = r` (`r ≥ 3`) avoiding all zeros by `epsilon191 r`, the product of the moduli
of the weighted factors over the zeros with `‖ρ‖ ≤ 2r` is at least
`exp (-((D₁ + C₁) (r+2) log² (r+2)))` (Phase 194 `middle_norm_weightedFactor_lower194`). -/
theorem middle_norm_weightedFactor_lower234 (hstrip : StripBoundL231) {r : ℝ} (hr : 3 ≤ r)
    {z : ℂ} (hz : ‖z‖ = r)
    (havoid : ∀ ρ : ZeroChi234, epsilon191 r ≤ ‖z - (ρ : ℂ)‖) :
    Real.exp (-((distFactorConst234 hstrip + firstMomentConst234 hstrip) * (r + 2) *
        Real.log (r + 2) * Real.log (r + 2))) ≤
      ∏ ρ ∈ middleSetChi234 r, ‖weightedFactorChi232 z ρ‖ := by
  have hL0 : (0 : ℝ) ≤ Real.log (r + 2) := by
    have := one_le_log_add_two193 hr
    linarith
  have hdist := middle_dist_prod_lower234 hstrip r hr z hz havoid
  have hprod_eq : ∏ ρ ∈ middleSetChi234 r, ‖weightedFactorChi232 z ρ‖ =
      (∏ ρ ∈ middleSetChi234 r, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ weightChi234 ρ) *
        Real.exp (∑ ρ ∈ middleSetChi234 r, (weightChi234 ρ : ℝ) * (z / (ρ : ℂ)).re) := by
    rw [Finset.prod_congr rfl (fun ρ _ => norm_weightedFactorChi232_eq_exp z ρ),
      Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum_lower : -r * ∑ ρ ∈ middleSetChi234 r, (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ≤
      ∑ ρ ∈ middleSetChi234 r, (weightChi234 ρ : ℝ) * (z / (ρ : ℂ)).re := by
    have hterm : ∀ ρ ∈ middleSetChi234 r,
        -((weightChi234 ρ : ℝ) * (r / ‖(ρ : ℂ)‖)) ≤
          (weightChi234 ρ : ℝ) * (z / (ρ : ℂ)).re := by
      intro ρ _
      have hw : (0 : ℝ) ≤ (weightChi234 ρ : ℝ) := by positivity
      have h1 : -(‖z / (ρ : ℂ)‖) ≤ (z / (ρ : ℂ)).re := by
        have h := (abs_le.mp (Complex.abs_re_le_norm (z / (ρ : ℂ)))).1
        linarith
      have h2 : ‖z / (ρ : ℂ)‖ = r / ‖(ρ : ℂ)‖ := by rw [norm_div, hz]
      rw [h2] at h1
      calc -((weightChi234 ρ : ℝ) * (r / ‖(ρ : ℂ)‖)) =
            (weightChi234 ρ : ℝ) * -(r / ‖(ρ : ℂ)‖) := by ring
        _ ≤ (weightChi234 ρ : ℝ) * (z / (ρ : ℂ)).re := mul_le_mul_of_nonneg_left h1 hw
    have h := Finset.sum_le_sum hterm
    have hneg : ∑ ρ ∈ middleSetChi234 r, -((weightChi234 ρ : ℝ) * (r / ‖(ρ : ℂ)‖)) =
        -r * ∑ ρ ∈ middleSetChi234 r, (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ _
      ring
    rwa [hneg] at h
  have hexp_lower : Real.exp (-(r * (firstMomentConst234 hstrip * (Real.log (r + 2)) ^ 2))) ≤
      Real.exp (∑ ρ ∈ middleSetChi234 r, (weightChi234 ρ : ℝ) * (z / (ρ : ℂ)).re) := by
    apply Real.exp_le_exp.mpr
    have hS := middle_weight_div_norm_le234 hstrip hr
    nlinarith [hsum_lower, hS]
  have hmiddle0 : (0 : ℝ) ≤ ∏ ρ ∈ middleSetChi234 r,
      (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ weightChi234 ρ := by positivity
  have hcomb := mul_le_mul hdist hexp_lower (Real.exp_pos _).le hmiddle0
  rw [hprod_eq]
  refine le_trans ?_ hcomb
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hD := distFactorConst234_nonneg hstrip
  have hF := firstMomentConst234_nonneg hstrip
  have hr2 : r ≤ r + 2 := by linarith
  nlinarith

/-! ## 4. The sharp tail lower bound (Phase 193 mirror) -/

/-- On the complement of `s`, when every remaining zero has `‖ρ‖ ≥ 2R` and
`‖z‖ ≤ R`, we have `‖z/ρ‖ ≤ 1/2` (Phase 190 `norm_div_zero190_le_half` mirror). -/
theorem norm_div_zero_le_half234 (z : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R)
    (s : Finset ZeroChi234) (hs : ∀ ρ, ρ ∉ s → 2 * R ≤ ‖(ρ : ℂ)‖)
    (ρ : {ρ : ZeroChi234 // ρ ∉ s}) : ‖z / ((ρ : ZeroChi234) : ℂ)‖ ≤ 1 / 2 := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hz
  have hρ : 2 * R ≤ ‖((ρ : ZeroChi234) : ℂ)‖ := hs _ ρ.2
  have hρpos : 0 < ‖((ρ : ZeroChi234) : ℂ)‖ := zero234_norm_pos _
  rw [norm_div]
  have h1 : ‖z‖ / ‖((ρ : ZeroChi234) : ℂ)‖ ≤ R / ‖((ρ : ZeroChi234) : ℂ)‖ := by gcongr
  refine h1.trans ?_
  rcases eq_or_lt_of_le hR0 with hR | hR
  · simp [← hR]
  · rw [div_le_iff₀ hρpos]
    linarith

/-- **A finite set of strip zeros with `|Im ρ| ≥ 2^K` has weighted sum at most
`8 D (K+2) 2^{-K}`** (Phase 193 `finset_weightSummand_le_of_im_ge` fed by the
Phase 232 telescoping). -/
theorem finset_weightSummand_le_of_im_ge234 (hstrip : StripBoundL231) {K : ℕ} (hK : 1 ≤ K)
    {u : Finset ZeroChi234}
    (hu : ∀ ρ ∈ u, (2 : ℝ) ^ K ≤ |((ρ : ZeroChi234) : ℂ).im|) :
    ∑ ρ ∈ u, weightSummandChi232 (ρ : ℂ) ≤
      8 * divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by
  classical
  rcases u.eq_empty_or_nonempty with rfl | ⟨ρ0, hρ0⟩
  · simp only [Finset.sum_empty]
    have hD := divisorWeightConstChi232_nonneg hstrip
    have hK2 : (0 : ℝ) ≤ (K : ℝ) + 2 := by positivity
    have h2K : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD) hK2) h2K
  set M : ℝ := ∑ ρ ∈ u, |((ρ : ZeroChi234) : ℂ).im| with hM
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have hLmem : ∀ ρ ∈ u, |((ρ : ZeroChi234) : ℂ).im| ≤ (2 : ℝ) ^ L := by
    intro ρ hρ
    have hsingle : |((ρ : ZeroChi234) : ℂ).im| ≤ M :=
      Finset.single_le_sum (f := fun ρ : ZeroChi234 => |((ρ : ZeroChi234) : ℂ).im|)
        (fun ρ _ => abs_nonneg _) hρ
    linarith
  have hKL : K ≤ L :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      (le_trans (hu ρ0 hρ0) (hLmem ρ0 hρ0))
  set ZL : Finset ℂ := (finite_zeroSet232 ((2 : ℝ) ^ L)).toFinset with hZL
  set ZK : Finset ℂ := (finite_zeroSet232 ((2 : ℝ) ^ (K - 1))).toFinset with hZK
  have hsub : ZK ⊆ ZL :=
    Set.Finite.toFinset_mono
      (zeroSet232_mono (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le K 1).trans hKL)))
  have hnotin : ∀ ρ ∈ u, (ρ : ℂ) ∉ ZK := by
    intro ρ hρ hmem
    have h1 : ((ρ : ZeroChi234) : ℂ) ∈ zeroSet232 ((2 : ℝ) ^ (K - 1)) :=
      (finite_zeroSet232 _).mem_toFinset.mp hmem
    have h2 : |((ρ : ZeroChi234) : ℂ).im| ≤ (2 : ℝ) ^ (K - 1) := h1.2.2.1
    have h3 : (2 : ℝ) ^ (K - 1) < (2 : ℝ) ^ K :=
      pow_lt_pow_right₀ (by norm_num)
        (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hK) Nat.one_pos)
    linarith [hu ρ hρ]
  have hin : ∀ ρ ∈ u, (ρ : ℂ) ∈ ZL := by
    intro ρ hρ
    exact (finite_zeroSet232 _).mem_toFinset.mpr
      ⟨ρ.2.1, ρ.2.2.1, hLmem ρ hρ, ρ.2.2.2⟩
  have hsum_image : ∑ ρ ∈ u, weightSummandChi232 (ρ : ℂ) =
      ∑ z ∈ u.image (fun ρ : ZeroChi234 => (ρ : ℂ)), weightSummandChi232 z := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact Subtype.ext hxy
  have hsub_image : u.image (fun ρ : ZeroChi234 => (ρ : ℂ)) ⊆ ZL \ ZK := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_sdiff.mpr ⟨hin ρ hρ, hnotin ρ hρ⟩
  have hle : ∑ z ∈ u.image (fun ρ : ZeroChi234 => (ρ : ℂ)), weightSummandChi232 z ≤
      ∑ z ∈ ZL \ ZK, weightSummandChi232 z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_image
      (fun z _ _ => weightSummandChi232_nonneg z)
  have hsdiff : ∑ z ∈ ZL \ ZK, weightSummandChi232 z + ∑ z ∈ ZK, weightSummandChi232 z =
      ∑ z ∈ ZL, weightSummandChi232 z :=
    Finset.sum_sdiff hsub
  have hdiff_eq : weightedPartialSumChi232 ((2 : ℝ) ^ L) -
      weightedPartialSumChi232 ((2 : ℝ) ^ (K - 1)) = ∑ z ∈ ZL \ ZK, weightSummandChi232 z := by
    unfold weightedPartialSumChi232
    rw [← hZL, ← hZK]
    linarith [hsdiff]
  have htwo := weightedPartialSumChi232_pow_two_sub_le hstrip ((Nat.sub_le K 1).trans hKL)
  have hgeom := sum_Ico_zeroWeight189_le (K - 1) L
  have hgeom' : ∑ k ∈ Finset.Ico (K - 1) L, zeroWeight189 k ≤
      8 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by
    refine hgeom.trans ?_
    have hcast : (((K - 1 : ℕ)) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub hK]
      norm_num
    have hpow : (1 / 2 : ℝ) ^ (K - 1) = 2 * (1 / 2 : ℝ) ^ K := by
      nth_rewrite 2 [← Nat.sub_add_cancel hK]
      rw [pow_add]
      norm_num
      ring
    rw [hcast, hpow]
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have h2K : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    nlinarith
  calc ∑ ρ ∈ u, weightSummandChi232 (ρ : ℂ)
      = ∑ z ∈ u.image (fun ρ : ZeroChi234 => (ρ : ℂ)), weightSummandChi232 z := hsum_image
    _ ≤ ∑ z ∈ ZL \ ZK, weightSummandChi232 z := hle
    _ = weightedPartialSumChi232 ((2 : ℝ) ^ L) -
          weightedPartialSumChi232 ((2 : ℝ) ^ (K - 1)) := hdiff_eq.symm
    _ ≤ divisorWeightConstChi232 hstrip * ∑ k ∈ Finset.Ico (K - 1) L, zeroWeight189 k := htwo
    _ ≤ divisorWeightConstChi232 hstrip * (8 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_left hgeom' (divisorWeightConstChi232_nonneg hstrip)
    _ = 8 * divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by ring

/-- **Weighted dyadic tail of the zero sum:** for `K ≥ 1`,
`Σ_{|Im ρ| ≥ 2^K} weight ρ / ‖ρ‖² ≤ 8 D (K+2) 2^{-K}`. -/
theorem tsum_weightSummand_tail_le234 (hstrip : StripBoundL231) {K : ℕ} (hK : 1 ≤ K) :
    ∑' ρ : {ρ : ZeroChi234 // (2 : ℝ) ^ K ≤ |((ρ : ZeroChi234) : ℂ).im|},
        weightSummandChi232 ((ρ : ZeroChi234) : ℂ) ≤
      8 * divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by
  refine Real.tsum_le_of_sum_le (fun ρ => weightSummandChi232_nonneg _) ?_
  intro u
  have h := finset_weightSummand_le_of_im_ge234 hstrip hK
    (u := u.image (fun x : {ρ : ZeroChi234 // (2 : ℝ) ^ K ≤
      |((ρ : ZeroChi234) : ℂ).im|} => (x : ZeroChi234)))
    (by
      intro ρ hρ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hρ
      exact x.2)
  rw [Finset.sum_image] at h
  · exact h
  · intro x _ y _ hxy
    exact Subtype.ext hxy

/-- The explicit constant of the sharpened tail bound. -/
noncomputable def tailConstChi234 (hstrip : StripBoundL231) : ℝ :=
  240 * divisorWeightConstChi232 hstrip + 4 * weightedSumBoundChi232 hstrip / Real.log 2

theorem tailConstChi234_nonneg (hstrip : StripBoundL231) : 0 ≤ tailConstChi234 hstrip := by
  unfold tailConstChi234
  have h1 := divisorWeightConstChi232_nonneg hstrip
  have h2 := weightedSumBoundChi232_nonneg hstrip
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : 0 ≤ 4 * weightedSumBoundChi232 hstrip / Real.log 2 := by positivity
  nlinarith

/-- **Weighted tail of the zero sum against the zero count** (Phase 193
`tsum_compl_weightDivNormSq_le` mirror): if every zero outside `s` has `‖ρ‖ ≥ 2R`,
then `Σ_{ρ ∉ s} weight ρ / ‖ρ‖² ≤ C log (R+2) / (R+2)`. -/
theorem tsum_compl_weightDivNormSq_le234 (hstrip : StripBoundL231)
    (s : Finset ZeroChi234) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ ρ, ρ ∉ s → 2 * R ≤ ‖((ρ : ZeroChi234) : ℂ)‖) :
    ∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
        (weightChi234 (ρ : ZeroChi234) : ℝ) / ‖((ρ : ZeroChi234) : ℂ)‖ ^ 2
      ≤ tailConstChi234 hstrip * (Real.log (R + 2) / (R + 2)) := by
  have hden : 0 < R + 2 := by linarith
  have hsummand : ∀ ρ : {ρ : ZeroChi234 // ρ ∉ s},
      (weightChi234 (ρ : ZeroChi234) : ℝ) / ‖((ρ : ZeroChi234) : ℂ)‖ ^ 2 =
        weightSummandChi232 ((ρ : ZeroChi234) : ℂ) := fun ρ => rfl
  rw [tsum_congr hsummand]
  rcases le_total R 2 with hR2 | hR2
  · -- small `R`: uniform zero-sum bound
    have htail : (∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
        weightSummandChi232 ((ρ : ZeroChi234) : ℂ)) ≤ weightedSumBoundChi232 hstrip := by
      refine (Summable.tsum_subtype_le (f := fun ρ : ZeroChi234 =>
        weightSummandChi232 (ρ : ℂ)) (β := {ρ : ZeroChi234 | ρ ∉ s})
        (fun _ => weightSummandChi232_nonneg _) (summable_weightSumChi232 hstrip)).trans ?_
      exact Real.tsum_le_of_sum_le (fun ρ => weightSummandChi232_nonneg _)
        (weightSumChi232_finset_sum_le hstrip)
    have hlog_ge : Real.log 2 / 4 ≤ Real.log (R + 2) / (R + 2) := by
      have h1 : Real.log 2 ≤ Real.log (R + 2) := Real.log_le_log (by norm_num) (by linarith)
      have h2 : (1 : ℝ) / 4 ≤ 1 / (R + 2) := one_div_le_one_div_of_le hden (by linarith)
      have h3 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h4 : Real.log 2 * (1 / 4) ≤ Real.log (R + 2) * (1 / (R + 2)) :=
        mul_le_mul h1 h2 (by norm_num) (le_trans h3 h1)
      simpa [div_eq_mul_inv] using h4
    have hW : weightedSumBoundChi232 hstrip ≤ tailConstChi234 hstrip * (Real.log 2 / 4) := by
      have hD := divisorWeightConstChi232_nonneg hstrip
      have hWs := weightedSumBoundChi232_nonneg hstrip
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      unfold tailConstChi234
      have hexp : (240 * divisorWeightConstChi232 hstrip +
            4 * weightedSumBoundChi232 hstrip / Real.log 2) * (Real.log 2 / 4) =
          60 * divisorWeightConstChi232 hstrip * Real.log 2 + weightedSumBoundChi232 hstrip := by
        field_simp
        ring
      rw [hexp]
      have hnon : 0 ≤ 60 * divisorWeightConstChi232 hstrip * Real.log 2 := by positivity
      linarith
    calc (∑' ρ : {ρ : ZeroChi234 // ρ ∉ s}, weightSummandChi232 ((ρ : ZeroChi234) : ℂ))
        ≤ weightedSumBoundChi232 hstrip := htail
      _ ≤ tailConstChi234 hstrip * (Real.log 2 / 4) := hW
      _ ≤ tailConstChi234 hstrip * (Real.log (R + 2) / (R + 2)) :=
          mul_le_mul_of_nonneg_left hlog_ge (tailConstChi234_nonneg hstrip)
  · -- large `R`
    have hL1 : 1 ≤ Real.log (R + 2) := by
      have h4 : Real.log 4 ≤ Real.log (R + 2) := Real.log_le_log (by norm_num) (by linarith)
      have h14 : (1 : ℝ) ≤ Real.log 4 := by
        rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)]
        linarith [Real.exp_one_lt_three]
      linarith
    have hL0 : 0 ≤ Real.log (R + 2) := le_trans (by norm_num) hL1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set T : ℝ := 2 * R - 1 with hT
    have hT3 : 3 ≤ T := by rw [hT]; linarith
    have hn2 : 2 ≤ ⌊T⌋₊ := by
      have h2T : (2 : ℝ) ≤ T := by linarith
      exact (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ T)).mpr h2T
    have hn0 : ⌊T⌋₊ ≠ 0 := by omega
    set K : ℕ := Nat.log 2 ⌊T⌋₊ with hKdef
    have hK1 : 1 ≤ K := by
      rw [hKdef]
      calc 1 = Nat.log 2 2 := by norm_num
        _ ≤ Nat.log 2 ⌊T⌋₊ := Nat.log_mono_right hn2
    have hKpow : (2 : ℝ) ^ K ≤ T := by
      have h1 : (2 : ℕ) ^ K ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 hn0
      have h2 : ((⌊T⌋₊ : ℕ) : ℝ) ≤ T := Nat.floor_le (by linarith)
      calc (2 : ℝ) ^ K = ((2 : ℕ) ^ K : ℝ) := by push_cast; ring
        _ ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ T := h2
    have hKlt : T < 2 * (2 : ℝ) ^ K := by
      have h1 : ⌊T⌋₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊T⌋₊
      have h2 : T < (⌊T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one T
      have h3 : ((⌊T⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) ^ (K + 1) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h1
      have h4 : ((2 : ℕ) ^ (K + 1) : ℝ) = 2 * (2 : ℝ) ^ K := by
        rw [pow_succ']
        push_cast
        ring
      linarith
    have h2inv : (1 / 2 : ℝ) ^ K ≤ 2 / R := by
      have h1 : (1 / 2 : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ := by
        rw [← inv_pow]
        norm_num
      rw [h1]
      have h2 : ((2 : ℝ) ^ K)⁻¹ < (T / 2)⁻¹ := by
        simpa only [one_div] using
          one_div_lt_one_div_of_lt (a := T / 2) (b := (2 : ℝ) ^ K) (by linarith) (by linarith)
      have h3 : (T / 2)⁻¹ = 2 / T := by rw [inv_div]
      have h4 : 2 / T ≤ 2 / R := by
        apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by rw [hT]; linarith)
      linarith
    have hKle : (K : ℝ) ≤ 1 + Real.log (R + 2) / Real.log 2 := by
      have h1 : (K : ℝ) * Real.log 2 ≤ Real.log (2 * (R + 2)) := by
        have h2Kx : (2 : ℝ) ^ K ≤ 2 * (R + 2) := by linarith
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K) h2Kx
        rwa [Real.log_pow] at h
      have h2 : Real.log (2 * (R + 2)) = Real.log 2 + Real.log (R + 2) :=
        Real.log_mul (by norm_num) (by linarith)
      rw [h2] at h1
      have h3 : ((K : ℝ) - 1) * Real.log 2 ≤ Real.log (R + 2) := by nlinarith
      have h4 : (K : ℝ) - 1 ≤ Real.log (R + 2) / Real.log 2 := (le_div_iff₀ hlog2).mpr h3
      linarith
    have hK2 : (K : ℝ) + 2 ≤ 5 * Real.log (R + 2) := by
      have h1 := log_div_log_two_le_two_mul (x := R + 2) (by linarith)
      have h2 : (K : ℝ) ≤ 1 + 2 * Real.log (R + 2) := by linarith
      nlinarith
    have htail : (∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
        weightSummandChi232 ((ρ : ZeroChi234) : ℂ)) ≤
        8 * divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by
      refine Real.tsum_le_of_sum_le (fun ρ => weightSummandChi232_nonneg _) ?_
      intro u
      have hu : ∀ x ∈ u, (2 : ℝ) ^ K ≤ |(((x : {ρ : ZeroChi234 // ρ ∉ s}) : ZeroChi234) : ℂ).im| := by
        intro x hx
        have hρ : 2 * R ≤ ‖(((x : {ρ : ZeroChi234 // ρ ∉ s}) : ZeroChi234) : ℂ)‖ := hs _ x.2
        have him : 2 * R - 1 ≤ |(((x : {ρ : ZeroChi234 // ρ ∉ s}) : ZeroChi234) : ℂ).im| := by
          have h1 : ‖(((x : {ρ : ZeroChi234 // ρ ∉ s}) : ZeroChi234) : ℂ)‖ ≤
              |(((x : {ρ : ZeroChi234 // ρ ∉ s}) : ZeroChi234) : ℂ).re| +
                |(((x : {ρ : ZeroChi234 // ρ ∉ s}) : ZeroChi234) : ℂ).im| :=
            Complex.norm_le_abs_re_add_abs_im _
          have h2 : |(((x : {ρ : ZeroChi234 // ρ ∉ s}) : ZeroChi234) : ℂ).re| < 1 := by
            rw [abs_of_pos x.1.2.1]
            exact x.1.2.2.1
          have hTp : (2 : ℝ) ^ K ≤ 2 * R - 1 := by linarith
          linarith
        exact le_trans hKpow him
      have h := finset_weightSummand_le_of_im_ge234 hstrip hK1
        (u := u.image (fun x : {ρ : ZeroChi234 // ρ ∉ s} => (x : ZeroChi234)))
        (by
          intro ρ hρ
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hρ
          exact hu x hx)
      rw [Finset.sum_image] at h
      · exact h
      · intro x _ y _ hxy
        exact Subtype.ext hxy
    have hratio : 8 * divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K ≤
        tailConstChi234 hstrip * (Real.log (R + 2) / (R + 2)) := by
      have hD := divisorWeightConstChi232_nonneg hstrip
      have h2inv' : (1 / 2 : ℝ) ^ K ≤ 4 / (R + 2) := by
        refine h2inv.trans ?_
        rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < R) (by linarith : (0 : ℝ) < R + 2)]
        nlinarith
      have hK2' : ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K ≤
          5 * Real.log (R + 2) * (4 / (R + 2)) := by
        have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
        have h2 : (0 : ℝ) ≤ (K : ℝ) + 2 := by positivity
        exact mul_le_mul hK2 h2inv' h1 (by positivity)
      calc 8 * divisorWeightConstChi232 hstrip * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K
          = 8 * divisorWeightConstChi232 hstrip *
              (((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K) := by ring
        _ ≤ 8 * divisorWeightConstChi232 hstrip *
              (5 * Real.log (R + 2) * (4 / (R + 2))) :=
            mul_le_mul_of_nonneg_left hK2' (by positivity)
        _ = 160 * divisorWeightConstChi232 hstrip * (Real.log (R + 2) / (R + 2)) := by
            field_simp
            ring
        _ ≤ 240 * divisorWeightConstChi232 hstrip * (Real.log (R + 2) / (R + 2)) := by
            have hL := div_nonneg hL0 hden.le
            nlinarith [mul_nonneg hD hL]
        _ ≤ tailConstChi234 hstrip * (Real.log (R + 2) / (R + 2)) := by
            apply mul_le_mul_of_nonneg_right _ (div_nonneg hL0 hden.le)
            unfold tailConstChi234
            have hW := weightedSumBoundChi232_nonneg hstrip
            have h2 : 0 ≤ 4 * weightedSumBoundChi232 hstrip / Real.log 2 := by positivity
            linarith
    exact htail.trans hratio

/-- **Sharpened tail lower bound for the multiplicity-weighted canonical product
of `L₃`.** There is `C ≥ 0` such that for `‖z‖ ≤ R` and every finite set `s` of
strip zeros with `‖ρ‖ ≥ 2R` outside `s`, the tail product over the complement is at
least `exp (-C (R+2) log (R+2))` (Phase 193 `exists_tail_lower_bound193` mirror). -/
theorem exists_tail_lower_boundChi234 (hstrip : StripBoundL231) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (s : Finset ZeroChi234) (R : ℝ), ‖z‖ ≤ R →
      (∀ ρ ∈ s, ‖((ρ : ZeroChi234) : ℂ)‖ ≤ 2 * R) →
      (∀ ρ ∉ s, 2 * R ≤ ‖((ρ : ZeroChi234) : ℂ)‖) →
      Real.exp (-(C * (R + 2) * Real.log (R + 2))) ≤
        ∏' ρ : ZeroChi234,
          if ρ ∈ s then 1 else
            ‖((1 - z / ((ρ : ZeroChi234) : ℂ)) * Complex.exp (z / ((ρ : ZeroChi234) : ℂ))) ^
              weightChi234 ρ‖ := by
  refine ⟨(15 / 2) * tailConstChi234 hstrip, ?_, ?_⟩
  · have h := tailConstChi234_nonneg hstrip
    positivity
  intro z s R hz hs hcompl
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hz
  have hL0 : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
  have hC : 0 ≤ tailConstChi234 hstrip := tailConstChi234_nonneg hstrip
  have hratio : (∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
      (weightChi234 (ρ : ZeroChi234) : ℝ) * ‖z / ((ρ : ZeroChi234) : ℂ)‖ ^ 2)
      ≤ tailConstChi234 hstrip * (R + 2) * Real.log (R + 2) := by
    have h1 : (∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
        (weightChi234 (ρ : ZeroChi234) : ℝ) * ‖z / ((ρ : ZeroChi234) : ℂ)‖ ^ 2)
        = ‖z‖ ^ 2 * ∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
            (weightChi234 (ρ : ZeroChi234) : ℝ) / ‖((ρ : ZeroChi234) : ℂ)‖ ^ 2 := by
      rw [← tsum_mul_left]
      exact tsum_congr fun ρ => by
        rw [norm_div, div_pow]
        ring
    have h2 := tsum_compl_weightDivNormSq_le234 hstrip s hR0 hcompl
    have h3 : ‖z‖ ^ 2 * (∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
            (weightChi234 (ρ : ZeroChi234) : ℝ) / ‖((ρ : ZeroChi234) : ℂ)‖ ^ 2)
        ≤ R ^ 2 * (tailConstChi234 hstrip * (Real.log (R + 2) / (R + 2))) :=
      mul_le_mul (by nlinarith [norm_nonneg z]) h2
        (tsum_nonneg fun ρ => by positivity) (sq_nonneg R)
    have h4 : R ^ 2 * (tailConstChi234 hstrip * (Real.log (R + 2) / (R + 2)))
        ≤ tailConstChi234 hstrip * (R + 2) * Real.log (R + 2) := by
      have hR2 : (0 : ℝ) < R + 2 := by linarith
      have hdiv : R ^ 2 / (R + 2) ≤ R + 2 := by
        rw [div_le_iff₀ hR2]
        nlinarith
      calc R ^ 2 * (tailConstChi234 hstrip * (Real.log (R + 2) / (R + 2)))
          = tailConstChi234 hstrip * Real.log (R + 2) * (R ^ 2 / (R + 2)) := by
            field_simp
        _ ≤ tailConstChi234 hstrip * Real.log (R + 2) * (R + 2) :=
            mul_le_mul_of_nonneg_left hdiv (mul_nonneg hC hL0)
        _ = tailConstChi234 hstrip * (R + 2) * Real.log (R + 2) := by ring
    calc (∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
          (weightChi234 (ρ : ZeroChi234) : ℝ) * ‖z / ((ρ : ZeroChi234) : ℂ)‖ ^ 2)
        = ‖z‖ ^ 2 * (∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
            (weightChi234 (ρ : ZeroChi234) : ℝ) / ‖((ρ : ZeroChi234) : ℂ)‖ ^ 2) := h1
      _ ≤ R ^ 2 * (tailConstChi234 hstrip * (Real.log (R + 2) / (R + 2))) := h3
      _ ≤ tailConstChi234 hstrip * (R + 2) * Real.log (R + 2) := h4
  have hsmall : ∀ ρ : {ρ : ZeroChi234 // ρ ∉ s},
      ‖-(z / ((ρ : ZeroChi234) : ℂ))‖ ≤ 1 / 2 := by
    intro ρ
    simpa using norm_div_zero_le_half234 z hz s hcompl ρ
  have hu : Summable fun ρ : {ρ : ZeroChi234 // ρ ∉ s} =>
      (weightChi234 (ρ : ZeroChi234) : ℝ) * ‖-(z / ((ρ : ZeroChi234) : ℂ))‖ ^ 2 := by
    have h := (summable_weightMulRatioSqChi232 hstrip z).subtype
      (fun ρ : ZeroChi234 => ρ ∉ s)
    simpa [Function.comp_def, norm_neg, weightChi234] using h
  have hK : (∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
      (weightChi234 (ρ : ZeroChi234) : ℝ) * ‖-(z / ((ρ : ZeroChi234) : ℂ))‖ ^ 2)
      ≤ tailConstChi234 hstrip * (R + 2) * Real.log (R + 2) := by
    simpa [norm_neg] using hratio
  have hmain := exp_neg_le_norm_tprod_weighted_of_summable_sq
    (u := fun ρ : {ρ : ZeroChi234 // ρ ∉ s} => -(z / ((ρ : ZeroChi234) : ℂ)))
    (w := fun ρ : {ρ : ZeroChi234 // ρ ∉ s} => weightChi234 (ρ : ZeroChi234))
    (fun ρ => one_le_weightChi234 ρ) hu hsmall hK
  have hexp : -(15 / 2) * (tailConstChi234 hstrip * (R + 2) * Real.log (R + 2)) =
      -(((15 / 2) * tailConstChi234 hstrip) * (R + 2) * Real.log (R + 2)) := by ring
  rw [hexp] at hmain
  have hmain' : Real.exp (-(((15 / 2) * tailConstChi234 hstrip) * (R + 2) *
        Real.log (R + 2))) ≤
      ∏' ρ : {ρ : ZeroChi234 // ρ ∉ s},
        ‖canonicalFactorChi232 z (ρ : ZeroChi234) ^ weightChi234 (ρ : ZeroChi234)‖ := by
    simpa only [canonicalFactorChi232, neg_neg, sub_eq_add_neg] using hmain
  have hprod : (∏' ρ : ({ρ : ZeroChi234 | ρ ∉ s} : Set ZeroChi234),
        ‖canonicalFactorChi232 z ρ ^ weightChi234 ρ‖)
      = ∏' ρ : ZeroChi234,
          if ρ ∈ s then 1 else
            ‖((1 - z / ((ρ : ZeroChi234) : ℂ)) * Complex.exp (z / ((ρ : ZeroChi234) : ℂ))) ^
              weightChi234 ρ‖ := by
    refine (tprod_subtype (s := {ρ : ZeroChi234 | ρ ∉ s})
      (f := fun ρ : ZeroChi234 => ‖canonicalFactorChi232 z ρ ^ weightChi234 ρ‖)).trans ?_
    refine tprod_congr fun ρ => ?_
    rw [Set.mulIndicator_apply]
    by_cases h : ρ ∈ s
    · rw [ite_eq_right (by simpa using h), ite_eq_left h]
    · rw [ite_eq_left (by simpa using h), ite_eq_right h]
      rfl
  have hbridge : (∏' ρ : ({ρ : ZeroChi234 | ρ ∉ s} : Set ZeroChi234),
        ‖canonicalFactorChi232 z ρ ^ weightChi234 ρ‖)
      = ∏' ρ : {ρ : ZeroChi234 // ρ ∉ s},
          ‖canonicalFactorChi232 z (ρ : ZeroChi234) ^ weightChi234 (ρ : ZeroChi234)‖ :=
    tprod_congr_subtype (fun ρ : ZeroChi234 => ‖canonicalFactorChi232 z ρ ^ weightChi234 ρ‖)
      (P := fun ρ : ZeroChi234 => ρ ∈ ({ρ : ZeroChi234 | ρ ∉ s} : Set ZeroChi234))
      (Q := fun ρ : ZeroChi234 => ρ ∉ s) (fun _ => Iff.rfl)
  rw [← hprod, hbridge]
  exact hmain'

/-! ## 5. Choosing a circle that avoids the L-zeros (Phase 191 mirror) -/

/-- The forbidden radii in `[R, 2R]`: those within `ε` of `‖ρ‖` for some strip zero. -/
def forbidden234 (R ε : ℝ) : Set ℝ :=
  {t : ℝ | t ∈ Set.Icc R (2 * R) ∧ ∃ ρ : ZeroChi234, |t - ‖((ρ : ZeroChi234) : ℂ)‖| < ε}

/-- The number of strip zeros with `‖ρ‖ ≤ 2R+1` is at most `N_χ(2R+1)`. -/
theorem card_norm_le234_le (R : ℝ) :
    (finite_norm_le234 (2 * R + 1)).toFinset.card ≤ zeroCount232 (2 * R + 1) := by
  have hcard : ((finite_norm_le234 (2 * R + 1)).toFinset.image
        (fun ρ : ZeroChi234 => (ρ : ℂ))).card =
      (finite_norm_le234 (2 * R + 1)).toFinset.card :=
    Finset.card_image_of_injective _ Subtype.coe_injective
  rw [← hcard]
  refine Finset.card_le_card ?_
  intro x hx
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
  rw [Set.Finite.mem_toFinset] at hρ
  rw [Set.Finite.mem_toFinset]
  exact ⟨ρ.2.1, ρ.2.2.1, le_trans (Complex.abs_im_le_norm _) hρ, ρ.2.2.2⟩

/-- The forbidden set is contained in the union of the `2ε`-intervals around the
norms of the zeros with `‖ρ‖ ≤ 2R + 1`. -/
theorem forbidden234_subset_iUnion (R ε : ℝ) (hε1 : ε ≤ 1) :
    forbidden234 R ε ⊆
      ⋃ ρ ∈ (finite_norm_le234 (2 * R + 1)).toFinset,
        Set.Ioo (‖((ρ : ZeroChi234) : ℂ)‖ - ε) (‖((ρ : ZeroChi234) : ℂ)‖ + ε) := by
  rintro t ⟨ht, ρ, hρt⟩
  have hnorm : ‖((ρ : ZeroChi234) : ℂ)‖ ≤ 2 * R + 1 := by
    have hlt : ‖((ρ : ZeroChi234) : ℂ)‖ < t + ε := by
      have h := (abs_lt.mp hρt).1
      linarith
    linarith [ht.2]
  refine Set.mem_iUnion₂.mpr ⟨ρ, ?_, ?_⟩
  · show ρ ∈ (finite_norm_le234 (2 * R + 1)).toFinset
    rw [Set.Finite.mem_toFinset]
    exact hnorm
  · have h := abs_lt.mp hρt
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Measure bound.** The forbidden set has measure at most `2ε · N_χ(2R+1)`. -/
theorem volume_forbidden234_le (R ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    volume (forbidden234 R ε) ≤
      ENNReal.ofReal ((zeroCount232 (2 * R + 1) : ℝ) * (2 * ε)) := by
  have hsub := forbidden234_subset_iUnion R ε hε1
  have hmono : volume (forbidden234 R ε) ≤
      volume (⋃ ρ ∈ (finite_norm_le234 (2 * R + 1)).toFinset,
        Set.Ioo (‖((ρ : ZeroChi234) : ℂ)‖ - ε) (‖((ρ : ZeroChi234) : ℂ)‖ + ε)) :=
    measure_mono hsub
  refine hmono.trans ?_
  have hunion : volume (⋃ ρ ∈ (finite_norm_le234 (2 * R + 1)).toFinset,
        Set.Ioo (‖((ρ : ZeroChi234) : ℂ)‖ - ε) (‖((ρ : ZeroChi234) : ℂ)‖ + ε)) ≤
      ∑ ρ ∈ (finite_norm_le234 (2 * R + 1)).toFinset,
        volume (Set.Ioo (‖((ρ : ZeroChi234) : ℂ)‖ - ε) (‖((ρ : ZeroChi234) : ℂ)‖ + ε)) :=
    measure_biUnion_finset_le _ _
  refine hunion.trans ?_
  have hsum : ∑ ρ ∈ (finite_norm_le234 (2 * R + 1)).toFinset,
        volume (Set.Ioo (‖((ρ : ZeroChi234) : ℂ)‖ - ε) (‖((ρ : ZeroChi234) : ℂ)‖ + ε)) =
      ENNReal.ofReal (((finite_norm_le234 (2 * R + 1)).toFinset.card : ℝ) * (2 * ε)) := by
    have hterm : ∀ ρ ∈ (finite_norm_le234 (2 * R + 1)).toFinset,
        volume (Set.Ioo (‖((ρ : ZeroChi234) : ℂ)‖ - ε) (‖((ρ : ZeroChi234) : ℂ)‖ + ε)) =
          ENNReal.ofReal (2 * ε) := by
      intro ρ _
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hsum]
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_norm_le234_le R

/-- **Selection.** If the forbidden set has measure `< R`, then `[R, 2R]` contains a
radius avoiding every zero by `ε`. -/
theorem exists_radius_avoiding234 (R ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsmall : ENNReal.ofReal ((zeroCount232 (2 * R + 1) : ℝ) * (2 * ε)) < ENNReal.ofReal R) :
    ∃ r ∈ Set.Icc R (2 * R), ∀ ρ : ZeroChi234, ε ≤ |r - ‖((ρ : ZeroChi234) : ℂ)‖| := by
  by_contra h
  push Not at h
  have hcover : Set.Icc R (2 * R) ⊆ forbidden234 R ε := fun t ht => ⟨ht, h t ht⟩
  have hvol : volume (Set.Icc R (2 * R)) ≤ volume (forbidden234 R ε) := measure_mono hcover
  have hIcc : volume (Set.Icc R (2 * R)) = ENNReal.ofReal R := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hIcc] at hvol
  exact absurd (hvol.trans (volume_forbidden234_le R ε hε0 hε1)) (not_le.mpr hsmall)

/-- **Circle transfer.** If `|r - ‖ρ‖| ≥ ε` for every zero `ρ` and `‖z‖ = r`, then
`z` is at distance at least `ε` from every zero (reverse triangle inequality). -/
theorem epsilon_le_norm_sub_of_norm_eq234 (z : ℂ) (ρ : ZeroChi234) {r ε : ℝ}
    (hz : ‖z‖ = r) (h : ε ≤ |r - ‖((ρ : ZeroChi234) : ℂ)‖|) :
    ε ≤ ‖z - ((ρ : ZeroChi234) : ℂ)‖ :=
  h.trans (by
    have htri := abs_norm_sub_norm_le z ((ρ : ZeroChi234) : ℂ)
    rwa [hz] at htri)

/-- Convert the `N_χ(T)` bound at `T = 2R+1` into the `2R+3` form used below. -/
theorem zeroCount232_two_mul_add_one_le234 (hstrip : StripBoundL231) {R : ℝ} (hR : 0 ≤ R) :
    (zeroCount232 (2 * R + 1) : ℝ) ≤
      zeroCountConst232 hstrip * (2 * R + 3) * Real.log (2 * R + 3) := by
  have h := zeroCount232_le_const232 hstrip (2 * R + 1) (by linarith)
  rwa [show 2 * R + 1 + 2 = 2 * R + 3 by ring] at h

/-- Arithmetic for the margin: `N_χ(2R+1)·2ε(R) < R` when `2C < R` and
`N_χ(2R+1) ≤ C(2R+3)log(2R+3)` (Phase 191 `count_mul_epsilon191_lt` mirror). -/
theorem count_mul_epsilon234_lt (hstrip : StripBoundL231) {R : ℝ} (hR : 2 ≤ R)
    (hR2 : 2 * zeroCountConst232 hstrip < R) :
    (zeroCount232 (2 * R + 1) : ℝ) * (2 * epsilon191 R) < R := by
  have hC := zeroCountConst232_nonneg hstrip
  have hN := zeroCount232_two_mul_add_one_le234 hstrip (R := R) (by linarith)
  have hR0 : 0 < R := by linarith
  have hlog : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  have hε0 : 0 ≤ 2 * epsilon191 R := by
    have h : 0 < 8 * R * Real.log (R + 2) := by positivity
    rw [epsilon191]
    positivity
  have hstep : (zeroCount232 (2 * R + 1) : ℝ) * (2 * epsilon191 R) ≤
      (zeroCountConst232 hstrip * (2 * R + 3) * Real.log (2 * R + 3)) * (2 * epsilon191 R) :=
    mul_le_mul_of_nonneg_right hN hε0
  refine hstep.trans_lt ?_
  have hmain : (zeroCountConst232 hstrip * (2 * R + 3) * Real.log (2 * R + 3)) *
        (2 * epsilon191 R) ≤ 2 * zeroCountConst232 hstrip := by
    have hcore := mul_log_two_mul_add_three_le191 hC hR
    have hden : 0 < 8 * R * Real.log (R + 2) := by positivity
    have hrewrite : (zeroCountConst232 hstrip * (2 * R + 3) * Real.log (2 * R + 3)) *
          (2 * epsilon191 R) =
        (zeroCountConst232 hstrip * (2 * R + 3) * Real.log (2 * R + 3) * 2) /
          (8 * R * Real.log (R + 2)) := by
      rw [epsilon191]
      ring
    rw [hrewrite, div_le_iff₀ hden]
    nlinarith [hcore]
  linarith

/-- **(A) Circle selection for L-zeros:** for all sufficiently large `R` there is a
radius `r ∈ [R, 2R]` with `|r - ‖ρ‖| ≥ 1/(8 R log(R+2))` for every strip zero. -/
theorem exists_circle_avoiding_zeros234 (hstrip : StripBoundL231) :
    ∃ R0 : ℝ, ∀ R : ℝ, R0 ≤ R → ∃ r ∈ Set.Icc R (2 * R),
      ∀ ρ : ZeroChi234, epsilon191 R ≤ |r - ‖((ρ : ZeroChi234) : ℂ)‖| := by
  have hC := zeroCountConst232_nonneg hstrip
  refine ⟨max 2 (2 * zeroCountConst232 hstrip + 1), fun R hR => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hRC : 2 * zeroCountConst232 hstrip + 1 ≤ R := le_trans (le_max_right _ _) hR
  refine exists_radius_avoiding234 R (epsilon191 R) (epsilon191_pos hR2).le
    (epsilon191_le_one hR2) ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < R)]
  exact count_mul_epsilon234_lt hstrip hR2 (by linarith)

/-- **(A) Distance corollary for L-zeros.** On the circle of radius `r` from the
selection, every point is at distance `≥ 1/(8 R log(R+2))` from every strip zero. -/
theorem exists_circle_avoiding_zeros_dist234 (hstrip : StripBoundL231) :
    ∃ R0 : ℝ, ∀ R : ℝ, R0 ≤ R → ∃ r ∈ Set.Icc R (2 * R),
      ∀ (z : ℂ) (ρ : ZeroChi234), ‖z‖ = r →
        epsilon191 R ≤ ‖z - ((ρ : ZeroChi234) : ℂ)‖ := by
  obtain ⟨R0, hR0⟩ := exists_circle_avoiding_zeros234 hstrip
  exact ⟨R0, fun R hR => by
    obtain ⟨r, hr, h⟩ := hR0 R hR
    exact ⟨r, hr, fun z ρ hz => epsilon_le_norm_sub_of_norm_eq234 z ρ hz (h ρ)⟩⟩

/-! ## 6. The weighted product on the selected circle (Phase 194 §4 mirror) -/

/-- The constant of the sharp tail bound, extracted. -/
noncomputable def tailExpConst234 (hstrip : StripBoundL231) : ℝ :=
  (exists_tail_lower_boundChi234 hstrip).choose

theorem tailExpConst234_nonneg (hstrip : StripBoundL231) : 0 ≤ tailExpConst234 hstrip :=
  (exists_tail_lower_boundChi234 hstrip).choose_spec.1

/-- The sharp tail bound with the extracted constant. -/
theorem exp_neg_tailExpConst234_le (hstrip : StripBoundL231) (z : ℂ) (s : Finset ZeroChi234)
    (R : ℝ) (hz : ‖z‖ ≤ R) (hs : ∀ ρ ∈ s, ‖((ρ : ZeroChi234) : ℂ)‖ ≤ 2 * R)
    (hc : ∀ ρ ∉ s, 2 * R ≤ ‖((ρ : ZeroChi234) : ℂ)‖) :
    Real.exp (-(tailExpConst234 hstrip * (R + 2) * Real.log (R + 2))) ≤
      ∏' ρ : ZeroChi234,
        if ρ ∈ s then 1 else
          ‖((1 - z / ((ρ : ZeroChi234) : ℂ)) * Complex.exp (z / ((ρ : ZeroChi234) : ℂ))) ^
            weightChi234 ρ‖ :=
  (exists_tail_lower_boundChi234 hstrip).choose_spec.2 z s R hz hs hc

/-- **Splitting the weighted product at the middle set:** on a circle avoiding all
zeros, the modulus of `P_w` is the finite middle product times the tail
`if`-product (Phase 194 `norm_riemannProductWeighted191_split194` mirror). -/
theorem norm_weightedProductChi232_split234 (hstrip : StripBoundL231) {r : ℝ} (hr : 3 ≤ r)
    {z : ℂ} (havoid : ∀ ρ : ZeroChi234, epsilon191 r ≤ ‖z - ((ρ : ZeroChi234) : ℂ)‖) :
    ‖weightedProductChi232 z‖ =
      (∏ ρ ∈ middleSetChi234 r, ‖weightedFactorChi232 z ρ‖) *
        ∏' ρ : ZeroChi234,
          if ρ ∈ middleSetChi234 r then 1 else ‖weightedFactorChi232 z ρ‖ := by
  have hmult : Multipliable (L := SummationFilter.unconditional ZeroChi234)
      (fun ρ : ZeroChi234 => ‖weightedFactorChi232 z ρ‖) :=
    (multipliable_weightedFactorChi232 hstrip z).norm
  have hu : Multipliable (L := SummationFilter.unconditional ZeroChi234)
      (fun ρ : ZeroChi234 => if ρ ∈ middleSetChi234 r then ‖weightedFactorChi232 z ρ‖ else 1) :=
    (hasProd_prod_of_ne_finset_one (s := middleSetChi234 r)
      (fun ρ hρ => by rw [ite_eq_right hρ])).multipliable
  have hw : Multipliable (L := SummationFilter.unconditional ZeroChi234)
      (fun ρ : ZeroChi234 => if ρ ∈ middleSetChi234 r then (‖weightedFactorChi232 z ρ‖)⁻¹
        else 1) :=
    (hasProd_prod_of_ne_finset_one (s := middleSetChi234 r)
      (fun ρ hρ => by rw [ite_eq_right hρ])).multipliable
  have hv : Multipliable (L := SummationFilter.unconditional ZeroChi234)
      (fun ρ : ZeroChi234 => if ρ ∈ middleSetChi234 r then 1 else ‖weightedFactorChi232 z ρ‖) := by
    refine (hmult.mul hw).congr ?_
    intro ρ
    by_cases hρ : ρ ∈ middleSetChi234 r
    · rw [ite_eq_left hρ, ite_eq_left hρ]
      refine mul_inv_cancel₀ (norm_ne_zero_iff.mpr (weightedFactorChi232_ne_zero ?_))
      intro h
      have hε := havoid ρ
      rw [h, sub_self, norm_zero] at hε
      exact absurd hε (not_le.mpr (epsilon191_pos (by linarith)))
    · rw [ite_eq_right hρ, ite_eq_right hρ, mul_one]
  have hmul := hu.tprod_mul hv
  have hprod_u : (∏' ρ : ZeroChi234,
        if ρ ∈ middleSetChi234 r then ‖weightedFactorChi232 z ρ‖ else 1) =
      ∏ ρ ∈ middleSetChi234 r, ‖weightedFactorChi232 z ρ‖ := by
    rw [tprod_eq_prod (s := middleSetChi234 r)]
    · exact Finset.prod_congr rfl fun ρ hρ => by rw [ite_eq_left hρ]
    · intro ρ hρ
      rw [ite_eq_right hρ]
  have hnorm : ‖weightedProductChi232 z‖ =
      ∏' ρ : ZeroChi234, ‖weightedFactorChi232 z ρ‖ := by
    rw [weightedProductChi232_eq_tprod]
    exact (multipliable_weightedFactorChi232 hstrip z).norm_tprod
  calc ‖weightedProductChi232 z‖ = ∏' ρ : ZeroChi234, ‖weightedFactorChi232 z ρ‖ := hnorm
    _ = ∏' ρ : ZeroChi234, ((if ρ ∈ middleSetChi234 r then ‖weightedFactorChi232 z ρ‖ else 1) *
          (if ρ ∈ middleSetChi234 r then 1 else ‖weightedFactorChi232 z ρ‖)) := by
        apply tprod_congr
        intro ρ
        by_cases h : ρ ∈ middleSetChi234 r <;> simp [h]
    _ = (∏' ρ : ZeroChi234,
          if ρ ∈ middleSetChi234 r then ‖weightedFactorChi232 z ρ‖ else 1) *
          ∏' ρ : ZeroChi234,
            if ρ ∈ middleSetChi234 r then 1 else ‖weightedFactorChi232 z ρ‖ := hmul
    _ = (∏ ρ ∈ middleSetChi234 r, ‖weightedFactorChi232 z ρ‖) *
          ∏' ρ : ZeroChi234,
            if ρ ∈ middleSetChi234 r then 1 else ‖weightedFactorChi232 z ρ‖ := by
        rw [hprod_u]

/-- **Weighted product lower bound on a zero-avoiding circle.** On `‖z‖ = r` with
`r ≥ 3` and every zero at distance at least `epsilon191 r`, the weighted product is
bounded below by `exp (-(C (r+2) log² (r+2)))` (Phase 194
`norm_riemannProductWeighted191_lower194` mirror). -/
theorem norm_weightedProduct_lower234 (hstrip : StripBoundL231) {r : ℝ} (hr : 3 ≤ r) {z : ℂ}
    (hz : ‖z‖ = r)
    (havoid : ∀ ρ : ZeroChi234, epsilon191 r ≤ ‖z - ((ρ : ZeroChi234) : ℂ)‖) :
    Real.exp (-((distFactorConst234 hstrip + firstMomentConst234 hstrip +
        tailExpConst234 hstrip) * (r + 2) * Real.log (r + 2) * Real.log (r + 2))) ≤
      ‖weightedProductChi232 z‖ := by
  have hmid := middle_norm_weightedFactor_lower234 hstrip hr hz havoid
  have htail := exp_neg_tailExpConst234_le hstrip z (middleSetChi234 r) r hz.le
    (fun ρ hρ => mem_middleSetChi234.mp hρ)
    (fun ρ hρ => le_of_lt (not_le.mp fun h => hρ (mem_middleSetChi234.mpr h)))
  have htail' : Real.exp (-(tailExpConst234 hstrip * (r + 2) * Real.log (r + 2))) ≤
      ∏' ρ : ZeroChi234,
        if ρ ∈ middleSetChi234 r then 1 else ‖weightedFactorChi232 z ρ‖ := by
    refine htail.trans_eq ?_
    apply tprod_congr
    intro ρ
    by_cases h : ρ ∈ middleSetChi234 r
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      rfl
  rw [norm_weightedProductChi232_split234 hstrip hr havoid]
  have hcomb := mul_le_mul hmid htail' (Real.exp_pos _).le (by positivity)
  refine le_trans ?_ hcomb
  have hL1 : (1 : ℝ) ≤ Real.log (r + 2) := one_le_log_add_two193 hr
  exact exp_neg_add_le_mul_exp_neg (tailExpConst234_nonneg hstrip) (by linarith) hL1

/-- **Circle bound for the quotient** `Ξχ/P_w` on a zero-avoiding circle of radius
`r` (Phase 194 `norm_quotient192_le_on_circle` mirror). -/
theorem norm_quotient233_le_on_circle (hstrip : StripBoundL231) {r A B : ℝ} (hr : 3 ≤ r)
    (hXi : ∀ u : ℂ, ‖u‖ = r →
      ‖XiChi231 u‖ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)))
    {z : ℂ} (hz : ‖z‖ = r)
    (havoid : ∀ ρ : ZeroChi234, epsilon191 r ≤ ‖z - ((ρ : ZeroChi234) : ℂ)‖) :
    ‖quotient233 z‖ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7) +
      (distFactorConst234 hstrip + firstMomentConst234 hstrip + tailExpConst234 hstrip) *
        (r + 2) * Real.log (r + 2) * Real.log (r + 2)) := by
  have hP := norm_weightedProduct_lower234 hstrip hr hz havoid
  have hPpos : 0 < ‖weightedProductChi232 z‖ := lt_of_lt_of_le (Real.exp_pos _) hP
  have hPne : weightedProductChi232 z ≠ 0 := norm_ne_zero_iff.mp hPpos.ne'
  rw [quotient233_of_ne hPne, norm_div, div_le_iff₀ hPpos]
  have hY : Real.exp ((distFactorConst234 hstrip + firstMomentConst234 hstrip +
        tailExpConst234 hstrip) * (r + 2) * Real.log (r + 2) * Real.log (r + 2)) *
      Real.exp (-((distFactorConst234 hstrip + firstMomentConst234 hstrip +
        tailExpConst234 hstrip) * (r + 2) * Real.log (r + 2) * Real.log (r + 2))) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  calc ‖XiChi231 z‖ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)) := hXi z hz
    _ = Real.exp (A + B * (r + 7) * Real.log (r + 7)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)) *
          (Real.exp ((distFactorConst234 hstrip + firstMomentConst234 hstrip +
              tailExpConst234 hstrip) * (r + 2) * Real.log (r + 2) * Real.log (r + 2)) *
            ‖weightedProductChi232 z‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← hY]
        exact mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
    _ = Real.exp (A + B * (r + 7) * Real.log (r + 7) +
          (distFactorConst234 hstrip + firstMomentConst234 hstrip + tailExpConst234 hstrip) *
            (r + 2) * Real.log (r + 2) * Real.log (r + 2)) * ‖weightedProductChi232 z‖ := by
        rw [← mul_assoc, ← Real.exp_add]

/-! ## 7. `Re g = O (R log² R)` and the affine conclusion (Phase 194 §6 mirror) -/

/-- **Subquadratic growth of `Re g`.** If `exp ∘ g = Ξχ / P_w` is the entire zero-free
quotient, then `Re g` is `O (R log² R)` on circles of radius `R` (Phase 194
`exists_re_g_le_mul_log_sq194` mirror). -/
theorem exists_re_g_le_mul_log_sq234 (hstrip : StripBoundL231) {g : ℂ → ℂ}
    (hge : ∀ z, Complex.exp (g z) = quotient233 z) :
    ∃ C R0 : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R0 ≤ R → ∀ θ : ℝ,
      (g (R * Complex.exp (θ * Complex.I))).re ≤ C * R * (Real.log (R + 2)) ^ 2 := by
  obtain ⟨A, B, hA, hB, hXi⟩ := exists_XiChi231_bound_on_circle233 hstrip
  obtain ⟨R0a, hR0a⟩ := exists_circle_avoiding_zeros_dist234 hstrip
  refine ⟨A + 15 * B + 36 * (distFactorConst234 hstrip + firstMomentConst234 hstrip +
    tailExpConst234 hstrip), max R0a 3, ?_, fun R hR θ => ?_⟩
  · have h1 := distFactorConst234_nonneg hstrip
    have h2 := firstMomentConst234_nonneg hstrip
    have h3 := tailExpConst234_nonneg hstrip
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
  have harg : ∀ z : ℂ, ‖z‖ = r → ∀ ρ : ZeroChi234,
      epsilon191 r ≤ ‖z - ((ρ : ZeroChi234) : ℂ)‖ := by
    intro z hz ρ
    exact (epsilon191_antitone193 (by linarith : 2 ≤ R + 1) hr1).trans (hdist z ρ hz)
  -- the quotient is bounded by `exp X` on the circle and hence in the disc
  have hcirc : ∀ z : ℂ, ‖z‖ = r → ‖quotient233 z‖ ≤
      Real.exp (A + B * (r + 7) * Real.log (r + 7) +
        (distFactorConst234 hstrip + firstMomentConst234 hstrip + tailExpConst234 hstrip) *
          (r + 2) * Real.log (r + 2) * Real.log (r + 2)) :=
    fun z hz => norm_quotient233_le_on_circle hstrip hr3 (fun u hu => hXi r hr3 u hu) hz
      (harg z hz)
  have hwnorm : ‖(R : ℂ) * Complex.exp (θ * Complex.I)‖ = R := by
    have hexp : ‖Complex.exp (θ * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
  have hlt : ‖(R : ℂ) * Complex.exp (θ * Complex.I)‖ < r := by
    rw [hwnorm]
    linarith
  have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) r), ‖quotient233 z‖ ≤
      Real.exp (A + B * (r + 7) * Real.log (r + 7) +
        (distFactorConst234 hstrip + firstMomentConst234 hstrip + tailExpConst234 hstrip) *
          (r + 2) * Real.log (r + 2) * Real.log (r + 2)) := by
    intro z hz
    rw [frontier_ball (0 : ℂ) hrpos.ne'] at hz
    exact hcirc z (by simpa [Metric.mem_sphere] using hz)
  have hdisc : ‖quotient233 ((R : ℂ) * Complex.exp (θ * Complex.I))‖ ≤
      Real.exp (A + B * (r + 7) * Real.log (r + 7) +
        (distFactorConst234 hstrip + firstMomentConst234 hstrip + tailExpConst234 hstrip) *
          (r + 2) * Real.log (r + 2) * Real.log (r + 2)) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le (f := quotient233)
      Metric.isBounded_ball (differentiable_quotient233 hstrip).diffContOnCl hfront
      (subset_closure (by rw [Metric.mem_ball, dist_zero_right]; exact hlt))
  have hlog : (g ((R : ℂ) * Complex.exp (θ * Complex.I))).re =
      Real.log ‖quotient233 ((R : ℂ) * Complex.exp (θ * Complex.I))‖ := by
    rw [← hge, Complex.norm_exp, Real.log_exp]
  rw [hlog]
  refine (Real.log_le_log (norm_pos_iff.mpr (quotient233_ne_zero hstrip _)) hdisc).trans ?_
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
  have hprod2 : (distFactorConst234 hstrip + firstMomentConst234 hstrip +
        tailExpConst234 hstrip) * (r + 2) *
        Real.log (r + 2) * Real.log (r + 2) ≤
      (distFactorConst234 hstrip + firstMomentConst234 hstrip + tailExpConst234 hstrip) *
        (36 * R * (Real.log (R + 2)) ^ 2) := by
    have hK : (0 : ℝ) ≤ distFactorConst234 hstrip + firstMomentConst234 hstrip +
        tailExpConst234 hstrip := by
      have h1 := distFactorConst234_nonneg hstrip
      have h2 := firstMomentConst234_nonneg hstrip
      have h3 := tailExpConst234_nonneg hstrip
      linarith
    have h1 : (r + 2) * Real.log (r + 2) * Real.log (r + 2) ≤
        (4 * R) * (3 * Real.log (R + 2)) * (3 * Real.log (R + 2)) := by
      refine mul_le_mul (mul_le_mul hr2 hlogr2 (Real.log_nonneg (by linarith)) (by linarith))
        hlogr2 (Real.log_nonneg (by linarith)) (by nlinarith [hRpos, hL1])
    calc (distFactorConst234 hstrip + firstMomentConst234 hstrip + tailExpConst234 hstrip) *
          (r + 2) * Real.log (r + 2) * Real.log (r + 2)
        = (distFactorConst234 hstrip + firstMomentConst234 hstrip + tailExpConst234 hstrip) *
            ((r + 2) * Real.log (r + 2) * Real.log (r + 2)) := by ring
      _ ≤ (distFactorConst234 hstrip + firstMomentConst234 hstrip + tailExpConst234 hstrip) *
            ((4 * R) * (3 * Real.log (R + 2)) * (3 * Real.log (R + 2))) :=
          mul_le_mul_of_nonneg_left h1 hK
      _ = (distFactorConst234 hstrip + firstMomentConst234 hstrip + tailExpConst234 hstrip) *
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

/-- **Affine factorisation of `Ξχ`** (conditional on `StripBoundL231`): there are
`a b : ℂ` with `Ξχ z = exp (a + b z) · P_w z` for all `z`. -/
theorem exists_affine_exp_mul_weightedProduct234 (hstrip : StripBoundL231) :
    ∃ a b : ℂ, ∀ z, XiChi231 z = Complex.exp (a + b * z) * weightedProductChi232 z := by
  obtain ⟨g, hg, hge⟩ :=
    exists_entire_exp_eq_of_zeroFree (differentiable_quotient233 hstrip)
      (quotient233_ne_zero hstrip)
  obtain ⟨C, R0, hC, hbound⟩ := exists_re_g_le_mul_log_sq234 hstrip hge
  obtain ⟨a, b, hab⟩ := exists_affine_of_re_le_mul_log_sq193 hg
    ⟨0, C, R0, fun R hR θ => by simpa using hbound R hR θ⟩
  refine ⟨b, a, fun z => ?_⟩
  rw [← quotient233_mul_weightedProductChi232 hstrip z, ← hge z, hab z]
  ring_nf

/-- **`XiChiAffineFactorization232` from the strip bound**: the affine factorisation
of `Ξχ` with the weighted product multipliable everywhere. -/
theorem xiChiAffineFactorization232_of_strip232 (hstrip : StripBoundL231) :
    XiChiAffineFactorization232 := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_weightedProduct234 hstrip
  exact ⟨a, b, fun z => by
      simpa [weightedFactorChi232, canonicalFactorChi232] using
        multipliable_weightedFactorChi232 hstrip z,
    hab⟩

/-- **`XiChiAffineFactorization232` proved** (unconditional via
`stripBoundL231_proved232`). -/
theorem xiChiAffineFactorization232_proved234 : XiChiAffineFactorization232 :=
  xiChiAffineFactorization232_of_strip232 stripBoundL231_proved232

end

end ProofGen.Erdos479
