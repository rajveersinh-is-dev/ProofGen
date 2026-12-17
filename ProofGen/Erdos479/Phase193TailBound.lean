module

public import ProofGen.Erdos479.Phase190ProductLowerBound
public import ProofGen.Erdos479.Phase191WeightedProduct

/-!
# Wall 1 (Phase 193): sharp tail bound for the canonical product

Phase 190 bounds the tail of the ζ-zero canonical product below by
`exp (-(15/2) R² K)` with `K` the full zero sum `Σ_ρ 1/‖ρ‖²`.  That loses a factor
`R`: the tail `Σ_{‖ρ‖ > 2R} 1/‖ρ‖²` actually decays like `log R / R` because the
zero count is `N(T) ≪ T log T`.  This phase proves the sharpened bound

`∏' ρ, if ρ ∈ s then 1 else ‖((1 - z/ρ) exp (z/ρ)) ^ weight ρ‖ ≥ exp (-C (R+2) log (R+2))`

for `‖z‖ ≤ R`, where outside the finite set `s` all zeros have `‖ρ‖ ≥ 2R`.

The proof has three layers:

* a per-factor weighted estimate from the Phase 190 one-factor bound;
* a weighted tail estimate for `Σ_ρ weight ρ / ‖ρ‖²` over the zeros with
  `|Im ρ| ≥ 2^K`, obtained from the Phase 191 dyadic count by telescoping;
* the assembly, where `R² · (log R / R) = R log R`.

Everything here is unconditional.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Filter Finset
open scoped Topology

noncomputable section

/-! ## 1. One-factor estimates with multiplicity -/

/-- The logarithm of the canonical factor is at least `-(15/2) ‖u‖²` in the
regime `‖u‖ ≤ 1/2`. -/
theorem log_norm_one_add_mul_exp_neg_ge {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    -(15 / 2) * ‖u‖ ^ 2 ≤ Real.log ‖(1 + u) * Complex.exp (-u)‖ := by
  have hpos : 0 < ‖(1 + u) * Complex.exp (-u)‖ := by
    rw [norm_pos_iff]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h0
    have hu1 : ‖u‖ = 1 := by
      have : u = -1 := by linear_combination h0
      rw [this, norm_neg]
      norm_num
    linarith
  exact (Real.le_log_iff_exp_le hpos).mpr
    (exp_neg_fifteen_mul_sq_le_norm_one_add_mul_exp_neg hu)

/-- The absolute value of the logarithm of the canonical factor is at most
`(15/2) ‖u‖²` in the regime `‖u‖ ≤ 1/2`.  (For the upper bound use
`log x ≤ x - 1 ≤ ‖x - 1‖` and the Phase 190 deviation estimate.) -/
theorem abs_log_norm_one_add_mul_exp_neg_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    |Real.log ‖(1 + u) * Complex.exp (-u)‖| ≤ (15 / 2) * ‖u‖ ^ 2 := by
  have hpos : 0 < ‖(1 + u) * Complex.exp (-u)‖ := by
    rw [norm_pos_iff]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h0
    have hu1 : ‖u‖ = 1 := by
      have : u = -1 := by linear_combination h0
      rw [this, norm_neg]
      norm_num
    linarith
  have hlow := log_norm_one_add_mul_exp_neg_ge hu
  have hup : Real.log ‖(1 + u) * Complex.exp (-u)‖ ≤ (15 / 2) * ‖u‖ ^ 2 := by
    have h1 : Real.log ‖(1 + u) * Complex.exp (-u)‖ ≤ ‖(1 + u) * Complex.exp (-u)‖ - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have h2 : ‖(1 + u) * Complex.exp (-u)‖ - 1 ≤
        ‖(1 + u) * Complex.exp (-u) - 1‖ := by
      have h := norm_sub_norm_le ((1 + u) * Complex.exp (-u)) 1
      rw [norm_one] at h
      linarith
    have h3 : ‖(1 + u) * Complex.exp (-u) - 1‖ ≤ (5 / 2) * ‖u‖ ^ 2 :=
      norm_one_add_mul_exp_neg_sub_one_le hu
    linarith
  rw [abs_le]
  exact ⟨by linarith, hup⟩

/-- **Weighted one-factor estimate.**  For `‖u‖ ≤ 1/2` and any multiplicity `w`,
`‖((1+u) exp (-u)) ^ w‖ ≥ exp (-(15/2) w ‖u‖²)`. -/
theorem exp_neg_fifteen_mul_weight_mul_sq_le_norm_pow (u : ℂ) (w : ℕ)
    (hu : ‖u‖ ≤ 1 / 2) :
    Real.exp (-(15 / 2) * (w : ℝ) * ‖u‖ ^ 2) ≤
      ‖((1 + u) * Complex.exp (-u)) ^ w‖ := by
  have hbase := exp_neg_fifteen_mul_sq_le_norm_one_add_mul_exp_neg hu
  rw [norm_pow]
  calc Real.exp (-(15 / 2) * (w : ℝ) * ‖u‖ ^ 2)
      = Real.exp (-(15 / 2) * ‖u‖ ^ 2) ^ w := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ ‖(1 + u) * Complex.exp (-u)‖ ^ w :=
        pow_le_pow_left₀ (Real.exp_pos _).le hbase w

/-! ## 2. Tail lower bound for the weighted product -/

/-- **Weighted tail lower bound (abstract form).**  For a family `u` with
`Σ w i ‖u i‖² ≤ K` and `‖u i‖ ≤ 1/2` everywhere, the weighted canonical product
`∏ ((1 + u i) exp (-u i)) ^ w i` has modulus at least `exp (-(15/2) K)`. -/
theorem exp_neg_le_norm_tprod_weighted_of_summable_sq {ι : Type*} {u : ι → ℂ}
    {w : ι → ℕ} (hw : ∀ i, 1 ≤ w i)
    (hu : Summable fun i => (w i : ℝ) * ‖u i‖ ^ 2)
    (hsmall : ∀ i, ‖u i‖ ≤ 1 / 2) {K : ℝ}
    (hK : (∑' i, (w i : ℝ) * ‖u i‖ ^ 2) ≤ K) :
    Real.exp (-(15 / 2) * K) ≤ ∏' i, ‖((1 + u i) * Complex.exp (-u i)) ^ w i‖ := by
  have hw0 : ∀ i, (0 : ℝ) ≤ (w i : ℝ) := fun i => by positivity
  -- the unweighted square sum is summable as well
  have hu' : Summable fun i => ‖u i‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hu
    have h1 : (1 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw i
    nlinarith [sq_nonneg ‖u i‖]
  -- the canonical factors never vanish
  have hne : ∀ i, (1 + u i) * Complex.exp (-u i) ≠ 0 := by
    intro i h0
    have h1 : 1 + u i = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h (Complex.exp_ne_zero _)
    have hu1 : ‖u i‖ = 1 := by
      have : u i = -1 := by linear_combination h1
      rw [this, norm_neg]
      norm_num
    linarith [hsmall i]
  have hpos : ∀ i, 0 < ‖(1 + u i) * Complex.exp (-u i)‖ := fun i =>
    norm_pos_iff.mpr (hne i)
  -- deviations of the factors from `1` are summable
  have hdev : Summable fun i => ‖(1 + u i) * Complex.exp (-u i) - 1‖ := by
    refine Summable.of_norm_bounded (g := fun i => (5 / 2) * ‖u i‖ ^ 2)
      (hu'.mul_left (5 / 2)) fun i => ?_
    simpa using norm_one_add_mul_exp_neg_sub_one_le (hsmall i)
  -- hence the logarithms of the factor moduli are summable
  have hlog : Summable fun i => Real.log ‖(1 + u i) * Complex.exp (-u i)‖ := by
    have h := Summable.summable_log_norm_one_add
      (f := fun i => (1 + u i) * Complex.exp (-u i) - 1) hdev
    simpa using h
  -- and so are the weighted logarithms
  have hlogw : Summable fun i =>
      (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖ := by
    refine Summable.of_norm_bounded
      (g := fun i => (15 / 2) * ((w i : ℝ) * ‖u i‖ ^ 2)) (hu.mul_left _) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
    have h := mul_le_mul_of_nonneg_left
      (abs_log_norm_one_add_mul_exp_neg_le (hsmall i)) (hw0 i)
    nlinarith
  -- pointwise lower bound on the weighted logarithms
  have hpoint : ∀ i, -(15 / 2) * ((w i : ℝ) * ‖u i‖ ^ 2) ≤
      (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖ := by
    intro i
    have h := mul_le_mul_of_nonneg_left
      (log_norm_one_add_mul_exp_neg_ge (hsmall i)) (hw0 i)
    nlinarith
  have hle := (hu.mul_left (-(15 / 2))).tsum_le_tsum hpoint hlogw
  have hK' : -(15 / 2) * K ≤ ∑' i, -(15 / 2) * ((w i : ℝ) * ‖u i‖ ^ 2) := by
    rw [tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 15 / 2)
    nlinarith
  have hExp : Real.exp (-(15 / 2) * K) ≤
      Real.exp (∑' i, (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖) :=
    Real.exp_le_exp.mpr (hK'.trans hle)
  have hlogpw : (∑' i, (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖) =
      ∑' i, Real.log (‖(1 + u i) * Complex.exp (-u i)‖ ^ w i) :=
    tsum_congr fun i => (Real.log_pow _ _).symm
  have hlogpw' : Summable fun i =>
      Real.log (‖(1 + u i) * Complex.exp (-u i)‖ ^ w i) :=
    hlogw.congr fun i => (Real.log_pow _ _).symm
  have htprod : Real.exp (∑' i, (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖) =
      ∏' i, ‖((1 + u i) * Complex.exp (-u i)) ^ w i‖ := by
    rw [hlogpw]
    rw [Real.rexp_tsum_eq_tprod
      (f := fun i => ‖(1 + u i) * Complex.exp (-u i)‖ ^ w i)
      (fun i => pow_pos (hpos i) _) hlogpw']
    exact tprod_congr fun i => by rw [norm_pow]
  exact hExp.trans_eq htprod

/-! ## 3. Dyadic tails of the weighted zero sum -/

/-- **The `k`-th dyadic layer of the weighted zero sum** is at most
`D (k+2) 2^{-k}`: each term is at most `weight ρ · 4^{-k}` and the total weight
in the layer is at most the divisor sum on the disc of radius `2^{k+1} + 3`. -/
theorem weightLayer191_le (k : ℕ) :
    ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (k + 1))).toFinset \
        (finite_zeroSet182 ((2 : ℝ) ^ k)).toFinset, weightSummand191 ρ
      ≤ divisorWeightConst191 * zeroWeight189 k := by
  have hsum_im : ∀ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (k + 1))).toFinset \
        (finite_zeroSet182 ((2 : ℝ) ^ k)).toFinset, (2 : ℝ) ^ k ≤ |ρ.im| := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hρ
    have hmem : ρ ∈ zeroSet182 ((2 : ℝ) ^ (k + 1)) :=
      (finite_zeroSet182 _).mem_toFinset.mp h1
    exact le_of_lt (not_le.mp fun hle => h2 ((finite_zeroSet182 _).mem_toFinset.mpr
      ⟨hmem.1, hmem.2.1, hle, hmem.2.2.2⟩))
  have hlayer :
      ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (k + 1))).toFinset \
          (finite_zeroSet182 ((2 : ℝ) ^ k)).toFinset, weightSummand191 ρ
        ≤ (∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (k + 1))).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ k)).toFinset,
              (zeroWeight191 ρ : ℝ)) * (1 / 4 : ℝ) ^ k := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ρ hρ => weightSummand191_le_of_le_im (hsum_im ρ hρ)
  have hweight :
      ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (k + 1))).toFinset \
          (finite_zeroSet182 ((2 : ℝ) ^ k)).toFinset, (zeroWeight191 ρ : ℝ)
        ≤ (divisorSum191 ((2 : ℝ) ^ (k + 1) + 3) : ℝ) :=
    sum_zeroWeight_le_divisorSum191 (T := (2 : ℝ) ^ (k + 1)) (U := _)
      (fun z hz => (finite_zeroSet182 _).mem_toFinset.mp (Finset.mem_sdiff.mp hz).1)
  calc ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (k + 1))).toFinset \
          (finite_zeroSet182 ((2 : ℝ) ^ k)).toFinset, weightSummand191 ρ
      ≤ (∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (k + 1))).toFinset \
          (finite_zeroSet182 ((2 : ℝ) ^ k)).toFinset,
            (zeroWeight191 ρ : ℝ)) * (1 / 4 : ℝ) ^ k := hlayer
    _ ≤ (divisorSum191 ((2 : ℝ) ^ (k + 1) + 3) : ℝ) * (1 / 4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hweight (by positivity)
    _ ≤ (divisorWeightConst191 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) *
          (1 / 4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (divisorSum191_pow_two_le k) (by positivity)
    _ = divisorWeightConst191 * zeroWeight189 k := by
        unfold zeroWeight189
        rw [show divisorWeightConst191 * ((k : ℝ) + 2) * (2 : ℝ) ^ k *
              (1 / 4 : ℝ) ^ k =
            divisorWeightConst191 * ((k : ℝ) + 2) *
              ((2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) by ring]
        rw [show (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k by
          rw [← mul_pow]
          norm_num]
        ring

/-- The weighted partial sum increases by at most `D (k+2) 2^{-k}` between
`2^k` and `2^{k+1}`. -/
theorem weightedPartialSum191_succ_sub (k : ℕ) :
    weightedPartialSum191 ((2 : ℝ) ^ (k + 1)) - weightedPartialSum191 ((2 : ℝ) ^ k)
      ≤ divisorWeightConst191 * zeroWeight189 k := by
  have hsub : (finite_zeroSet182 ((2 : ℝ) ^ k)).toFinset ⊆
      (finite_zeroSet182 ((2 : ℝ) ^ (k + 1))).toFinset :=
    Set.Finite.toFinset_mono
      (zeroSet182_mono (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
  have hsplit : weightedPartialSum191 ((2 : ℝ) ^ (k + 1)) =
      weightedPartialSum191 ((2 : ℝ) ^ k) +
        ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (k + 1))).toFinset \
          (finite_zeroSet182 ((2 : ℝ) ^ k)).toFinset, weightSummand191 ρ := by
    have h := Finset.sum_sdiff (f := weightSummand191) hsub
    simp only [weightedPartialSum191]
    rw [← h, add_comm]
  linarith [hsplit, weightLayer191_le k]

/-- **Two-index dyadic telescoping:** for `K ≤ L`, the weighted partial sum grows by
at most `D Σ_{k ∈ [K,L)} (k+2) 2^{-k}` between `2^K` and `2^L`. -/
theorem weightedPartialSum191_pow_two_sub_le {K L : ℕ} (hKL : K ≤ L) :
    weightedPartialSum191 ((2 : ℝ) ^ L) - weightedPartialSum191 ((2 : ℝ) ^ K) ≤
      divisorWeightConst191 * ∑ k ∈ Finset.Ico K L, zeroWeight189 k := by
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
        have hstep := weightedPartialSum191_succ_sub L
        have hprev := ih hKL'
        have hsum := Finset.sum_Ico_succ_top hKL' (f := zeroWeight189)
        have hgroup : weightedPartialSum191 ((2 : ℝ) ^ (L + 1)) -
              weightedPartialSum191 ((2 : ℝ) ^ K) =
            (weightedPartialSum191 ((2 : ℝ) ^ (L + 1)) -
              weightedPartialSum191 ((2 : ℝ) ^ L)) +
            (weightedPartialSum191 ((2 : ℝ) ^ L) -
              weightedPartialSum191 ((2 : ℝ) ^ K)) := by ring
        rw [hgroup, hsum]
        have h := add_le_add hstep hprev
        calc (weightedPartialSum191 ((2 : ℝ) ^ (L + 1)) -
                weightedPartialSum191 ((2 : ℝ) ^ L)) +
              (weightedPartialSum191 ((2 : ℝ) ^ L) -
                weightedPartialSum191 ((2 : ℝ) ^ K))
            ≤ divisorWeightConst191 * zeroWeight189 L +
                divisorWeightConst191 * ∑ k ∈ Finset.Ico K L, zeroWeight189 k := h
          _ = divisorWeightConst191 *
                (∑ k ∈ Finset.Ico K L, zeroWeight189 k + zeroWeight189 L) := by ring

/-- The comparison series `Σ (j+1) 2^{-j}` has partial sums at most `4`. -/
theorem sum_range_add_one_mul_half_pow_le (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j ≤ 4 := by
  have hexact : ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j =
      4 - (2 * (n : ℝ) + 4) * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        push_cast
        ring
  rw [hexact]
  have h : (0 : ℝ) ≤ (2 * (n : ℝ) + 4) * (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- **Geometric tail of the comparison series:**
`Σ_{k ∈ [K,L)} (k+2) 2^{-k} ≤ 4 (K+2) 2^{-K}`. -/
theorem sum_Ico_zeroWeight189_le (K L : ℕ) :
    ∑ k ∈ Finset.Ico K L, zeroWeight189 k ≤ 4 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hterm : ∀ j, zeroWeight189 (K + j) =
      (1 / 2 : ℝ) ^ K * (((K : ℝ) + (j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) := by
    intro j
    unfold zeroWeight189
    rw [pow_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
  have hmain : ∑ j ∈ Finset.range (L - K), ((K : ℝ) + (j : ℝ) + 2) * (1 / 2 : ℝ) ^ j
      ≤ 4 * ((K : ℝ) + 2) := by
    calc ∑ j ∈ Finset.range (L - K), ((K : ℝ) + (j : ℝ) + 2) * (1 / 2 : ℝ) ^ j
        ≤ ∑ j ∈ Finset.range (L - K),
            (((K : ℝ) + 2) * ((j : ℝ) + 1)) * (1 / 2 : ℝ) ^ j := by
          apply Finset.sum_le_sum
          intro j _
          have hle : (K : ℝ) + (j : ℝ) + 2 ≤ ((K : ℝ) + 2) * ((j : ℝ) + 1) := by
            have hj : (0 : ℝ) ≤ (j : ℝ) := by positivity
            have hK : (0 : ℝ) ≤ (K : ℝ) + 2 := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ((K : ℝ) + 2) *
            ∑ j ∈ Finset.range (L - K), ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((K : ℝ) + 2) * 4 :=
          mul_le_mul_of_nonneg_left (sum_range_add_one_mul_half_pow_le _) (by positivity)
      _ = 4 * ((K : ℝ) + 2) := by ring
  calc (1 / 2 : ℝ) ^ K * ∑ j ∈ Finset.range (L - K), ((K : ℝ) + (j : ℝ) + 2) * (1 / 2 : ℝ) ^ j
      ≤ (1 / 2 : ℝ) ^ K * (4 * ((K : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 4 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by ring

/-- A finite set of zeros all of whose imaginary parts are `≥ 2^K` (`K ≥ 1`) has
weighted sum at most `8 D (K+2) 2^{-K}`. -/
theorem finset_weightSummand_le_of_im_ge {K : ℕ} (hK : 1 ≤ K) {u : Finset Zero190}
    (hu : ∀ ρ ∈ u, (2 : ℝ) ^ K ≤ |((ρ : Zero190) : ℂ).im|) :
    ∑ ρ ∈ u, weightSummand191 (ρ : ℂ) ≤
      8 * divisorWeightConst191 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by
  classical
  rcases u.eq_empty_or_nonempty with rfl | ⟨ρ0, hρ0⟩
  · simp only [Finset.sum_empty]
    have hD := divisorWeightConst191_nonneg
    have hK2 : (0 : ℝ) ≤ (K : ℝ) + 2 := by positivity
    have h2K : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD) hK2) h2K
  -- choose `L` with all `|Im| ≤ 2^L`
  set M : ℝ := ∑ ρ ∈ u, |((ρ : Zero190) : ℂ).im| with hM
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have hLmem : ∀ ρ ∈ u, |((ρ : Zero190) : ℂ).im| ≤ (2 : ℝ) ^ L := by
    intro ρ hρ
    have hsingle : |((ρ : Zero190) : ℂ).im| ≤ M :=
      Finset.single_le_sum (f := fun ρ : Zero190 => |((ρ : Zero190) : ℂ).im|)
        (fun ρ _ => abs_nonneg _) hρ
    linarith
  have hKL : K ≤ L :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      (le_trans (hu ρ0 hρ0) (hLmem ρ0 hρ0))
  set ZL : Finset ℂ := (finite_zeroSet182 ((2 : ℝ) ^ L)).toFinset with hZL
  set ZK : Finset ℂ := (finite_zeroSet182 ((2 : ℝ) ^ (K - 1))).toFinset with hZK
  have hsub : ZK ⊆ ZL :=
    Set.Finite.toFinset_mono
      (zeroSet182_mono (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le K 1).trans hKL)))
  have hnotin : ∀ ρ ∈ u, (ρ : ℂ) ∉ ZK := by
    intro ρ hρ hmem
    have h1 : ((ρ : Zero190) : ℂ) ∈ zeroSet182 ((2 : ℝ) ^ (K - 1)) :=
      (finite_zeroSet182 _).mem_toFinset.mp hmem
    have h2 : |((ρ : Zero190) : ℂ).im| ≤ (2 : ℝ) ^ (K - 1) := h1.2.2.1
    have h3 : (2 : ℝ) ^ (K - 1) < (2 : ℝ) ^ K :=
      pow_lt_pow_right₀ (by norm_num) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hK) Nat.one_pos)
    linarith [hu ρ hρ]
  have hin : ∀ ρ ∈ u, (ρ : ℂ) ∈ ZL := by
    intro ρ hρ
    exact (finite_zeroSet182 _).mem_toFinset.mpr
      ⟨ρ.2.1, ρ.2.2.1, hLmem ρ hρ, ρ.2.2.2⟩
  have hsum_image : ∑ ρ ∈ u, weightSummand191 (ρ : ℂ) =
      ∑ z ∈ u.image (fun ρ : Zero190 => (ρ : ℂ)), weightSummand191 z := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact Subtype.ext hxy
  have hsub_image : u.image (fun ρ : Zero190 => (ρ : ℂ)) ⊆ ZL \ ZK := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_sdiff.mpr ⟨hin ρ hρ, hnotin ρ hρ⟩
  have hle : ∑ z ∈ u.image (fun ρ : Zero190 => (ρ : ℂ)), weightSummand191 z ≤
      ∑ z ∈ ZL \ ZK, weightSummand191 z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_image (fun z _ _ => weightSummand191_nonneg z)
  have hsdiff : ∑ z ∈ ZL \ ZK, weightSummand191 z + ∑ z ∈ ZK, weightSummand191 z =
      ∑ z ∈ ZL, weightSummand191 z :=
    Finset.sum_sdiff hsub
  have hdiff_eq : weightedPartialSum191 ((2 : ℝ) ^ L) -
      weightedPartialSum191 ((2 : ℝ) ^ (K - 1)) = ∑ z ∈ ZL \ ZK, weightSummand191 z := by
    unfold weightedPartialSum191
    rw [← hZL, ← hZK]
    linarith [hsdiff]
  have htwo := weightedPartialSum191_pow_two_sub_le (K := K - 1) (L := L)
    ((Nat.sub_le K 1).trans hKL)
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
  calc ∑ ρ ∈ u, weightSummand191 (ρ : ℂ)
      = ∑ z ∈ u.image (fun ρ : Zero190 => (ρ : ℂ)), weightSummand191 z := hsum_image
    _ ≤ ∑ z ∈ ZL \ ZK, weightSummand191 z := hle
    _ = weightedPartialSum191 ((2 : ℝ) ^ L) -
          weightedPartialSum191 ((2 : ℝ) ^ (K - 1)) := hdiff_eq.symm
    _ ≤ divisorWeightConst191 * ∑ k ∈ Finset.Ico (K - 1) L, zeroWeight189 k := htwo
    _ ≤ divisorWeightConst191 * (8 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_left hgeom' divisorWeightConst191_nonneg
    _ = 8 * divisorWeightConst191 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by ring

/-- **Weighted dyadic tail of the zero sum:** for `K ≥ 1`,
`Σ_{|Im ρ| ≥ 2^K} weight ρ / ‖ρ‖² ≤ 8 D (K+2) 2^{-K}`. -/
theorem tsum_weightSummand_tail_le {K : ℕ} (hK : 1 ≤ K) :
    ∑' ρ : {ρ : Zero190 // (2 : ℝ) ^ K ≤ |((ρ : Zero190) : ℂ).im|},
        weightSummand191 ((ρ : Zero190) : ℂ) ≤
      8 * divisorWeightConst191 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by
  refine Real.tsum_le_of_sum_le (fun ρ => weightSummand191_nonneg _) ?_
  intro u
  have h := finset_weightSummand_le_of_im_ge hK
    (u := u.image (fun x : {ρ : Zero190 // (2 : ℝ) ^ K ≤ |((ρ : Zero190) : ℂ).im|} =>
      (x : Zero190)))
    (by
      intro ρ hρ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hρ
      exact x.2)
  rw [Finset.sum_image] at h
  · exact h
  · intro x _ y _ hxy
    exact Subtype.ext hxy

/-! ## 4. The weighted tail sum over the complement of a finite set -/

/-- The explicit constant of the sharpened tail bound. -/
def tailConst193 : ℝ :=
  240 * divisorWeightConst191 + 4 * weightedSumBound191 / Real.log 2

theorem tailConst193_nonneg : 0 ≤ tailConst193 := by
  unfold tailConst193
  have h1 := divisorWeightConst191_nonneg
  have h2 := weightedSumBound191_nonneg
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : 0 ≤ 4 * weightedSumBound191 / Real.log 2 := by positivity
  nlinarith

/-- `log x / log 2 ≤ 2 log x` for `x ≥ 1` (since `1 ≤ 2 log 2`). -/
theorem log_div_log_two_le_two_mul {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / Real.log 2 ≤ 2 * Real.log x := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h12 : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  rw [div_le_iff₀ h2]
  have hmul := mul_le_mul_of_nonneg_right h12 hx0
  nlinarith

/-- **Weighted tail of the zero sum against the zero count:** if every zero
outside the finite set `s` has `‖ρ‖ ≥ 2R`, then
`Σ_{ρ ∉ s} weight ρ / ‖ρ‖² ≤ C log (R+2) / (R+2)`.

For `R ≥ 2` we split at `2^K ≤ 2R - 1 < 2^{K+1}`: the geometric tail gives
`Σ_{k ≥ K} (k+2) 2^{-k} ≤ 8 (K+2) 2^{-K}`, while `2^{-K} ≤ 2/R` and
`K + 2 ≤ 5 log (R+2)` from the zero count.  For `R ≤ 2` we use the uniform bound. -/
theorem tsum_compl_weightDivNormSq_le (s : Finset Zero190) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ ρ, ρ ∉ s → 2 * R ≤ ‖((ρ : Zero190) : ℂ)‖) :
    ∑' ρ : {ρ : Zero190 // ρ ∉ s}, (weight190 ρ : ℝ) / ‖((ρ : Zero190) : ℂ)‖ ^ 2
      ≤ tailConst193 * (Real.log (R + 2) / (R + 2)) := by
  have hden : 0 < R + 2 := by linarith
  have hsummand : ∀ ρ : {ρ : Zero190 // ρ ∉ s},
      (weight190 (ρ : Zero190) : ℝ) / ‖((ρ : Zero190) : ℂ)‖ ^ 2 =
        weightSummand191 ((ρ : Zero190) : ℂ) := fun ρ => rfl
  rw [tsum_congr hsummand]
  rcases le_total R 2 with hR2 | hR2
  · -- small `R`: uniform zero-sum bound
    have htail : (∑' ρ : {ρ : Zero190 // ρ ∉ s}, weightSummand191 ((ρ : Zero190) : ℂ))
        ≤ weightedSumBound191 := by
      refine (Summable.tsum_subtype_le (f := fun ρ : Zero190 => weightSummand191 (ρ : ℂ))
        (β := {ρ : Zero190 | ρ ∉ s}) (fun _ => weightSummand191_nonneg _)
        summable_weightSum191).trans ?_
      exact Real.tsum_le_of_sum_le (fun ρ => weightSummand191_nonneg _)
        (fun u => weightSum191_finset_sum_le u)
    have hlog_ge : Real.log 2 / 4 ≤ Real.log (R + 2) / (R + 2) := by
      have h1 : Real.log 2 ≤ Real.log (R + 2) := Real.log_le_log (by norm_num) (by linarith)
      have h2 : (1 : ℝ) / 4 ≤ 1 / (R + 2) := one_div_le_one_div_of_le hden (by linarith)
      have h3 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h4 : Real.log 2 * (1 / 4) ≤ Real.log (R + 2) * (1 / (R + 2)) :=
        mul_le_mul h1 h2 (by norm_num) (le_trans h3 h1)
      simpa [div_eq_mul_inv] using h4
    have hW : weightedSumBound191 ≤ tailConst193 * (Real.log 2 / 4) := by
      have hD := divisorWeightConst191_nonneg
      have hWs := weightedSumBound191_nonneg
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      unfold tailConst193
      have hexp : (240 * divisorWeightConst191 + 4 * weightedSumBound191 / Real.log 2) *
            (Real.log 2 / 4) =
          60 * divisorWeightConst191 * Real.log 2 + weightedSumBound191 := by
        field_simp
        ring
      rw [hexp]
      have hnon : 0 ≤ 60 * divisorWeightConst191 * Real.log 2 := by positivity
      linarith
    calc (∑' ρ : {ρ : Zero190 // ρ ∉ s}, weightSummand191 ((ρ : Zero190) : ℂ))
        ≤ weightedSumBound191 := htail
      _ ≤ tailConst193 * (Real.log 2 / 4) := hW
      _ ≤ tailConst193 * (Real.log (R + 2) / (R + 2)) :=
          mul_le_mul_of_nonneg_left hlog_ge tailConst193_nonneg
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
    -- `K` is at most `1 + log₂ (R+2)`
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
    have htail : (∑' ρ : {ρ : Zero190 // ρ ∉ s}, weightSummand191 ((ρ : Zero190) : ℂ))
        ≤ 8 * divisorWeightConst191 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by
      refine Real.tsum_le_of_sum_le (fun ρ => weightSummand191_nonneg _) ?_
      intro u
      have hu : ∀ x ∈ u, (2 : ℝ) ^ K ≤ |(((x : Zero190)) : ℂ).im| := by
        intro x hx
        have hρ : 2 * R ≤ ‖((x : Zero190) : ℂ)‖ := hs (x : Zero190) x.2
        have him : 2 * R - 1 ≤ |((x : Zero190) : ℂ).im| := by
          have h1 : ‖((x : Zero190) : ℂ)‖ ≤
              |((x : Zero190) : ℂ).re| + |((x : Zero190) : ℂ).im| :=
            Complex.norm_le_abs_re_add_abs_im _
          have h2 : |((x : Zero190) : ℂ).re| < 1 := by
            rw [abs_of_pos x.1.2.1]
            exact x.1.2.2.1
          have hTp : (2 : ℝ) ^ K ≤ 2 * R - 1 := by linarith
          linarith
        exact le_trans hKpow him
      have h := finset_weightSummand_le_of_im_ge hK1
        (u := u.image (fun x : {ρ : Zero190 // ρ ∉ s} => (x : Zero190)))
        (by
          intro ρ hρ
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hρ
          exact hu x hx)
      rw [Finset.sum_image] at h
      · exact h
      · intro x _ y _ hxy
        exact Subtype.ext hxy
    have hratio : 8 * divisorWeightConst191 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K ≤
        tailConst193 * (Real.log (R + 2) / (R + 2)) := by
      have hD := divisorWeightConst191_nonneg
      have h2inv' : (1 / 2 : ℝ) ^ K ≤ 4 / (R + 2) := by
        refine h2inv.trans ?_
        rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < R) (by linarith : (0 : ℝ) < R + 2)]
        nlinarith
      have hK2' : ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K ≤
          5 * Real.log (R + 2) * (4 / (R + 2)) := by
        have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
        have h2 : (0 : ℝ) ≤ (K : ℝ) + 2 := by positivity
        exact mul_le_mul hK2 h2inv' h1 (by positivity)
      calc 8 * divisorWeightConst191 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K
          = 8 * divisorWeightConst191 * (((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K) := by ring
        _ ≤ 8 * divisorWeightConst191 *
              (5 * Real.log (R + 2) * (4 / (R + 2))) :=
            mul_le_mul_of_nonneg_left hK2' (by positivity)
        _ = 160 * divisorWeightConst191 * (Real.log (R + 2) / (R + 2)) := by
            field_simp
            ring
        _ ≤ 240 * divisorWeightConst191 * (Real.log (R + 2) / (R + 2)) := by
            have hL := div_nonneg hL0 hden.le
            nlinarith [mul_nonneg hD hL]
        _ ≤ tailConst193 * (Real.log (R + 2) / (R + 2)) := by
            apply mul_le_mul_of_nonneg_right _ (div_nonneg hL0 hden.le)
            unfold tailConst193
            have hW := weightedSumBound191_nonneg
            have h2 : 0 ≤ 4 * weightedSumBound191 / Real.log 2 := by positivity
            linarith
    exact htail.trans hratio

/-! ## 5. The sharpened tail lower bound -/

/-- **Sharpened tail lower bound for the multiplicity-weighted canonical product.**
There is `C ≥ 0` such that for `‖z‖ ≤ R` and every finite set `s` of zeros with
`‖ρ‖ ≥ 2R` outside `s`, the tail product over the complement is at least
`exp (-C (R+2) log (R+2))`. -/
theorem exists_tail_lower_bound193 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (s : Finset Zero190) (R : ℝ), ‖z‖ ≤ R →
      (∀ ρ ∈ s, ‖(ρ : ℂ)‖ ≤ 2 * R) → (∀ ρ ∉ s, 2 * R ≤ ‖(ρ : ℂ)‖) →
      Real.exp (-(C * (R + 2) * Real.log (R + 2))) ≤
        ∏' ρ : Zero190,
          if ρ ∈ s then 1 else
            ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖ := by
  refine ⟨(15 / 2) * tailConst193, ?_, ?_⟩
  · have h := tailConst193_nonneg
    positivity
  intro z s R hz hs hcompl
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hz
  have hL0 : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
  have hC : 0 ≤ tailConst193 := tailConst193_nonneg
  -- the weighted square-ratio sum over the complement
  have hratio : (∑' ρ : {ρ : Zero190 // ρ ∉ s},
      (weight190 (ρ : Zero190) : ℝ) * ‖z / ((ρ : Zero190) : ℂ)‖ ^ 2)
      ≤ tailConst193 * (R + 2) * Real.log (R + 2) := by
    have h1 : (∑' ρ : {ρ : Zero190 // ρ ∉ s},
        (weight190 (ρ : Zero190) : ℝ) * ‖z / ((ρ : Zero190) : ℂ)‖ ^ 2)
        = ‖z‖ ^ 2 * ∑' ρ : {ρ : Zero190 // ρ ∉ s},
            (weight190 (ρ : Zero190) : ℝ) / ‖((ρ : Zero190) : ℂ)‖ ^ 2 := by
      rw [← tsum_mul_left]
      exact tsum_congr fun ρ => by
        rw [norm_div, div_pow]
        ring
    have h2 := tsum_compl_weightDivNormSq_le s hR0 hcompl
    have h3 : ‖z‖ ^ 2 * (∑' ρ : {ρ : Zero190 // ρ ∉ s},
            (weight190 (ρ : Zero190) : ℝ) / ‖((ρ : Zero190) : ℂ)‖ ^ 2)
        ≤ R ^ 2 * (tailConst193 * (Real.log (R + 2) / (R + 2))) :=
      mul_le_mul (by nlinarith [norm_nonneg z]) h2
        (tsum_nonneg fun ρ => by positivity) (sq_nonneg R)
    have h4 : R ^ 2 * (tailConst193 * (Real.log (R + 2) / (R + 2)))
        ≤ tailConst193 * (R + 2) * Real.log (R + 2) := by
      have hR2 : (0 : ℝ) < R + 2 := by linarith
      have hdiv : R ^ 2 / (R + 2) ≤ R + 2 := by
        rw [div_le_iff₀ hR2]
        nlinarith
      calc R ^ 2 * (tailConst193 * (Real.log (R + 2) / (R + 2)))
          = tailConst193 * Real.log (R + 2) * (R ^ 2 / (R + 2)) := by
            field_simp
        _ ≤ tailConst193 * Real.log (R + 2) * (R + 2) :=
            mul_le_mul_of_nonneg_left hdiv (mul_nonneg hC hL0)
        _ = tailConst193 * (R + 2) * Real.log (R + 2) := by ring
    calc (∑' ρ : {ρ : Zero190 // ρ ∉ s},
          (weight190 (ρ : Zero190) : ℝ) * ‖z / ((ρ : Zero190) : ℂ)‖ ^ 2)
        = ‖z‖ ^ 2 * (∑' ρ : {ρ : Zero190 // ρ ∉ s},
            (weight190 (ρ : Zero190) : ℝ) / ‖((ρ : Zero190) : ℂ)‖ ^ 2) := h1
      _ ≤ R ^ 2 * (tailConst193 * (Real.log (R + 2) / (R + 2))) := h3
      _ ≤ tailConst193 * (R + 2) * Real.log (R + 2) := h4
  -- the abstract weighted product bound
  have hsmall : ∀ ρ : {ρ : Zero190 // ρ ∉ s}, ‖-(z / ((ρ : Zero190) : ℂ))‖ ≤ 1 / 2 := by
    intro ρ
    simpa using norm_div_zero190_le_half z hz s hcompl ρ
  have hu : Summable fun ρ : {ρ : Zero190 // ρ ∉ s} =>
      (weight190 (ρ : Zero190) : ℝ) * ‖-(z / ((ρ : Zero190) : ℂ))‖ ^ 2 := by
    have h := (summable_weightMulRatioSq191 z).subtype (fun ρ : Zero191 => ρ ∉ s)
    simpa [Function.comp_def, norm_neg] using h
  have hK : (∑' ρ : {ρ : Zero190 // ρ ∉ s},
      (weight190 (ρ : Zero190) : ℝ) * ‖-(z / ((ρ : Zero190) : ℂ))‖ ^ 2)
      ≤ tailConst193 * (R + 2) * Real.log (R + 2) := by
    simpa [norm_neg] using hratio
  have hmain := exp_neg_le_norm_tprod_weighted_of_summable_sq
    (u := fun ρ : {ρ : Zero190 // ρ ∉ s} => -(z / ((ρ : Zero190) : ℂ)))
    (w := fun ρ : {ρ : Zero190 // ρ ∉ s} => weight190 (ρ : Zero190))
    (fun ρ => one_le_weight190 ρ) hu hsmall hK
  have hexp : -(15 / 2) * (tailConst193 * (R + 2) * Real.log (R + 2)) =
      -(((15 / 2) * tailConst193) * (R + 2) * Real.log (R + 2)) := by ring
  rw [hexp] at hmain
  have hmain' : Real.exp (-(((15 / 2) * tailConst193) * (R + 2) * Real.log (R + 2))) ≤
      ∏' ρ : {ρ : Zero190 // ρ ∉ s},
        ‖canonicalFactor190 z (ρ : Zero190) ^ weight190 (ρ : Zero190)‖ := by
    simpa [canonicalFactor190] using hmain
  -- rewrite the full product as the product over the complement
  have hprod : (∏' ρ : ({ρ : Zero190 | ρ ∉ s} : Set Zero190),
        ‖canonicalFactor190 z ρ ^ weight190 ρ‖)
      = ∏' ρ : Zero190,
          if ρ ∈ s then 1 else
            ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖ := by
    refine (tprod_subtype (s := {ρ : Zero190 | ρ ∉ s})
      (f := fun ρ : Zero190 => ‖canonicalFactor190 z ρ ^ weight190 ρ‖)).trans ?_
    refine tprod_congr fun ρ => ?_
    rw [Set.mulIndicator_apply]
    by_cases h : ρ ∈ s
    · rw [ite_eq_right (by simpa using h), ite_eq_left h]
    · rw [ite_eq_left (by simpa using h), ite_eq_right h, canonicalFactor190_eq]
  have hbridge : (∏' ρ : ({ρ : Zero190 | ρ ∉ s} : Set Zero190),
        ‖canonicalFactor190 z ρ ^ weight190 ρ‖)
      = ∏' ρ : {ρ : Zero190 // ρ ∉ s},
          ‖canonicalFactor190 z (ρ : Zero190) ^ weight190 (ρ : Zero190)‖ :=
    tprod_congr_subtype (fun ρ : Zero190 => ‖canonicalFactor190 z ρ ^ weight190 ρ‖)
      (P := fun ρ : Zero190 => ρ ∈ ({ρ : Zero190 | ρ ∉ s} : Set Zero190))
      (Q := fun ρ : Zero190 => ρ ∉ s) (fun _ => Iff.rfl)
  rw [← hprod, hbridge]
  exact hmain'

end

end ProofGen.Erdos479
