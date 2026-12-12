module

public import ProofGen.Erdos479.Phase182ZeroFn

/-!
# Wall 1 layer-3 (Phase 189): convergence of the zero sum `Σ_ρ 1/‖ρ‖²` for ζ

Hadamard's canonical product for `ξ` needs the summability of `Σ_ρ 1/‖ρ‖²` over the
nontrivial zeros `ρ` of `ζ`. Phase 182 provides the exact zero count
`N(T) = zeroCount182 T` with `N(T) ≪ T log T`. Splitting the zeros into dyadic annuli
`2^k ≤ |Im ρ| ≤ 2^{k+1}` and using `‖ρ‖ ≥ |Im ρ|` gives

`Σ_{ρ in annulus k} 1/‖ρ‖² ≤ N(2^{k+1}) · 4^{-k} ≪ k / 2^k`,

whose sum over `k` converges. This file formalises that chain and concludes that
`1/‖ρ‖²` is summable over the nontrivial zeros.

## Main results

* `zeroSummand189`: the summand `1/‖ρ‖²` of the zero sum.
* `zeroSummand189_le_of_le_im`: on the dyadic annulus `2^k ≤ |Im ρ|` the summand is
  at most `4^{-k}` (since `‖ρ‖ ≥ |Im ρ|`).
* `zeroCount182_pow_two_le`: the dyadic zero-count bound `N(2^{k+1}) ≤ 4C(k+2)2^k`.
* `zeroPartialSum189_pow_two_le`: the dyadic telescoping bound on the partial sums
  `Σ_{|Im ρ| ≤ 2^K} 1/‖ρ‖² ≤ Σ_{|Im ρ| ≤ 1} 1/‖ρ‖² + 4C Σ_{k<K} (k+2)/2^k`.
* `zeroPartialSum189_le_zeroSumBound189`: the uniform bound (deliverable A) on
  `Σ_{|Im ρ| ≤ T} 1/‖ρ‖²` for all `T ≥ 1`, with the explicit constant
  `zeroSumBound189 = Σ_{|Im ρ| ≤ 1} 1/‖ρ‖² + 4C Σ_k (k+2)/2^k`.
* `summable_zeroSum189`: `Σ_ρ 1/‖ρ‖²` is summable over the nontrivial zeros, and
  `tsum_zeroSum189_le` bounds its value by `zeroSumBound189`.

Everything here is unconditional.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Complex
open scoped Topology

noncomputable section

/-! ## 1. The summand `1/‖ρ‖²` -/

/-- The summand `1/‖ρ‖²` of the zero sum. -/
def zeroSummand189 (ρ : ℂ) : ℝ := 1 / ‖ρ‖ ^ 2

theorem zeroSummand189_nonneg (ρ : ℂ) : 0 ≤ zeroSummand189 ρ := by
  unfold zeroSummand189
  positivity

/-- On the dyadic annulus `2^k ≤ |Im ρ|` the summand is at most `4^{-k}`:
`‖ρ‖ ≥ |Im ρ| ≥ 2^k`, hence `1/‖ρ‖² ≤ 1/(2^k)² = (1/4)^k`. -/
theorem zeroSummand189_le_of_le_im {k : ℕ} {ρ : ℂ} (h : (2 : ℝ) ^ k ≤ |ρ.im|) :
    zeroSummand189 ρ ≤ (1 / 4 : ℝ) ^ k := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  -- `‖ρ‖ ≥ |Im ρ| ≥ 2^k`
  have hnorm : (2 : ℝ) ^ k ≤ ‖ρ‖ := le_trans h (Complex.abs_im_le_norm ρ)
  have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ ‖ρ‖ ^ 2 := pow_le_pow_left₀ h2.le hnorm 2
  -- `1/‖ρ‖² ≤ 1/(2^k)²`
  have h1 : 1 / ‖ρ‖ ^ 2 ≤ 1 / ((2 : ℝ) ^ k) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hsq
  -- `1/(2^k)² = (2^(2k))⁻¹ = (4^k)⁻¹ = (1/4)^k`
  have h14 : 1 / ((2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
    have h4 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
      rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm]
    rw [h4, one_div, ← inv_pow]
    norm_num
  unfold zeroSummand189
  exact h1.trans_eq h14

/-! ## 2. The zero-count constant and the dyadic count bound -/

/-- The constant `C ≥ 0` in the zero-count estimate `N(T) ≤ C (T+2) log (T+2)`
of Phase 182. -/
noncomputable def zeroCountConst189 : ℝ := (exists_zeroCount182_le).choose

theorem zeroCountConst189_nonneg : 0 ≤ zeroCountConst189 := by
  rw [zeroCountConst189]
  exact (exists_zeroCount182_le).choose_spec.1

/-- The Phase 182 zero-count estimate with the constant extracted. -/
theorem zeroCount182_le_const189 (T : ℝ) (hT : 1 ≤ T) :
    (zeroCount182 T : ℝ) ≤ zeroCountConst189 * (T + 2) * Real.log (T + 2) := by
  rw [zeroCountConst189]
  exact (exists_zeroCount182_le).choose_spec.2 T hT

/-- **Dyadic zero count (deliverable C):** `N(2^{k+1}) ≤ 4C (k+2) 2^k`.

This is `N(T) ≪ T log T` at `T = 2^{k+1}`: `T + 2 ≤ 4·2^k` and
`log (T+2) ≤ log (2^{k+2}) = (k+2) log 2 ≤ k+2`. -/
theorem zeroCount182_pow_two_le (k : ℕ) :
    (zeroCount182 ((2 : ℝ) ^ (k + 1)) : ℝ)
      ≤ 4 * zeroCountConst189 * ((k : ℝ) + 2) * (2 : ℝ) ^ k := by
  have hT : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    calc (1 : ℝ) = (2 : ℝ) ^ 0 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)
  refine (zeroCount182_le_const189 _ hT).trans ?_
  have hC : 0 ≤ zeroCountConst189 := zeroCountConst189_nonneg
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
  have h4 : (0 : ℝ) ≤ zeroCountConst189 * (4 * (2 : ℝ) ^ k) :=
    mul_nonneg hC (by positivity)
  calc zeroCountConst189 * ((2 : ℝ) ^ (k + 1) + 2) * Real.log ((2 : ℝ) ^ (k + 1) + 2)
      ≤ zeroCountConst189 * (4 * (2 : ℝ) ^ k) * ((k : ℝ) + 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hC) hlog hlog0 h4
    _ = 4 * zeroCountConst189 * ((k : ℝ) + 2) * (2 : ℝ) ^ k := by ring

/-! ## 3. Partial sums over the zeros with `|Im| ≤ T` -/

/-- The partial zero sum `Σ_{ρ : |Im ρ| ≤ T} 1/‖ρ‖²` over the zeros of `ζ` in the
critical strip. -/
noncomputable def zeroPartialSum189 (T : ℝ) : ℝ :=
  ∑ ρ ∈ (finite_zeroSet182 T).toFinset, zeroSummand189 ρ

theorem zeroPartialSum189_nonneg (T : ℝ) : 0 ≤ zeroPartialSum189 T :=
  Finset.sum_nonneg fun ρ _ => zeroSummand189_nonneg ρ

/-- Enlarging the imaginary-part window only adds nonnegative terms. -/
theorem zeroPartialSum189_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    zeroPartialSum189 T₁ ≤ zeroPartialSum189 T₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_mono (zeroSet182_mono h))
    (fun ρ _ _ => zeroSummand189_nonneg ρ)

/-! ## 4. The comparison series `Σ (k+2)/2^k` -/

/-- The dyadic weight `(k+2)/2^k` of the comparison series. -/
def zeroWeight189 (k : ℕ) : ℝ := ((k : ℝ) + 2) * (1 / 2) ^ k

theorem zeroWeight189_nonneg (k : ℕ) : 0 ≤ zeroWeight189 k := by
  unfold zeroWeight189
  positivity

/-- `Σ_k (k+2)/2^k` converges: `k·(1/2)^k` is summable by
`summable_pow_mul_geometric_of_norm_lt_one` and `(1/2)^k` is geometric. -/
theorem summable_zeroWeight189 : Summable zeroWeight189 := by
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hk : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := hk.add (hgeo.mul_left 2)
  refine h.congr (fun k => ?_)
  rw [zeroWeight189]
  ring

/-! ## 5. Dyadic telescoping bound on the partial sums -/

/-- **Dyadic tail bound (deliverable B):** for every `K`,
`Σ_{|Im ρ| ≤ 2^K} 1/‖ρ‖² ≤ Σ_{|Im ρ| ≤ 1} 1/‖ρ‖² + 4C Σ_{k<K} (k+2)/2^k`.

Proof by telescoping `Z(2^{K})` against `Z(1)`: the `k`-th layer
`Z(2^{k+1}) \ Z(2^k)` has `|Im ρ| > 2^k`, so each of its terms is at most `4^{-k}`,
and it has at most `N(2^{k+1}) ≤ 4C(k+2)2^k` elements; hence its sum is at most
`4C(k+2)(1/2)^k`. -/
theorem zeroPartialSum189_pow_two_le (K : ℕ) :
    zeroPartialSum189 ((2 : ℝ) ^ K) ≤
      zeroPartialSum189 1 + 4 * zeroCountConst189 * ∑ k ∈ Finset.range K, zeroWeight189 k := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hsub : (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset ⊆
          (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset :=
        Set.Finite.toFinset_mono (zeroSet182_mono (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)))
      have hsplit : zeroPartialSum189 ((2 : ℝ) ^ (K + 1)) =
          zeroPartialSum189 ((2 : ℝ) ^ K) +
            ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, zeroSummand189 ρ := by
        have h := Finset.sum_sdiff (f := zeroSummand189) hsub
        simp only [zeroPartialSum189]
        rw [← h, add_comm]
      -- the `K`-th dyadic layer contributes at most `4C(K+2)/2^K`
      have hdiff :
          ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, zeroSummand189 ρ
            ≤ 4 * zeroCountConst189 * zeroWeight189 K := by
        have hcard : (((finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset).card : ℝ)
            ≤ 4 * zeroCountConst189 * ((K : ℝ) + 2) * (2 : ℝ) ^ K := by
          refine le_trans ?_ (zeroCount182_pow_two_le K)
          have hcard_nat : ((finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset).card
              ≤ zeroCount182 ((2 : ℝ) ^ (K + 1)) := by
            rw [zeroCount182]
            exact Finset.card_le_card Finset.sdiff_subset
          exact_mod_cast hcard_nat
        calc ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                  (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, zeroSummand189 ρ
            ≤ ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                  (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (1 / 4 : ℝ) ^ K := by
              apply Finset.sum_le_sum
              intro ρ hρ
              obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hρ
              have hmem : ρ ∈ zeroSet182 ((2 : ℝ) ^ (K + 1)) :=
                (finite_zeroSet182 _).mem_toFinset.mp h1
              -- `ρ` is outside `Z(2^K)`, so `2^K < |Im ρ|`
              have him : (2 : ℝ) ^ K < |ρ.im| :=
                not_le.mp fun hle => h2 ((finite_zeroSet182 _).mem_toFinset.mpr
                  ⟨hmem.1, hmem.2.1, hle, hmem.2.2.2⟩)
              exact zeroSummand189_le_of_le_im him.le
          _ = (((finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                  (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset).card : ℝ) * (1 / 4 : ℝ) ^ K := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * zeroCountConst189 * ((K : ℝ) + 2) * (2 : ℝ) ^ K) * (1 / 4 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 4 * zeroCountConst189 * zeroWeight189 K := by
              unfold zeroWeight189
              rw [show 4 * zeroCountConst189 * ((K : ℝ) + 2) * (2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K
                  = 4 * zeroCountConst189 * ((K : ℝ) + 2) *
                    ((2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K) by ring]
              rw [show (2 : ℝ) ^ K * (1 / 4 : ℝ) ^ K = (1 / 2 : ℝ) ^ K by
                rw [← mul_pow]
                norm_num]
              ring
      have h1 := add_le_add ih hdiff
      calc zeroPartialSum189 ((2 : ℝ) ^ (K + 1))
          = zeroPartialSum189 ((2 : ℝ) ^ K) +
              ∑ ρ ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
                (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, zeroSummand189 ρ := hsplit
        _ ≤ (zeroPartialSum189 1 +
              4 * zeroCountConst189 * ∑ k ∈ Finset.range K, zeroWeight189 k) +
              4 * zeroCountConst189 * zeroWeight189 K := h1
        _ = zeroPartialSum189 1 +
              4 * zeroCountConst189 * ∑ k ∈ Finset.range (K + 1), zeroWeight189 k := by
            rw [Finset.sum_range_succ]
            ring

/-! ## 6. Uniform bound and summability -/

/-- The explicit constant bounding all partial zero sums:
`Σ_{|Im ρ| ≤ 1} 1/‖ρ‖² + 4C Σ_k (k+2)/2^k`. -/
noncomputable def zeroSumBound189 : ℝ :=
  zeroPartialSum189 1 + 4 * zeroCountConst189 * ∑' k : ℕ, zeroWeight189 k

theorem zeroSumBound189_nonneg : 0 ≤ zeroSumBound189 := by
  unfold zeroSumBound189
  have h1 := zeroPartialSum189_nonneg 1
  have h2 : 0 ≤ ∑' k : ℕ, zeroWeight189 k := tsum_nonneg zeroWeight189_nonneg
  have h3 := zeroCountConst189_nonneg
  have h4 : 0 ≤ 4 * zeroCountConst189 * ∑' k : ℕ, zeroWeight189 k :=
    mul_nonneg (by linarith) h2
  linarith

/-- **Bounded partial sums (deliverable A):** for every `T` (in particular every
`T ≥ 1`), `Σ_{|Im ρ| ≤ T} 1/‖ρ‖² ≤ zeroSumBound189`. -/
theorem zeroPartialSum189_le_zeroSumBound189 (T : ℝ) :
    zeroPartialSum189 T ≤ zeroSumBound189 := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  refine (zeroPartialSum189_mono hK.le).trans ?_
  refine (zeroPartialSum189_pow_two_le K).trans ?_
  unfold zeroSumBound189
  have hsum := summable_zeroWeight189.sum_le_tsum (Finset.range K)
    (fun i _ => zeroWeight189_nonneg i)
  have h4C : (0 : ℝ) ≤ 4 * zeroCountConst189 := by
    have h := zeroCountConst189_nonneg
    linarith
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum h4C)

/-- A nontrivial zero of `ζ`: a zero in the open critical strip. -/
def NontrivialZero189 (ρ : ℂ) : Prop := 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0

/-- Every finite set of nontrivial zeros has sum at most `zeroSumBound189`: all its
elements lie in `Z(T)` for `T = max 1 (Σ_{ρ ∈ u} |Im ρ|)`. -/
theorem zeroSum189_finset_sum_le (u : Finset {ρ : ℂ // NontrivialZero189 ρ}) :
    ∑ x ∈ u, zeroSummand189 x ≤ zeroSumBound189 := by
  let T : ℝ := max 1 (∑ x ∈ u, |(x : ℂ).im|)
  have hTval : T = max 1 (∑ x ∈ u, |(x : ℂ).im|) := rfl
  have hmem : ∀ x ∈ u, (x : ℂ) ∈ zeroSet182 T := by
    intro x hx
    have him : |(x : ℂ).im| ≤ T := by
      rw [hTval]
      have hsingle : |(x : ℂ).im| ≤ ∑ y ∈ u, |(y : ℂ).im| :=
        Finset.single_le_sum
          (f := fun y : {ρ : ℂ // NontrivialZero189 ρ} => |(y : ℂ).im|)
          (fun y _ => abs_nonneg ((y : ℂ).im)) hx
      exact le_trans hsingle (le_max_right _ _)
    exact ⟨x.2.1, x.2.2.1, him, x.2.2.2⟩
  have hsub : u.image Subtype.val ⊆ (finite_zeroSet182 T).toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (finite_zeroSet182 T).mem_toFinset.mpr (hmem x hx)
  calc ∑ x ∈ u, zeroSummand189 x
      = ∑ z ∈ u.image Subtype.val, zeroSummand189 z := by
        rw [Finset.sum_image (fun x _ y _ hxy => Subtype.ext hxy)]
    _ ≤ ∑ z ∈ (finite_zeroSet182 T).toFinset, zeroSummand189 z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => zeroSummand189_nonneg z)
    _ = zeroPartialSum189 T := by rw [zeroPartialSum189]
    _ ≤ zeroSumBound189 := zeroPartialSum189_le_zeroSumBound189 T

/-- **Zero-sum convergence (Wall 1 foundation):** `Σ_ρ 1/‖ρ‖²` is summable over the
nontrivial zeros `ρ` of `ζ`, i.e. the `tsum` exists in `ℝ`. -/
theorem summable_zeroSum189 :
    Summable (fun ρ : {ρ : ℂ // NontrivialZero189 ρ} => zeroSummand189 ρ) :=
  summable_of_sum_le (fun ρ => zeroSummand189_nonneg ρ) zeroSum189_finset_sum_le

/-- The value of the zero sum is bounded by the explicit constant `zeroSumBound189`. -/
theorem tsum_zeroSum189_le :
    ∑' ρ : {ρ : ℂ // NontrivialZero189 ρ}, zeroSummand189 ρ ≤ zeroSumBound189 :=
  Real.tsum_le_of_sum_le (fun ρ => zeroSummand189_nonneg ρ) zeroSum189_finset_sum_le

end

end ProofGen.Erdos479
