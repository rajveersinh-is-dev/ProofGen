module

public import ProofGen.Erdos479.Phase201ZeroRepulsion

/-!
# Phase 202: the first moment of the zero sum is only `O (log²)` truncated

## The obstruction

The weighted-sum count bound of Phase 201
(`finset_weighted_count_le_of_sup_norm`) controls the number of zeros in a disc of
radius `r` by `r · M`, where `M` is a bound for the principal-part sum
`Σ_ρ w(ρ)(1/(z-ρ) + 1/ρ)` on the circle.  Turning this into the target
`LocalZeroCountHyp184` (`m + C h log T` at `h = c / log T`) needs `M = O (log T)`.
The best bound available from the zero density is the **first moment**
`Σ_{|Im ρ| ≤ T} w(ρ)/‖ρ‖`, and this file shows it is only `O (log² T)`.

## Main results

* `weightDivNormPartial202`: the truncated first moment
  `Σ_{|Im ρ| ≤ T} w(ρ)/‖ρ‖`.
* `weightDivNormPartial202_mono`: the partial sums are monotone.
* `weightDivNormPartial202_pow_two_le`: the dyadic bound
  `Σ_{|Im ρ| ≤ 2^K} w/‖ρ‖ ≤ 2 Σ_{|Im ρ| ≤ 1} w/‖ρ‖² + 4D (K+2)²`.
* `exists_weightSum_div_norm_le202`: `∃ C ≥ 0, ∀ T ≥ 1,
  Σ_{|Im ρ| ≤ T} w(ρ)/‖ρ‖ ≤ C (log (T+2))²`.
* `not_summable_add_two202`: the dyadic majorant `Σ_k (k+2)` is not summable, so the
  argument gives no convergence of the full first moment, only the `log²` truncation.
* `localCount_le202`: the Phase 201 count bound for the (infinite) zero set, reduced
  to its finite window `|Im| ≤ ‖c‖ + r`:
  if every truncation of the principal-part sum is bounded by `M` on the circle
  `|z - c| = r`, then the weighted zeros inside satisfy `Σ w ≤ r M`.
* `finite_ball_zeros202`, `finsum_ball_eq_filter202`: the zeros in a disc are
  finite and their finsum is the finite-disc sum (so `localCount_le202` is a
  statement about the whole zero set, not a truncation of the count).
* `firstMoment_route_insufficient202`: with `M = C log² T` and `r = c/log T`
  the count bound is `C c log T` (`moment_count_eq202`), which **cannot** be
  bounded by the target `C' c` (`h_mul_log_eq202`): the first-moment route misses
  `LocalZeroCountHyp184` by a factor `log T`.

Everything here is unconditional.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Metric Real
open scoped Topology

noncomputable section

/-! ## 1. The truncated first moment `Σ_{|Im ρ| ≤ T} w(ρ)/‖ρ‖` -/

/-- The truncated first moment of the zero sum: `Σ_{|Im ρ| ≤ T} weight ρ / ‖ρ‖`
over the zeros of `ζ` in the critical strip. -/
def weightDivNormPartial202 (T : ℝ) : ℝ :=
  ∑ ρ ∈ (finite_zeroSet182 T).toFinset, (zeroWeight191 ρ : ℝ) / ‖ρ‖

theorem weightDivNormPartial202_nonneg (T : ℝ) : 0 ≤ weightDivNormPartial202 T :=
  Finset.sum_nonneg fun ρ _ => by positivity

/-- The truncated first moment is monotone in the truncation height. -/
theorem weightDivNormPartial202_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    weightDivNormPartial202 T₁ ≤ weightDivNormPartial202 T₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_mono (zeroSet182_mono h))
    (fun ρ _ _ => by positivity)

/-- **Dyadic first-moment bound.**  On the `k`-th annulus the weight is at most
`D (k+2) 2^k` (Phase 191/193 divisor count) and `1/‖ρ‖ ≤ 2^{-k}`, so the layer
contributes at most `D (k+2)`; summing gives `O (K²)` at height `2^K`.

This is the Phase 194 estimate `weightedPartialSum_one_div_norm_le` with the
arithmetic sum bounded by `(K+2)²`. -/
theorem weightDivNormPartial202_pow_two_le (K : ℕ) :
    weightDivNormPartial202 ((2 : ℝ) ^ K) ≤
      2 * weightedSumBound191 + 4 * divisorWeightConst191 * ((K : ℝ) + 2) ^ 2 := by
  refine (weightedPartialSum_one_div_norm_le K).trans ?_
  have hD := divisorWeightConst191_nonneg
  have h := sum_range_add_two_le_sq K
  nlinarith

/-- The explicit constant of the truncated first-moment bound. -/
def firstMomentConst202 : ℝ :=
  (2 * weightedSumBound191 + 4 * divisorWeightConst191) * (1 / Real.log 2 + 3) ^ 2

theorem firstMomentConst202_nonneg : 0 ≤ firstMomentConst202 := by
  unfold firstMomentConst202
  have h1 := weightedSumBound191_nonneg
  have h2 := divisorWeightConst191_nonneg
  have h3 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : (0 : ℝ) ≤ 1 / Real.log 2 + 3 := by positivity
  positivity

/-- **The truncated first moment is `O (log² T)` (Tier A).**  For every `T ≥ 1`,
`Σ_{|Im ρ| ≤ T} weight ρ / ‖ρ‖ ≤ C (log (T+2))²` with an explicit `C ≥ 0`.

The proof picks the least `K` with `T < 2^K`; then `2^(K-1) ≤ T`, so
`K + 2 ≤ (1/log 2 + 3) log (T+2)`, and the dyadic bound gives
`O ((K+2)²) = O (log² (T+2))`. -/
theorem exists_weightSum_div_norm_le202 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      weightDivNormPartial202 T ≤ C * (Real.log (T + 2)) ^ 2 := by
  refine ⟨firstMomentConst202, firstMomentConst202_nonneg, fun T hT => ?_⟩
  have hex : ∃ K : ℕ, T < (2 : ℝ) ^ K :=
    pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  let K := Nat.find hex
  have hKspec : T < (2 : ℝ) ^ K := Nat.find_spec hex
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exfalso
      rw [h] at hKspec
      norm_num at hKspec
      linarith
    · exact h
  have hKprev : (2 : ℝ) ^ (K - 1) ≤ T :=
    not_lt.mp (Nat.find_min hex (Nat.sub_one_lt (Nat.ne_of_gt hKpos)))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT2 : (0 : ℝ) < T + 2 := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le hT2]
    have h3 : (3 : ℝ) ≤ T + 2 := by linarith
    refine le_trans ?_ h3
    linarith [Real.exp_one_lt_d9]
  -- `(K-1) log 2 ≤ log (T+2)`
  have hlogK : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (T + 2) := by
    have hlogpow : Real.log ((2 : ℝ) ^ (K - 1)) = ((K - 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    rw [← hlogpow]
    exact Real.log_le_log (by positivity) (by linarith)
  have hKle : (K : ℝ) ≤ Real.log (T + 2) / Real.log 2 + 1 := by
    have h1 : ((K - 1 : ℕ) : ℝ) ≤ Real.log (T + 2) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr hlogK
    have h2 : ((K : ℕ) : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
      have hnat : K - 1 + 1 = K := Nat.sub_one_add_one_eq_of_pos hKpos
      rw [← hnat]
      push_cast
      ring
    linarith
  have hKle' : (K : ℝ) + 2 ≤ (1 / Real.log 2 + 3) * Real.log (T + 2) := by
    have h1 : (K : ℝ) + 2 ≤ Real.log (T + 2) / Real.log 2 + 3 := by linarith
    have h2 : Real.log (T + 2) / Real.log 2 + 3 ≤
        (1 / Real.log 2 + 3) * Real.log (T + 2) := by
      have h3 : Real.log (T + 2) / Real.log 2 = (1 / Real.log 2) * Real.log (T + 2) := by
        rw [one_div]
        ring
      rw [h3]
      nlinarith [hlog1, hlog2]
    exact h1.trans h2
  have hKsq : ((K : ℝ) + 2) ^ 2 ≤
      (1 / Real.log 2 + 3) ^ 2 * (Real.log (T + 2)) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (K : ℝ) + 2 := by positivity
    have h0' : (0 : ℝ) ≤ 1 / Real.log 2 + 3 := by positivity
    have h0'' : (0 : ℝ) ≤ Real.log (T + 2) := by linarith
    calc ((K : ℝ) + 2) ^ 2
        ≤ ((1 / Real.log 2 + 3) * Real.log (T + 2)) ^ 2 :=
          pow_le_pow_left₀ h0 hKle' 2
      _ = (1 / Real.log 2 + 3) ^ 2 * (Real.log (T + 2)) ^ 2 := by ring
  have hfinal : 2 * weightedSumBound191 + 4 * divisorWeightConst191 * ((K : ℝ) + 2) ^ 2 ≤
      firstMomentConst202 * (Real.log (T + 2)) ^ 2 := by
    have hW := weightedSumBound191_nonneg
    have hD := divisorWeightConst191_nonneg
    have hsq1 : (1 : ℝ) ≤ ((K : ℝ) + 2) ^ 2 := by nlinarith
    have h2 : 2 * weightedSumBound191 + 4 * divisorWeightConst191 * ((K : ℝ) + 2) ^ 2 ≤
        (2 * weightedSumBound191 + 4 * divisorWeightConst191) * ((K : ℝ) + 2) ^ 2 := by
      have hWs : weightedSumBound191 ≤ weightedSumBound191 * ((K : ℝ) + 2) ^ 2 :=
        le_mul_of_one_le_right hW hsq1
      have hDs : 4 * divisorWeightConst191 ≤ 4 * divisorWeightConst191 * ((K : ℝ) + 2) ^ 2 :=
        le_mul_of_one_le_right (by linarith) hsq1
      nlinarith
    refine h2.trans ?_
    have hstep := mul_le_mul_of_nonneg_left hKsq (by linarith :
      (0 : ℝ) ≤ 2 * weightedSumBound191 + 4 * divisorWeightConst191)
    refine hstep.trans_eq ?_
    unfold firstMomentConst202
    ring
  exact (weightDivNormPartial202_mono hKspec.le).trans
    ((weightDivNormPartial202_pow_two_le K).trans hfinal)

/-! ## 2. The full first moment is not summable (the truncation is essential) -/

/-- The harmonic model series `Σ 1/k` is not summable. -/
theorem not_summable_one_div_nat202 : ¬ Summable (fun k : ℕ => (1 : ℝ) / k) :=
  Real.not_summable_one_div_natCast

/-- The dyadic majorant `Σ_k (k+2)` of the first-moment argument is not summable.
Hence the dyadic argument cannot give convergence of the full first moment
`Σ_ρ w(ρ)/‖ρ‖`; it gives exactly the `O (K²) = O (log² T)` truncation of
`exists_weightSum_div_norm_le202`. -/
theorem not_summable_add_two202 : ¬ Summable (fun k : ℕ => (k : ℝ) + 2) := by
  intro h
  apply not_summable_one_div_nat202
  refine h.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · positivity
  · rcases k with _ | k
    · norm_num
    · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hk
      push_cast at h1 ⊢
      linarith

/-! ## 3. The local count with exact error -/

/-- The finite principal-part sum over the zeros with `|Im| ≤ T`:
`Σ_{|Im ρ| ≤ T} w(ρ)(1/(z-ρ) + 1/ρ)`. This is the truncation of the zero sum of
`ζ'/ζ`; the full sum is the limit over the increasing exhaustion by `T`. -/
def zeroSumTrunc202 (w : ℂ → ℕ) (T : ℝ) (z : ℂ) : ℂ :=
  ∑ ρ ∈ (finite_zeroSet182 T).toFinset, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)

/-- Every nontrivial zero inside the disc `ball c r` has `|Im| ≤ ‖c‖ + r`, so the
finite window `|Im| ≤ ‖c‖ + r` already contains all zeros of the disc. -/
theorem mem_zeroSet182_of_mem_ball202 {c : ℂ} {r : ℝ} {ρ : ℂ}
    (hρ : NontrivialZero189 ρ) (hin : ρ ∈ Metric.ball c r) :
    ρ ∈ zeroSet182 (‖c‖ + r) := by
  refine ⟨hρ.1, hρ.2.1, ?_, hρ.2.2⟩
  have hdist : ‖ρ - c‖ < r := by
    rwa [Metric.mem_ball, dist_eq_norm] at hin
  have hdecomp : ρ = c + (ρ - c) := by ring
  calc |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    _ = ‖c + (ρ - c)‖ := congrArg norm hdecomp
    _ ≤ ‖c‖ + ‖ρ - c‖ := norm_add_le _ _
    _ ≤ ‖c‖ + r := by linarith

/-- **Local count with exact error (Tier A).**  Let `r > 0` and suppose that on the
circle `|z - c| = r` (free of zeros) every truncation of the weighted principal-part
sum is bounded by `M`:
`‖Σ_{|Im ρ| ≤ T} w(ρ)(1/(z-ρ) + 1/ρ)‖ ≤ M` for all `T` and all `z` with `|z-c| = r`.
Then the weighted number of zeros in the disc is at most `r M`:
`Σ_{ρ ∈ ball c r} w(ρ) ≤ r M`, summed over the finite window `|Im| ≤ ‖c‖ + r`
which contains every zero of the disc (`mem_zeroSet182_of_mem_ball202`).

This is the Phase 201 identity `finset_weighted_count_le_of_sup_norm` applied to the
truncation `s = {ρ : |Im ρ| ≤ ‖c‖ + r}`.  The uniform-in-`T` hypothesis is what the
pointwise bound of the infinite sum does not provide by itself: passing from the
limit `Σ'_ρ` to the truncations needs the summability of the first moment
(Phase 201, `not_forall_summable_div_of_summable_div_sq`), which is exactly the
obstruction of this phase. -/
theorem localCount_le202 {c : ℂ} {r M : ℝ} (hr : 0 < r) (w : ℂ → ℕ)
    (hcircle : ∀ ρ : Zero191, (ρ : ℂ) ∉ Metric.sphere c r)
    (hM : ∀ T : ℝ, ∀ z ∈ Metric.sphere c r, ‖zeroSumTrunc202 w T z‖ ≤ M) :
    ∑ ρ ∈ (finite_zeroSet182 (‖c‖ + r)).toFinset.filter (fun ρ => ‖ρ - c‖ < r),
      (w ρ : ℝ) ≤ r * M := by
  have hs : ∀ ρ ∈ (finite_zeroSet182 (‖c‖ + r)).toFinset, ρ ∉ Metric.sphere c r := by
    intro ρ hρ
    have h := (finite_zeroSet182 _).mem_toFinset.mp hρ
    exact hcircle ⟨ρ, h.1, h.2.1, h.2.2.2⟩
  exact finset_weighted_count_le_of_sup_norm hr hs w (fun z hz => hM _ z hz)

/-- The set of nontrivial zeros inside the disc is finite: it is contained in the
finite window `|Im| ≤ ‖c‖ + r`. -/
theorem finite_ball_zeros202 (c : ℂ) (r : ℝ) :
    {ρ : Zero191 | (ρ : ℂ) ∈ Metric.ball c r}.Finite :=
  Set.Finite.of_injOn (f := fun ρ : Zero191 => (ρ : ℂ))
    (fun ρ hρ => mem_zeroSet182_of_mem_ball202 ρ.2 hρ)
    (fun _ _ _ _ hxy => Subtype.ext hxy) (finite_zeroSet182 _)

/-- The finsum of `w` over all nontrivial zeros in the disc is the finite-disc sum
of `localCount_le202`: the disc sum over the infinite zero set is a finite sum. -/
theorem finsum_ball_eq_filter202 (c : ℂ) (r : ℝ) (w : ℂ → ℕ) :
    (∑ᶠ ρ ∈ {ρ : Zero191 | (ρ : ℂ) ∈ Metric.ball c r}, (w ρ : ℝ)) =
      ∑ ρ ∈ (finite_zeroSet182 (‖c‖ + r)).toFinset.filter (fun ρ => ‖ρ - c‖ < r),
        (w ρ : ℝ) := by
  have hfin := finite_ball_zeros202 c r
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have himage : hfin.toFinset.image Subtype.val =
      (finite_zeroSet182 (‖c‖ + r)).toFinset.filter (fun ρ => ‖ρ - c‖ < r) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨mem_zeroSet182_of_mem_ball202 ρ.2 hρ, by
        rwa [Metric.mem_ball, dist_eq_norm] at hρ⟩
    · rintro ⟨hz, hzr⟩
      exact ⟨⟨z, hz.1, hz.2.1, hz.2.2.2⟩, by rwa [Metric.mem_ball, dist_eq_norm], rfl⟩
  calc ∑ ρ ∈ hfin.toFinset, (w ρ : ℝ)
      = ∑ z ∈ hfin.toFinset.image Subtype.val, (w z : ℝ) :=
        (Finset.sum_image (s := hfin.toFinset) (g := Subtype.val)
          (f := fun z : ℂ => (w z : ℝ)) (fun _ _ _ _ hxy => Subtype.ext hxy)).symm
    _ = ∑ z ∈ (finite_zeroSet182 (‖c‖ + r)).toFinset.filter (fun ρ => ‖ρ - c‖ < r),
          (w z : ℝ) := by rw [himage]

/-! ## 4. Comparison with the `h log T` target -/

/-- For every `C` and every bound `C'` there is `T ≥ 3` with `C' / C < log T`. -/
theorem exists_log_gt_div202 {C C' : ℝ} :
    ∃ T : ℝ, 3 ≤ T ∧ C' / C < Real.log T := by
  refine ⟨max 3 (Real.exp (C' / C + 1)), le_max_left _ _, ?_⟩
  have hpos : 0 < Real.exp (C' / C + 1) := Real.exp_pos _
  have hle : Real.exp (C' / C + 1) ≤ max 3 (Real.exp (C' / C + 1)) := le_max_right _ _
  have hlog : C' / C + 1 ≤ Real.log (max 3 (Real.exp (C' / C + 1))) := by
    calc C' / C + 1 = Real.log (Real.exp (C' / C + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (max 3 (Real.exp (C' / C + 1))) := Real.log_le_log hpos hle
  linarith

/-- At `h = c / log T` the target budget `h log T` of `LocalZeroCountHyp184` is the
constant `c`. -/
theorem h_mul_log_eq202 {c T : ℝ} (hlog : Real.log T ≠ 0) :
    c / Real.log T * Real.log T = c :=
  div_mul_cancel₀ c hlog

/-- The count bound produced by the truncated moment at the repulsion radius
`r = c / log T`: `(c / log T) · C log²(T+2) = C c log²(T+2) / log T`, i.e. it grows
like `C c log T` rather than being the constant `c` of the target. -/
theorem moment_count_eq202 {C c T : ℝ} (hlog : Real.log T ≠ 0) :
    c / Real.log T * (C * (Real.log (T + 2)) ^ 2) =
      C * c * (Real.log (T + 2)) ^ 2 / Real.log T := by
  field_simp

/-- **The first-moment route is insufficient by one logarithm.**  Suppose the
truncated moment gives `M = C (log (T+2))²` and we take the repulsion radius
`r = c / log T` (`h = c / log T` in `LocalZeroCountHyp184`).  Then the count bound
`localCount_le202` reads
`count ≤ (c/log T) · C log²(T+2)`,
while the target `h log T` form is the constant `C' c`.  This theorem says that
`C log²(T+2)/log T ≤ C'` **fails** for some `T ≥ 3`: the route misses the target by
a factor `log T`. -/
theorem firstMoment_route_insufficient202 {C C' c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ¬ ∀ T : ℝ, 3 ≤ T →
      c / Real.log T * (C * (Real.log (T + 2)) ^ 2) ≤ C' * c := by
  intro h
  obtain ⟨T, hT3, hTgt⟩ := exists_log_gt_div202 (C := C) (C' := C')
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hlog_le : Real.log T ≤ Real.log (T + 2) := Real.log_le_log hT0 (by linarith)
  -- the target form, after multiplying by `log T / c`
  have h2 : C * (Real.log (T + 2)) ^ 2 ≤ C' * Real.log T := by
    have h1 := h T hT3
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (div_pos hlogT hc))
    have hleft : c / Real.log T * (C * (Real.log (T + 2)) ^ 2) * (Real.log T / c)
        = C * (Real.log (T + 2)) ^ 2 := by
      field_simp
    have hright : C' * c * (Real.log T / c) = C' * Real.log T := by
      field_simp
    rwa [hleft, hright] at hmul
  -- but `C' < C log T` makes it false
  have h3 : C' * Real.log T < C * (Real.log (T + 2)) ^ 2 := by
    have hA : C' < C * Real.log T := by
      have := mul_lt_mul_of_pos_right hTgt hC
      rwa [div_mul_cancel₀ C' hC.ne', mul_comm] at this
    calc C' * Real.log T < (C * Real.log T) * Real.log T :=
          mul_lt_mul_of_pos_right hA hlogT
      _ = C * (Real.log T) ^ 2 := by ring
      _ ≤ C * (Real.log (T + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogT.le hlog_le 2) hC.le
  linarith

end

end ProofGen.Erdos479

