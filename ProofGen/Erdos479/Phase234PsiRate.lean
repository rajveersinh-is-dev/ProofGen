module

public import ProofGen.Erdos479.Phase200PsiRateWired
public import ProofGen.Erdos479.Phase219LogPrincipal
public import ProofGen.Erdos479.Phase232PartialReHalf

/-!
# Erdős Problem 479: Phase 234 — the vertical integral of `‖ζ'/ζ‖` from `N(T) ≪ T log T`

## Goal

Phase 200 reduced `psiRate173` to three named inputs, the vertical integral bound
`VerticalLogDerivBound199 Cv` among them. This phase attacks that bound with the
multiplicity-aware zero count `N(T) ≪ T log T` of Phase 181/191 instead of a pointwise
zero sum.

## Why the integral is the right target

The pointwise bound `‖ζ'/ζ(σ+it)‖ ≤ C log²(|t|+2)` fails at `σ` close to `1` because of
the pole `1/(s-1)`; the *integral* of `1/|σ-1+it|` over `[-T,T]` is only `O(log² T)`
(and `O(log T)` when `|σ-1|` is not too small). The zero sum, pointwise unbounded, has
an integral controlled by `N(T)`:

`∫_{-T}^{T} ‖Σ_ρ w(ρ)(1/(z_t-ρ) + 1/ρ)‖ dt ≤ Σ_ρ w(ρ) ∫_{-T}^{T} ‖1/(z_t-ρ) + 1/ρ‖ dt`,

and for a zero at height `u` the inner integral is `O(1/u)` in the bulk and `O(T²/u²)`
far out, so the total is `O(T log² T)` against `Σ_{|Im ρ| ≤ R} w(ρ) ≪ R log R`.

## What is proved in this file

* `weightedZeroCount234`: the multiplicity-weighted count `Σ_{|Im ρ| ≤ R} w(ρ)`, and
  `weightedZeroCount234_le`: `≪ R log R` (unconditional, from Phase 181/191);
* `weightedInvNormPartial234`: `Σ_{|Im ρ| ≤ T} w(ρ)/‖ρ‖`, and
  `weightedInvNormPartial234_le`: `≪ log² T` (the dyadic consequence used for the
  bulk of the zero sum);
* `weightedNormSqTail234`: `Σ_{|Im ρ| > 2T} w(ρ)/‖ρ‖²`, and
  `weightedNormSqTail234_le`: `≪ log T / T` (the far tail).

## A correction to `VerticalLogDerivBound199`

`VerticalLogDerivBound199` (`Phase199PsiRateAssembly.lean:122`) quantifies over
`σ₀ ≤ 2`, but at `σ₀ ∈ (1, 2]` the bound is *false*: the segment is zero-free for
free (`Re ≥ 1`), `ζ'/ζ = -1/(s-1) + O(1)` near the pole, and
`∫_{-T}^{T} dt/√((σ₀-1)² + t²) = 2 asinh(T/(σ₀-1)) → ∞` as `σ₀ → 1⁺`, while the
right-hand side `Cv·T·log²(T+2)` stays fixed. The application in Phase 200 only uses
`σ₀ < 1` (there `σ₀ = max(σ₀(T), 1-c0)`), so the usable form restricts to `σ₀ ≤ 1`;
the weighted sums proved here are the `N(T)`-side ingredients for that corrected
statement.

Erdős 479 remains open. No `sorry`/`admit`/`native_decide`/axioms are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The multiplicity-weighted zero count `Σ_{|Im ρ| ≤ R} w(ρ)` -/

/-- Multiplicity-weighted count of the nontrivial zeros with `|Im ρ| ≤ R`:
`Σ_{ρ ∈ zeroSet182 R} weight ρ`. -/
noncomputable def weightedZeroCount234 (R : ℝ) : ℝ :=
  ∑ z ∈ (finite_zeroSet182 R).toFinset, (zeroWeight191 z : ℝ)

theorem weightedZeroCount234_nonneg (R : ℝ) : 0 ≤ weightedZeroCount234 R :=
  Finset.sum_nonneg fun z _ => by positivity

theorem weightedZeroCount234_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    weightedZeroCount234 R₁ ≤ weightedZeroCount234 R₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_mono (zeroSet182_mono h))
    (fun _ _ _ => by positivity)

/-- The weighted count is dominated by the divisor sum of `ξ` on the disc of radius
`R + 3` (Phase 191), which Phase 181 bounds by `≪ R log R`. -/
theorem weightedZeroCount234_le_divisorSum (R : ℝ) :
    weightedZeroCount234 R ≤ (divisorSum191 (R + 3) : ℝ) :=
  sum_zeroWeight_le_divisorSum191 (T := R) (U := (finite_zeroSet182 R).toFinset)
    (fun _ hz => (finite_zeroSet182 R).mem_toFinset.mp hz)

/-- **Weighted zero count `≪ R log R` (unconditional).** For `R ≥ 1`,
`Σ_{|Im ρ| ≤ R} w(ρ) ≤ 6(log 6 + 1)·D·(R+2)·log(R+2)`, where `D` is Phase 181's
disc-count constant. -/
theorem weightedZeroCount234_le (R : ℝ) (hR : 1 ≤ R) :
    weightedZeroCount234 R
      ≤ 6 * (Real.log 6 + 1) * divisorCountConst191 * (R + 2) * Real.log (R + 2) := by
  have hR3 : (3 : ℝ) ≤ R + 3 := by linarith
  refine (weightedZeroCount234_le_divisorSum R).trans ?_
  refine (divisorSum191_le hR3).trans ?_
  have hC := divisorCountConst191_nonneg
  have harg : 2 * (R + 3) + 4 ≤ 6 * (R + 2) := by linarith
  have harg0 : (0 : ℝ) < 2 * (R + 3) + 4 := by linarith
  have hR2 : (0 : ℝ) < R + 2 := by linarith
  have hlog2 : 1 ≤ Real.log (R + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hlog : Real.log (2 * (R + 3) + 4) ≤ (Real.log 6 + 1) * Real.log (R + 2) := by
    calc Real.log (2 * (R + 3) + 4) ≤ Real.log (6 * (R + 2)) :=
          Real.log_le_log harg0 harg
      _ = Real.log 6 + Real.log (R + 2) := Real.log_mul (by norm_num) hR2.ne'
      _ ≤ (Real.log 6 + 1) * Real.log (R + 2) := by nlinarith
  have h1 : divisorCountConst191 * (2 * (R + 3) + 4)
      ≤ divisorCountConst191 * (6 * (R + 2)) :=
    mul_le_mul_of_nonneg_left harg hC
  calc divisorCountConst191 * (2 * (R + 3) + 4) * Real.log (2 * (R + 3) + 4)
      ≤ (divisorCountConst191 * (6 * (R + 2))) * ((Real.log 6 + 1) * Real.log (R + 2)) :=
        mul_le_mul h1 hlog (Real.log_nonneg (by linarith)) (by positivity)
    _ = 6 * (Real.log 6 + 1) * divisorCountConst191 * (R + 2) * Real.log (R + 2) := by ring

/-! ## 2. The dyadic weighted sum `Σ_{|Im ρ| ≤ T} w(ρ)/‖ρ‖ ≪ log² T` -/

/-- `Σ_{|Im ρ| ≤ T} w(ρ)/‖ρ‖` over the nontrivial zeros. -/
noncomputable def weightedInvNormPartial234 (T : ℝ) : ℝ :=
  ∑ z ∈ (finite_zeroSet182 T).toFinset, (zeroWeight191 z : ℝ) / ‖z‖

theorem weightedInvNormPartial234_nonneg (T : ℝ) : 0 ≤ weightedInvNormPartial234 T :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem weightedInvNormPartial234_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    weightedInvNormPartial234 T₁ ≤ weightedInvNormPartial234 T₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_mono (zeroSet182_mono h))
    (fun _ _ _ => by positivity)

/-- **Dyadic weighted-sum bound.** `Σ_{|Im ρ| ≤ 2^K} w(ρ)/‖ρ‖`
`≤ Σ_{|Im ρ| ≤ 1} w(ρ)/‖ρ‖ + 4 log 2 · C · Σ_{k<K} (k+2)`, where `C` is the constant of
`weightedZeroCount234_le`.

Proof: on the annulus `2^K < |Im ρ| ≤ 2^{K+1}`, `1/‖ρ‖ ≤ 2^{−K}` and the weighted count is
`≤ C·(2^{K+1}+2)·log(2^{K+1}+2) ≤ 4 C log 2 · (K+2)`. -/
theorem weightedInvNormPartial234_pow_two_le (K : ℕ) :
    weightedInvNormPartial234 ((2 : ℝ) ^ K)
      ≤ weightedInvNormPartial234 1
        + 4 * Real.log 2 * (6 * (Real.log 6 + 1) * divisorCountConst191)
            * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsub : (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset ⊆
        (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset :=
      Set.Finite.toFinset_mono (zeroSet182_mono (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)))
    have hsplit : weightedInvNormPartial234 ((2 : ℝ) ^ (K + 1)) =
        weightedInvNormPartial234 ((2 : ℝ) ^ K) +
          ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 z : ℝ) / ‖z‖ := by
      have h := Finset.sum_sdiff (f := fun z : ℂ => (zeroWeight191 z : ℝ) / ‖z‖) hsub
      simp only [weightedInvNormPartial234]
      rw [← h, add_comm]
    have hlayer :
        ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 z : ℝ) / ‖z‖
          ≤ 4 * Real.log 2 * (6 * (Real.log 6 + 1) * divisorCountConst191)
              * ((K : ℝ) + 2) := by
      have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      -- on the layer, `2^K < |Im z|`, hence `2^K ≤ ‖z‖`
      have hsum_im : ∀ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ K.succ)).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (2 : ℝ) ^ K ≤ |z.im| := by
        intro z hz
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hz
        have hmem : z ∈ zeroSet182 ((2 : ℝ) ^ K.succ) :=
          (finite_zeroSet182 _).mem_toFinset.mp h1
        refine le_of_lt (not_le.mp fun hle => h2 ?_)
        exact (finite_zeroSet182 _).mem_toFinset.mpr ⟨hmem.1, hmem.2.1, hle, hmem.2.2.2⟩
      have hle1 : ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 z : ℝ) / ‖z‖
          ≤ (∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 z : ℝ))
            * (1 / (2 : ℝ) ^ K) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun z hz => ?_
        have hznorm : (2 : ℝ) ^ K ≤ ‖z‖ :=
          le_trans (hsum_im z hz) (Complex.abs_im_le_norm z)
        have hz0 : (0 : ℝ) < ‖z‖ := lt_of_lt_of_le h2K hznorm
        rw [div_le_iff₀ hz0]
        have hw : (0 : ℝ) ≤ (zeroWeight191 z : ℝ) := by positivity
        calc (zeroWeight191 z : ℝ)
            = (zeroWeight191 z : ℝ) * ((1 / (2 : ℝ) ^ K) * (2 : ℝ) ^ K) := by
              rw [one_div_mul_cancel h2K.ne', mul_one]
          _ ≤ (zeroWeight191 z : ℝ) * ((1 / (2 : ℝ) ^ K) * ‖z‖) := by
              apply mul_le_mul_of_nonneg_left _ hw
              exact mul_le_mul_of_nonneg_left hznorm (by positivity)
          _ = (zeroWeight191 z : ℝ) * (1 / (2 : ℝ) ^ K) * ‖z‖ := by ring
      have hle2 : ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 z : ℝ)
          ≤ weightedZeroCount234 ((2 : ℝ) ^ (K + 1)) := by
        unfold weightedZeroCount234
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_sdiff.mp hz).1)
          (fun _ _ _ => by positivity)
      have hK1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        calc (1 : ℝ) ≤ (2 : ℝ) ^ K := this
          _ ≤ (2 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)
      have hle3 := weightedZeroCount234_le ((2 : ℝ) ^ (K + 1)) hK1
      -- arithmetic: `(2^{K+1}+2) log(2^{K+1}+2) · 2^{−K} ≤ 4 log 2 · (K+2)`
      have hcount : (6 * (Real.log 6 + 1) * divisorCountConst191)
            * ((2 : ℝ) ^ (K + 1) + 2) * Real.log ((2 : ℝ) ^ (K + 1) + 2) * (1 / (2 : ℝ) ^ K)
          ≤ 4 * Real.log 2 * (6 * (Real.log 6 + 1) * divisorCountConst191) * ((K : ℝ) + 2) := by
        have harg : (2 : ℝ) ^ (K + 1) + 2 ≤ 4 * (2 : ℝ) ^ K := by
          have h4 : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by rw [pow_succ]; ring
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
          rw [h4]; linarith
        have harg0 : (0 : ℝ) < (2 : ℝ) ^ (K + 1) + 2 := by positivity
        have hlog : Real.log ((2 : ℝ) ^ (K + 1) + 2) ≤ ((K : ℝ) + 2) * Real.log 2 := by
          calc Real.log ((2 : ℝ) ^ (K + 1) + 2) ≤ Real.log (4 * (2 : ℝ) ^ K) :=
                Real.log_le_log harg0 harg
            _ = Real.log 4 + Real.log ((2 : ℝ) ^ K) := Real.log_mul (by norm_num) (by positivity)
            _ = ((K : ℝ) + 2) * Real.log 2 := by
                rw [Real.log_pow]
                have h4 : Real.log 4 = 2 * Real.log 2 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
                rw [h4]; ring
        have hC0 : (0 : ℝ) ≤ 6 * (Real.log 6 + 1) * divisorCountConst191 := by
          have h := divisorCountConst191_nonneg
          have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
          positivity
        calc (6 * (Real.log 6 + 1) * divisorCountConst191)
              * ((2 : ℝ) ^ (K + 1) + 2) * Real.log ((2 : ℝ) ^ (K + 1) + 2) * (1 / (2 : ℝ) ^ K)
            = ((6 * (Real.log 6 + 1) * divisorCountConst191)
                * ((2 : ℝ) ^ (K + 1) + 2) * Real.log ((2 : ℝ) ^ (K + 1) + 2)) / (2 : ℝ) ^ K := by
              rw [one_div, div_eq_mul_inv]
          _ ≤ ((6 * (Real.log 6 + 1) * divisorCountConst191) * (4 * (2 : ℝ) ^ K)
                * (((K : ℝ) + 2) * Real.log 2)) / (2 : ℝ) ^ K := by
              apply div_le_div_of_nonneg_right _ h2K.le
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left harg hC0
              · exact hlog
              · exact Real.log_nonneg (by linarith)
              · positivity
          _ = 4 * Real.log 2 * (6 * (Real.log 6 + 1) * divisorCountConst191)
                * ((K : ℝ) + 2) := by
              field_simp
      calc ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 z : ℝ) / ‖z‖
          ≤ (∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1))).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K)).toFinset, (zeroWeight191 z : ℝ))
              * (1 / (2 : ℝ) ^ K) := hle1
        _ ≤ weightedZeroCount234 ((2 : ℝ) ^ (K + 1)) * (1 / (2 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_right hle2 (by positivity)
        _ ≤ (6 * (Real.log 6 + 1) * divisorCountConst191)
              * ((2 : ℝ) ^ (K + 1) + 2) * Real.log ((2 : ℝ) ^ (K + 1) + 2)
              * (1 / (2 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_right hle3 (by positivity)
        _ ≤ 4 * Real.log 2 * (6 * (Real.log 6 + 1) * divisorCountConst191)
              * ((K : ℝ) + 2) := hcount
    rw [hsplit, Finset.sum_range_succ]
    linarith [ih, hlayer]

/-- The constant in `Σ_{|Im ρ| ≤ T} w(ρ)/‖ρ‖ ≪ log² T`. -/
noncomputable def invNormConst234 : ℝ :=
  weightedInvNormPartial234 1
    + 200 * (Real.log 2 * (6 * (Real.log 6 + 1) * divisorCountConst191))

/-- **`Σ_{|Im ρ| ≤ T} w(ρ)/‖ρ‖ ≪ log² T` (unconditional)** for `T ≥ 1`. -/
theorem weightedInvNormPartial234_le (T : ℝ) (hT : 1 ≤ T) :
    weightedInvNormPartial234 T
      ≤ invNormConst234 * (Real.log (T + 2)) ^ 2 := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hceil : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have hceil0 : (0 : ℕ) < ⌈T⌉₊ := Nat.ceil_pos.mpr (by linarith)
  set K : ℕ := Nat.log2 ⌈T⌉₊ + 1 with hK
  have hlt : ⌈T⌉₊ < 2 ^ K := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌈T⌉₊
    rw [hK]
    rwa [Nat.log2_eq_log_two]
  have hTle : T ≤ (2 : ℝ) ^ K := by
    calc T ≤ (⌈T⌉₊ : ℝ) := hceil
      _ ≤ ((2 : ℕ) ^ K : ℕ) := by exact_mod_cast hlt.le
      _ = (2 : ℝ) ^ K := by push_cast; ring
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog1 : (1 : ℝ) ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  -- `K + 2 ≤ 5 log (T+2)`
  have hK2 : (K : ℝ) + 2 ≤ 5 * Real.log (T + 2) := by
    have h1 : (Nat.log2 ⌈T⌉₊ : ℝ) ≤ 2 * Real.log (T + 2) := by
      have h := Real.log2_le_logb ⌈T⌉₊
      rw [Real.logb] at h
      have hpos : (0 : ℝ) < ⌈T⌉₊ := by exact_mod_cast hceil0
      have hle : (⌈T⌉₊ : ℝ) ≤ T + 2 := by
        have : (⌈T⌉₊ : ℝ) ≤ T + 1 := by
          have := Nat.ceil_lt_add_one hT0
          linarith
        linarith
      have hstep : Real.log (⌈T⌉₊ : ℝ) / Real.log 2 ≤ Real.log (T + 2) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log hpos hle) (Real.log_nonneg (by norm_num))
      have h2 : Real.log (T + 2) / Real.log 2 ≤ 2 * Real.log (T + 2) := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
        nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 2)]
      linarith [h.trans hstep]
    have h2 : (K : ℝ) = (Nat.log2 ⌈T⌉₊ : ℝ) + 1 := by rw [hK]; push_cast; ring
    rw [h2]
    linarith
  have hsum : ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ≤ ((K : ℝ) + 2) ^ 2 := by
    have h1 : ∑ k ∈ Finset.range K, ((k : ℝ) + 2)
        ≤ ∑ _k ∈ Finset.range K, ((K : ℝ) + 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : (k : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hk)
      linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith
  have hmain := weightedInvNormPartial234_pow_two_le K
  have hmono := weightedInvNormPartial234_mono hTle
  set A : ℝ := Real.log 2 * (6 * (Real.log 6 + 1) * divisorCountConst191) with hAdef
  have hA : (0 : ℝ) ≤ A := by
    rw [hAdef]
    have h1 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have h3 := divisorCountConst191_nonneg
    positivity
  have h1 : weightedInvNormPartial234 T
      ≤ weightedInvNormPartial234 1 + 4 * A * ((K : ℝ) + 2) ^ 2 := by
    refine hmono.trans (hmain.trans ?_)
    have hX : (0 : ℝ) ≤ 4 * A := by linarith
    have := mul_le_mul_of_nonneg_left hsum hX
    linarith
  have h2' : 4 * A * ((K : ℝ) + 2) ^ 2 ≤ 100 * A * (Real.log (T + 2)) ^ 2 := by
    have hsq : ((K : ℝ) + 2) ^ 2 ≤ 25 * (Real.log (T + 2)) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (K : ℝ) + 2 := by positivity
      nlinarith [hK2, Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 2)]
    calc 4 * A * ((K : ℝ) + 2) ^ 2 ≤ 4 * A * (25 * (Real.log (T + 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = 100 * A * (Real.log (T + 2)) ^ 2 := by ring
  have hq1 : (1 : ℝ) ≤ (Real.log (T + 2)) ^ 2 := by nlinarith [hlog1]
  have hP1 : weightedInvNormPartial234 1
      ≤ weightedInvNormPartial234 1 * (Real.log (T + 2)) ^ 2 := by
    have h0 := weightedInvNormPartial234_nonneg 1
    nlinarith
  have hq : (0 : ℝ) ≤ (Real.log (T + 2)) ^ 2 := sq_nonneg _
  have h3 : weightedInvNormPartial234 T
      ≤ (weightedInvNormPartial234 1 + 200 * A) * (Real.log (T + 2)) ^ 2 := by
    calc weightedInvNormPartial234 T ≤ weightedInvNormPartial234 1 + 4 * A * ((K : ℝ) + 2) ^ 2 := h1
      _ ≤ weightedInvNormPartial234 1 + 100 * A * (Real.log (T + 2)) ^ 2 := by linarith [h2']
      _ ≤ weightedInvNormPartial234 1 * (Real.log (T + 2)) ^ 2
            + 100 * A * (Real.log (T + 2)) ^ 2 := by linarith [hP1]
      _ ≤ weightedInvNormPartial234 1 * (Real.log (T + 2)) ^ 2
            + 200 * A * (Real.log (T + 2)) ^ 2 := by nlinarith [hA, hq]
      _ = (weightedInvNormPartial234 1 + 200 * A) * (Real.log (T + 2)) ^ 2 := by ring
  rwa [hAdef] at h3

/-! ## 3. The far tail `Σ_{|Im ρ| > 2T} w(ρ)/‖ρ‖² ≪ log T / T` -/

/-- The weighted `1/‖ρ‖²` mass of the zeros with `2T < |Im ρ| ≤ R`. -/
noncomputable def weightedNormSqWindow234 (T R : ℝ) : ℝ :=
  ∑ z ∈ (finite_zeroSet182 R).toFinset \ (finite_zeroSet182 (2 * T)).toFinset,
    (zeroWeight191 z : ℝ) / ‖z‖ ^ 2

theorem weightedNormSqWindow234_nonneg (T R : ℝ) : 0 ≤ weightedNormSqWindow234 T R :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The dyadic geometric tail: `Σ_{k<K} (k + 2 + A)/2^k ≤ 2A + 12` for `A ≥ 0`. -/
theorem sum_div_pow_two_le234 (A : ℝ) (hA : 0 ≤ A) (K : ℕ) :
    ∑ k ∈ Finset.range K, (((k : ℝ) + 2 + A) / (2 : ℝ) ^ k) ≤ 2 * A + 12 := by
  have key : ∀ K : ℕ, ∑ k ∈ Finset.range K, (((k : ℝ) + 2 + A) / (2 : ℝ) ^ k)
      ≤ 2 * A + 12 - (2 * (K : ℝ) + 2 * A + 6) / (2 : ℝ) ^ K := by
    intro K
    induction K with
    | zero => simp; norm_num
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hstep : (2 * ((K : ℝ) + 1) + 2 * A + 6) / (2 : ℝ) ^ (K + 1)
          = (2 * (K : ℝ) + 2 * A + 6) / (2 : ℝ) ^ K - ((K : ℝ) + 2 + A) / (2 : ℝ) ^ K := by
        rw [pow_succ]
        field_simp
        ring
      linarith [ih, hstep]
  have hK := key K
  have hnonneg : 0 ≤ (2 * (K : ℝ) + 2 * A + 6) / (2 : ℝ) ^ K := by positivity
  linarith

/-- **Dyadic window bound:** `Σ_{2T < |Im ρ| ≤ 2^K T} w(ρ)/‖ρ‖²
≤ 56 C (log(T+2)+1)/T`, where `C = 6(log 6+1)·D` is the weighted-count constant.

Induction on `K`: the layer `(2^K T, 2^{K+1} T]` contributes at most
`(4C/(2^K T))·(K + 2 + log T)` (each `1/‖ρ‖² ≤ (2^K T)^{-2}` and the weighted count is
`≤ C·2^{K+1}T·log(2^{K+1}T+2) ≤ 4C·2^K T·(K+2+log T)`), and
`Σ_k (k+2+A)/2^k ≤ 2A + 12` (`sum_div_pow_two_le234`). -/
theorem weightedNormSqWindow234_pow_two_le {T : ℝ} (hT : 1 ≤ T) (K : ℕ) :
    weightedNormSqWindow234 T ((2 : ℝ) ^ K * T)
      ≤ 56 * (6 * (Real.log 6 + 1) * divisorCountConst191) * (Real.log (T + 2) + 1) / T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT
  -- the sum-style bound
  have hmain : weightedNormSqWindow234 T ((2 : ℝ) ^ K * T)
      ≤ 4 * (6 * (Real.log 6 + 1) * divisorCountConst191)
          * (∑ k ∈ Finset.range K, (((k : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ k)) / T := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · subst hK0
      unfold weightedNormSqWindow234
      rw [pow_zero, one_mul]
      have hempty : (finite_zeroSet182 T).toFinset \ (finite_zeroSet182 (2 * T)).toFinset = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Set.Finite.toFinset_mono
          (zeroSet182_mono (by linarith : T ≤ 2 * T)))
      rw [hempty]
      simp
    · induction K, hKpos using Nat.le_induction with
      | base =>
        unfold weightedNormSqWindow234
        rw [show (2 : ℝ) ^ 1 * T = 2 * T by norm_num, Finset.sdiff_self]
        simp only [Finset.sum_empty]
        have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
        have hD := divisorCountConst191_nonneg
        have hS : (0 : ℝ) ≤ ∑ k ∈ Finset.range 1, (((k : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ k) := by
          apply Finset.sum_nonneg
          intro k _
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          exact div_nonneg (by linarith) (by positivity)
        positivity
      | succ K hK ih =>
      have hK1 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hKT : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)
      have hKT1 : (1 : ℝ) ≤ (2 : ℝ) ^ K * T := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        nlinarith
      have hsub1 : (finite_zeroSet182 (2 * T)).toFinset ⊆ (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset := by
        refine Set.Finite.toFinset_mono (zeroSet182_mono ?_)
        have h2K : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK
          simpa using this
        nlinarith
      have hsub2 : (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset ⊆
          (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset :=
        Set.Finite.toFinset_mono (zeroSet182_mono (by nlinarith : (2 : ℝ) ^ K * T ≤ (2 : ℝ) ^ (K + 1) * T))
      have hunion : ((finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset \
            (finite_zeroSet182 (2 * T)).toFinset)
          ∪ ((finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset)
          = (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
            (finite_zeroSet182 (2 * T)).toFinset := by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨hsub2 h1, h2⟩
          · exact ⟨h1, fun h => h2 (hsub1 h)⟩
        · rintro ⟨h1, h2⟩
          by_cases hz : z ∈ (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset
          · exact Or.inl ⟨hz, h2⟩
          · exact Or.inr ⟨h1, hz⟩
      have hdisj : Disjoint ((finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset \
            (finite_zeroSet182 (2 * T)).toFinset)
          ((finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact (Finset.mem_sdiff.mp hz2).2 (Finset.mem_sdiff.mp hz1).1
      have hlayer : ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
            (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset, (zeroWeight191 z : ℝ) / ‖z‖ ^ 2
          ≤ 4 * (6 * (Real.log 6 + 1) * divisorCountConst191)
              * (((K : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ K) / T := by
        have hsum_im : ∀ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset, (2 : ℝ) ^ K * T ≤ |z.im| := by
          intro z hz
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hz
          have hmem : z ∈ zeroSet182 ((2 : ℝ) ^ (K + 1) * T) :=
            (finite_zeroSet182 _).mem_toFinset.mp h1
          exact le_of_lt (not_le.mp fun hle => h2 ((finite_zeroSet182 _).mem_toFinset.mpr
            ⟨hmem.1, hmem.2.1, hle, hmem.2.2.2⟩))
        have hle1 : ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset, (zeroWeight191 z : ℝ) / ‖z‖ ^ 2
            ≤ (∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset, (zeroWeight191 z : ℝ))
              * (1 / ((2 : ℝ) ^ K * T) ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun z hz => ?_
          have hznorm : (2 : ℝ) ^ K * T ≤ ‖z‖ :=
            le_trans (hsum_im z hz) (Complex.abs_im_le_norm z)
          have hz0 : (0 : ℝ) < ‖z‖ := lt_of_lt_of_le (by positivity) hznorm
          rw [div_le_iff₀ (pow_pos hz0 2)]
          have hw : (0 : ℝ) ≤ (zeroWeight191 z : ℝ) := by positivity
          calc (zeroWeight191 z : ℝ)
              = (zeroWeight191 z : ℝ) * ((1 / ((2 : ℝ) ^ K * T) ^ 2) * ((2 : ℝ) ^ K * T) ^ 2) := by
                rw [one_div_mul_cancel (by positivity : ((2 : ℝ) ^ K * T) ^ 2 ≠ 0), mul_one]
            _ ≤ (zeroWeight191 z : ℝ) * ((1 / ((2 : ℝ) ^ K * T) ^ 2) * ‖z‖ ^ 2) := by
                apply mul_le_mul_of_nonneg_left _ hw
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hznorm 2)
                  (by positivity)
            _ = (zeroWeight191 z : ℝ) * (1 / ((2 : ℝ) ^ K * T) ^ 2) * ‖z‖ ^ 2 := by ring
        have hle2 : ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset, (zeroWeight191 z : ℝ)
            ≤ weightedZeroCount234 ((2 : ℝ) ^ (K + 1) * T) := by
          unfold weightedZeroCount234
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_sdiff.mp hz).1)
            (fun _ _ _ => by positivity)
        have hK1' : (1 : ℝ) ≤ (2 : ℝ) ^ (K + 1) * T := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K + 1) := one_le_pow₀ (by norm_num)
          nlinarith
        have hle3 := weightedZeroCount234_le ((2 : ℝ) ^ (K + 1) * T) hK1'
        have harg : (2 : ℝ) ^ (K + 1) * T + 2 ≤ 4 * ((2 : ℝ) ^ K * T) := by
          have h4 : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by rw [pow_succ]; ring
          nlinarith
        have harg0 : (0 : ℝ) < (2 : ℝ) ^ (K + 1) * T + 2 := by positivity
        have hlog : Real.log ((2 : ℝ) ^ (K + 1) * T + 2)
            ≤ ((K : ℝ) + 2 + Real.log T) := by
          calc Real.log ((2 : ℝ) ^ (K + 1) * T + 2)
              ≤ Real.log (4 * ((2 : ℝ) ^ K * T)) := Real.log_le_log harg0 harg
            _ = Real.log 4 + Real.log ((2 : ℝ) ^ K) + Real.log T := by
                rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
                ring
            _ = Real.log 4 + (K : ℝ) * Real.log 2 + Real.log T := by
                rw [Real.log_pow]
            _ ≤ ((K : ℝ) + 2 + Real.log T) := by
                have h4 : Real.log 4 ≤ 2 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
                  have h2 : Real.log 2 ≤ 1 := by
                    rw [Real.log_le_iff_le_exp (by norm_num)]
                    linarith [Real.exp_one_gt_d9]
                  push_cast
                  linarith
                have h2le : (K : ℝ) * Real.log 2 ≤ (K : ℝ) := by
                  have h2 : Real.log 2 ≤ 1 := by
                    rw [Real.log_le_iff_le_exp (by norm_num)]
                    linarith [Real.exp_one_gt_d9]
                  calc (K : ℝ) * Real.log 2 ≤ (K : ℝ) * 1 :=
                        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K)
                    _ = (K : ℝ) := mul_one _
                nlinarith
        have hC0 : (0 : ℝ) ≤ 6 * (Real.log 6 + 1) * divisorCountConst191 := by
          have h := divisorCountConst191_nonneg
          have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
          positivity
        calc ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset, (zeroWeight191 z : ℝ) / ‖z‖ ^ 2
            ≤ (∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset, (zeroWeight191 z : ℝ))
              * (1 / ((2 : ℝ) ^ K * T) ^ 2) := hle1
          _ ≤ weightedZeroCount234 ((2 : ℝ) ^ (K + 1) * T) * (1 / ((2 : ℝ) ^ K * T) ^ 2) :=
              mul_le_mul_of_nonneg_right hle2 (by positivity)
          _ ≤ ((6 * (Real.log 6 + 1) * divisorCountConst191)
                * ((2 : ℝ) ^ (K + 1) * T + 2) * Real.log ((2 : ℝ) ^ (K + 1) * T + 2))
                * (1 / ((2 : ℝ) ^ K * T) ^ 2) :=
              mul_le_mul_of_nonneg_right hle3 (by positivity)
          _ ≤ 4 * (6 * (Real.log 6 + 1) * divisorCountConst191)
                * (((K : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ K) / T := by
              have hq : (0 : ℝ) < ((2 : ℝ) ^ K * T) ^ 2 := by positivity
              calc (6 * (Real.log 6 + 1) * divisorCountConst191)
                    * ((2 : ℝ) ^ (K + 1) * T + 2) * Real.log ((2 : ℝ) ^ (K + 1) * T + 2)
                    * (1 / ((2 : ℝ) ^ K * T) ^ 2)
                  = ((6 * (Real.log 6 + 1) * divisorCountConst191)
                      * ((2 : ℝ) ^ (K + 1) * T + 2) * Real.log ((2 : ℝ) ^ (K + 1) * T + 2))
                    / ((2 : ℝ) ^ K * T) ^ 2 := by
                    rw [one_div, div_eq_mul_inv]
                _ ≤ ((6 * (Real.log 6 + 1) * divisorCountConst191) * (4 * ((2 : ℝ) ^ K * T))
                      * (((K : ℝ) + 2 + Real.log T))) / ((2 : ℝ) ^ K * T) ^ 2 := by
                    apply div_le_div_of_nonneg_right _ hq.le
                    exact mul_le_mul (mul_le_mul_of_nonneg_left harg hC0) hlog
                      (Real.log_nonneg (by linarith)) (by positivity)
                _ = 4 * (6 * (Real.log 6 + 1) * divisorCountConst191)
                      * (((K : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ K) / T := by
                    field_simp
      have hsplit : weightedNormSqWindow234 T ((2 : ℝ) ^ (K + 1) * T)
          = weightedNormSqWindow234 T ((2 : ℝ) ^ K * T)
            + ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset, (zeroWeight191 z : ℝ) / ‖z‖ ^ 2 := by
        unfold weightedNormSqWindow234
        rw [← hunion, Finset.sum_union hdisj]
      rw [hsplit]
      have hC0 : (0 : ℝ) ≤ 4 * (6 * (Real.log 6 + 1) * divisorCountConst191) := by
        have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
        have h := divisorCountConst191_nonneg
        positivity
      have hTinv : (0 : ℝ) < T := hT0
      calc weightedNormSqWindow234 T ((2 : ℝ) ^ K * T)
            + ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ (K + 1) * T)).toFinset \
              (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset, (zeroWeight191 z : ℝ) / ‖z‖ ^ 2
          ≤ 4 * (6 * (Real.log 6 + 1) * divisorCountConst191)
              * (∑ k ∈ Finset.range K, (((k : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ k)) / T
            + 4 * (6 * (Real.log 6 + 1) * divisorCountConst191)
              * (((K : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ K) / T := by
            apply add_le_add ih hlayer
        _ = 4 * (6 * (Real.log 6 + 1) * divisorCountConst191)
              * (∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ k)) / T := by
            have hSsucc : ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ k)
                = (∑ k ∈ Finset.range K, (((k : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ k))
                  + (((K : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ K) := by
              rw [Finset.sum_range_succ]
            rw [hSsucc]
            ring
  have hS := sum_div_pow_two_le234 (Real.log T) hlogT0 K
  have hlog1 : (1 : ℝ) ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlogTle : Real.log T ≤ Real.log (T + 2) :=
    Real.log_le_log hT0 (by linarith)
  calc weightedNormSqWindow234 T ((2 : ℝ) ^ K * T)
      ≤ 4 * (6 * (Real.log 6 + 1) * divisorCountConst191)
          * (∑ k ∈ Finset.range K, (((k : ℝ) + 2 + Real.log T) / (2 : ℝ) ^ k)) / T := hmain
    _ ≤ 4 * (6 * (Real.log 6 + 1) * divisorCountConst191)
          * (2 * Real.log T + 12) / T := by
        have hC0 : (0 : ℝ) ≤ 4 * (6 * (Real.log 6 + 1) * divisorCountConst191) := by
          have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
          have h := divisorCountConst191_nonneg
          positivity
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS hC0) hT0.le
    _ ≤ 56 * (6 * (Real.log 6 + 1) * divisorCountConst191) * (Real.log (T + 2) + 1) / T := by
        have hC0 : (0 : ℝ) ≤ 6 * (Real.log 6 + 1) * divisorCountConst191 := by
          have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
          have h := divisorCountConst191_nonneg
          positivity
        have hnum : 2 * Real.log T + 12 ≤ 14 * (Real.log (T + 2) + 1) := by linarith
        have := mul_le_mul_of_nonneg_left hnum (by linarith : (0 : ℝ) ≤ 4 * (6 * (Real.log 6 + 1) * divisorCountConst191))
        calc 4 * (6 * (Real.log 6 + 1) * divisorCountConst191) * (2 * Real.log T + 12) / T
            ≤ 4 * (6 * (Real.log 6 + 1) * divisorCountConst191)
                * (14 * (Real.log (T + 2) + 1)) / T := by
              apply div_le_div_of_nonneg_right _ hT0.le
              linarith [this]
          _ = 56 * (6 * (Real.log 6 + 1) * divisorCountConst191)
                * (Real.log (T + 2) + 1) / T := by ring

/-- The far tail `Σ_{|Im ρ| > 2T} w(ρ)/‖ρ‖²` as a `tsum` over the zeros. -/
noncomputable def weightedNormSqTail234 (T : ℝ) : ℝ :=
  ∑' ρ : Zero190, if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0

theorem summable_weightedNormSqTail234 (T : ℝ) :
    Summable fun ρ : Zero190 =>
      if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0 := by
  refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_) summable_weightDivNormSq
  split_ifs with h
  · exact le_rfl
  · positivity

/-- **Far tail bound:** for `T ≥ 1`,
`Σ_{|Im ρ| > 2T} w(ρ)/‖ρ‖² ≤ 56 C (log(T+2)+1)/T`.

Proof: every finite partial sum is bounded by the dyadic window bound
(`weightedNormSqWindow234_pow_two_le`, choosing the dyadic radius beyond the largest
height in the finite set), and the partial sums converge to the `tsum`. -/
theorem weightedNormSqTail234_le {T : ℝ} (hT : 1 ≤ T) :
    weightedNormSqTail234 T
      ≤ 56 * (6 * (Real.log 6 + 1) * divisorCountConst191) * (Real.log (T + 2) + 1) / T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hsum := (summable_weightedNormSqTail234 T).hasSum
  have hall : ∀ s : Finset Zero190,
      ∑ ρ ∈ s, (if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0)
        ≤ 56 * (6 * (Real.log 6 + 1) * divisorCountConst191) * (Real.log (T + 2) + 1) / T := by
    intro s
    set sf : Finset Zero190 := s.filter (fun ρ => 2 * T < |(ρ : ℂ).im|) with hsf
    have hsum_eq : ∑ ρ ∈ s,
          (if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0)
        = ∑ ρ ∈ sf, (zeroWeight191 (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
      rw [hsf, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ρ _
      by_cases h : 2 * T < |(ρ : ℂ).im|
      · rw [ite_eq_left h, ite_eq_left h]
        simp [weight190]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [hsum_eq]
    rcases sf.eq_empty_or_nonempty with hempty | hne
    · rw [hempty]
      simp only [Finset.sum_empty]
      have hC0 : (0 : ℝ) ≤ 6 * (Real.log 6 + 1) * divisorCountConst191 := by
        have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
        have h := divisorCountConst191_nonneg
        positivity
      have hL0 : 0 ≤ Real.log (T + 2) + 1 := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 2)
        linarith
      positivity
    · obtain ⟨ρ₀, hρ₀⟩ := hne
      set R : ℝ := ∑ ρ ∈ sf, |(ρ : ℂ).im| with hR
      have hRpos : 0 < R := by
        have := (Finset.mem_of_mem_filter ρ₀ hρ₀)
        have hsingle : |(ρ₀ : ℂ).im| ≤ R := by
          rw [hR]
          exact Finset.single_le_sum (f := fun ρ : Zero190 => |(ρ : ℂ).im|)
            (fun _ _ => abs_nonneg _) hρ₀
        have h2 : (0 : ℝ) < |(ρ₀ : ℂ).im| := by
          have := (Finset.mem_filter.mp hρ₀).2
          linarith
        linarith
      have hR2 : 2 * T < R := by
        have := (Finset.mem_filter.mp hρ₀).2
        have hsingle : |(ρ₀ : ℂ).im| ≤ R := by
          rw [hR]
          exact Finset.single_le_sum (f := fun ρ : Zero190 => |(ρ : ℂ).im|)
            (fun _ _ => abs_nonneg _) hρ₀
        linarith
      -- choose the dyadic radius
      set K : ℕ := Nat.log2 ⌈R / T⌉₊ + 1 with hK
      have hKpow : R ≤ (2 : ℝ) ^ K * T := by
        have hlt : ⌈R / T⌉₊ < (2 : ℕ) ^ K := by
          have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌈R / T⌉₊
          rw [hK]
          rwa [Nat.log2_eq_log_two]
        have hle1 : R / T ≤ (⌈R / T⌉₊ : ℝ) := Nat.le_ceil _
        have hle2 : R / T ≤ ((2 : ℕ) ^ K : ℝ) := le_trans hle1 (by exact_mod_cast hlt.le)
        rwa [div_le_iff₀ hT0] at hle2
      -- the subset of the full window
      have hsub : sf.image Subtype.val ⊆
          (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset \
            (finite_zeroSet182 (2 * T)).toFinset := by
        intro z hz
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
        have hρsf := Finset.mem_filter.mp hρ
        have him : |(ρ : ℂ).im| ≤ R := by
          rw [hR]
          exact Finset.single_le_sum (f := fun ρ : Zero190 => |(ρ : ℂ).im|)
            (fun _ _ => abs_nonneg _) hρ
        refine Finset.mem_sdiff.mpr ⟨(finite_zeroSet182 _).mem_toFinset.mpr
          ⟨ρ.2.1, ρ.2.2.1, ?_, ρ.2.2.2⟩, fun hz2 => ?_⟩
        · calc |(ρ : ℂ).im| ≤ R := him
            _ ≤ (2 : ℝ) ^ K * T := hKpow
        · have hmem : (ρ : ℂ) ∈ zeroSet182 (2 * T) := (finite_zeroSet182 _).mem_toFinset.mp hz2
          exact absurd hmem.2.2.1 (not_le.mpr hρsf.2)
      calc ∑ ρ ∈ sf, (zeroWeight191 (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2
          = ∑ z ∈ sf.image Subtype.val, (zeroWeight191 z : ℝ) / ‖z‖ ^ 2 := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            exact Subtype.ext hxy
        _ ≤ ∑ z ∈ (finite_zeroSet182 ((2 : ℝ) ^ K * T)).toFinset \
              (finite_zeroSet182 (2 * T)).toFinset, (zeroWeight191 z : ℝ) / ‖z‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = weightedNormSqWindow234 T ((2 : ℝ) ^ K * T) := rfl
        _ ≤ _ := weightedNormSqWindow234_pow_two_le hT K
  refine le_of_tendsto_of_tendsto hsum tendsto_const_nhds ?_
  exact Filter.Eventually.of_forall hall

end

end ProofGen.Erdos479
