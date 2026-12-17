module

public import ProofGen.Erdos479.Phase231LChi3Hadamard
public import ProofGen.Erdos479.Phase153MiddleStrip
public import ProofGen.Erdos479.Phase185DigammaLog

/-!
# Erdős Problem 479: Phase 232 — the strip bound for `L(s, χ₃)` (Tier A)

## Goal and outcome (Tier A, proved)

`StripBoundL231` (Phase 231, §5) is discharged unconditionally, in the
stronger explicit form: there is `C = 3` with
`‖L(s,χ₃)‖ ≤ 3·(|Im s|+2)` for `1/2 ≤ Re s ≤ 2` (hence also
`‖L(s,χ₃)‖ ≤ 3·(|Im s|+2)^(1:ℝ)` and the Phase 231 shape
`C·((|Im s|+2)²·(4+log(|Im s|+2)))`).

## Route (honest note on three-lines)

The assigned route was Mathlib's Hadamard three-lines theorem on the strip
`[-1/2, 3/2]`, with boundary `Re = 3/2` from the Dirichlet series and
boundary `Re = -1/2` from the functional equation
(`XiChi231_one_sub231` + `XiChi231_eq231`, Phase 231) transferred from
`Re = 3/2`. Both boundaries are proved below (§4, Tier B in the assigned
taxonomy). However, the three-lines interpolation itself is **not needed**:
grouping the χ₃ Dirichlet series in triples
`(3k+1)^{-s} - (3k+2)^{-s}` (the `χ₃(3k+3)` term vanishes) gives an
absolutely convergent series for `Re s > 0` whose sum is `L(s,χ₃)` by the
identity theorem from `Re s > 1`, and the first-difference bound
(Phase 153 `norm_cpow_neg_sub_le`) gives `‖L(s,χ₃)‖ ≤ 3‖s‖` already on
`1/2 ≤ Re s ≤ 3/2` — an a priori polynomial bound on the whole middle
strip, stronger than what damping would consume. On `3/2 ≤ Re s ≤ 2` the
absolutely convergent series gives `‖L‖ ≤ 3`. The functional-equation
boundary at `Re = -1/2` (§4) is therefore recorded as the requested
boundary input (gamma-factor ratio bound via Phase 152 sharp Γ decay and
the reflection lower bound), but the headline bound does not pass through
it. No circular use of `Ξχ` growth occurs anywhere.

## Tiers

* **Tier A (proved):** §1 (`∑ n^{-3/2} ≤ 3`, triple sub-sum `≤ 3`),
  §2 (series bound `‖L‖ ≤ 3` on `Re ≥ 3/2`; triple-grouped series
  `F(s) = ∑'_k ((3k+1)^{-s} - (3k+2)^{-s})`, summable for `Re > 0`,
  holomorphic there, `F = L` on `Re > 0` by identity theorem,
  `‖F(s)‖ ≤ 3‖s‖` for `Re ≥ 1/2`), §3 (`StripBoundL231_proved232`,
  explicit `C₀ = 1` rpow form).
* **Tier B (proved boundaries):** §4 (gamma-factor ratio
  `‖Gammaℝ(2-s)‖/‖Gammaℝ(s+1)‖ ≤ (16e⁶/π)(|Im s|+2)⁸` on `Re s = -1/2`,
  and `‖L(s,χ₃)‖ ≤ K(|Im s|+2)⁸` there via the FE).
* **Tier C (analysis):** this header. A literal damped three-lines
  application on `[-1/2,3/2]` would now follow from §2–§4, but is
  redundant given §2.

No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

set_option linter.style.setOption false
set_option linter.style.openClassical false

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology

/-! ## 1. Finite `∑ n^{-3/2}` bounds (Tier A) -/

/-- `∑_{i<N} (i+1)^{-3/2} ≤ 3` (Phase 232): the `i = 0` term is `1` and the
rest is Phase 153's telescoping bound `sum_Ico_rpow_neg_add_one_le` at
`α = 1/2` (bound `1^{-1/2}/(1/2) = 2`). -/
theorem sum_range_succ_rpow_neg_three_half_le232 (N : ℕ) :
    ∑ i ∈ Finset.range N, (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  rcases N with _ | N
  · simp
  · have hsplit : (∑ i ∈ Finset.range (N + 1), (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)))
        = (∑ i ∈ Finset.range 1, (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)))
          + ∑ i ∈ Finset.Ico 1 (N + 1), (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      (Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ N + 1)).symm
    rw [hsplit]
    have h0 : (∑ i ∈ Finset.range 1, (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ))) = 1 := by
      simp
    have hIco : (∑ i ∈ Finset.Ico 1 (N + 1), (((i + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ) - 1)) ≤ 2 := by
      have h := sum_Ico_rpow_neg_add_one_le (α := (1 : ℝ) / 2) (by norm_num)
        (N := 1) (M := N + 1) le_rfl (by omega)
      simpa using h
    rw [h0, show (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) - 1 by norm_num]
    linarith [hIco]

/-- `∑_{n<N} n^{-3/2} ≤ 3` (Phase 232; the `n = 0` term is `0`), by peeling
the first term with `Finset.sum_range_succ'`. -/
theorem sum_range_nat_rpow_neg_three_half_le232 (N : ℕ) :
    ∑ n ∈ Finset.range N, (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  rcases N with _ | N
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, Real.zero_rpow (show (-(3 / 2 : ℝ)) ≠ 0 by norm_num),
      add_zero]
    exact sum_range_succ_rpow_neg_three_half_le232 N

/-- `∑' n, n^{-3/2} ≤ 3` (Phase 232). -/
theorem tsum_nat_rpow_neg_three_half_le232 :
    ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 :=
  Real.tsum_le_of_sum_range_le
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    sum_range_nat_rpow_neg_three_half_le232

/-- The triple sub-sum is dominated by the full sum (Phase 232, by
induction: each `(3k+1)^{-3/2}` is one term of the block
`∑_{i∈Ico 3k (3k+3)} (i+1)^{-3/2}`). -/
theorem sum_range_triple_rpow_le_aux232 (K : ℕ) :
    ∑ k ∈ Finset.range K, ((3 * k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
      ≤ ∑ i ∈ Finset.range (3 * K), (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h3 : 3 * (K + 1) = 3 * K + 3 := by ring
    have hsplit : (∑ i ∈ Finset.range (3 * K + 3), (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)))
        = (∑ i ∈ Finset.range (3 * K), (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)))
          + ∑ i ∈ Finset.Ico (3 * K) (3 * K + 3),
              (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      (Finset.sum_range_add_sum_Ico _ (by omega : 3 * K ≤ 3 * K + 3)).symm
    have hsingle : ((3 * K + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ∑ i ∈ Finset.Ico (3 * K) (3 * K + 3),
            (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Finset.single_le_sum (f := fun i : ℕ => (((i + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)))
        (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (by norm_num)⟩)
    rw [Finset.sum_range_succ, h3, hsplit]
    exact add_le_add ih hsingle

/-- `∑_{k<K} (3k+1)^{-3/2} ≤ 3` (Phase 232). -/
theorem sum_range_triple_rpow_neg_three_half_le232 (K : ℕ) :
    ∑ k ∈ Finset.range K, ((3 * k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 :=
  (sum_range_triple_rpow_le_aux232 K).trans
    (sum_range_succ_rpow_neg_three_half_le232 (3 * K))

/-! ## 2a. Series bound on `Re s ≥ 3/2` (Tier A, the `Re = 3/2` boundary) -/

/-- Term bound for the Dirichlet series of `L₃` on `Re s ≥ 3/2`
(Phase 232, analogue of Phase 231 `norm_term_chi3_le231`). -/
theorem norm_term_chi3_le_three_half232 {s : ℂ} (hs : (3 : ℝ) / 2 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun k : ℕ => chi3Dir226 (k : ZMod 3)) s n‖
      ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [LSeries.term_zero, norm_zero,
      show ((0 : ℕ) : ℝ) = (0 : ℝ) by norm_cast,
      Real.zero_rpow (show (-(3 / 2 : ℝ)) ≠ 0 by norm_num)]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hnorm : ‖((n : ℂ)) ^ s‖ = (n : ℝ) ^ s.re := by
      rw [show ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hnR]
    have hX : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hnR _
    rw [LSeries.term_of_ne_zero hn0, norm_div, hnorm, div_le_iff₀ hX]
    calc ‖chi3Dir226 (n : ZMod 3)‖ ≤ 1 := norm_chi3Dir226_natCast231 n
      _ = (n : ℝ) ^ (-s.re) * (n : ℝ) ^ s.re := by
          rw [Real.rpow_neg hnR.le]
          exact (inv_mul_cancel₀ hX.ne').symm
      _ ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ s.re :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hX.le

/-- **`‖L₃(s)‖ ≤ 3` for `Re s ≥ 3/2` (Phase 232, Tier A):** the Dirichlet
series is dominated termwise by `∑ n^{-3/2} ≤ 3` (§1). This is the
`Re = 3/2` boundary bound. -/
theorem norm_LFunction_chi3_le_three232 {s : ℂ} (hs : (3 : ℝ) / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction chi3Dir226 s‖ ≤ 3 := by
  have hs1 : 1 < s.re := by linarith
  have hg : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hnorm_summ : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k : ℕ => chi3Dir226 (k : ZMod 3)) s n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => norm_term_chi3_le_three_half232 hs n) hg
  rw [chi3Dir226_LFunction_eq_LSeries hs1]
  calc ‖LSeries (fun k : ℕ => chi3Dir226 (k : ZMod 3)) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => chi3Dir226 (k : ZMod 3)) s n‖ :=
        norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        hnorm_summ.tsum_le_tsum (fun n => norm_term_chi3_le_three_half232 hs n) hg
    _ ≤ 3 := tsum_nat_rpow_neg_three_half_le232

/-! ## 2b. The triple-grouped series (Tier A) -/

/-- **Triple-grouped term (Phase 232):** `(3k+1)^{-s} - (3k+2)^{-s}`, the
`k`-th block of the `χ₃` Dirichlet series (the `3k+3` term vanishes since
`χ₃(3k+3) = 0`). -/
noncomputable def tripleTerm232 (s : ℂ) (k : ℕ) : ℂ :=
  (((3 * k + 1 : ℕ) : ℂ)) ^ (-s) - (((3 * k + 2 : ℕ) : ℂ)) ^ (-s)

/-- **Triple-grouped sum (Phase 232):** `F(s) = ∑'_k tripleTerm232 s k`.
Absolutely convergent for `Re s > 0` (§2b) and equal to `L(s,χ₃)` there
(§2c, identity theorem). -/
noncomputable def tripleSum232 (s : ℂ) : ℂ :=
  ∑' k : ℕ, tripleTerm232 s k

/-- First-difference bound for a triple term (Phase 232), from Phase 153
`norm_cpow_neg_sub_le` at `x = 3k+1`, `y = 3k+2`. -/
theorem norm_tripleTerm232_le {s : ℂ} (hs0 : s ≠ 0) (hσ : 0 ≤ s.re) (k : ℕ) :
    ‖tripleTerm232 s k‖ ≤ ‖s‖ * ((3 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  have hcast2 : (((3 * k + 2 : ℕ) : ℝ) : ℂ) = ((3 * k + 2 : ℕ) : ℂ) := by norm_cast
  have hcast1 : (((3 * k + 1 : ℕ) : ℝ) : ℂ) = ((3 * k + 1 : ℕ) : ℂ) := by norm_cast
  have h := norm_cpow_neg_sub_le hs0 hσ (x := ((3 * k + 1 : ℕ) : ℝ))
    (y := ((3 * k + 2 : ℕ) : ℝ))
    (by exact_mod_cast (show 1 ≤ 3 * k + 1 by omega))
    (by exact_mod_cast (show 3 * k + 1 ≤ 3 * k + 2 by omega))
    (by have e : ((3 * k + 2 : ℕ) : ℝ) = ((3 * k + 1 : ℕ) : ℝ) + 1 := by
          push_cast; ring
        rw [e])
  rw [hcast2, hcast1] at h
  rw [tripleTerm232, norm_sub_rev]
  exact h

/-- Summability of `(3k+1)^{-p}` for `p > 1` (Phase 232), by comparison with
the shifted `p`-series `∑ (k+1)^{-p}`. -/
theorem summable_triple_rpow232 {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => ((3 * k + 1 : ℕ) : ℝ) ^ (-p)) := by
  have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ)) : ℝ) ^ (-p)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-p)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun k => ?_) hshift
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.succ_pos k)
    (by exact_mod_cast (show k + 1 ≤ 3 * k + 1 by omega)) (by linarith)

/-- Summability of the dominating bound `‖s‖·(3k+1)^{-Re s - 1}` (Phase 232). -/
theorem summable_norm_bound232 {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => ‖s‖ * ((3 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
  ((summable_triple_rpow232 (p := s.re + 1) (by linarith)).mul_left ‖s‖).congr
    (fun k => by rw [show (-(s.re + 1)) = -s.re - 1 by ring])

/-- The triple-grouped series is (absolutely) summable for `Re s > 0`
(Phase 232). -/
theorem summable_tripleTerm232 {s : ℂ} (hs : 0 < s.re) :
    Summable (tripleTerm232 s) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  exact Summable.of_norm_bounded (summable_norm_bound232 hs)
    (fun k => norm_tripleTerm232_le hs0 hs.le k)

/-- Norm-summability of the triple terms (Phase 232). -/
theorem summable_norm_tripleTerm232 {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => ‖tripleTerm232 s k‖) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (fun k => norm_tripleTerm232_le hs0 hs.le k) (summable_norm_bound232 hs)

/-- **`‖F(s)‖ ≤ 3‖s‖` for `Re s ≥ 1/2` (Phase 232, Tier A):** termwise
first-difference bound, then `∑_k (3k+1)^{-3/2} ≤ 3` (§1) since
`-Re s - 1 ≤ -3/2`. -/
theorem norm_tripleSum232_le {s : ℂ} (hs0 : s ≠ 0) (hσ : (1 : ℝ) / 2 ≤ s.re) :
    ‖tripleSum232 s‖ ≤ 3 * ‖s‖ := by
  have hspos : 0 < s.re := by linarith
  have hsumm_rpow : Summable (fun k : ℕ => ((3 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
    (summable_triple_rpow232 (p := s.re + 1) (by linarith)).congr
      (fun k => by rw [show (-(s.re + 1)) = -s.re - 1 by ring])
  have htsum3 : ∑' k : ℕ, ((3 * k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 :=
    Real.tsum_le_of_sum_range_le
      (fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      sum_range_triple_rpow_neg_three_half_le232
  unfold tripleSum232
  calc ‖∑' k : ℕ, tripleTerm232 s k‖
      ≤ ∑' k : ℕ, ‖tripleTerm232 s k‖ :=
        norm_tsum_le_tsum_norm (summable_norm_tripleTerm232 hspos)
    _ ≤ ∑' k : ℕ, ‖s‖ * ((3 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
        (summable_norm_tripleTerm232 hspos).tsum_le_tsum
          (fun k => norm_tripleTerm232_le hs0 (by linarith) k)
            (summable_norm_bound232 hspos)
    _ = ‖s‖ * ∑' k : ℕ, ((3 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ ‖s‖ * ∑' k : ℕ, ((3 * k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          ((summable_triple_rpow232 (p := s.re + 1) (by linarith)).congr
              (fun k => by rw [show (-(s.re + 1)) = -s.re - 1 by ring])
            |>.tsum_le_tsum
            (fun k => Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (show 1 ≤ 3 * k + 1 by omega)) (by linarith))
            (summable_triple_rpow232 (p := (3 : ℝ) / 2) (by norm_num)))
          (norm_nonneg s)
    _ ≤ ‖s‖ * 3 := mul_le_mul_of_nonneg_left htsum3 (norm_nonneg s)
    _ = 3 * ‖s‖ := mul_comm _ _

/-- **The triple-grouped sum is holomorphic on `Re s > 0` (Phase 232):**
at each `s₀` with `Re s₀ > 0`, apply Mathlib's
`Complex.differentiableOn_tsum_of_summable_norm` on the ball of radius
`min (Re s₀/2) 1` around `s₀`, where `Re ≥ Re s₀/2` and `‖s‖ ≤ ‖s₀‖+1`
give the summable majorant `(‖s₀‖+1)(3k+1)^{-Re s₀/2-1}`. -/
theorem differentiableAt_tripleSum232 {s0 : ℂ} (hs : 0 < s0.re) :
    DifferentiableAt ℂ tripleSum232 s0 := by
  set r : ℝ := min (s0.re / 2) 1 with hrdef
  have hrpos : 0 < r := lt_min (by linarith) (by norm_num)
  have hr_re : r ≤ s0.re / 2 := min_le_left _ _
  have hr_one : r ≤ 1 := min_le_right _ _
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (tripleTerm232 · k) (Metric.ball s0 r) := by
    intro k
    have hc1 : (((3 * k + 1 : ℕ)) : ℂ) ≠ 0 := by
      exact_mod_cast (show 3 * k + 1 ≠ 0 by omega)
    have hc2 : (((3 * k + 2 : ℕ)) : ℂ) ≠ 0 := by
      exact_mod_cast (show 3 * k + 2 ≠ 0 by omega)
    have h1 : Differentiable ℂ (fun s : ℂ => (((3 * k + 1 : ℕ)) : ℂ) ^ (-s)) :=
      fun s => (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z) s).const_cpow
        (Or.inl hc1)
    have h2 : Differentiable ℂ (fun s : ℂ => (((3 * k + 2 : ℕ)) : ℂ) ^ (-s)) :=
      fun s => (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z) s).const_cpow
        (Or.inl hc2)
    exact (h1.sub h2).differentiableOn
  have hle : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball s0 r →
      ‖tripleTerm232 w k‖ ≤ (‖s0‖ + 1) * ((3 * k + 1 : ℕ) : ℝ) ^ (-(s0.re / 2) - 1) := by
    intro k w hw
    have hdist : ‖w - s0‖ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact hw
    have hre : s0.re / 2 ≤ w.re := by
      have h1 : |(w - s0).re| ≤ ‖w - s0‖ := Complex.abs_re_le_norm _
      have h2 : (w - s0).re = w.re - s0.re := by simp
      rw [h2] at h1
      have h3 := (abs_le.mp h1).1
      linarith [hdist.le, hr_re, h3]
    have hw0 : w ≠ 0 := by
      intro h
      rw [h] at hre
      simp at hre
      linarith
    have hnormw : ‖w‖ ≤ ‖s0‖ + 1 := by
      calc ‖w‖ = ‖w - s0 + s0‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - s0‖ + ‖s0‖ := norm_add_le _ _
        _ ≤ 1 + ‖s0‖ := by linarith [hdist.le, hr_one]
        _ = ‖s0‖ + 1 := by ring
    calc ‖tripleTerm232 w k‖
        ≤ ‖w‖ * ((3 * k + 1 : ℕ) : ℝ) ^ (-w.re - 1) :=
          norm_tripleTerm232_le hw0 (by linarith) k
      _ ≤ (‖s0‖ + 1) * ((3 * k + 1 : ℕ) : ℝ) ^ (-(s0.re / 2) - 1) :=
          mul_le_mul hnormw
            (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (show 1 ≤ 3 * k + 1 by omega)) (by linarith))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (by linarith [norm_nonneg s0])
  have hu : Summable (fun k : ℕ =>
      (‖s0‖ + 1) * ((3 * k + 1 : ℕ) : ℝ) ^ (-(s0.re / 2) - 1)) :=
    ((summable_triple_rpow232 (p := s0.re / 2 + 1) (by linarith)).mul_left _).congr
      (fun k => by rw [show (-(s0.re / 2 + 1)) = -(s0.re / 2) - 1 by ring])
  have hD := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun k s => tripleTerm232 s k) (U := Metric.ball s0 r)
    (u := fun k : ℕ => (‖s0‖ + 1) * ((3 * k + 1 : ℕ) : ℝ) ^ (-(s0.re / 2) - 1))
    hu hdiff Metric.isOpen_ball hle
  exact hD.differentiableAt (Metric.ball_mem_nhds s0 hrpos)

/-! ## 2c. Identification `F = L₃` on `Re s > 0` (Tier A) -/

/-- The `3k` term of the χ₃ series vanishes (Phase 232). -/
theorem lseries_term_chi3_three_mul232 (s : ℂ) (k : ℕ) :
    LSeries.term (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s (3 * k) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero (by omega : 3 * k ≠ 0),
      chi3Dir226_natCast (3 * k)]
    simp

/-- The `3k+1` term of the χ₃ series is `(3k+1)^{-s}` (Phase 232). -/
theorem lseries_term_chi3_three_mul_add_one232 (s : ℂ) (k : ℕ) :
    LSeries.term (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s (3 * k + 1)
      = (((3 * k + 1 : ℕ)) : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero (by omega : 3 * k + 1 ≠ 0),
    chi3Dir226_prime_of_mod_one (by omega : (3 * k + 1) % 3 = 1),
    Complex.cpow_neg, one_div]

/-- The `3k+2` term of the χ₃ series is `-(3k+2)^{-s}` (Phase 232). -/
theorem lseries_term_chi3_three_mul_add_two232 (s : ℂ) (k : ℕ) :
    LSeries.term (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s (3 * k + 2)
      = -(((3 * k + 2 : ℕ)) : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero (by omega : 3 * k + 2 ≠ 0),
    chi3Dir226_prime_of_mod_two (by omega : (3 * k + 2) % 3 = 2),
    Complex.cpow_neg]
  rw [div_eq_mul_inv]
  ring

/-- Finite regrouping (Phase 232): the first `K` triple blocks sum to the
first `3K` Dirichlet terms. -/
theorem sum_range_tripleTerm232_eq (s : ℂ) (K : ℕ) :
    ∑ k ∈ Finset.range K, tripleTerm232 s k
      = ∑ n ∈ Finset.range (3 * K),
          LSeries.term (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s n := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h3 : 3 * (K + 1) = 3 * K + 3 := by ring
    have hsplit : (∑ n ∈ Finset.range (3 * K + 3),
          LSeries.term (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s n)
        = (∑ n ∈ Finset.range (3 * K),
            LSeries.term (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s n)
          + ∑ n ∈ Finset.Ico (3 * K) (3 * K + 3),
              LSeries.term (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s n :=
      (Finset.sum_range_add_sum_Ico _ (by omega : 3 * K ≤ 3 * K + 3)).symm
    rw [Finset.sum_range_succ, ih, h3, hsplit,
      Finset.sum_Ico_succ_top (by omega : 3 * K ≤ 3 * K + 2),
      Finset.sum_Ico_succ_top (by omega : 3 * K ≤ 3 * K + 1),
      Finset.sum_Ico_succ_top (by omega : 3 * K ≤ 3 * K)]
    simp only [Finset.Ico_self, Finset.sum_empty]
    rw [tripleTerm232, lseries_term_chi3_three_mul232,
      lseries_term_chi3_three_mul_add_one232, lseries_term_chi3_three_mul_add_two232]
    ring

/-- **`F(s) = L(s,χ₃)` for `Re s > 1` (Phase 232):** both sides are limits
of the same finite regrouped partial sums. -/
theorem tripleSum232_eq_LFunction_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    tripleSum232 s = DirichletCharacter.LFunction chi3Dir226 s := by
  have htendF : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, tripleTerm232 s k)
      atTop (𝓝 (tripleSum232 s)) :=
    (summable_tripleTerm232 (by linarith)).hasSum.tendsto_sum_nat
  have hsumL : HasSum (LSeries.term (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s)
      (LSeries (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s) :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re chi3Dir226 hs).LSeriesHasSum
  have htendL : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N,
          LSeries.term (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s n)
      atTop (𝓝 (LSeries (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s)) :=
    hsumL.tendsto_sum_nat
  have htend3 : Tendsto (fun K : ℕ => 3 * K) atTop atTop :=
    tendsto_atTop_mono (fun K => by omega : ∀ K : ℕ, K ≤ 3 * K) tendsto_id
  have heq : tripleSum232 s = LSeries (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s :=
    tendsto_nhds_unique htendF
      ((htendL.comp htend3).congr (fun K => (sum_range_tripleTerm232_eq s K).symm))
  exact heq.trans (chi3Dir226_LFunction_eq_LSeries hs).symm

/-- **`F(s) = L(s,χ₃)` for `Re s > 0` (Phase 232, Tier A):** identity
theorem on the half-plane, from `Re s > 1` (the `Phase230` pattern). -/
theorem tripleSum232_eq_LFunction232 {s : ℂ} (hs : 0 < s.re) :
    tripleSum232 s = DirichletCharacter.LFunction chi3Dir226 s := by
  have hUopen : IsOpen {z : ℂ | (0 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hUconv : Convex ℝ {z : ℂ | (0 : ℝ) < z.re} :=
    (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hdiffF : DifferentiableOn ℂ tripleSum232 {z : ℂ | (0 : ℝ) < z.re} :=
    fun z hz => (differentiableAt_tripleSum232 hz).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ tripleSum232 {z : ℂ | (0 : ℝ) < z.re} :=
    hdiffF.analyticOnNhd hUopen
  have hg : AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi3Dir226)
      {z : ℂ | (0 : ℝ) < z.re} :=
    (chi3Dir226_differentiable_LFunction.differentiableOn).analyticOnNhd hUopen
  have hev : tripleSum232 =ᶠ[𝓝 (2 : ℂ)]
      DirichletCharacter.LFunction chi3Dir226 := by
    have hmem : {z : ℂ | (1 : ℝ) < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz using tripleSum232_eq_LFunction_of_one_lt_re hz
  have h2mem : (2 : ℂ) ∈ {z : ℂ | (0 : ℝ) < z.re} := by simp
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg
    hUconv.isPreconnected h2mem hev
  exact heq hs

/-! ## 3. The strip bound (Tier A) -/

/-- **`‖L₃(s)‖ ≤ 3(|Im s|+2)` on `1/2 ≤ Re s ≤ 2` (Phase 232, Tier A):**
on `Re s ≤ 3/2` the triple-grouped bound `‖F(s)‖ ≤ 3‖s‖` (§2) with
`‖s‖ ≤ |Im s| + 2`; on `Re s ≥ 3/2` the series bound `‖L₃‖ ≤ 3` (§2a). -/
theorem norm_LFunction_chi3_le_strip232 {s : ℂ} (h1 : (1 : ℝ) / 2 ≤ s.re)
    (_h2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction chi3Dir226 s‖ ≤ 3 * (|s.im| + 2) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
    linarith
  by_cases hle : s.re ≤ (3 : ℝ) / 2
  · have heq : ‖DirichletCharacter.LFunction chi3Dir226 s‖ = ‖tripleSum232 s‖ :=
      congrArg norm (tripleSum232_eq_LFunction232 (by linarith)).symm
    have hnorms : ‖s‖ ≤ |s.im| + 2 := by
      have he : s = ((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * Complex.I :=
        (Complex.re_add_im s).symm
      calc ‖s‖ = ‖((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * Complex.I‖ :=
            congrArg norm he
        _ ≤ ‖((s.re : ℝ) : ℂ)‖ + ‖((s.im : ℝ) : ℂ) * Complex.I‖ :=
            norm_add_le _ _
        _ = |s.re| + |s.im| := by
            rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
        _ ≤ |s.im| + 2 := by
            have habs : |s.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, hle⟩
            linarith
    rw [heq]
    exact (norm_tripleSum232_le hs0 h1).trans
      (mul_le_mul_of_nonneg_left hnorms (by norm_num))
  · have h32 : (3 : ℝ) / 2 ≤ s.re := by
      have hlt : (3 : ℝ) / 2 < s.re := lt_of_not_ge hle
      linarith
    refine (norm_LFunction_chi3_le_three232 h32).trans ?_
    have h1le : (1 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
    calc (3 : ℝ) = 3 * 1 := by norm_num
      _ ≤ 3 * (|s.im| + 2) := mul_le_mul_of_nonneg_left h1le (by norm_num)

/-- **`StripBoundL231` is proved (Phase 232, Tier A), with `C = 3`:**
`‖L₃(s)‖ ≤ 3·(|Im s|+2) ≤ 3·((|Im s|+2)²·(4+log(|Im s|+2)))` on
`1/2 ≤ Re s ≤ 2`. -/
theorem stripBoundL231_proved232 : StripBoundL231 := by
  refine ⟨3, by norm_num, fun s h1 h2 => ?_⟩
  refine (norm_LFunction_chi3_le_strip232 h1 h2).trans ?_
  have hx1 : (1 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
  have hlognn : (0 : ℝ) ≤ Real.log (|s.im| + 2) := Real.log_nonneg hx1
  have hfac : (|s.im| + 2) ≤ (|s.im| + 2) ^ 2 * (4 + Real.log (|s.im| + 2)) := by
    calc (|s.im| + 2) = (|s.im| + 2) * 1 := (mul_one _).symm
      _ ≤ (|s.im| + 2) * (4 + Real.log (|s.im| + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [abs_nonneg s.im])
      _ ≤ ((|s.im| + 2) * (|s.im| + 2)) * (4 + Real.log (|s.im| + 2)) :=
          mul_le_mul_of_nonneg_right
            (by calc (|s.im| + 2) = (|s.im| + 2) * 1 := (mul_one _).symm
                  _ ≤ (|s.im| + 2) * (|s.im| + 2) :=
                      mul_le_mul_of_nonneg_left hx1 (by linarith [abs_nonneg s.im]))
            (by linarith)
      _ = (|s.im| + 2) ^ 2 * (4 + Real.log (|s.im| + 2)) := by ring
  exact mul_le_mul_of_nonneg_left hfac (by norm_num)

/-- **Explicit-exponent form (Phase 232, Tier A):** `C₀ = 1`,
`‖L₃(s)‖ ≤ 3·(|Im s|+2)^(1:ℝ)` on `1/2 ≤ Re s ≤ 2`. -/
theorem exists_norm_LFunction_chi3_le_rpow232 :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re → s.re ≤ 2 →
      ‖DirichletCharacter.LFunction chi3Dir226 s‖ ≤ C * (|s.im| + 2) ^ (1 : ℝ) := by
  refine ⟨3, by norm_num, fun s h1 h2 => ?_⟩
  rw [Real.rpow_one]
  exact norm_LFunction_chi3_le_strip232 h1 h2

/-! ## 4. Gamma-factor ratio and the `Re = -1/2` FE boundary (Tier B) -/

/-- **Γ lower bound on `Re v = 1/4` (Phase 232, all heights):**
`(π/(4e³))·(|Im v|+2)^{-4}·exp(-(π/2)|Im v|) ≤ ‖Γ(v)‖`, from Euler's
reflection formula, `‖sin(πv)‖ ≤ exp(π|Im v|)` (Phase 182
`norm_sin_le_exp_abs_im`) and Phase 152's sharp upper decay at `1-v`
(`Re (1-v) = 3/4`). This is the `Re = 1/4` case of Phase 185's
`exists_norm_Gamma_ge_rpow_exp`, proved here for all `|Im v|` (no
`|Im v| ≥ 2` restriction) because the sharp decay and sin bounds hold
for all heights. -/
theorem gamma_lower_of_re_quarter232 {v : ℂ} (hv : v.re = 1 / 4) :
    (Real.pi / (4 * Real.exp 3)) * ((|v.im| + 2) ^ 4)⁻¹
        * Real.exp (-(Real.pi / 2) * |v.im|)
      ≤ ‖Complex.Gamma v‖ := by
  have hΓ1 : ‖Complex.Gamma (1 - v)‖
      ≤ (4 * Real.exp 3) * (|v.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |v.im|) := by
    have h := norm_Gamma_le_sharp_decay (s := 1 - v)
      (by simp only [Complex.sub_re, Complex.one_re]; linarith [hv])
      (by simp only [Complex.sub_re, Complex.one_re]; linarith [hv])
    rwa [show (1 - v).im = -v.im by simp, abs_neg] at h
  have hsin : ‖Complex.sin (Real.pi * v)‖ ≤ Real.exp (Real.pi * |v.im|) := by
    have h := norm_sin_le_exp_abs_im (Real.pi * v)
    rwa [show (Real.pi * v).im = Real.pi * v.im by simp, abs_mul,
      abs_of_pos Real.pi_pos] at h
  have hrefl := Complex.Gamma_mul_Gamma_one_sub v
  have hΓs0 : Complex.Gamma v ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith [hv])
  have hΓ1s0 : Complex.Gamma (1 - v) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.sub_re, Complex.one_re]
    linarith [hv]
  have hsin0 : Complex.sin (Real.pi * v) ≠ 0 := by
    intro h
    have hπ : (Real.pi : ℂ) / Complex.sin (Real.pi * v) = 0 := by rw [h]; simp
    rw [← hrefl] at hπ
    exact (mul_ne_zero hΓs0 hΓ1s0) hπ
  have hsinpos : 0 < ‖Complex.sin (Real.pi * v)‖ := norm_pos_iff.mpr hsin0
  have hΓ1pos : 0 < ‖Complex.Gamma (1 - v)‖ := norm_pos_iff.mpr hΓ1s0
  have hnorm : ‖Complex.Gamma v‖ * ‖Complex.Gamma (1 - v)‖
      = Real.pi / ‖Complex.sin (Real.pi * v)‖ := by
    have h := congrArg norm hrefl
    rw [norm_mul, norm_div] at h
    rw [h]
    rw [show ‖(Real.pi : ℂ)‖ = Real.pi by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
  have hden : ‖Complex.sin (Real.pi * v)‖ * ‖Complex.Gamma (1 - v)‖
      ≤ Real.exp (Real.pi * |v.im|)
        * ((4 * Real.exp 3) * (|v.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |v.im|)) :=
    mul_le_mul hsin hΓ1 hΓ1pos.le (Real.exp_pos _).le
  have hstep : Real.pi / (Real.exp (Real.pi * |v.im|)
        * ((4 * Real.exp 3) * (|v.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |v.im|)))
      ≤ ‖Complex.Gamma v‖ := by
    have h1 : Real.pi / (Real.exp (Real.pi * |v.im|)
          * ((4 * Real.exp 3) * (|v.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |v.im|)))
        ≤ Real.pi / (‖Complex.sin (Real.pi * v)‖ * ‖Complex.Gamma (1 - v)‖) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hsinpos hΓ1pos) hden
    have h2 : Real.pi / (‖Complex.sin (Real.pi * v)‖ * ‖Complex.Gamma (1 - v)‖)
        = ‖Complex.Gamma v‖ := by
      rw [← div_div, ← hnorm]
      field_simp
    exact h1.trans_eq h2
  refine hstep.trans_eq' ?_
  have hden2 : Real.exp (Real.pi * |v.im|)
        * ((4 * Real.exp 3) * (|v.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |v.im|))
      = (4 * Real.exp 3) * (|v.im| + 2) ^ 4 * Real.exp (Real.pi / 2 * |v.im|) := by
    have hexp : Real.exp (Real.pi * |v.im|) * Real.exp (-(Real.pi / 2) * |v.im|)
        = Real.exp (Real.pi / 2 * |v.im|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (Real.pi * |v.im|)
          * ((4 * Real.exp 3) * (|v.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |v.im|))
        = (4 * Real.exp 3) * (|v.im| + 2) ^ 4
            * (Real.exp (Real.pi * |v.im|) * Real.exp (-(Real.pi / 2) * |v.im|)) := by ring
      _ = (4 * Real.exp 3) * (|v.im| + 2) ^ 4 * Real.exp (Real.pi / 2 * |v.im|) := by
          rw [hexp]
  rw [hden2]
  have hexp2 : Real.exp (-(Real.pi / 2) * |v.im|)
      = (Real.exp (Real.pi / 2 * |v.im|))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hexp2]
  have hπne : Real.pi ≠ 0 := Real.pi_ne_zero
  have he3ne : Real.exp 3 ≠ 0 := (Real.exp_pos 3).ne'
  have hPne : ((|v.im| + 2) ^ 4) ≠ 0 :=
    pow_ne_zero 4 (by linarith [abs_nonneg v.im] : (|v.im| + 2) ≠ 0)
  have hEne : Real.exp (Real.pi / 2 * |v.im|) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- **Gamma-factor ratio on `Re s = -1/2` (Phase 232, Tier B/C):**
`‖Gammaℝ(2-s)‖/‖Gammaℝ(s+1)‖ ≤ (16e⁶/π)·(|Im s|+2)⁸`. The π-powers
contribute `π^{-1} ≤ 1`; the Γ factors are Phase 152's sharp decay at
`(2-s)/2` (`Re = 5/4`, exponent `exp(-(π/4)|Im s|)`) divided by the
reflection lower bound at `(s+1)/2` (`Re = 1/4`, same exponential rate),
so the exponentials cancel. -/
theorem norm_GammaR_ratio_neg_half232 {s : ℂ} (hs : s.re = -1 / 2) :
    ‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖
      ≤ (16 * (Real.exp 3) ^ 2 / Real.pi) * ((|s.im| + 2) ^ 8) := by
  have hure : ((2 - s) / 2).re = 5 / 4 := by simp [hs]; norm_num
  have huim : ((2 - s) / 2).im = -(s.im / 2) := by simp; ring
  have hvre : ((s + 1) / 2).re = 1 / 4 := by simp [hs]; norm_num
  have hvim : ((s + 1) / 2).im = s.im / 2 := by simp
  have habs_half : |s.im / 2| = |s.im| / 2 := by rw [abs_div]; norm_num
  set P : ℝ := |s.im| / 2 + 2 with hPdef
  have hPpos : 0 < P := by rw [hPdef]; linarith [abs_nonneg s.im]
  have hPle : P ≤ |s.im| + 2 := by rw [hPdef]; linarith [abs_nonneg s.im]
  have hΓu : ‖Complex.Gamma ((2 - s) / 2)‖
      ≤ (4 * Real.exp 3) * P ^ 4 * Real.exp (-(Real.pi / 4) * |s.im|) := by
    have h := norm_Gamma_le_sharp_decay (s := (2 - s) / 2)
      (by rw [hure]; norm_num) (by rw [hure]; norm_num)
    rw [huim, abs_neg, habs_half, ← hPdef] at h
    refine h.trans_eq ?_
    rw [show (-(Real.pi / 2) * (|s.im| / 2)) = -(Real.pi / 4) * |s.im| by ring]
  have hΓv : (Real.pi / (4 * Real.exp 3)) * (P ^ 4)⁻¹
        * Real.exp (-(Real.pi / 4) * |s.im|)
      ≤ ‖Complex.Gamma ((s + 1) / 2)‖ := by
    have h := gamma_lower_of_re_quarter232 (v := (s + 1) / 2) hvre
    rw [hvim, habs_half, ← hPdef,
      show (-(Real.pi / 2) * (|s.im| / 2)) = -(Real.pi / 4) * |s.im| by ring] at h
    exact h
  have hΓvpos : 0 < ‖Complex.Gamma ((s + 1) / 2)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by rw [hvre]; norm_num))
  have hratioΓ : ‖Complex.Gamma ((2 - s) / 2)‖ / ‖Complex.Gamma ((s + 1) / 2)‖
      ≤ (16 * (Real.exp 3) ^ 2 / Real.pi) * ((|s.im| + 2) ^ 8) := by
    have hcoeffnn : (0 : ℝ) ≤ 16 * (Real.exp 3) ^ 2 / Real.pi := by positivity
    calc ‖Complex.Gamma ((2 - s) / 2)‖ / ‖Complex.Gamma ((s + 1) / 2)‖
        ≤ ((4 * Real.exp 3) * P ^ 4 * Real.exp (-(Real.pi / 4) * |s.im|))
            / ‖Complex.Gamma ((s + 1) / 2)‖ :=
          (div_le_div_iff_of_pos_right hΓvpos).mpr hΓu
      _ ≤ ((4 * Real.exp 3) * P ^ 4 * Real.exp (-(Real.pi / 4) * |s.im|))
            / ((Real.pi / (4 * Real.exp 3)) * (P ^ 4)⁻¹
              * Real.exp (-(Real.pi / 4) * |s.im|)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hΓv
      _ = (16 * (Real.exp 3) ^ 2 / Real.pi) * P ^ 8 := by
          have hPne : P ≠ 0 := hPpos.ne'
          have hEne : Real.exp (-(Real.pi / 4) * |s.im|) ≠ 0 := (Real.exp_pos _).ne'
          have hπne : Real.pi ≠ 0 := Real.pi_ne_zero
          have he3ne : Real.exp 3 ≠ 0 := (Real.exp_pos 3).ne'
          field_simp
          norm_num
      _ ≤ (16 * (Real.exp 3) ^ 2 / Real.pi) * ((|s.im| + 2) ^ 8) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPpos.le hPle 8) hcoeffnn
  have hnormR2 : ‖Complex.Gammaℝ (2 - s)‖
      = (Real.pi) ^ (-(5 / 4 : ℝ)) * ‖Complex.Gamma ((2 - s) / 2)‖ := by
    have hre2 : (-(2 - s) / 2).re = -(5 / 4 : ℝ) := by
      have e : (-(2 - s) / 2) = -((2 - s) / 2) := by ring
      rw [e]
      simp [hure]
    rw [Complex.Gammaℝ_def, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hre2]
  have hnormR1 : ‖Complex.Gammaℝ (s + 1)‖
      = (Real.pi) ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma ((s + 1) / 2)‖ := by
    have hre1 : (-(s + 1) / 2).re = -(1 / 4 : ℝ) := by
      have e : (-(s + 1) / 2) = -((s + 1) / 2) := by ring
      rw [e]
      simp [hvre]
    rw [Complex.Gammaℝ_def, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hre1]
  calc ‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖
      = ((Real.pi) ^ (-(5 / 4 : ℝ)) * ‖Complex.Gamma ((2 - s) / 2)‖)
          / ((Real.pi) ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma ((s + 1) / 2)‖) := by
        rw [hnormR2, hnormR1]
    _ = (Real.pi) ^ (-1 : ℝ)
          * (‖Complex.Gamma ((2 - s) / 2)‖ / ‖Complex.Gamma ((s + 1) / 2)‖) := by
        rw [mul_div_mul_comm, ← Real.rpow_sub Real.pi_pos,
          show (-(5 / 4 : ℝ)) - (-(1 / 4 : ℝ)) = (-1 : ℝ) by norm_num]
    _ ≤ 1 * (‖Complex.Gamma ((2 - s) / 2)‖ / ‖Complex.Gamma ((s + 1) / 2)‖) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
            (by norm_num))
          (div_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (16 * (Real.exp 3) ^ 2 / Real.pi) * ((|s.im| + 2) ^ 8) := by
        rw [one_mul]
        exact hratioΓ

/-- **`‖L₃(s)‖ ≤ K(|Im s|+2)⁸` on `Re s = -1/2` (Phase 232, Tier B), with
`K = 144(e³)²/π`:** the functional equation `Ξχ(1-s) = Ξχ(s)`
(Phase 231) at `Re s = -1/2`, where `1-s` has `Re = 3/2` (series bound
`≤ 3`, §2a), times the gamma-factor ratio bound above; the `3`-power
factor contributes `3^{(3/4)-(-1/4)} = 3`. This is the left boundary of
the assigned three-lines strip `[-1/2, 3/2]`. -/
theorem exists_norm_LFunction_chi3_neg_half_le232 :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, s.re = -1 / 2 →
      ‖DirichletCharacter.LFunction chi3Dir226 s‖ ≤ K * ((|s.im| + 2) ^ 8) := by
  refine ⟨9 * (16 * (Real.exp 3) ^ 2 / Real.pi), by positivity, fun s hs => ?_⟩
  have hΓ1 : Complex.Gammaℝ (s + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp [hs]; norm_num)
  have hΓ2 : Complex.Gammaℝ (2 - s) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp [hs]; norm_num)
  have hΓ2' : Complex.Gammaℝ ((1 - s) + 1) ≠ 0 := by
    rw [show (1 - s) + 1 = 2 - s by ring]
    exact hΓ2
  have h1 := XiChi231_eq231 (s := s) hΓ1
  have h2 := XiChi231_eq231 (s := 1 - s) hΓ2'
  rw [XiChi231_one_sub231 s] at h2
  have he2 : (1 - s) + 1 = 2 - s := by ring
  rw [he2] at h2
  have heq : (3 : ℂ) ^ (s / 2) * DirichletCharacter.LFunction chi3Dir226 s
        * Complex.Gammaℝ (s + 1)
      = (3 : ℂ) ^ ((1 - s) / 2) * DirichletCharacter.LFunction chi3Dir226 (1 - s)
        * Complex.Gammaℝ (2 - s) :=
    h1.symm.trans h2
  have hnormeq : ‖(3 : ℂ) ^ (s / 2)‖
        * ‖DirichletCharacter.LFunction chi3Dir226 s‖ * ‖Complex.Gammaℝ (s + 1)‖
      = ‖(3 : ℂ) ^ ((1 - s) / 2)‖
        * ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖
        * ‖Complex.Gammaℝ (2 - s)‖ := by
    have h := congrArg norm heq
    simpa [norm_mul] using h
  have h3norm1 : ‖(3 : ℂ) ^ (s / 2)‖ = (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    simp [hs]
    norm_num
  have h3norm2 : ‖(3 : ℂ) ^ ((1 - s) / 2)‖ = (3 : ℝ) ^ ((3 / 4 : ℝ)) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    simp [hs]
    norm_num
  have hΓ1pos : 0 < ‖Complex.Gammaℝ (s + 1)‖ := norm_pos_iff.mpr hΓ1
  have h3pos : 0 < ‖(3 : ℂ) ^ (s / 2)‖ :=
    norm_pos_iff.mpr (three_cpow_div_two_ne_zero231 s)
  have hsol : ‖DirichletCharacter.LFunction chi3Dir226 s‖
        * (‖(3 : ℂ) ^ (s / 2)‖ * ‖Complex.Gammaℝ (s + 1)‖)
      = ‖(3 : ℂ) ^ ((1 - s) / 2)‖
        * ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖
        * ‖Complex.Gammaℝ (2 - s)‖ := by
    linear_combination hnormeq
  have hL1s : ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖ ≤ 3 :=
    norm_LFunction_chi3_le_three232 (by simp [hs]; norm_num)
  have hratio := norm_GammaR_ratio_neg_half232 hs
  have hΓ1ne : ‖Complex.Gammaℝ (s + 1)‖ ≠ 0 := hΓ1pos.ne'
  calc ‖DirichletCharacter.LFunction chi3Dir226 s‖
      = (‖(3 : ℂ) ^ ((1 - s) / 2)‖
          * ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖
          * ‖Complex.Gammaℝ (2 - s)‖)
        / (‖(3 : ℂ) ^ (s / 2)‖ * ‖Complex.Gammaℝ (s + 1)‖) := by
        rw [eq_div_iff (mul_pos h3pos hΓ1pos).ne']
        exact hsol
    _ = ((3 : ℝ) ^ ((3 / 4 : ℝ)) / (3 : ℝ) ^ (-(1 / 4 : ℝ)))
          * (‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖)
          * ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖ := by
        rw [h3norm1, h3norm2]
        field_simp
    _ = 3 * (‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖)
          * ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖ := by
        rw [← Real.rpow_sub (show (0 : ℝ) < 3 by norm_num),
          show ((3 / 4 : ℝ)) - (-(1 / 4 : ℝ)) = (1 : ℝ) by norm_num, Real.rpow_one]
    _ ≤ 3 * ((16 * (Real.exp 3) ^ 2 / Real.pi) * ((|s.im| + 2) ^ 8)) * 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num)) hL1s
          (norm_nonneg _) (by positivity)
    _ = (9 * (16 * (Real.exp 3) ^ 2 / Real.pi)) * ((|s.im| + 2) ^ 8) := by ring

end ProofGen.Erdos479
