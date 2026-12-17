module

public import ProofGen.Erdos479.Phase261OrbitTwoWeighted
public import ProofGen.Erdos479.Phase258Base2FirstMoment
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Erdős Problem 479: Phase 262 — interaction second-moment bridge

Formalises the Cauchy–Schwarz bridge of `research/wave18/RES_INTERACTION.md` §4
(Idea A), the only new reduction of that memo that is provable from in-tree
lemmas:

* `InteractionSecondMomentTwo k`: the `ℓ`-weighted interaction second moment
  `∑_{ℓ ∈ levelRangeTwo X} ℓ · res_ℓ² ≤ C · X² / (log X)⁵`;
* `interactionRemainderTwo_of_secondMoment262`: the second moment implies the
  interaction remainder `InteractionRemainderTwo k`
  (`∑ |res_ℓ| ≤ C · X/(log X)²`), by Cauchy–Schwarz with weights `1/√ℓ` and
  `∑_{ℓ ≤ X} 1/ℓ ≤ 1 + log X` (`harmonic_le_one_add_log`);
* `interactionSecondMomentTwo_of_orbitLogFive262`: the in-tree interaction orbit
  hypothesis `InteractionOrbitLogFiveWeighted k`
  (`Phase261OrbitTwoWeighted.lean:77`) implies the second moment (its scale
  `X^{3/2}/log⁵X` is stronger than `X²/log⁵X`);
* `interactionRemainderTwo_of_orbitTwoLogFive262`: the chain
  `OrbitTwoLogFiveWeighted k ⟹ InteractionRemainderTwo k`.

## Not formalised here

The remaining moves of the memo (the per-level `√N` interface, the interpolation
inequality `|res| ≤ (ℓ−1)N/ℓ² + (ℓ−2)(|u|+|v|)/(2ℓ)`, the exact `k ↦ k^ℓ`
identity, and the Hecke/sharp-sieve `[NO-GO]` audit) are not part of this file.
The named hypotheses `InteractionSecondMomentTwo`,
`InteractionOrbitLogFiveWeighted` and `OrbitTwoLogFiveWeighted` are open
analytic inputs: Erdős 479 remains **OPEN** and no infinitude is claimed here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Filter

/-! ## 1. The interaction second moment -/

/-- **Interaction second moment** at the scale where Cauchy–Schwarz over the
levels (with weights `1/ℓ`) still gives `InteractionRemainderTwo`:
`∑_{ℓ ∈ levelRangeTwo X} ℓ · res_ℓ² ≤ C · X²/(log X)⁵` eventually, where
`res_ℓ = interactionResTwo k X ℓ`. -/
def InteractionSecondMomentTwo (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X, (ℓ : ℝ) * interactionResTwo k X ℓ ^ 2) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 5

/-- **The interaction second moment implies the interaction remainder.**
Cauchy–Schwarz with weights `1/√ℓ`:
`∑ |res| = ∑ (1/√ℓ)(√ℓ|res|) ≤ √(∑ 1/ℓ) · √(∑ ℓ·res²)`, and
`∑_{ℓ ∈ levelRangeTwo X} 1/ℓ ≤ ∑_{n ≤ X} 1/n ≤ 1 + log X`; then
`√(1+logX) · √(C X²/log⁵X) ≤ 2√C · X/log²X` for `log X ≥ 1/3`. -/
theorem interactionRemainderTwo_of_secondMoment262 {k : ℤ}
    (h : InteractionSecondMomentTwo k) : InteractionRemainderTwo k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  -- `log X` is eventually at least `1/3`.
  have hlog_ev : ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have h1 : ∀ᶠ X : ℕ in atTop, (1 / 3 : ℝ) ≤ Real.log (X : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (1 / 3))
    filter_upwards [h1] with X hX
    linarith
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hlog_ev
  refine ⟨2 * Real.sqrt C, by positivity, max X₀ X₁, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : X₁ ≤ X := le_trans (le_max_right _ _) hX
  have hlog3 : (1 : ℝ) ≤ 3 * Real.log (X : ℝ) := hX₁ X hX1
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  -- (a) The reciprocal levels are a subsom of the harmonic sum up to `X`.
  have hharm : (∑ ℓ ∈ levelRangeTwo X, (ℓ : ℝ)⁻¹) ≤ 1 + Real.log (X : ℝ) := by
    have hsub : levelRangeTwo X ⊆ Finset.Icc 1 X := by
      intro ℓ hℓ
      obtain ⟨h3, hXle, -, -⟩ := mem_levelRangeTwo.mp hℓ
      exact Finset.mem_Icc.mpr ⟨by omega, hXle⟩
    have hstep : (∑ ℓ ∈ levelRangeTwo X, (ℓ : ℝ)⁻¹) ≤
        ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    have hcast : (harmonic X : ℝ) = ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    have hharm2 : (∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹) ≤ 1 + Real.log (X : ℝ) := by
      rw [← hcast]
      exact harmonic_le_one_add_log X
    exact le_trans hstep hharm2
  -- (b) Cauchy–Schwarz with the weights `1/√ℓ`.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (levelRangeTwo X)
    (fun ℓ : ℕ => 1 / Real.sqrt (ℓ : ℝ))
    (fun ℓ : ℕ => Real.sqrt (ℓ : ℝ) * |interactionResTwo k X ℓ|)
  have hleft : (∑ ℓ ∈ levelRangeTwo X,
        (1 / Real.sqrt (ℓ : ℝ)) * (Real.sqrt (ℓ : ℝ) * |interactionResTwo k X ℓ|)) =
      ∑ ℓ ∈ levelRangeTwo X, |interactionResTwo k X ℓ| := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
    have hs : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓ0).ne'
    field_simp
  have hf2 : (∑ ℓ ∈ levelRangeTwo X, (1 / Real.sqrt (ℓ : ℝ)) ^ 2) =
      ∑ ℓ ∈ levelRangeTwo X, (ℓ : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
    rw [div_pow, one_pow, Real.sq_sqrt hℓ0.le, one_div]
  have hg2 : (∑ ℓ ∈ levelRangeTwo X,
        (Real.sqrt (ℓ : ℝ) * |interactionResTwo k X ℓ|) ^ 2) =
      ∑ ℓ ∈ levelRangeTwo X, (ℓ : ℝ) * interactionResTwo k X ℓ ^ 2 := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
    rw [mul_pow, Real.sq_sqrt hℓ0, sq_abs]
  rw [hleft, hf2, hg2] at hcs
  -- (c) Assemble with the second-moment hypothesis.
  have hS2 : (∑ ℓ ∈ levelRangeTwo X, (ℓ : ℝ) * interactionResTwo k X ℓ ^ 2) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 5 := hb X hX0
  have hharm_nn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRangeTwo X, (ℓ : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hfinal : (1 + Real.log (X : ℝ)) *
        (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 5) ≤
      (2 * Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
    have hlog4 : (1 : ℝ) + Real.log (X : ℝ) ≤ 4 * Real.log (X : ℝ) := by linarith
    have hstep : (1 + Real.log (X : ℝ)) * C ≤ 4 * C * Real.log (X : ℝ) := by
      calc (1 + Real.log (X : ℝ)) * C ≤ (4 * Real.log (X : ℝ)) * C :=
            mul_le_mul_of_nonneg_right hlog4 hC.le
        _ = 4 * C * Real.log (X : ℝ) := by ring
    have h5 : (0 : ℝ) < (Real.log (X : ℝ)) ^ 5 := by positivity
    have hlog5 : (Real.log (X : ℝ)) ^ 5 =
        (Real.log (X : ℝ)) ^ 4 * Real.log (X : ℝ) := by ring
    have hEq : (2 * Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 =
        4 * C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
      have hnum : (2 * Real.sqrt C * (X : ℝ)) ^ 2 = 4 * C * (X : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC.le]
        norm_num
      have hlog4' : ((Real.log (X : ℝ)) ^ 2) ^ 2 = (Real.log (X : ℝ)) ^ 4 := by ring
      rw [div_pow, hnum, hlog4']
    rw [hEq]
    calc (1 + Real.log (X : ℝ)) * (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 5)
        = ((1 + Real.log (X : ℝ)) * C) * (X : ℝ) ^ 2 /
            (Real.log (X : ℝ)) ^ 5 := by ring
      _ ≤ (4 * C * Real.log (X : ℝ)) * (X : ℝ) ^ 2 /
            (Real.log (X : ℝ)) ^ 5 := by
          apply div_le_div_of_nonneg_right _ h5.le
          exact mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
      _ = 4 * C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
          have hlog_ne : Real.log (X : ℝ) ≠ 0 := hlogpos.ne'
          have h4ne : (Real.log (X : ℝ)) ^ 4 ≠ 0 := pow_ne_zero 4 hlog_ne
          rw [hlog5]
          field_simp
  have hS2_nn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRangeTwo X, (ℓ : ℝ) * interactionResTwo k X ℓ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h1log_nn : (0 : ℝ) ≤ 1 + Real.log (X : ℝ) := le_trans hharm_nn hharm
  have hmain : (∑ ℓ ∈ levelRangeTwo X, |interactionResTwo k X ℓ|) ^ 2 ≤
      (2 * Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 :=
    le_trans hcs (le_trans (mul_le_mul hharm hS2 hS2_nn h1log_nn) hfinal)
  have hS1_nn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRangeTwo X, |interactionResTwo k X ℓ| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT_nn : (0 : ℝ) ≤ 2 * Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    positivity
  have habs := abs_le_of_sq_le_sq hmain hT_nn
  rwa [abs_of_nonneg hS1_nn] at habs

/-! ## 2. From the interaction orbit hypothesis -/

/-- **The interaction orbit hypothesis gives the interaction second moment.**
Per level `ℓ ≥ 3` one has `1 ≤ (ℓ/(ℓ−1))²`, so `ℓ·res² ≤ ℓ(ℓ/(ℓ−1))²res²`;
summing and using `InteractionOrbitLogFiveWeighted` at scale
`X^{3/2}/log⁵X ≤ X²/log⁵X` (for `X ≥ 1`) gives `InteractionSecondMomentTwo`. -/
theorem interactionSecondMomentTwo_of_orbitLogFive262 {k : ℤ}
    (h : InteractionOrbitLogFiveWeighted k) : InteractionSecondMomentTwo k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, max X₀ 1, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hlog_nn : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_nonneg hX1R
  have hlog5_nn : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ 5 := by positivity
  -- Per level: `ℓ·res² ≤ ℓ(ℓ/(ℓ−1))²·res²`.
  have hterm : (∑ ℓ ∈ levelRangeTwo X, (ℓ : ℝ) * interactionResTwo k X ℓ ^ 2) ≤
      ∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2 := by
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    have hℓ3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
    have hℓm1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have hratio : (1 : ℝ) ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 1) := by
      rw [le_div_iff₀ hℓm1]
      linarith
    have hsq : (1 : ℝ) ≤ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hratio 2
    have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * interactionResTwo k X ℓ ^ 2 := by positivity
    calc (ℓ : ℝ) * interactionResTwo k X ℓ ^ 2
        = 1 * ((ℓ : ℝ) * interactionResTwo k X ℓ ^ 2) := (one_mul _).symm
      _ ≤ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 *
            ((ℓ : ℝ) * interactionResTwo k X ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right hsq hnn
      _ = (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 *
            interactionResTwo k X ℓ ^ 2 := by ring
  -- `X^{3/2}/log⁵X ≤ X²/log⁵X` for `X ≥ 1`.
  have hscale : C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 5 := by
    apply div_le_div_of_nonneg_right _ hlog5_nn
    calc C * (X : ℝ) * Real.sqrt (X : ℝ) ≤ C * (X : ℝ) * (X : ℝ) := by
          apply mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ C * (X : ℝ))
          exact (Real.sqrt_le_self_iff).mpr (Or.inr hX1R)
      _ = C * (X : ℝ) ^ 2 := by ring
  exact le_trans hterm (le_trans (hb X hX0) hscale)

/-! ## 3. The chain from the weighted 2-D orbit hypothesis -/

/-- **The weighted 2-D orbit hypothesis implies the interaction remainder**:
project `OrbitTwoLogFiveWeighted` onto its interaction piece
(`orbitTwoLogFiveWeighted_iff_residual`), then apply the second-moment bridge. -/
theorem interactionRemainderTwo_of_orbitTwoLogFive262 {k : ℤ}
    (h : OrbitTwoLogFiveWeighted k) : InteractionRemainderTwo k :=
  interactionRemainderTwo_of_secondMoment262
    (interactionSecondMomentTwo_of_orbitLogFive262
      ((orbitTwoLogFiveWeighted_iff_residual k).mp h).2)

end ProofGen.Erdos479
