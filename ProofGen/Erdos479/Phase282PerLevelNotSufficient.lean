module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Tactic

/-!
# Erdős Problem 479: Phase 282 -- Crude per-level bounds are not sufficient

The two unconditional per-level bounds used in the tail analysis are

* `card_splitPrimesLe_M4_le_sq` (Phase 129,
  `ProofGen/Erdos479/Phase129TailCount.lean`):
  `#(splitPrimesLe (M4 ℓ k) X) ≤ 2 + 3 * (X / (2 * ℓ) + 1) ^ 2`, and
* `apFinset169_card_le172` (Phase 172,
  `ProofGen/Erdos479/Phase172RemainderSplit.lean`):
  `#(apFinset169 X ℓ E) ≤ X / (2 * ℓ) + 1`.

The per-level target consumed downstream (`UniformSplitPlusOneHypFour`,
Phase 124, `ProofGen/Erdos479/Phase124WeakMaster.lean`) has the shape
`C * X / (ℓ ^ 2 * log X) + 1`.  That target is much smaller than the
crude bounds in the diagonal range `ℓ ≈ √X` (where `√X` levels occur):
the crude bounds grow like `X^2 / ℓ^2`, the target like
`X / (ℓ^2 * log X)`.

This file records the obstruction formally: for **every** constant
`C > 0` there is no threshold `X₀` from which the crude right-hand side
dominates `C * X / (ℓ ^ 2 * log X)` at **all** prime levels `ℓ ≥ 3`.
Hence the crude per-level bounds alone cannot imply the Phase 124
uniform split bound; the diagonal range of levels has to be treated
separately (as Phase 129's summed tail count does).

Both statements are pure analytic estimates -- neither `M4`, `Mk` nor
`apFinset169` is mentioned -- they only compare the numerical
right-hand sides.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **The Phase 129 per-level bound `2 + 3·(X/(2ℓ)+1)²` cannot imply
the Phase 124 uniform split bound.**  For every `C > 0` there are
arbitrarily large `X` and prime levels `ℓ ≥ 3` at which
`C·X/(ℓ²·log X)` exceeds `2 + 3·(X/(2ℓ)+1)²`.

Mathematically: at a level with `2ℓ ≤ X`, writing `q = X/(2ℓ) ≥ 1`
gives `X < 2ℓ(q+1)`, so the crude bound is at least `3(q+1)²` while
the target is at most `2C(q+1)/(3 log X)`; for large `X` the former
wins.  At levels with `2ℓ > X` the crude bound is `5`, while the
target is `< 4C/(X log X) < 5` for large `X`. -/
theorem card_splitPrimesLe_M4_le_sq_not_suffices (C : ℝ) (hC : 0 < C) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) <
        ((2 + 3 * (X / (2 * ℓ) + 1) ^ 2 : ℕ) : ℝ) := by
  have htend : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Filter.eventually_ge_atTop (max (C / 9) 1)))
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_gt_atTop (⌈4 * C / 5⌉₊))
  refine ⟨max 3 (max X₁ X₂), fun X hX ℓ hℓprime hℓ3 => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_left 3 (max X₁ X₂)) hX
  have hX1 : X₁ ≤ X :=
    le_trans (le_trans (le_max_left X₁ X₂) (le_max_right 3 (max X₁ X₂))) hX
  have hX2 : X₂ ≤ X :=
    le_trans (le_trans (le_max_right X₁ X₂) (le_max_right 3 (max X₁ X₂))) hX
  have hlogM : max (C / 9) 1 ≤ Real.log (X : ℝ) := hX₁ X hX1
  have hlogC9 : C / 9 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogM
  have hlog1 : 1 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogM
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓprime.pos
  have hℓ3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hX45 : 4 * C / 5 < (X : ℝ) := by
    have h1 : 4 * C / 5 ≤ (⌈4 * C / 5⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 * C / 5⌉₊ : ℝ) < (X : ℝ) := by exact_mod_cast hX₂ X hX2
    linarith
  set q : ℕ := X / (2 * ℓ) with hqdef
  by_cases hcase : 2 * ℓ ≤ X
  · -- Diagonal range: `q = X/(2ℓ) ≥ 1`.
    have hqpos : 0 < q := by
      rw [hqdef]
      exact Nat.div_pos hcase (by omega)
    have hq1 : 1 ≤ q := hqpos
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hq2R : (2 : ℝ) ≤ (q : ℝ) + 1 := by linarith
    -- `X < (q+1)·2ℓ`
    have hXlt : X < q * (2 * ℓ) + 2 * ℓ := by
      have hlt := Nat.lt_div_mul_add (a := X) (b := 2 * ℓ) (by omega : 0 < 2 * ℓ)
      simpa [hqdef] using hlt
    have hXltR : (X : ℝ) < 2 * (ℓ : ℝ) * ((q : ℝ) + 1) := by
      have hcast : (X : ℝ) < ((q * (2 * ℓ) + 2 * ℓ : ℕ) : ℝ) := by
        exact_mod_cast hXlt
      push_cast at hcast
      nlinarith
    have hnum_lt : C * (X : ℝ) < C * (2 * (ℓ : ℝ) * ((q : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hXltR hC
    have hden : (0 : ℝ) < (ℓ : ℝ) ^ 2 * Real.log (X : ℝ) :=
      mul_pos (pow_pos hℓpos 2) hlogpos
    have h1 : C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) <
        C * (2 * (ℓ : ℝ) * ((q : ℝ) + 1)) /
          ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) :=
      div_lt_div_of_pos_right hnum_lt hden
    have h2 : C * (2 * (ℓ : ℝ) * ((q : ℝ) + 1)) /
          ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
        2 * C * ((q : ℝ) + 1) / ((ℓ : ℝ) * Real.log (X : ℝ)) := by
      field_simp [hℓpos.ne', hlogpos.ne']
    have h3 : 2 * C * ((q : ℝ) + 1) / ((ℓ : ℝ) * Real.log (X : ℝ)) ≤
        2 * C * ((q : ℝ) + 1) / (3 * Real.log (X : ℝ)) := by
      refine div_le_div_of_nonneg_left ?_ ?_ ?_
      · have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith [hC, hqnn]
      · linarith
      · have hmul := mul_le_mul_of_nonneg_right hℓ3R hlogpos.le
        linarith [hmul]
    have hkey : 2 * C ≤ 9 * ((q : ℝ) + 1) * Real.log (X : ℝ) := by
      nlinarith [hlogC9, hq2R, hlogpos]
    have h4 : 2 * C * ((q : ℝ) + 1) / (3 * Real.log (X : ℝ)) ≤
        3 * ((q : ℝ) + 1) ^ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * Real.log (X : ℝ))]
      have hmul : 2 * C * ((q : ℝ) + 1) ≤
          9 * ((q : ℝ) + 1) * Real.log (X : ℝ) * ((q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hkey (by linarith : (0 : ℝ) ≤ (q : ℝ) + 1)
      nlinarith [hmul]
    calc C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))
        < C * (2 * (ℓ : ℝ) * ((q : ℝ) + 1)) /
            ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := h1
      _ = 2 * C * ((q : ℝ) + 1) / ((ℓ : ℝ) * Real.log (X : ℝ)) := h2
      _ ≤ 2 * C * ((q : ℝ) + 1) / (3 * Real.log (X : ℝ)) := h3
      _ ≤ 3 * ((q : ℝ) + 1) ^ 2 := h4
      _ < 2 + 3 * ((q : ℝ) + 1) ^ 2 := by linarith
      _ = ((2 + 3 * (q + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
  · -- Large levels: `2ℓ > X`, so `q = 0` and the crude bound is `5`.
    have hXlt2ℓ : X < 2 * ℓ := by omega
    have hq0 : q = 0 := by
      rw [hqdef]
      exact Nat.div_eq_of_lt hXlt2ℓ
    have hRHS : ((2 + 3 * (q + 1) ^ 2 : ℕ) : ℝ) = 5 := by
      rw [hq0]
      norm_num
    rw [hRHS]
    have hXlt2ℓR : (X : ℝ) < 2 * (ℓ : ℝ) := by exact_mod_cast hXlt2ℓ
    have hℓsq : (X : ℝ) ^ 2 / 4 < (ℓ : ℝ) ^ 2 := by
      have h2 : (X : ℝ) / 2 < (ℓ : ℝ) := by linarith
      have hprod : 0 < ((ℓ : ℝ) + (X : ℝ) / 2) * ((ℓ : ℝ) - (X : ℝ) / 2) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [hprod]
    have hden : (0 : ℝ) < (ℓ : ℝ) ^ 2 * Real.log (X : ℝ) :=
      mul_pos (pow_pos hℓpos 2) hlogpos
    rw [div_lt_iff₀ hden]
    have h5ℓ2 : 5 * ((X : ℝ) ^ 2 / 4) < 5 * (ℓ : ℝ) ^ 2 := by linarith
    have h5ℓ2L : 5 * ((X : ℝ) ^ 2 / 4) ≤
        5 * (ℓ : ℝ) ^ 2 * Real.log (X : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog1
        (by positivity : (0 : ℝ) ≤ 5 * (ℓ : ℝ) ^ 2)
      nlinarith [hmul, h5ℓ2]
    have h4C : 4 * C < 5 * (X : ℝ) := by linarith
    have hCX : C * (X : ℝ) < 5 * ((X : ℝ) ^ 2 / 4) := by
      have hm := mul_lt_mul_of_pos_right h4C (show (0 : ℝ) < (X : ℝ) / 4 by linarith)
      nlinarith [hm]
    linarith [hCX, h5ℓ2L]

set_option linter.unusedVariables false in
/-- **The Phase 172 AP-count bound `X/(2ℓ)+1` cannot imply the
Phase 124 uniform split bound.**  For every `C > 0` there are
arbitrarily large `X` and prime levels `ℓ ≥ 3` at which
`C·X/(ℓ²·log X)` exceeds `X/(2ℓ)+1`.

Mathematically: the ratio of `X/(2ℓ)+1` to `C·X/(ℓ²·log X)` is at
least `ℓ·log X/(2C) ≥ 3·log X/(2C)`, which is `> 1` once
`log X > 2C/3`. -/
theorem apFinset169_card_le_not_suffices (C : ℝ) (hC : 0 < C) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) <
        (X : ℝ) / (2 * (ℓ : ℝ)) + 1 := by
  have htend : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Filter.eventually_ge_atTop (max (2 * C / 3) 1)))
  refine ⟨max 3 X₀, fun X hX ℓ hℓprime hℓ3 => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_left 3 X₀) hX
  have hXX₀ : X₀ ≤ X := le_trans (le_max_right 3 X₀) hX
  have hlog := hX₀ X hXX₀
  have hlog1 : 1 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlog
  have hlogC : 2 * C / 3 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓprime.pos
  have hℓ3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hden : (0 : ℝ) < (ℓ : ℝ) ^ 2 * Real.log (X : ℝ) :=
    mul_pos (pow_pos hℓpos 2) hlogpos
  rw [div_lt_iff₀ hden]
  have h3log : 3 * Real.log (X : ℝ) ≤ (ℓ : ℝ) * Real.log (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hℓ3R hlogpos.le
    linarith [hmul]
  have hkey : 2 * C ≤ (ℓ : ℝ) * Real.log (X : ℝ) := by linarith [h3log, hC]
  have hCX : C * (X : ℝ) ≤ (X : ℝ) * ((ℓ : ℝ) * Real.log (X : ℝ) / 2) := by
    have hCle : C ≤ (ℓ : ℝ) * Real.log (X : ℝ) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hCle hXpos.le
    linarith [hmul]
  have heq : (X : ℝ) / (2 * (ℓ : ℝ)) * ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
      (X : ℝ) * ((ℓ : ℝ) * Real.log (X : ℝ) / 2) := by
    field_simp [hℓpos.ne', hlogpos.ne']
  have h1 : C * (X : ℝ) ≤
      (X : ℝ) / (2 * (ℓ : ℝ)) * ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
    rw [heq]
    exact hCX
  have h2 : (X : ℝ) / (2 * (ℓ : ℝ)) * ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) <
      ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) * ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
    have hlt : (X : ℝ) / (2 * (ℓ : ℝ)) < (X : ℝ) / (2 * (ℓ : ℝ)) + 1 := by
      linarith
    exact mul_lt_mul_of_pos_right hlt hden
  linarith [h1, h2]

end ProofGen.Erdos479
