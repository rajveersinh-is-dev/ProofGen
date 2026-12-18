module

public import ProofGen.Erdos479.Phase220Canonical
public import ProofGen.Erdos479.Phase124WeakMaster

/-!
# Erdős Problem 479: Phase 281 — uniform split `+1` bridge from a per-level Kummer deviation

This phase records a single named per-level hypothesis
`PerLevelKummerDevFour k` and proves that it implies the Phase 124
`+1` uniform split-prime upper bound `UniformSplitPlusOneHypFour k`.

## What is proved

`uniformSplitPlusOne_of_perLevelKummerDevFour`: for `k ≠ 0`, if the
corrected per-level pair deviation of Phase 220 is `O(X / (ℓ² log X))`
uniformly in `X` and in the prime level `ℓ ≤ √X · log X`, then each of
`#split(M4 ℓ k, X)` and `#split(Mk ℓ k, X)` is at most
`(C + 3/2) · X / (ℓ² log X) + 1`.

The `3/2` is the elementary main-term loss: the corrected main term is
`X / (ℓ (ℓ-1) log X) = (X / (ℓ² log X)) · ℓ/(ℓ-1)` and `ℓ/(ℓ-1) ≤ 3/2`
for `ℓ ≥ 3` (and `X / (2ℓ (ℓ-1) log X)` is half of that).  The `+1`
slack is the integrality slack of the Phase 124 `+1` form.

## Inputs consumed (all from earlier phases, all verified)

- `abs_splitM4_sub_main_signed220` / `abs_splitMk_sub_main_signed220`
  (Phase 220): the per-level signed deviation bounds.
- `main4_eq169` / `maink_eq169` (Phase 169) are used inside Phase 220.

## Status

`PerLevelKummerDevFour k` is a named hypothesis: it is NOT proved here.
Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Per-level corrected Kummer deviation hypothesis** (named, open).
There are `C > 0` and `X₀` such that for all `X ≥ X₀` and every prime
level `ℓ ≥ 3` with `ℓ ≤ √X · log X`, the sum of

- the `M4` AP-count deviation `ℓ⁻¹·|#apFinset(E4') − X/((ℓ-1) log X)|`,
- the signed Kummer remainder
  `‖(2ℓ)⁻¹ ∑_{j ≠ 0, ℓ} S_j^{(4)}‖` for `E4'`,
- the exceptional split count `#(split(M4) ∩ E4')`,
- the `Mk` AP-count deviation
  `(2ℓ)⁻¹·|#apFinset(Ek') − X/((ℓ-1) log X)|`,
- the signed Kummer remainder
  `‖(2ℓ)⁻¹ ∑_{j ≠ 0} S_j^{(k)}‖` for `Ek'`,
- the exceptional split count `#(split(Mk) ∩ Ek')`,

is at most `C · X / (ℓ² log X)`. -/
def PerLevelKummerDevFour (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) →
    ((ℓ : ℝ)⁻¹ * |((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
      ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ +
      ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ) +
      (2 * (ℓ : ℝ))⁻¹ * |((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
      ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ +
      ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) ≤
      C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))

/-- **Bridge:** the per-level corrected Kummer deviation hypothesis
implies the Phase 124 `+1` uniform split-prime upper bound, with
constant `C + 3/2` (the `3/2` absorbing the main-term factor
`ℓ/(ℓ-1) ≤ 3/2`).  Conditional on `PerLevelKummerDevFour k`, which is
open and unproved. -/
theorem uniformSplitPlusOne_of_perLevelKummerDevFour {k : ℤ} (hk : k ≠ 0)
    (h : PerLevelKummerDevFour k) : UniformSplitPlusOneHypFour k := by
  obtain ⟨C, hC, X₀, hdev⟩ := h
  refine ⟨C + 3 / 2, by linarith, max X₀ 3, ?_⟩
  intro X hX ℓ hℓ h3 hℓZ
  have hX₀ : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hX3R : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
  have hlog : 0 < Real.log (X : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hX3R)
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hℓ1pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
  have hℓ1ne : ((ℓ : ℝ) - 1) ≠ 0 := ne_of_gt hℓ1pos
  have hℓ2ne : ((ℓ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hℓne
  have hlogne : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlog
  -- The scale `T = X / (ℓ² log X)`.
  set T : ℝ := (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) with hT
  have hTnonneg : 0 ≤ T := by
    rw [hT]
    exact div_nonneg (Nat.cast_nonneg X) (mul_pos (pow_pos hℓpos 2) hlog).le
  -- The ratio `ℓ/(ℓ-1) ≤ 3/2` for `ℓ ≥ 3`.
  have hratio : (ℓ : ℝ) / ((ℓ : ℝ) - 1) ≤ 3 / 2 := by
    rw [div_le_iff₀ hℓ1pos]
    linarith
  -- Main term `M4` is at most `(3/2)·T`.
  have hmain4_le : (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
      (3 / 2) * T := by
    have heq : (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
        T * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) := by
      rw [hT]
      field_simp
    rw [heq]
    calc T * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ≤ T * (3 / 2) :=
          mul_le_mul_of_nonneg_left hratio hTnonneg
      _ = (3 / 2) * T := by ring
  -- Main term `Mk` is at most `(3/2)·T` as well.
  have hmaink_le : (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
      (3 / 2) * T := by
    have heq : (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
        (1 / 2) * ((X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))) := by
      field_simp
    rw [heq]
    linarith [hmain4_le, hTnonneg]
  -- Restate the deviation hypothesis with the scale `T`.
  have hCT : C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) = C * T := by
    rw [hT]
    exact (mul_div_assoc' _ _ _).symm
  have hgoal : (C + 3 / 2) * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) + 1 =
      (C + 3 / 2) * T + 1 := by
    rw [hT, mul_div_assoc']
  rw [hgoal]
  have hD0 := hdev X hX₀ ℓ hℓ h3 hℓZ
  have hD : ((ℓ : ℝ)⁻¹ * |((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
      ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ +
      ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ) +
      (2 * (ℓ : ℝ))⁻¹ * |((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
      ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ +
      ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) ≤ C * T := by
    rw [hCT] at hD0
    exact hD0
  -- Extract the `M4` half of the deviation bound.
  have hA4 : (ℓ : ℝ)⁻¹ * |((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
      ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ +
      ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ) ≤ C * T := by
    have h1 : (0 : ℝ) ≤ (2 * (ℓ : ℝ))⁻¹ *
        |((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| :=
      mul_nonneg (by positivity) (abs_nonneg _)
    have h2 : (0 : ℝ) ≤ ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ := norm_nonneg _
    have h3' : (0 : ℝ) ≤ ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ) :=
      Nat.cast_nonneg _
    linarith [hD, h1, h2, h3']
  -- Extract the `Mk` half of the deviation bound.
  have hBk : (2 * (ℓ : ℝ))⁻¹ * |((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
      ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ +
      ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ) ≤ C * T := by
    have h1 : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ *
        |((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| :=
      mul_nonneg (by positivity) (abs_nonneg _)
    have h2 : (0 : ℝ) ≤ ‖(2 * ℓ : ℂ)⁻¹ *
        ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ := norm_nonneg _
    have h3' : (0 : ℝ) ≤ ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ) :=
      Nat.cast_nonneg _
    linarith [hD, h1, h2, h3']
  constructor
  · -- `M4` split count.
    have hs := abs_splitM4_sub_main_signed220 hℓ h3 hk X
    have h1 : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
      |((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| := le_abs_self _
    calc ((splitPrimesLe (M4 ℓ k) X).card : ℝ)
        ≤ (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) +
            ((ℓ : ℝ)⁻¹ * |((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) -
                (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
              ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
                kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ +
              ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) := by
          linarith [hs, h1]
      _ ≤ (3 / 2) * T + C * T := add_le_add hmain4_le hA4
      _ = (C + 3 / 2) * T := by ring
      _ ≤ (C + 3 / 2) * T + 1 := by linarith
  · -- `Mk` split count.
    have hs := abs_splitMk_sub_main_signed220 hℓ h3 hk X
    have h1 : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
      |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| := le_abs_self _
    calc ((splitPrimesLe (Mk ℓ k) X).card : ℝ)
        ≤ (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) +
            ((2 * (ℓ : ℝ))⁻¹ * |((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) -
                (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
              ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
                kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ +
              ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) := by
          linarith [hs, h1]
      _ ≤ (3 / 2) * T + C * T := add_le_add hmaink_le hBk
      _ = (C + 3 / 2) * T := by ring
      _ ≤ (C + 3 / 2) * T + 1 := by linarith

end ProofGen.Erdos479
