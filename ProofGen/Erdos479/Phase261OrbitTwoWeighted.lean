module

public import ProofGen.Erdos479.Phase260Base2Covariance
public import ProofGen.Erdos479.Phase250Orbit1D

/-!
# Erdős Problem 479: Phase 261 — the weighted 2-D orbit aggregate at `k = 3`

Target of this phase: `OrbitTwoLogFiveWeighted 3` (`Phase255FullKummerTwo.lean:58`),
one of the two remaining analytic inputs of `FullKummerRemainderTwo 3`
(`FullKummerRemainderTwo_of_weightedOrbit_apLevel`, `Phase255FullKummerTwo.lean:981`).
Plan sources: `research/wave14/WALL_BASE2E_ROUND2.md` and
`research/wave16/WALL_base2_R2.md`.

## What is proved here

1. **Exact 3-DOF decomposition of the aggregate** (§1–2).  With
   `AxisOrbitLogFiveWeighted` / `InteractionOrbitLogFiveWeighted` the two pieces of
   the Phase 257 identity
   `orbitWeighted2D = (u² + v²)/(ℓ−1) + (ℓ/(ℓ−1))²·res²`
   (`orbitWeighted2D_eq_threeDOF257`), one has the exact sum identity
   `∑ ℓ·OW = ∑ ℓ/(ℓ−1)(u²+v²) + ∑ ℓ(ℓ/(ℓ−1))²res²` and the equivalence
   `OrbitTwoLogFiveWeighted k ↔ AxisOrbitLogFiveWeighted k ∧ InteractionOrbitLogFiveWeighted k`
   (`orbitTwoLogFiveWeighted_iff_residual`), specialised at `k = 3`.
2. **The `ℓ = 3` level at `k = 3`** (§3): the exact form of the 3-DOF identity at
   `ℓ = 3` (`orbitWeighted2D_three_eq`), the two `k = 3` identities whose densities
   are in tree
   (`apFinsetTwo X 3 3 = apMod6Finset170 X` and `levelCountTwo 3 X 3 1 = levelCountTwo 2 X 3 3`),
   the resulting limit `(L_{3,1} − N/3)·logX/X → 0`, and the unconditional per-level
   bounds `|u|, |v| ≤ N`, `|res| ≤ 4N/9`, `3·OW ≤ (13/3)N²`.
3. **The residual** (§4): `OrbitTwoLogFiveResidual`, exactly equivalent to
   `OrbitTwoLogFiveWeighted`; at `k = 3` neither piece is proved.

## What is NOT proved (the exact gap)

`OrbitTwoLogFiveWeighted 3` needs
`∑_{ℓ ∈ levelRangeTwo X} ℓ·OW_ℓ ≤ C·X^{3/2}/(log X)^5`.  The in-tree tools give only

* first-order densities at `ℓ = 3` for the left axis (`1/6`) and the AP count (`1/2`);
* **no** density for the right axis (`3` a cubic residue) nor for the joint `(2,3)`
  cubic-residue count (the interaction);
* per-level absolute bounds of size `N ≍ X/logX`, whose squares are a factor
  `√X·log³X` above the target budget.

So even the `ℓ = 3` summand is not controlled at the target scale, and no summed
second-moment saving exists in the tree.  Erdős 479 remains **OPEN**: no
infinitude is claimed here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Filter
open scoped Topology

set_option linter.style.haveILetI false

/-! ## 1. The two pieces of the weighted 2-D orbit aggregate -/

/-- **Axis aggregate** of the weighted 2-D orbit statistic: the level sum of the
`ℓ`-weighted axis ANOVA energy
`(ℓ/(ℓ−1))·(u² + v²)`, where `u = L_{ℓ,1} − N/ℓ` and `v = L_{1,ℓ} − N/ℓ` are the
two axis marginal deviations (`axisDevTwoLeft`, `axisDevTwoRight`).  This is the
first summand of the exact decomposition of `OrbitTwoLogFiveWeighted`. -/
def AxisOrbitLogFiveWeighted (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) *
        (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **Interaction aggregate** of the weighted 2-D orbit statistic: the level sum
of `ℓ·(ℓ/(ℓ−1))²·res²` with `res = interactionResTwo` the ANOVA interaction
residual.  This is the second summand of the exact decomposition of
`OrbitTwoLogFiveWeighted`. -/
def InteractionOrbitLogFiveWeighted (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **The two-piece residual**: `OrbitTwoLogFiveWeighted k` is *equivalent* to it
(proved in §2), so it records the exact remaining gap as a pair of named
inequalities.  Neither piece is proved for any `k`. -/
def OrbitTwoLogFiveResidual (k : ℤ) : Prop :=
  AxisOrbitLogFiveWeighted k ∧ InteractionOrbitLogFiveWeighted k

/-! ## 2. The exact decomposition -/

/-- Nonnegativity of the axis piece at a prime level. -/
theorem axis_orbit_term_nonneg {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    0 ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 1) *
      (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2) := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
    linarith
  exact mul_nonneg (div_nonneg hℓ0.le hℓ1.le)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Nonnegativity of the interaction piece at a prime level. -/
theorem interaction_orbit_term_nonneg {X ℓ : ℕ} (_hℓp : ℓ.Prime) (_h3 : 3 ≤ ℓ) {k : ℤ} :
    0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2 := by
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  exact mul_nonneg (mul_nonneg hℓ0 (sq_nonneg _)) (sq_nonneg _)

/-- **Per-level 3-DOF decomposition of the weighted orbit summand**: multiplying
`orbitWeighted2D_eq_threeDOF257` by `ℓ` gives

`ℓ·OW = (ℓ/(ℓ−1))·(u² + v²) + ℓ·(ℓ/(ℓ−1))²·res²`.

At `ℓ = 3` this is `3·OW = (3/2)(u² + v²) + (27/4)res²`. -/
theorem level_mul_orbitWeighted2D_eq_axis_add_interaction {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} :
    (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k =
      (ℓ : ℝ) / ((ℓ : ℝ) - 1) *
          (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2) +
        (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2 := by
  rw [orbitWeighted2D_eq_threeDOF257 hℓp h3]
  have hℓ1 : ((ℓ : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
    linarith
  field_simp

/-- **Exact sum identity**: the `ℓ`-weighted orbit aggregate is the axis aggregate
plus the interaction aggregate, level by level. -/
theorem sum_level_mul_orbitWeighted2D_eq (X : ℕ) (k : ℤ) :
    (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k) =
      (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) / ((ℓ : ℝ) - 1) *
          (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2)) +
      (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
  exact level_mul_orbitWeighted2D_eq_axis_add_interaction hℓp h3

/-- The `k = 3` instance of the exact sum identity. -/
theorem sum_level_mul_orbitWeighted2D_three_eq (X : ℕ) :
    (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ 3) =
      (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) / ((ℓ : ℝ) - 1) *
          (axisDevTwoLeft 3 X ℓ ^ 2 + axisDevTwoRight 3 X ℓ ^ 2)) +
      (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo 3 X ℓ ^ 2) :=
  sum_level_mul_orbitWeighted2D_eq X 3

/-- **Exact decomposition of the weighted 2-D orbit hypothesis**: it is equivalent
to the conjunction of its axis and interaction aggregates.  (`→`: every piece is
nonnegative and pointwise bounded by the sum; `←`: the two bounds add.) -/
theorem orbitTwoLogFiveWeighted_iff_residual (k : ℤ) :
    OrbitTwoLogFiveWeighted k ↔ OrbitTwoLogFiveResidual k := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    have hsplit : ∀ X : ℕ, X₀ ≤ X →
        (∑ ℓ ∈ levelRangeTwo X,
          (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k) ≤
          C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := fun X h => hb X h
    constructor
    · refine ⟨C, hC, X₀, fun X hX => ?_⟩
      calc (∑ ℓ ∈ levelRangeTwo X,
            (ℓ : ℝ) / ((ℓ : ℝ) - 1) *
              (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2))
          ≤ ∑ ℓ ∈ levelRangeTwo X,
              ((ℓ : ℝ) / ((ℓ : ℝ) - 1) *
                  (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2) +
                (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2) := by
            apply Finset.sum_le_sum
            intro ℓ hℓ
            obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
            exact le_add_of_nonneg_right (interaction_orbit_term_nonneg hℓp h3)
        _ = ∑ ℓ ∈ levelRangeTwo X,
              (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
            rw [Finset.sum_add_distrib, sum_level_mul_orbitWeighted2D_eq]
        _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := hsplit X hX
    · refine ⟨C, hC, X₀, fun X hX => ?_⟩
      calc (∑ ℓ ∈ levelRangeTwo X,
            (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2)
          ≤ ∑ ℓ ∈ levelRangeTwo X,
              ((ℓ : ℝ) / ((ℓ : ℝ) - 1) *
                  (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2) +
                (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2) := by
            apply Finset.sum_le_sum
            intro ℓ hℓ
            obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
            exact le_add_of_nonneg_left (axis_orbit_term_nonneg hℓp h3)
        _ = ∑ ℓ ∈ levelRangeTwo X,
              (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
            rw [Finset.sum_add_distrib, sum_level_mul_orbitWeighted2D_eq]
        _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := hsplit X hX
  · rintro ⟨⟨C₁, hC₁, X₁, hb₁⟩, ⟨C₂, hC₂, X₂, hb₂⟩⟩
    refine ⟨C₁ + C₂, by positivity, max X₁ X₂, fun X hX => ?_⟩
    have h1 := hb₁ X (le_trans (le_max_left _ _) hX)
    have h2 := hb₂ X (le_trans (le_max_right _ _) hX)
    rw [sum_level_mul_orbitWeighted2D_eq]
    calc (∑ ℓ ∈ levelRangeTwo X,
          (ℓ : ℝ) / ((ℓ : ℝ) - 1) *
            (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2)) +
        (∑ ℓ ∈ levelRangeTwo X,
          (ℓ : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2)
        ≤ C₁ * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) +
            C₂ * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) := by
          apply add_le_add
          · calc _ ≤ C₁ * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := h1
              _ = C₁ * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) := by ring
          · calc _ ≤ C₂ * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := h2
              _ = C₂ * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) := by ring
      _ = (C₁ + C₂) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by ring

/-- The `k = 3` instance: `OrbitTwoLogFiveWeighted 3` is exactly the two-piece
residual. -/
theorem orbitTwoLogFiveWeighted_three_iff_residual :
    OrbitTwoLogFiveWeighted 3 ↔ OrbitTwoLogFiveResidual 3 :=
  orbitTwoLogFiveWeighted_iff_residual 3

/-! ## 3. The `ℓ = 3` level: exact identity, in-tree densities, unconditional bounds

At `ℓ = 3` the 3-DOF identity reads `OW = (u² + v²)/2 + (9/4)res²`.  The only
`k = 3` densities available in the tree are the AP count (`1/2`) and the left axis
count (`1/6`, because `levelCountTwo 3 X 3 1 = levelCountTwo 2 X 3 3` is the
`k = 2` diagonal of `Phase250Orbit1D`); the right axis (`3` a cubic residue) and the
joint `(2,3)` count are not in tree. -/

/-- **Exact 3-DOF identity at `ℓ = 3`**: `OW = (u² + v²)/2 + (9/4)·res²`. -/
theorem orbitWeighted2D_three_eq (X : ℕ) (k : ℤ) :
    orbitWeighted2D powResidueValTwo powResidueValTwo X 3 k =
      (axisDevTwoLeft k X 3 ^ 2 + axisDevTwoRight k X 3 ^ 2) / 2 +
        (9 / 4) * interactionResTwo k X 3 ^ 2 := by
  have h := orbitWeighted2D_eq_threeDOF257 (X := X) (k := k)
    (by norm_num : (3 : ℕ).Prime) (le_rfl : 3 ≤ 3)
  norm_num at h ⊢
  exact h

/-- **The axis piece at a prime level is the 1-D orbit aggregate plus the right
marginal**: `(ℓ/(ℓ−1))(u² + v²) = orbitWeighted1D + (ℓ/(ℓ−1))v²`
(`orbitWeighted1D = ℓ/(ℓ−1)u²`, `orbitWeighted1D_eq_axis260`). -/
theorem axis_orbit_term_eq_orbitWeighted1D_add {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} :
    (ℓ : ℝ) / ((ℓ : ℝ) - 1) *
        (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2) =
      orbitWeighted1D powResidueValTwo X ℓ k +
        (ℓ : ℝ) / ((ℓ : ℝ) - 1) * axisDevTwoRight k X ℓ ^ 2 := by
  rw [orbitWeighted1D_eq_axis260 hℓp h3]
  ring

/-- **Summed form of the axis split**: the axis aggregate is the in-tree 1-D orbit
aggregate plus the right-marginal aggregate. -/
theorem sum_axis_eq_sum_orbitWeighted1D_add (X : ℕ) (k : ℤ) :
    (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) / ((ℓ : ℝ) - 1) *
          (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2)) =
      (∑ ℓ ∈ levelRangeTwo X, orbitWeighted1D powResidueValTwo X ℓ k) +
      (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) / ((ℓ : ℝ) - 1) * axisDevTwoRight k X ℓ ^ 2) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
  exact axis_orbit_term_eq_orbitWeighted1D_add hℓp h3

/-- Trivial marginal bound `|u| ≤ N` for the left axis deviation
(`0 ≤ levelCountTwo k X ℓ 1 ≤ N`). -/
theorem abs_axisDevTwoLeft_le_card {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    |axisDevTwoLeft k X ℓ| ≤ ((apFinsetTwo X ℓ k).card : ℝ) := by
  have hLle : levelCountTwo k X ℓ 1 ≤ (apFinsetTwo X ℓ k).card := by
    rw [levelCountTwo_axis_left_eq_card_filter hℓp h3]
    exact Finset.card_filter_le _ _
  have hNle : (levelCountTwo k X ℓ 1 : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) := by
    exact_mod_cast hLle
  have hL0 : (0 : ℝ) ≤ (levelCountTwo k X ℓ 1 : ℝ) := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) := Nat.cast_nonneg _
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
  have hdiv : ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ≤
      ((apFinsetTwo X ℓ k).card : ℝ) := by
    rw [div_le_iff₀ hℓ0]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓp.one_le
    nlinarith
  have hdiv0 : (0 : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) := by positivity
  unfold axisDevTwoLeft
  rw [abs_le]
  constructor <;> linarith

/-- Trivial marginal bound `|v| ≤ N` for the right axis deviation. -/
theorem abs_axisDevTwoRight_le_card {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    |axisDevTwoRight k X ℓ| ≤ ((apFinsetTwo X ℓ k).card : ℝ) := by
  have hLle : levelCountTwo k X 1 ℓ ≤ (apFinsetTwo X ℓ k).card := by
    rw [levelCountTwo_axis_right_eq_card_filter hℓp h3]
    exact Finset.card_filter_le _ _
  have hNle : (levelCountTwo k X 1 ℓ : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) := by
    exact_mod_cast hLle
  have hL0 : (0 : ℝ) ≤ (levelCountTwo k X 1 ℓ : ℝ) := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) := Nat.cast_nonneg _
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
  have hdiv : ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ≤
      ((apFinsetTwo X ℓ k).card : ℝ) := by
    rw [div_le_iff₀ hℓ0]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓp.one_le
    nlinarith
  have hdiv0 : (0 : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) := by positivity
  unfold axisDevTwoRight
  rw [abs_le]
  constructor <;> linarith

/-- Unconditional per-level interaction bound at `ℓ = 3`: `|res| ≤ 4N/9`
(`abs_interactionResTwo_le_sq260` at `ℓ = 3`). -/
theorem abs_interactionResTwo_three_le (X : ℕ) (k : ℤ) :
    |interactionResTwo k X 3| ≤ 4 * ((apFinsetTwo X 3 k).card : ℝ) / 9 := by
  have h := abs_interactionResTwo_le_sq260 (X := X) (k := k)
    (by norm_num : (3 : ℕ).Prime) (le_rfl : 3 ≤ 3)
  norm_num at h ⊢
  exact h

/-- **The `ℓ = 3` summand of the weighted orbit aggregate is at most `(13/3)N²`**
(from `|u|, |v| ≤ N` and `|res| ≤ 4N/9`):
`3·OW = (3/2)(u²+v²) + (27/4)res² ≤ 3N² + (4/3)N² = (13/3)N²`. -/
theorem three_mul_orbitWeighted2D_three_le (X : ℕ) (k : ℤ) :
    3 * orbitWeighted2D powResidueValTwo powResidueValTwo X 3 k ≤
      (13 / 3) * ((apFinsetTwo X 3 k).card : ℝ) ^ 2 := by
  have hu := abs_axisDevTwoLeft_le_card (X := X) (k := k)
    (by norm_num : (3 : ℕ).Prime) (le_rfl : 3 ≤ 3)
  have hv := abs_axisDevTwoRight_le_card (X := X) (k := k)
    (by norm_num : (3 : ℕ).Prime) (le_rfl : 3 ≤ 3)
  have hr := abs_interactionResTwo_three_le X k
  have hu2 : axisDevTwoLeft k X 3 ^ 2 ≤ ((apFinsetTwo X 3 k).card : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hv2 : axisDevTwoRight k X 3 ^ 2 ≤ ((apFinsetTwo X 3 k).card : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hr2 : interactionResTwo k X 3 ^ 2 ≤
      (4 * ((apFinsetTwo X 3 k).card : ℝ) / 9) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [orbitWeighted2D_three_eq]
  calc 3 * ((axisDevTwoLeft k X 3 ^ 2 + axisDevTwoRight k X 3 ^ 2) / 2 +
        (9 / 4) * interactionResTwo k X 3 ^ 2)
      = (3 / 2) * (axisDevTwoLeft k X 3 ^ 2 + axisDevTwoRight k X 3 ^ 2) +
          (27 / 4) * interactionResTwo k X 3 ^ 2 := by ring
    _ ≤ (3 / 2) * (2 * ((apFinsetTwo X 3 k).card : ℝ) ^ 2) +
          (27 / 4) * ((4 * ((apFinsetTwo X 3 k).card : ℝ) / 9) ^ 2) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          nlinarith [hu2, hv2]
        · apply mul_le_mul_of_nonneg_left hr2 (by norm_num)
    _ = (13 / 3) * ((apFinsetTwo X 3 k).card : ℝ) ^ 2 := by ring

/-- **The `k = 3` AP count is the mod-6 AP count**: `p ∤ 6` and `3 ∣ p−1` for a
prime `p ≥ 3` is `p ≡ 1 (mod 6)`; equivalently the `k = 2` AP (the `a = 1` case of
`apFinsetTwo_three_two_pow_eq_apMod6`). -/
theorem apFinsetTwo_three_three_eq_apMod6 (X : ℕ) :
    apFinsetTwo X 3 3 = apMod6Finset170 X := by
  have h23 : apFinsetTwo X 3 3 = apFinsetTwo X 3 2 := by
    ext p
    rw [mem_apFinsetTwo, mem_apFinsetTwo]
    constructor
    · rintro ⟨hp3, hpX, hpp, h2k, hdvd⟩
      refine ⟨hp3, hpX, hpp, ?_, hdvd⟩
      intro hd4
      have hd4' : p ∣ 4 := by
        have : (p : ℤ) ∣ (4 : ℤ) := by simpa using hd4
        exact (Int.natCast_dvd_natCast).mp this
      have hp2 : p ∣ 2 := by
        have h22 : p ∣ 2 ^ 2 := by simpa using hd4'
        exact hpp.dvd_of_dvd_pow h22
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2
      · exact hpp.ne_one h1
      · exact h2k (by rw [h2]; norm_num)
    · rintro ⟨hp3, hpX, hpp, h2k, hdvd⟩
      refine ⟨hp3, hpX, hpp, ?_, hdvd⟩
      intro hd6
      have hd6' : p ∣ 6 := by
        have : (p : ℤ) ∣ (6 : ℤ) := by simpa using hd6
        exact (Int.natCast_dvd_natCast).mp this
      have h6 : p ∣ 2 * 3 := by simpa using hd6'
      rcases hpp.dvd_mul.mp h6 with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
        · exact hpp.ne_one h1
        · rw [h2] at hdvd; norm_num at hdvd
      · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | h3
        · exact hpp.ne_one h1
        · rw [h3] at hdvd; norm_num at hdvd
  rw [h23]
  have h := apFinsetTwo_three_two_pow_eq_apMod6 1 X
  simpa using h

/-- `#(apFinsetTwo X 3 3)·logX/X → 1/2` (the mod-6 PNT in APs). -/
theorem tendsto_card_apFinsetTwo_three_three_mul_log_div :
    Tendsto (fun X : ℕ => ((apFinsetTwo X 3 3).card : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      atTop (𝓝 (1 / 2)) := by
  have h : (fun X : ℕ => ((apFinsetTwo X 3 3).card : ℝ) *
      Real.log (X : ℝ) / (X : ℝ)) =
      fun X : ℕ => ((apMod6Finset170 X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ) := by
    funext X
    rw [apFinsetTwo_three_three_eq_apMod6]
  rw [h]
  exact tendsto_apMod6Finset170_mul_log_div

/-- **The left axis count at `k = 3`, `ℓ = 3`, is the `k = 2` diagonal count**:
`levelCountTwo 3 X 3 1 = levelCountTwo 2 X 3 3` (both count primes `p ≥ 3` with
`3 ∣ p−1` and `2` a cubic residue; the extra Fermat conditions are automatic). -/
theorem levelCountTwo_three_one_eq_levelCountTwo_two_three_three (X : ℕ) :
    levelCountTwo 3 X 3 1 = levelCountTwo 2 X 3 3 := by
  unfold levelCountTwo
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_Icc] at hp
  obtain ⟨hp3, -⟩ := hp
  constructor
  · rintro ⟨hpp, hdvd, -, h2, -⟩
    exact ⟨hpp, hdvd, hdvd, h2, by push_cast; exact h2⟩
  · rintro ⟨hpp, hdvd, -, h2, -⟩
    refine ⟨hpp, hdvd, one_dvd _, h2, ?_⟩
    have hpne3 : p ≠ 3 := by
      intro h
      rw [h] at hdvd
      norm_num at hdvd
    have hpndvd : ¬ p ∣ 3 := by
      intro h
      have h3 : p = 3 := Nat.le_antisymm (Nat.le_of_dvd (by norm_num) h) hp3
      exact hpne3 h3
    letI : Fact p.Prime := ⟨hpp⟩
    rw [Nat.div_one]
    push_cast
    exact ZMod.pow_card_sub_one_eq_one (a := (3 : ZMod p)) (by
      intro hzero
      exact hpndvd ((ZMod.natCast_eq_zero_iff 3 p).mp hzero))

/-- `L_{3,1}·logX/X → 1/6` at `k = 3` (the `k = 2` diagonal density of
`Phase250Orbit1D.tendsto_levelCountTwo_two_pow_mul_log_div`). -/
theorem tendsto_levelCountTwo_three_one_mul_log_div :
    Tendsto (fun X : ℕ => (levelCountTwo 3 X 3 1 : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      atTop (𝓝 (1 / 6)) := by
  have h := tendsto_levelCountTwo_two_pow_mul_log_div 1
  have h' : (fun X : ℕ => (levelCountTwo ((2 : ℤ) ^ 1) X 3 3 : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) =
      fun X : ℕ => (levelCountTwo 3 X 3 1 : ℝ) * Real.log (X : ℝ) / (X : ℝ) := by
    funext X
    rw [show (2 : ℤ) ^ 1 = 2 by norm_num,
      ← levelCountTwo_three_one_eq_levelCountTwo_two_three_three]
  rwa [h'] at h

/-- **The left axis deviation at `k = 3`, `ℓ = 3`, is `o(X/logX)`**:
`(L_{3,1} − N/3)·logX/X → 1/6 − (1/3)(1/2) = 0`. -/
theorem tendsto_axisDevTwoLeft_three_mul_log_div :
    Tendsto (fun X : ℕ => axisDevTwoLeft 3 X 3 * Real.log (X : ℝ) / (X : ℝ))
      atTop (𝓝 0) := by
  have hratio : Tendsto (fun X : ℕ =>
        (levelCountTwo 3 X 3 1 : ℝ) * Real.log (X : ℝ) / (X : ℝ) -
          (1 / 3) * (((apFinsetTwo X 3 3).card : ℝ) * Real.log (X : ℝ) / (X : ℝ)))
      atTop (𝓝 (1 / 6 - (1 / 3) * (1 / 2))) :=
    tendsto_levelCountTwo_three_one_mul_log_div.sub
      (tendsto_card_apFinsetTwo_three_three_mul_log_div.const_mul (1 / 3))
  have h0 : (1 / 6 : ℝ) - (1 / 3) * (1 / 2) = 0 := by norm_num
  rw [h0] at hratio
  have heq : (fun X : ℕ => axisDevTwoLeft 3 X 3 * Real.log (X : ℝ) / (X : ℝ)) =
      fun X : ℕ =>
        (levelCountTwo 3 X 3 1 : ℝ) * Real.log (X : ℝ) / (X : ℝ) -
          (1 / 3) * (((apFinsetTwo X 3 3).card : ℝ) * Real.log (X : ℝ) / (X : ℝ)) := by
    funext X
    unfold axisDevTwoLeft
    ring
  rw [heq]
  exact hratio

/-- **The left half of the axis piece at `ℓ = 3` is `o((X/logX)²)`**:
`orbitWeighted1D = (3/2)u²` and `u·logX/X → 0`, so
`orbitWeighted1D·log²X/X² → 0`. -/
theorem tendsto_orbitWeighted1D_three_mul_log_sq_div_sq :
    Tendsto (fun X : ℕ =>
        orbitWeighted1D powResidueValTwo X 3 3 * (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have h := tendsto_axisDevTwoLeft_three_mul_log_div
  have hsq : Tendsto
      (fun X : ℕ => (axisDevTwoLeft 3 X 3 * Real.log (X : ℝ) / (X : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    simpa using h.pow 2
  have h32 := hsq.const_mul (3 / 2 : ℝ)
  rw [mul_zero] at h32
  have heq : (fun X : ℕ =>
        orbitWeighted1D powResidueValTwo X 3 3 * (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2) =
      fun X : ℕ => (3 / 2 : ℝ) *
        (axisDevTwoLeft 3 X 3 * Real.log (X : ℝ) / (X : ℝ)) ^ 2 := by
    funext X
    rw [orbitWeighted1D_eq_axis260 (by norm_num : (3 : ℕ).Prime) (le_rfl : 3 ≤ 3)]
    ring
  rw [heq]
  exact h32

/-! ## 4. The residual at `k = 3` -/

/-- **The named residual at `k = 3`**, with the exact gap: the axis aggregate is
(unconditionally, at the single level `ℓ = 3`) only known to be `o((X/logX)²)` on
its left half plus `O((X/logX)²)` on the right, and the interaction aggregate only
`O(X²/log²X)` per level; the target is `X^{3/2}/log⁵X`, a factor `√X·log³X`
smaller.  The two pieces are exactly `OrbitTwoLogFiveWeighted 3`
(`orbitTwoLogFiveWeighted_three_iff_residual`). -/
theorem orbitTwoLogFiveResidual_three_iff_axis_interaction :
    OrbitTwoLogFiveResidual 3 ↔
      AxisOrbitLogFiveWeighted 3 ∧ InteractionOrbitLogFiveWeighted 3 :=
  Iff.rfl

end ProofGen.Erdos479
