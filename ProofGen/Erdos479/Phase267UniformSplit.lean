module

public import ProofGen.Erdos479.Phase264Base2Capstone

/-!
# Erdős Problem 479: Phase 267 — the three-species decomposition of the uniform split remainder

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

## Scope

`research/wave12/WALL_BASE2C.md` §2 Item 1 factors the base-2 uniform split
remainder `UniformSplitRemainderTwo k hk` (`Phase249KummerTwo.lean:651`)
through three species of different mathematical nature:

* `OrbitHRemainderTwo k` — the summed H-centred orbit (Pearson) aggregate over
  the character group `μ_ℓ × μ_ℓ` (the memo's `OrbitTwoLogFive`);
* `APCentreRemainderTwo k` — the summed AP-centre gap
  `Σ_ℓ |#AP_ℓ/ℓ² − π(X)/[K2MN ℓ ℓ k:ℚ]|` (the memo's `APCentreTwo`);
* `ExcRemainderTwo k hk` — the per-level exception comparison
  `|levelCountTwo − #split| ≤ C ℓ` together with a level-uniform budget
  `UniformExcBoundTwo C` (the memo's `hR1`/`hE` pair).

This file defines the three species and proves the decomposition
`uniformSplitRemainderTwo_of_three267`:

`OrbitHRemainderTwo k → APCentreRemainderTwo k → ExcRemainderTwo k hk → UniformSplitRemainderTwo k hk`,

by the per-level triangle inequality around `levelCountTwo` and `#AP_ℓ/ℓ²`,
Cauchy–Schwarz over the levels for the orbit term, and the memo's box estimate
`√(2√X log X · C X^{3/2}/log⁵X) = √(2C)·X/log²X`.

## Statement correction (load-bearing)

The requested equivalence
`UniformSplitRemainderTwo k hk ↔ OrbitHRemainderTwo k ∧ APCentreRemainderTwo k ∧ ExcRemainderTwo k`
is **not provable and not true as stated**.  `UniformSplitRemainderTwo` controls
only the `(1,1)` class count `levelCountTwo` against `π(X)/[K2MN ℓ ℓ k]`: an
`ℓ¹`-type aggregate of one class.  `OrbitHRemainderTwo` is a second-moment
(Pearson `χ²`) statement over all `ℓ²` order-pair classes of `μ_ℓ × μ_ℓ`, and
`ExcRemainderTwo` is a level-uniform statement independent of `X`.  Neither is
a consequence of the split remainder: the other `ℓ² − 1` character classes are
unconstrained by the `(1,1)`-class count (only `Σ_v N_v = N` links them), and a
summed asymptotic cannot produce a level-uniform exception budget.  Only the
direction `three ⟹ UniformSplit` holds; it is what this file proves.  The
converse would require the H-centred Chebotarev second moment, which is
exactly the wall (§6).

## Faithfulness notes

* The memo's `OrbitTwoLogFive` uses `orbitWeightedH2D`, the H-centred aggregate
  of the Kummer image `H_{k,ℓ} = Gal(K2MN ℓ ℓ k / Fcyc2 ℓ ℓ k)`.  That image is
  a `[DESIGN]` object in the memo (its definition would be a major project).
  Under `HrAll k` we have `h_{k,ℓ} = ℓ²` and `orbitWeightedH2D = orbitWeighted2D`
  (memo Item 3), so this file uses the existing `orbitWeighted2D` and carries
  `HrAll k` explicitly in the decomposition theorem.
* `APCentreRemainderTwo` uses the Chebotarev centre `π(X)/[K2MN ℓ ℓ k:ℚ]`
  (`Module.finrank ℚ (K2MN ℓ ℓ k)`), matching the in-tree
  `APCentreSum_of_APLevelDevTwo` (`Phase255FullKummerTwo.lean:692`); under
  `HrAll k` this is the memo's `N/h` with `h = ℓ²` against `π/[K2MN]`.

## What is proved and what is not

Proved here (kernel-checked): the implication above; `OrbitHRemainderTwo` from
the in-tree weighted orbit hypothesis `OrbitTwoLogFiveWeighted`; and
`APCentreRemainderTwo` from the in-tree scalar AP discrepancy `APLevelDevTwo`
(which is *equivalent* to its Siegel–Walfisz range part,
`apLevelDevTwo_iff_smallRange`, `Phase261APLevelDev.lean:489`).

**Not** reached: an unconditional AP-centre theorem.  The AP second moment
`APSecMomentHyp` (`Phase250TypeIIL2Collapse.lean:628`) and the
Siegel–Walfisz/Bombieri–Vinogradov AP input are open hypotheses; Phase 265
(`apSecMoment_level_le265`, `apSecMoment_psiDev_le265`) extracts per-level ψ
second-moment consequences, but the Abel conversion `ψ → π` *uniformly in
`t ≤ X`* is not in the tree (see the docstring of `Phase265PiPsiSharp`).
The remaining wall after the decomposition is `OrbitHRemainderTwo`: an averaged
Chebotarev second moment over `ℚ(ζ_ℓ)` with power-residue (Hecke) characters,
a different character family from the Dirichlet characters of the AP second
moment (memo Item 2, `[NO-GO]` boundary).

Erdős 479 remains **OPEN**: no infinitude is claimed, and every statement below
is either unconditional combinatorics or conditional on named open inputs.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

set_option linter.style.haveILetI false

/-! ## 1. The three species of the base-2 uniform split remainder -/

/-- **H-centred orbit remainder** (memo `OrbitTwoLogFive`): the summed 2-D
orbit (Pearson) aggregate over the prime levels is `O(X^{3/2}/(log X)^5)`.

At `HrAll k` the H-centred aggregate `orbitWeightedH2D` is the existing
`orbitWeighted2D` (memo Item 3); in general the centre must be `N/h_{k,ℓ}` and
this definition is the `HrAll` branch.  This is the primitive remaining wall. -/
def OrbitHRemainderTwo (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X, orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **AP-centre remainder** (memo `APCentreTwo`, `HrAll` branch): the summed
gap between the AP count mean `#AP_ℓ/ℓ²` and the Chebotarev centre
`π(X)/[K2MN ℓ ℓ k:ℚ]` is `O(X/(log X)²)`.

Under `HrAll k` the index is `h = ℓ²` and the gap is
`ℓ⁻²|#AP_ℓ − π(X)/(ℓ−1)|`; the form with `finrank` is what the in-tree
`APCentreSum_of_APLevelDevTwo` controls. -/
def APCentreRemainderTwo (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)|) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- The `K2MN ℓ ℓ k` completely split prime count, junk-guarded at `ℓ = 0`
(the counting counterpart of the guard in `splitDevTwo`,
`Phase249KummerTwo.lean:595`). -/
noncomputable def splitCardTwo (k : ℤ) (hk : k ≠ 0) (X ℓ : ℕ) : ℕ :=
  if hℓ : ℓ ≠ 0 then
    letI : NumberField (K2MN ℓ ℓ k) := numberField_K2MN hℓ hℓ hk
    (splitPrimesLe (K2MN ℓ ℓ k) X).card
  else 0

/-- **Exception remainder** (the memo's `hR1` + `hE`): there is an exception
function `C` with the per-level two-sided comparison
`|levelCountTwo − #split| ≤ C ℓ` and a level-uniform budget
`UniformExcBoundTwo C`.

The comparison exists in the tree for *some* `C`
(`exists_abs_levelCountTwo_sub_split_card_le`, `Phase240K2MNDensity.lean:180`,
re-exported as `exists_exc267`); the budget is the open conductor-support gap
(memo Item 4). -/
def ExcRemainderTwo (k : ℤ) (hk : k ≠ 0) : Prop :=
  ∃ C : ℕ → ℕ,
    (∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      |(levelCountTwo k X ℓ ℓ : ℝ) - (splitCardTwo k hk X ℓ : ℝ)| ≤ (C ℓ : ℝ)) ∧
    UniformExcBoundTwo C

/-! ## 2. The guarded split count and the split deviation -/

/-- Unfolding `splitCardTwo` at a nonzero level. -/
theorem splitCardTwo_eq267 {k : ℤ} (hk : k ≠ 0) {X ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    splitCardTwo k hk X ℓ = (splitPrimesLe (K2MN ℓ ℓ k) X).card := by
  letI : NumberField (K2MN ℓ ℓ k) := numberField_K2MN hℓ hℓ hk
  rw [splitCardTwo, dite_eq_left hℓ]

/-- **`splitDevTwo` is the absolute deviation of the split count from the
Chebotarev mean** at a nonzero level. -/
theorem splitDevTwo_eq267 {k : ℤ} (hk : k ≠ 0) {X ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    splitDevTwo k hk X ℓ =
      |(splitCardTwo k hk X ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| := by
  letI : NumberField (K2MN ℓ ℓ k) := numberField_K2MN hℓ hℓ hk
  rw [splitDevTwo, dite_eq_left hℓ, splitCardTwo_eq267 hk hℓ]

/-- **The per-level exception comparison exists** (R1's two-sided form): for
`k ≠ 0` there is `C : ℕ → ℕ` with
`|levelCountTwo k X ℓ ℓ − #split(K2MN ℓ ℓ k, X)| ≤ C ℓ` at every prime level
`ℓ ≥ 3` (`exists_abs_levelCountTwo_sub_split_card_le`). -/
theorem exists_exc267 (k : ℤ) (hk : k ≠ 0) :
    ∃ C : ℕ → ℕ, ∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      |(levelCountTwo k X ℓ ℓ : ℝ) - (splitCardTwo k hk X ℓ : ℝ)| ≤ (C ℓ : ℝ) := by
  classical
  have hex : ∀ ℓ : ℕ, ℓ ≠ 0 → ∃ C : ℕ, ∀ X : ℕ,
      |(levelCountTwo k X ℓ ℓ : ℤ) -
        ((splitPrimesLe (K2MN ℓ ℓ k) X).card : ℤ)| ≤ (C : ℤ) := by
    intro ℓ hℓ
    letI : NumberField (K2MN ℓ ℓ k) := numberField_K2MN hℓ hℓ hk
    letI : NumberField (Falpha2 ℓ ℓ k) := numberField_falpha2 hℓ hℓ hk
    letI : NumberField (Fcyc2 ℓ ℓ k) := numberField_fcyc2 hℓ hℓ k
    exact exists_abs_levelCountTwo_sub_split_card_le hℓ hℓ hk
  choose C hC using hex
  refine ⟨fun ℓ => if h : ℓ ≠ 0 then C ℓ h else 0, fun X ℓ hℓp h3 => ?_⟩
  have hℓ : ℓ ≠ 0 := hℓp.ne_zero
  have hval : (fun ℓ => if h : ℓ ≠ 0 then C ℓ h else 0) ℓ = C ℓ hℓ := by
    simp only [dite_eq_left hℓ]
  rw [hval, splitCardTwo_eq267 hk hℓ]
  have h := hC ℓ hℓ X
  have h' : |((levelCountTwo k X ℓ ℓ : ℤ) : ℝ) -
      (((splitPrimesLe (K2MN ℓ ℓ k) X).card : ℤ) : ℝ)| ≤ ((C ℓ hℓ : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  exact h'

/-! ## 3. The orbit species from the in-tree weighted orbit hypothesis -/

/-- **The weighted orbit hypothesis implies the H-centred orbit species**
(weight removal: `ℓ ≥ 1` and the aggregate is nonnegative). -/
theorem orbitHRemainderTwo_of_orbitTwoLogFiveWeighted267 {k : ℤ}
    (h : OrbitTwoLogFiveWeighted k) : OrbitHRemainderTwo k := by
  obtain ⟨C, hC, X₀, hX⟩ := h
  refine ⟨C, hC, X₀, fun X hX0 => ?_⟩
  refine le_trans (Finset.sum_le_sum (fun ℓ hℓ => ?_)) (hX X hX0)
  obtain ⟨h3, -, -, -⟩ := mem_levelRangeTwo.mp hℓ
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hnn := orbitWeighted2D_nonneg powResidueValTwo powResidueValTwo X ℓ k
  calc orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k
      = 1 * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := (one_mul _).symm
    _ ≤ (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k :=
        mul_le_mul_of_nonneg_right hℓ1 hnn

/-! ## 4. The AP-centre species from the scalar AP discrepancy -/

/-- **The AP-centre term in the memo's `N/h` form** (`h = ℓ²` under `HrAll k`):
`|#AP/ℓ² − π/[K2MN ℓ ℓ k]| = ℓ⁻²·|#AP − π/(ℓ−1)|`. -/
theorem apCentreTerm_eq267 {k : ℤ} (hHr : HrAll k) {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| =
      (1 / (ℓ : ℝ) ^ 2) *
        |((apFinsetTwo X ℓ k).card : ℝ) -
          (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)| := by
  have hfr := finrank_K2MN_diag_of_hrAll hℓp h3 hHr
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
    linarith
  have hcast : ((ℓ ^ 2 * (ℓ - 1) : ℕ) : ℝ) = (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  rw [hfr, hcast]
  have hN : ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
        (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1)) =
      (1 / (ℓ : ℝ) ^ 2) *
        (((apFinsetTwo X ℓ k).card : ℝ) -
          (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)) := by
    field_simp
  rw [hN, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (ℓ : ℝ) ^ 2)]

/-- **The scalar AP discrepancy implies the AP-centre species**: the diagonal
component of `APCentreSum_of_APLevelDevTwo` (`Phase255FullKummerTwo.lean:692`)
under `HrAll k`.  `APLevelDevTwo` is the in-tree named input, equivalent to its
Siegel–Walfisz range part (`apLevelDevTwo_iff_smallRange`,
`Phase261APLevelDev.lean:489`). -/
theorem apCentreRemainderTwo_of_apLevelDevTwo267 {k : ℤ} (hHr : HrAll k)
    (hAP : APLevelDevTwo k) : APCentreRemainderTwo k := by
  obtain ⟨C, hC, X₀, hX⟩ := APCentreSum_of_APLevelDevTwo hHr hAP
  refine ⟨C, hC, X₀, fun X hX0 => ?_⟩
  refine le_trans (Finset.sum_le_sum (fun ℓ hℓ => ?_)) (hX X hX0)
  -- the diagonal gap is one summand of the three-term centre sum
  have hdiagle : |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| ≤
      (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
        |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
        |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) := by
    have h1 : (0 : ℝ) ≤ |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| :=
      abs_nonneg _
    have h2 : (0 : ℝ) ≤ |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| :=
      abs_nonneg _
    linarith
  exact hdiagle

/-- **The AP-centre species from the Siegel–Walfisz range part**: if
`APSmallRangeTwo Q k` holds for a cutoff `Q ≥ (log X)³` eventually, then
`APCentreRemainderTwo k` under `HrAll k` (via `apLevelDevTwo_of_smallRange`,
`Phase261APLevelDev.lean:459`, and the previous theorem). -/
theorem apCentreRemainderTwo_of_smallRange267 {Q : ℕ → ℕ} {k : ℤ} (hHr : HrAll k)
    (hQ : ∃ X₀ : ℕ, ∀ X ≥ X₀, Real.log (X : ℝ) ^ 3 ≤ (Q X : ℝ))
    (h : APSmallRangeTwo Q k) : APCentreRemainderTwo k :=
  apCentreRemainderTwo_of_apLevelDevTwo267 hHr (apLevelDevTwo_of_smallRange hQ h)

/-! ## 5. The decomposition -/

/-- Box estimate for the orbit Cauchy–Schwarz step:
`√(2√X log X · C X^{3/2}/log⁵X) = √(2C)·X/log²X`. -/
private theorem sqrt_orbit_product267 {X : ℕ} {C : ℝ} (hX : 0 < (X : ℝ)) (hC : 0 ≤ C)
    (hlog : 0 < Real.log (X : ℝ)) :
    Real.sqrt (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
      Real.sqrt (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) =
    Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hL0 : Real.log (X : ℝ) ≠ 0 := hlog.ne'
  have hss : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt hX.le
  have harg : 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) *
      (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) =
      (Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
    have hsqc : Real.sqrt (2 * C) ^ 2 = 2 * C := Real.sq_sqrt (by positivity)
    calc 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) *
          (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5)
        = 2 * C * (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
            Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by ring
      _ = 2 * C * (X : ℝ) * (X : ℝ) * Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
          rw [hss]
      _ = 2 * C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
          field_simp
      _ = (Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
          rw [div_pow, mul_pow, hsqc]
          ring
  calc Real.sqrt (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
        Real.sqrt (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5)
      = Real.sqrt ((2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
          (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5)) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt ((Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2) := by
        rw [harg]
    _ = |Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2| := Real.sqrt_sq_eq_abs _
    _ = Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := abs_of_nonneg (by positivity)

/-- **Summed orbit-to-centre deviation bound** (Cauchy–Schwarz over levels):
from `(levelCountTwo − #AP/ℓ²)² ≤ orbitWeighted2D` per level and the summed
orbit bound, the summed absolute centre deviation is `O(X/log²X)`. -/
private theorem sum_mid_le267 {k : ℤ} {C_O : ℝ} {X : ℕ} (hX16 : 16 ≤ X) (hC_O : 0 ≤ C_O)
    (hOb : (∑ ℓ ∈ levelRangeTwo X,
        orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k) ≤
      C_O * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) :
    (∑ ℓ ∈ levelRangeTwo X,
      |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2|) ≤
      Real.sqrt (2 * C_O) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsq : ∀ ℓ ∈ levelRangeTwo X,
      (|(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2|) ^ 2 ≤
        orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    rw [sq_abs]
    exact sq_levelDevTwo_le_orbitWeighted2D_240 hℓp h3
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (levelRangeTwo X)
    (fun _ : ℕ => (1 : ℝ))
    (fun ℓ => |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2|)
  have hcs' : (∑ ℓ ∈ levelRangeTwo X,
      |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2|) ≤
      Real.sqrt ((levelRangeTwo X).card : ℝ) *
        Real.sqrt (∑ ℓ ∈ levelRangeTwo X,
          (|(levelCountTwo k X ℓ ℓ : ℝ) -
            ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2|) ^ 2) := by
    simpa using hcs
  have hcard : ((levelRangeTwo X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    rw [show levelRangeTwo X = levelRange169 X from rfl]
    exact card_levelRange169_le X hX16
  have hsumsq : (∑ ℓ ∈ levelRangeTwo X,
      (|(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2|) ^ 2) ≤
      C_O * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
    le_trans (Finset.sum_le_sum hsq) hOb
  refine le_trans hcs' ?_
  calc Real.sqrt ((levelRangeTwo X).card : ℝ) *
        Real.sqrt (∑ ℓ ∈ levelRangeTwo X,
          (|(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2|) ^ 2)
      ≤ Real.sqrt (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
          Real.sqrt (C_O * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) :=
        mul_le_mul (Real.sqrt_le_sqrt hcard) (Real.sqrt_le_sqrt hsumsq)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * C_O) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        sqrt_orbit_product267 hXpos hC_O hlogpos

/-- **Per-level three-term decomposition of the split deviation**:
`splitDev ≤ C ℓ + |levelCount − #AP/ℓ²| + |#AP/ℓ² − π/[K2MN]|`. -/
private theorem splitDev_le_three267 {k : ℤ} (hk : k ≠ 0) {C : ℕ → ℕ}
    (hR1 : ∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      |(levelCountTwo k X ℓ ℓ : ℝ) - (splitCardTwo k hk X ℓ : ℝ)| ≤ (C ℓ : ℝ))
    {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    splitDevTwo k hk X ℓ ≤
      (C ℓ : ℝ) +
        |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2| +
        |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| := by
  have hℓ0 : ℓ ≠ 0 := hℓp.ne_zero
  rw [splitDevTwo_eq267 hk hℓ0]
  have htri : |(splitCardTwo k hk X ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| ≤
      |(splitCardTwo k hk X ℓ : ℝ) - (levelCountTwo k X ℓ ℓ : ℝ)| +
      |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2| +
      |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| := by
    have h1 := abs_sub_le (a := (splitCardTwo k hk X ℓ : ℝ))
      (b := (levelCountTwo k X ℓ ℓ : ℝ))
      (c := (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ))
    have h2 := abs_sub_le (a := (levelCountTwo k X ℓ ℓ : ℝ))
      (b := ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2)
      (c := (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ))
    linarith
  have hR1ℓ := hR1 X ℓ hℓp h3
  have habs : |(splitCardTwo k hk X ℓ : ℝ) - (levelCountTwo k X ℓ ℓ : ℝ)| =
      |(levelCountTwo k X ℓ ℓ : ℝ) - (splitCardTwo k hk X ℓ : ℝ)| := abs_sub_comm _ _
  linarith

/-- **The three-species decomposition (proved direction).**

The memo's Item 1 theorem: `OrbitHRemainderTwo`, `APCentreRemainderTwo` and
`ExcRemainderTwo` together imply the uniform split remainder
`UniformSplitRemainderTwo`.

The requested reverse implication (hence the iff) is **not** available; see
the module docstring and §6. `HrAll k` is carried because `OrbitHRemainderTwo`
uses the `ℓ²`-centre aggregate, which is the H-centre only under `HrAll`
(memo Item 3); the proof itself does not consume it. -/
theorem uniformSplitRemainderTwo_of_three267 {k : ℤ} (hk : k ≠ 0) (_hHr : HrAll k)
    (hOrb : OrbitHRemainderTwo k) (hAP : APCentreRemainderTwo k)
    (hExc : ExcRemainderTwo k hk) :
    UniformSplitRemainderTwo k hk := by
  obtain ⟨C_E, hR1, hE⟩ := hExc
  obtain ⟨C_O, hC_O, X_O, hOb⟩ := hOrb
  obtain ⟨C_A, hC_A, X_A, hAb⟩ := hAP
  obtain ⟨C_E', hC_E', X_E, hEb⟩ := hE
  have h0 : 0 < Real.sqrt (2 * C_O) + C_E' + C_A := by
    have : 0 < Real.sqrt (2 * C_O) := Real.sqrt_pos.mpr (by linarith)
    linarith
  refine ⟨Real.sqrt (2 * C_O) + C_E' + C_A, h0,
    max (max X_O X_A) (max X_E 16), fun X hX => ?_⟩
  have hXO : X_O ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXA : X_A ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXE : X_E ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hsumC : (∑ ℓ ∈ levelRangeTwo X, (C_E ℓ : ℝ)) ≤
      C_E' * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hEb X hXE
  have hsumM : (∑ ℓ ∈ levelRangeTwo X,
      |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2|) ≤
      Real.sqrt (2 * C_O) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    sum_mid_le267 hX16 hC_O.le (hOb X hXO)
  have hsumA : (∑ ℓ ∈ levelRangeTwo X,
      |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)|) ≤
      C_A * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hAb X hXA
  calc (∑ ℓ ∈ levelRangeTwo X, splitDevTwo k hk X ℓ)
      ≤ ∑ ℓ ∈ levelRangeTwo X, ((C_E ℓ : ℝ) +
          |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2| +
          |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)|) :=
        Finset.sum_le_sum (fun ℓ hℓ => by
          obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
          exact splitDev_le_three267 hk hR1 hℓp h3)
    _ = (∑ ℓ ∈ levelRangeTwo X, (C_E ℓ : ℝ)) +
          (∑ ℓ ∈ levelRangeTwo X,
            |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2|) +
          (∑ ℓ ∈ levelRangeTwo X,
            |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)|) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ C_E' * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          Real.sqrt (2 * C_O) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          C_A * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (add_le_add hsumC hsumM) hsumA
    _ = (Real.sqrt (2 * C_O) + C_E' + C_A) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        ring

/-! ## 6. Which species remains the wall, and why

After the decomposition the three inputs have different status.

* `ExcRemainderTwo` (routine algebraic number theory, memo Item 4).  The
  per-level comparison exists (`exists_exc267`).  What is missing is the
  conductor-norm support for the `dα, dβ` of `splitCompletely_K2MN_iff_level240`
  (`Phase240K2MNSplit.lean:450`), which would give a level-independent
  exception function; together with `primeFactors_discr_K2MN_subset`
  (`Phase250Base2ExcBound.lean:252`) and `UniformExcBoundTwo_of_le_mul_log`
  (`:293`) this would prove the budget.  Base-4 analogue already proved:
  `exceptionBoundHypFour'_proved` (`Phase97ExplicitConductor.lean:955`).

* `APCentreRemainderTwo` (classical analytic NT).  In tree it is implied by
  the scalar `APLevelDevTwo` (`apCentreRemainderTwo_of_apLevelDevTwo267`),
  which is exactly its Siegel–Walfisz range part
  (`apLevelDevTwo_iff_smallRange`, `Phase261APLevelDev.lean:489`).  The
  available sufficient inputs are the AP second moment `APSecMomentHyp`
  (`Phase250TypeIIL2Collapse.lean:628`) or Siegel–Walfisz/Bombieri–Vinogradov;
  neither is formalised.  The ψ-rate at every exponent
  (`psiOneRate238_of_rectangleZeroFree249` with the proved zero-free
  rectangle `rectangleShift_zeroFree249`) controls only the principal term and
  does not supply the AP second moment.  See memo Item 2.

* `OrbitHRemainderTwo` (the wall, difficulty 5, class 1–2).  This is the
  averaged Chebotarev second moment for the family
  `ℚ(ζ_ℓ, 2^{1/ℓ}, k^{1/ℓ}) / ℚ(ζ_ℓ)` as `ℓ → √X log X`.  The splitting in
  `K2MN ℓ ℓ k` over the cyclotomic base `Fcyc2 = ℚ(ζ_ℓ)` is governed by the
  Kummer pairing `(2, k) : Gal → μ_ℓ × μ_ℓ`, so its character sums are
  power-residue symbols `(2/𝔭)_ℓ^{j₁}(k/𝔭)_ℓ^{j₂}`: Hecke characters over
  `ℚ(ζ_ℓ)`, *not* Dirichlet characters over `ℚ`.  The AP second moment is a
  Parseval identity over `DirichletCharacter ℂ ℓ`
  (`sum_psiChi_norm_sq_eq249`, `Phase250TypeIIL2Collapse.lean:638`), a disjoint
  character family; no implication connects the two (memo Item 2, `[NO-GO]`
  boundary).  Likewise the ψ-rate (principal character) is orthogonal to both
  primitive masses.  At `k = 2^a` the `ℓ²`-centre version of this aggregate is
  even *false* (`not_eventually_sum_levelRangeTwo_orbitWeighted2D_two_pow_le`,
  `Phase250Orbit1D.lean:585`), which is why the H-centre (memo Item 3) is the
  correct object in general.

Erdős 479 remains open; this file proves a decomposition, not a bound on any
of the three species. -/

end ProofGen.Erdos479
