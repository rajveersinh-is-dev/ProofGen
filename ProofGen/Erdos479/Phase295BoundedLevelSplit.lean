module

public import ProofGen.Erdos479.Phase99Implication
public import ProofGen.Erdos479.Phase39Density

/-!
# Erdős Problem 479: Phase 295 — Bounded Level Range Split Bound

The uniform split-prime upper bound `UniformSplitPrimeUpperHypFour`
(Phase 98) / its `+1` form `UniformSplitPlusOneHypFour` (Phase 124)
quantifies over prime levels `3 ≤ ℓ ≤ √X · log X` *simultaneously with*
`X`.  This file proves the only special case that is provable from
plain PNT without effective Chebotarev: a **bounded** level range
`ℓ ≤ L` for a fixed `L`.

For fixed `L` the levels form a finite set, so the constant can absorb
`ℓ²` via `ℓ² ≤ (max L 3)²`: with `π(X) ≤ 2X/log X` eventually
(`primeCounting_bounds_eventually`, Phase 39, from PNT) and the
bad-level bound `card_splitPrimesLe_le_of_le_primeCounting`
(Phase 99), both `#(splitPrimesLe (M4 ℓ k) X)` and
`#(splitPrimesLe (Mk ℓ k) X)` are `O(X / (ℓ² · log X))` uniformly in
`ℓ ≤ L`, with the integrality-safe `+ 1` slack of the `+1` form.

This does **not** discharge the full `UniformSplitPrimeUpperHypFour`,
which ranges over `ℓ ≤ √X · log X` (growing with `X`) and needs an
effective Chebotarev uniform in `ℓ`; that remains OPEN.  Erdős 479
remains OPEN.  No infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Bounded-level split bound:** for fixed `k : ℤ` and level ceiling
`L : ℕ`, there is `C > 0` and `X₀` such that for all `X ≥ X₀` and all
primes `3 ≤ ℓ ≤ L`, both split-prime counts in the subfields `M4 ℓ k`
and `Mk ℓ k` are at most `C · X / (ℓ² · log X) + 1`.

Constant `C = max 1 (2 · (max L 3)²)`; the `+1` slack matches
`UniformSplitPlusOneHypFour`.  Only the bounded range `ℓ ≤ L` is
covered (finite level set, `ℓ²` absorbed into `C`); the uniform
`ℓ ≤ √X · log X` range remains OPEN. -/
theorem uniformSplitPlusOne_bounded_level (k : ℤ) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ L →
      ((splitPrimesLe (M4 ℓ k) X).card : ℝ) ≤
        C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) + 1 ∧
      ((splitPrimesLe (Mk ℓ k) X).card : ℝ) ≤
        C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) + 1 := by
  -- Level ceiling and constant: `ℓ ≤ L ≤ M` and `2 M² ≤ C`.
  set M : ℕ := max L 3 with hMdef
  set C : ℝ := max 1 (2 * (M : ℝ) ^ 2) with hCdef
  have hCpos : (0 : ℝ) < C := by
    rw [hCdef]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCM : 2 * (M : ℝ) ^ 2 ≤ C := by
    rw [hCdef]
    exact le_max_right _ _
  -- PNT two-sided bound (only the upper half is used).
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  refine ⟨C, hCpos, max Xπ 3, fun X hX ℓ hℓprime hℓ3 hℓL => ?_⟩
  have hXπle : Xπ ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hπXub : (Nat.primeCounting X : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ) :=
    (hπ X hXπle).2
  have hℓM : ℓ ≤ M := by
    rw [hMdef]
    exact le_trans hℓL (le_max_left _ _)
  -- Both subfields: `#split ≤ C · X / (ℓ² · log X)`, then `+ 1`.
  have h4 := card_splitPrimesLe_le_of_le_primeCounting (K := M4 ℓ k)
    hℓprime hℓM hπXub hlogX hCM
  have hk := card_splitPrimesLe_le_of_le_primeCounting (K := Mk ℓ k)
    hℓprime hℓM hπXub hlogX hCM
  exact ⟨le_trans h4 (le_add_of_nonneg_right zero_le_one),
    le_trans hk (le_add_of_nonneg_right zero_le_one)⟩

end ProofGen.Erdos479
