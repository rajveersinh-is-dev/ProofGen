# Phase 295 — Final Report

**Module:** [`Phase295BoundedLevelSplit.lean`](../../ProofGen/Erdos479/Phase295BoundedLevelSplit.lean)
**Plan:** uniform-in-ℓ split scout Move 2 (bounded-level special case).

## What was done

```lean
theorem uniformSplitPlusOne_bounded_level (k : ℤ) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ L →
      ((splitPrimesLe (M4 ℓ k) X).card : ℝ) ≤
        C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) + 1 ∧
      ((splitPrimesLe (Mk ℓ k) X).card : ℝ) ≤
        C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) + 1
```

Proof: `primeCounting_bounds_eventually` (`Phase39Density.lean:38`) gives
`π X ≤ 2X/log X`; `card_splitPrimesLe_le_of_le_primeCounting`
(`Phase99Implication.lean:103`) applied to `M4` and `Mk` with `M := L`;
`ℓ² ≤ (max L 3)²` absorbs the level into the constant.  Constant
`C = max 1 (2·(max L 3)²)`, threshold `X₀ = max Xπ 3`.  The `+1` slack matches
`UniformSplitPlusOneHypFour`.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase295BoundedLevelSplit.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19326 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27769 declarations, 0 non-standard; `uniformSplitPlusOne_bounded_level` depends only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Remaining obligations

This is the bounded level range `ℓ ≤ L` only (a fixed finite level set per `L`).
The full `UniformSplitPrimeUpperHypFour` over `ℓ ≤ √X·log X` remains OPEN: it
needs effective Chebotarev uniform in `ℓ`, strictly stronger than the pointwise
PIT already proved (`primeIdealTheoremHyp_all220`).  Erdős 479 remains OPEN.
