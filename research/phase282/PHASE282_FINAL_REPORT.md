# Phase 282 — Final Report

**Module:** [`Phase282PerLevelNotSufficient.lean`](../../ProofGen/Erdos479/Phase282PerLevelNotSufficient.lean)
**Plan:** Move 2 of the wave-D uniform-split scout (route-closing NO-GOs).

## What was done

Two rigorous NO-GOs retiring the remaining unconditional per-level strategies:

```lean
theorem card_splitPrimesLe_M4_le_sq_not_suffices (C : ℝ) (hC : 0 < C) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) <
        ((2 + 3 * (X / (2 * ℓ) + 1) ^ 2 : ℕ) : ℝ)

theorem apFinset169_card_le_not_suffices (C : ℝ) (hC : 0 < C) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) <
        (X : ℝ) / (2 * (ℓ : ℝ)) + 1
```

The right-hand sides are the crude bounds `card_splitPrimesLe_M4_le_sq` and
`apFinset169_card_le172`; both theorems say no constant dominates them
uniformly, so those crude bounds alone can never prove the Phase 124 target.
The file imports only generic Mathlib modules and mentions neither `M4`/`Mk`
nor `apFinset169`: the content is the numerical comparison.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase282PerLevelNotSufficient.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19302 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27741 declarations, 0 non-standard.
- Marker scan on the file: 0 hits.

## Remaining obligations

These close two strategies, not the wall: the per-level Hecke averaged
Chebotarev second moment (`PerLevelKummerDevFour`, Phase 281) remains open.
Erdős 479 remains OPEN.
