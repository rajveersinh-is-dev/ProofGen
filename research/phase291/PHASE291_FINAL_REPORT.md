# Phase 291 — Final Report

**Module:** [`Phase291PerLevelException.lean`](../../ProofGen/Erdos479/Phase291PerLevelException.lean)
**Plan:** `PerLevelKummerDevFour` scout Move 1 (exception conjuncts).

## What was done

`PerLevelKummerDevFour k` (`Phase281UniformSplitBridge.lean:60`) is a per-level
bound on a sum of six terms. This phase proves the **two exception-count
conjuncts** on the full BV range and the **bounded-range Kummer** part:

```lean
theorem one_le_scale291 {X ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (hX : 3 ≤ X)
    (hℓX : ℓ ≤ levelCut172 X) :
    (1 : ℝ) ≤ (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))

theorem card_splitPrimesLe_inter_E4'_le {X ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (hX : 3 ≤ X) (hℓX : ℓ ≤ levelCut172 X) :
    ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ) ≤
      ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) * (X : ℝ) /
        ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))

theorem card_splitPrimesLe_inter_Ek'_le {X ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (hX : 3 ≤ X) (hℓX : ℓ ≤ levelCut172 X) :
    ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ) ≤
      ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) * (X : ℝ) /
        ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))

theorem perLevelKummer_half_bounded {k : ℤ} (hk : k ≠ 0) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ L →
      kummerSignedDev220 X ℓ k ≤
        C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))
```

- `one_le_scale291`: from `ℓ ≤ levelCut172 X = ⌊√X/(log X)³⌋₊`, squaring gives
  `ℓ² (log X)⁶ ≤ X`; with `log X ≥ 1` this yields `ℓ² log X ≤ X`.
- The exception counts are `≤ |E4'|` resp. `≤ |Ek'|`, and
  `|E4'| + |Ek'| ≤ 4 + ω(k)` (`card_E4'_add_card_Ek'_le`,
  `Phase97ExplicitConductor.lean:939`).
- `perLevelKummer_half_bounded`: `kummerSignedDev220 ≤ kummerDev172`
  (`Phase220Canonical.lean:692`) and `kummerDev172 ≤ 4X/log X`
  (`kummerDev172_eventually_le220`, `Phase220SmallL.lean:396`), with
  `C = 4·(max L 3)²`.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase291PerLevelException.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19318 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27760 declarations, 0 non-standard; all four new theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Remaining obligations

The AP conjuncts of `PerLevelKummerDevFour` are `APDevSmallHyp172`
(`Phase172RemainderSplit.lean:185`), per Phase 283 only conditional on
`APSecMomentHyp`; the unbounded signed Kummer part is the named
`KummerSignedRemainder220 k` (`Phase220Canonical.lean:682`). Erdős 479 remains
OPEN.
