# Phase 324 Final Report

**Module:** [`Phase324EkPrimeUniform.lean`](../../ProofGen/Erdos479/Phase324EkPrimeUniform.lean)
**Plan:** `Ek'` small-ℓ remainder scout.

## What was done

```lean
theorem card_splitPrimesLe_inter_Ek'_le_all {k : ℤ} (hk : k ≠ 0) :
    ∀ X : ℕ, 3 ≤ X → ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ) ≤
        (((2 + k.natAbs.primeFactors.card) * (Nat.maxPrimeFac k.natAbs) ^ 2 : ℕ) : ℝ)
          * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))
```

This removes the BV restriction from the `Ek'` exception conjunct entirely, with
no threshold.  For `ℓ ≤ maxPrimeFac k` the intersection is at most `2 + ω(k)`
(`Ek'_subset`, `card_Ek'_le`) and `X/(ℓ² log X) ≥ 1/L²` for `X ≥ 3`; for
`ℓ > maxPrimeFac k` Phase 302 gives an empty intersection.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate (with Phases 322-323): `lake build` exit 0, 19384 jobs, zero `sorry` warnings.
- Axiom audit: 27843 declarations, 0 non-standard; standard axioms only.

## Remaining obligations

This discharges only the `Ek'` exception term of `PerLevelKummerDevFour`; the AP
and Kummer terms remain open, so the split wall and Erdős 479 remain OPEN.
