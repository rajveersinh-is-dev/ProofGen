# Phase 279 — Final Report

**Module:** [`Phase279BadSetDensity.lean`](../../ProofGen/Erdos479/Phase279BadSetDensity.lean)
**Plan:** move M3.2 of `research/wave21/SIGNED_BUDGET_NEXT.md` §M3.

## What was done

The bad-set density consequence of the average-`ω` input is now formalised:

```lean
theorem card_badSet_le_of_avgOmega267 (h : AvgOmega267) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ Y : ℕ, 1 ≤ Y →
      ((badSetFour257 X).card : ℝ) ≤
        6 * (Y : ℝ) ^ 3 +
          C * ((admLeFour (4 : ℤ) X).card : ℝ) * Real.log X / (Y : ℝ)
```

plus the exact split and its supporting facts:

- `badSetFour257_subset_admLeFour`;
- `totient_ordFour_le_omegaFour_of_bad`: for a bad prime
  (`1 ≤ m_p = ω_p/φ_p`) we have `φ_p ≤ ω_p`;
- `sum_totient_badSet_le_sum_omegaFour`;
- `card_badSet_le_card_small_add_div`: split at `φ_p ≤ Y`, small part
  counted by M3.1 (Phase 276), large part bounded by `(1/Y)` times the
  `φ`-mass.

The memo's `∀ Y` is corrected to `1 ≤ Y`: at `Y = 0` the right-hand side
is junk (`0` plus a division by zero), so the unrestricted form is false.
The conclusion under `AvgOmega267` is the honest statement.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase279BadSetDensity.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19298 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27738 declarations, 0 non-standard (only `propext`, `Classical.choice`, `Quot.sound`).
- Marker scan on the file: 0 hits.

## Remaining obligations

`AvgOmega267` is itself an open input, and density zero is not mass zero:
`BadSetPointwise257 1` remains open.  Erdős 479 remains OPEN.
