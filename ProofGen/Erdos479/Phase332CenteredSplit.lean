module

public import ProofGen.Erdos479.Phase228Discover3
public import ProofGen.Erdos479.Phase237FourRepL3

/-!
# Erdős 479: composing the `a = 4` centered-pairs split

## Target

`fourCenteredPairsHyp228_iff_three_and_rest237`:

`FourCenteredPairsHyp228 k ↔ FourRepChiSq225Three k ∧ FourRepChiSq225Rest k`.

## Proof

Transitivity of three already-proved `Iff`s:

* `fourCenteredPairsHyp228_iff` (Phase 228):
  `FourCenteredPairsHyp228 k ↔ FourPartHyp225 k`;
* `fourPartHyp225_iff225` (Phase 225):
  `FourPartHyp225 k ↔ FourRepChiSq225 k`;
* `fourRepChiSq225_iff_three_and_rest237` (Phase 237):
  `FourRepChiSq225 k ↔ FourRepChiSq225Three k ∧ FourRepChiSq225Rest k`.

## What this isolates

The result isolates a fixed-field `ℓ = 3` condition
(`FourRepChiSq225Three`) plus a uniform general-`ℓ` aggregate
(`FourRepChiSq225Rest`).  It proves neither factor: both remain open
named hypotheses.  Erdős 479 is **OPEN**; nothing here proves an
infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **Centered-pairs split at `ℓ = 3` (Phase 332):** the centered equal-pairs
hypothesis `FourCenteredPairsHyp228` is exactly the conjunction of the
fixed `ℓ = 3` condition `FourRepChiSq225Three` and the general-`ℓ`
aggregate `FourRepChiSq225Rest`.  Composed from
`fourCenteredPairsHyp228_iff` (Phase 228), `fourPartHyp225_iff225`
(Phase 225) and `fourRepChiSq225_iff_three_and_rest237` (Phase 237). -/
theorem fourCenteredPairsHyp228_iff_three_and_rest237 (k : ℤ) :
    FourCenteredPairsHyp228 k ↔ FourRepChiSq225Three k ∧ FourRepChiSq225Rest k :=
  (fourCenteredPairsHyp228_iff (k := k)).trans
    ((fourPartHyp225_iff225 (k := k)).trans
      (fourRepChiSq225_iff_three_and_rest237 (k := k)))

end ProofGen.Erdos479
