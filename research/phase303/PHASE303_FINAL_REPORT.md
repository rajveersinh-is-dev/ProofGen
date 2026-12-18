# Phase 303 — Final Report

**Module:** [`Phase303KMNConverse.lean`](../../ProofGen/Erdos479/Phase303KMNConverse.lean)
**Plan:** corrected-KMN route audit (exact split + `4^a` refutation).

## What was done

```lean
theorem kmnCharRemainder169_implies_apDev_kummer172 {k : ℤ}
    (h : KMNCharRemainder169 k) :
    APDeviationHyp172 k ∧ KummerCharRemainder172 k

theorem not_KMNCharRemainder169_four_pow (a : ℕ) (ha : 1 ≤ a) :
    ¬ KMNCharRemainder169 ((4 : ℤ) ^ a)
```

The first closes the converse of `KMNCharRemainder169_of_APDev_Kummer172`
(`Phase172RemainderSplit.lean:196`): since `KMNCharRemainder169` is the sum of
`apDev172 + kummerDev172` (`kmnSummand172_eq`, `:141`) and both are nonnegative
(`apDev172_nonneg220`, `Phase220SignedMaster.lean:624`;
`kummerDev172_nonneg220`, `Phase220SmallL.lean:288`), each part is bounded by the
total.  So the corrected route is exactly `APDeviationHyp172 ∧
KummerCharRemainder172` (both open).

The second chains `KMNCharRemainder169 → KummerSignedRemainder220SM`
(`Phase220SignedMaster.lean:630`) `↔ KummerSignedRemainderC231`
(`Phase231CanonicalChain.lean:266`) `↔ KummerSignedRemainder220` (`:241`) with
`not_kummerSignedRemainder220_four_pow237` (`Phase237RefuteFourPow.lean:420`).
It bites even though `PPowHyp219` is proved at `4^a`.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase303KMNConverse.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19342 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27793 declarations, 0 non-standard; both theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Remaining obligations

These are interface/refutation lemmas: they prove `KMNCharRemainder169` for no
`k` and give no infinitude.  The corrected route still needs both
`APDeviationHyp172` (BDH/primitive-mass wall) and `KummerCharRemainder172`
(Dedekind-rate wall).  Erdős 479 remains OPEN.
