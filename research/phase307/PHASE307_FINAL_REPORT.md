# Phase 307 Final Report

**Module:** [`Phase307SignedObstructions.lean`](../../ProofGen/Erdos479/Phase307SignedObstructions.lean)
**Plan:** signed-`k = 4` cycle (bad-set finiteness angle, no-go lemmas).

## What was done

```lean
theorem totient_ordFour_le_half {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.totient (ordFour p) ≤ (p - 1) / 2

theorem charSecondMomentTermFour_four_seven_ne_zero :
    charSecondMomentTermFour (4 : ℤ) 7 ≠ 0
```

Supporting (re-proved because the source facts were local `have`s):
`bigPrimeDivsFour_four_seven : bigPrimeDivsFour 4 7 = {13}`,
`pairsCardFour_four_seven : pairsCardFour 4 7 = 1`,
`charSecondMomentTermFour_four_seven : charSecondMomentTermFour 4 7 = 1/4`.

- The first permanently kills any route needing `φ(ord_p 4) > c·p`: the totient is
  at most `(p−1)/2`.
- The second documents that exact χ² balance is **not** general: `1/4` at `p = 7`
  versus `0` at `p = 13` (`charSecondMomentTermFour_four_thirteen237`).

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate (with Phase 308): `lake build` exit 0, 19352 jobs, zero `sorry` warnings.
- Axiom audit: 27801 declarations, 0 non-standard; standard axioms only.

## Source corrections

`ordFour_seven237` is at `Phase237SignedEquid.lean:614` (not `Phase252:614`);
`bigPrimeDivsFour 4 7 = {13}` was a local `have` at `Phase252:537`, not a theorem.

## Remaining obligations

No-go lemmas only; the signed wall remains open. Erdős 479 remains OPEN.
