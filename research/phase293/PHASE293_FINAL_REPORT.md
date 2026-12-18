# Phase 293 — Final Report

**Module:** [`Phase293OrderWitnessThirteen.lean`](../../ProofGen/Erdos479/Phase293OrderWitnessThirteen.lean)
**Plan:** `OrderWitnessSupplyFour255` scout (single-prime failure).

## What was done

```lean
theorem not_orderWitness_thirteen :
    ¬ (Nat.totient (ordFour 13) : ℝ) ≤ (orderWitnessCountFour 13 : ℝ)
```

At `p = 13`: `13 ∈ admissibleFourPrimes 4`, `orderWitnessCountFour 13 ≤ nuFour 4 13 = 1`
(`orderWitnessCountFour_le_nuFour255`, `nuFour_four_thirteen237`) while
`Nat.totient (ordFour 13) = 2` (`totient_ordFour_thirteen237`).

This is a **single-prime** failure.  `OrderWitnessSupplyFour255`
(`Phase255SignedLinearL2.lean:247`) is eventual and is **not** refuted here.
Note the direction: if it held it would prove `m_p ≥ 1` eventually and hence
**refute** `SignedFourTail252 P₀` for every `P₀`; it can never close the
`k = 4` signed wall.  The scout judged it almost surely false under Artin's
conjecture.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase293OrderWitnessThirteen.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19322 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27765 declarations, 0 non-standard; `not_orderWitness_thirteen` depends only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Remaining obligations

`SignedEquidHypFour 4` remains open: the tail route needs an unconditional
order-witness or class-count supply, which the current machinery does not
provide.  Erdős 479 remains OPEN.
