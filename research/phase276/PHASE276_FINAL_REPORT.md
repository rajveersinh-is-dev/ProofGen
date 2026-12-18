# Phase 276 — Final Report

**Module:** [`Phase276SmallOrderCount.lean`](../../ProofGen/Erdos479/Phase276SmallOrderCount.lean)
**Plan:** move M3.1 of `research/wave21/SIGNED_BUDGET_NEXT.md` §M3.

## What was done

Proved the small-order count exactly as planned, with no statement change:

```lean
theorem card_filter_totient_ordFour_le254 (X Y : ℕ) :
    ((admLeFour (4 : ℤ) X).filter (fun p => Nat.totient (ordFour p) ≤ Y)).card ≤ 6 * Y ^ 3
```

For an admissible `p` in the filter, `d = ordFour p` satisfies `d > 0` and
`φ(d) ≤ Y`, so `d ≤ 2 φ(d)^2 ≤ 2 Y^2` (`le_two_mul_totient_sq`).  The filtered
set is contained in the disjoint union, over `d ≤ 2Y²` with `φ(d) ≤ Y`, of the
exact-order fibres `{p ≤ X : p prime, ord_p(4) = d}`, each of size `≤ 3 φ(d)`
(`card_filter_orderOf_eq_four_le`); summing gives `≤ 3Y · 2Y² = 6Y³`.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase276SmallOrderCount.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19294 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27736 declarations, 0 non-standard (only `propext`, `Classical.choice`, `Quot.sound`).
- Marker scan on the file: 0 hits.

## Remaining obligations

M3.2–M3.3 (the `AvgOmega` density consequences) and the `[NO-GO]` for the
mass budget remain as recorded: density zero is not mass zero, so
`BadSetPointwise257` stays open.  Erdős 479 remains OPEN.
