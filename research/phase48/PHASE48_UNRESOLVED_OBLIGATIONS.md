# Phase 48 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.
Phase 48 tested iteration mechanisms and found none unconditional.

## 2. Exact missing statements (unchanged after Phase 48)

- Any infinitude mechanism: abc (`AbcPow10`), eventual `ω₂ ≥ 1`, HT-AD,
  intermediate per-prime UB, `SectorSplitHypFour`, PIT, `H_adjoin`
  (adjoin-prime existence at every seed — now tested numerically:
  step-1 exists at 137 seed instances with `p ≤ 1.1×10^6`, chains stop
  ≤3 steps within that bound).

## 3. Recorded defects / housekeeping

1. Phase 48 to be committed (follow-up to `4265b10`).
2. Adjoin stop points: existence of adjoin primes `> 1.1×10^6` not
   excluded — requires factoring `2^n − k` at stop points (ECM;
   feasible only for the smaller stop points, e.g. `n = 9570`).
3. Prime-power exclusion (`k = ±1` only) is a recorded `Z_p`-limit
   argument, not formalized in Lean.
4. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
