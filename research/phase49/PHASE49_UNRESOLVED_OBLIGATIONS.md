# Phase 49 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (unchanged after Phase 49)

- Any infinitude mechanism: abc (`AbcPow10`), eventual `ω₂ ≥ 1`, HT-AD,
  intermediate per-prime UB, `SectorSplitHypFour`, PIT, `H_adjoin`
  (now numerically tested to prime bound `10⁸` at all Phase 48 stop
  points: continuation exists at only 3 of 94).

## 3. Recorded defects / housekeeping

1. Phase 49 to be committed (follow-up to `5915e6f`).
2. Composite cofactors of `2^n − k` at 24 small stop points remain
   unfactored (all prime factors `>10⁸`; sizes 146–9528 bits).
   ECM/Pollard on the smaller cofactors (146–600 bits) is the concrete
   next test if adjoin continuation is pursued; a qualifying factor
   `>10⁸` there is not excluded.
3. First extraction run died with `MemoryError` after 20/28 points;
   rerun with precomputed block products completed the rest (logs
   archived in `research/phase49/computational/`).
4. Lean pitfalls recorded: `norm_num` primality fails at `27196313`;
   primality by kernel `decide` OOMs; `exponentiation.threshold`
   at `10^29` causes kernel `Nat.pow` panic. Avoided via
   `adjoin_coprime_of_dvd` (no primality hypothesis).
5. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
