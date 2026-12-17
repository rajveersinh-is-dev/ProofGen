# Phase 47 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.
Phase 47 adds finite witnesses only.

## 2. Exact missing statements (unchanged after Phase 47)

- Any infinitude mechanism: abc (`AbcPow10`), eventual `ω₂ ≥ 1`, HT-AD
  (all equivalent forms), intermediate per-prime UB, `SectorSplitHypFour`,
  PIT (`PrimeIdealTheoremHyp` for all `K`, ζ_K continuation blocked).
- Adjoin-iteration closure from seeds (Phase 33: length-0 chains at the
  12 earlier seeds; the 89 new seeds have not been iteration-audited).

## 3. Formalization backlog from the Phase 47 census

- Of the 98 NEW hits with `n > 3,000,000`, 38 (those `≤ 6,611,474`) are
  now formalized in `Phase47LargeSeeds`; the remaining 60 (`n > 6,611,474`)
  stay Python-level: pair-shaped ones need structured `ZMod`
  exponent-reduction proofs (pattern in `Phase47Seeds`), and the direct
  route hits a hard kernel numeral-size ceiling somewhere in
  `(6,611,474, 174,934,013)` (S2 §2.0).
- Multiprime shapes above the direct ceiling (e.g. `(68, 22505775)`,
  `(98, 19776819)`) have no existing pair theorem; CRT-component
  assembly (`Nat.Coprime.mul_dvd`, S2 §4) would be new work.

## 4. Recorded defects / housekeeping

1. Phase 47 committed at `6f20bd4`; S2-integrated follow-up (38 large
   witnesses) committed on top.
2. S2 verification-route audit (`PHASE47_VERIFY_ROUTES.md`) delivered
   and integrated (direct-route ceiling bracket
   `(6,611,474, 174,934,013)` untested inside).
3. S1 census JSON (388 KB) is committed by design (< 1 MB threshold).
4. 30 `exponentiation.threshold` elaborator warnings in the Phase 47
   module build (kernel-checked proofs; not errors).
5. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
