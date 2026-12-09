# Phase 47 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.
Phase 47 adds finite witnesses only.

## 2. Exact missing statements (unchanged after Phase 47)

- Any infinitude mechanism: abc (`AbcPow10`), eventual `ω₂ ≥ 1`, HT-AD
  (all equivalent forms), intermediate per-prime UB, `SectorSplitHypFour`,
  PIT (`PrimeIdealTheoremHyp` for all `K`, ζ_K continuation blocked).
- Adjoin-iteration closure from seeds (Phase 33: length-0 chains at the
  12 earlier seeds; the 51 new seeds have not been iteration-audited).

## 3. Formalization backlog from the Phase 47 census

- 98 NEW hits with `n > 3,000,000` remain Python-level (17 semiprime,
  81 multiprime shapes); pair-shaped ones with large `p` need structured
  `ZMod` exponent-reduction proofs (pattern now in `Phase47Seeds`).
- Multiprime shapes (e.g. `(68, 22505775)`, `(98, 19776819)`) have no
  existing pair theorem; CRT-component assembly would be new work.

## 4. Recorded defects / housekeeping

1. Phase 47 to be committed (follow-up to `f4521ba`).
2. S2 verification-route audit (`PHASE47_VERIFY_ROUTES.md`) pending at
   commit time; integrate as follow-up if delivered.
3. S1 census JSON (388 KB) is committed by design (< 1 MB threshold).
4. 30 `exponentiation.threshold` elaborator warnings in the Phase 47
   module build (kernel-checked proofs; not errors).
5. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
