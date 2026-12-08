# Phase 42 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 42)

- `SectorUBHypFour' k` (k∉{±1}): FinPass main term (finite-field
  Chebotarev — unconditional theorem, absent from Mathlib) + per-prime
  intermediate UB `BadFour ≪ π(X)/ℓ²` (averaged Chebotarev, GRH-strength).
  ⟹ SectorDensityHypFour ⟹ Σ_{P_k}1/p→∞ (proved chain, large tail now
  discharged unconditionally for k∉{±1}).
- HD′ track (per track): abc/ω₂, HT-AD equivalents.
- Composite/divisor tracks: SharpCompSupplyHypFour, DivEquidHypFour.

## 3. Recorded defects / housekeeping

1. Phase 42 to be committed (follow-up to `e51ec6e`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
3. Deprecated `Finset.prod_le_prod'` alias used in Phase42 (warning only).
