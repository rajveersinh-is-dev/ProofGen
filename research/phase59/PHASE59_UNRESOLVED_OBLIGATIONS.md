# Phase 59 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 59)

- Assembly: `splitCompletely (KMN m n k) p ↔ Level_{m,n,k}(p)`
  outside finite exceptions, from Lemma R ×2 + cyclotomic step +
  tower packaging + conductor bounds (Phases 55–59 inputs ready).
  Needs: `splitCompletely` interface (`Ideal.SplitCompletely` in
  repo Phase 43/45 form), level-condition bridging in `ℤ/p`
  (Phase 55 criterion), discriminant control for total `e=1`
  reverse direction (audit §3.3).
- Degree closed form (audit gaps G4–G8).
- `ζ_K` continuation/nonvanishing/PIT (Phase 44 roadmap (ii)).
- Intermediates: abc (`AbcPow10`), eventual `ω₂ ≥ 1`, HT-AD.

## 3. Recorded defects / housekeeping

1. Phase 59 to be committed (follow-up to `82374cf`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
