# Phase 69 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 69)

- G7–G8: 2-part closed form for `d₂` (Phase 43 §3.4 tests,
  `s₂ ∈ {1,2}`): determine exactly when the 2-step degree is
  1, 2, or 4 (bound now: `d₂ ∣ 2^(2s)`), in terms of `4^(l/m)`
  and `k^(l/n)` 2-adic behaviour over Fcyc.
- Closed form: `[K_{m,n}:ℚ] = φ(2l) · oddPart(l) · oddPart(gcd) · d₂`
  (multiply Phase 69 assembly by `finrank_fcyc`; needs G7–G8
  only for the `d₂` factor's evaluation, statement already
  assemblable).
- Non-squarefree `m, n` (prime-power exponents >1): Phase 68/69
  assume squarefree; general case needs q^s steps inside
  Phase 63's decomposition.
- PIT/continuation (Phase 44 roadmap (ii)): quantitative
  ideal-counting error absent from Mathlib. Deepest blocker.

## 3. Recorded defects / housekeeping

1. Phase 69 to be committed (follow-up to stack commit `5ba48ae`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
3. README "556 audited Lean declarations" figure is a stale
   Phase-9-era metric (real count: 988 at Phase 69); left as-is
   per prior-phase convention — fix opportunistically only.
