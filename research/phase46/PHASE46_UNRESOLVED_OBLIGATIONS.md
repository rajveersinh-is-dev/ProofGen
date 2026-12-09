# Phase 46 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 46)

- Prime-ideal local factor: Σ'_e a(p^e)(p^e)^{-s} = ∏_{𝔭|p}(1-N𝔭^{-s})^{-1}
  (finsupp generating identity) + tprod over fibers ⟹
  ζ_K(s)=∏'_𝔭(1-N𝔭^{-s})^{-1}.
- ζ_K analytic continuation to Re s≥1 + nonvanishing on Re s=1
  (blocked: quantitative ideal-counting error absent from Mathlib —
  Phase 44 S1 roadmap (ii)).
- Λ_K + Wiener–Ikehara ⟹ PIT(K_{m,n}) (Phase 45 isolation then gives
  split densities; Phase 43 FinPass reduction gives SectorSplitHypFour).
- K_{m,n} construction (ℂ-adjoin, S1 scratch-verified route) +
  splitting characterization (relative Kummer–Dedekind lemma,
  conductor finite exceptions) + degree formula (gaps G4–G8).
- Intermediate per-prime UB; abc/ω₂; HT-AD; DivEquidHyp; SharpCompSupply.

## 3. Recorded defects / housekeeping

1. Phase 46 to be committed (follow-up to `0d5a698`); S3 red team pending (provider limit).
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
