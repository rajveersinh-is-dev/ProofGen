# Phase 53 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 53)

- `ζ_K` analytic continuation to `Re s ≥ 1` + nonvanishing on
  `Re s = 1` (Phase 44 roadmap (ii): quantitative ideal-counting
  error term absent from Mathlib — the hard analytic input).
- `Λ_K` + Wiener–Ikehara ⟹ `PrimeIdealTheoremHyp` for `K_{m,n}`,
  then Phase 43 `SectorSplitHypFour` discharge and Phase 45 isolation.
- `K_{m,n}` construction (Phase 46 S1 audit: ℂ-adjoin route; one new
  relative Kummer–Dedekind lemma) + degree formula gaps G4–G8.
- Intermediates: abc (`AbcPow10`), eventual `ω₂ ≥ 1`, HT-AD,
  intermediate per-prime UB.

## 3. Recorded defects / housekeeping

1. Phase 53 to be committed (follow-up to `db3440f`).
2. `localFactor_eq`/`dedekindZeta_eq_eulerProduct_primeIdeals`
   require `1 < s.re` (the proved domain); continuation to the
   `Re s ≥ 1` boundary is *not* addressed.
3. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
