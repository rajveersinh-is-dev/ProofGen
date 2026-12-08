# Phase 44 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 44)

- `PrimeIdealTheoremHyp K_{m,n}`: ψ_K(x)~x. Blocked (S1): ζ_K Euler
  product (constructible), analytic continuation to Re s≥1 (needs
  quantitative ideal-counting error O(x^θ) — absent from Mathlib, or
  theta functional equation), nonvanishing on Re=1 (3-4-1 given
  continuation), Λ_K + Wiener–Ikehara. Multi-phase project.
- Split-prime isolation: PIT(K) + [IsGalois ℚ K] ⟹ split density
  1/[K:ℚ] (S3: inertiaDeg/ramificationIdx API, fiber bounds,
  ramified⇒p∣discr — scratch pieces compiled, Phase 45).
- Intermediate per-prime UB; abc/ω₂; HT-AD; DivEquidHyp; SharpCompSupply.

## 3. Recorded defects / housekeeping

1. Phase 44 to be committed (follow-up to `db381cd`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
