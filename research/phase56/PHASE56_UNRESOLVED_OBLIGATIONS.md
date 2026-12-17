# Phase 56 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 56)

- Splitting assembly: two applications of Lemma R (steps for `a=4`,
  `N=2m` and `a=k`, `N=2n`) + tower multiplicativity of `e`/`f` +
  cyclotomic inputs (Phase 46 audit §3.2–3.3) ⇒
  `splitCompletely (KMN m n k) p ↔ Level_{m,n,k}(p)` outside enlarged
  finite exceptions (conductor norms via Lemma C1, §3.6).
- Degree closed form `[K_{m,n}:ℚ] = φ(2l)·l_odd·gcd_odd·d_2`
  (audit gaps G4–G8; only the tower factorization is proved).
- `ζ_K` continuation/nonvanishing/PIT (Phase 44 roadmap (ii)).
- Intermediates: abc (`AbcPow10`), eventual `ω₂ ≥ 1`, HT-AD.

## 3. Recorded defects / housekeeping

1. Phase 56 to be committed (follow-up to `0a7bfaa`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
