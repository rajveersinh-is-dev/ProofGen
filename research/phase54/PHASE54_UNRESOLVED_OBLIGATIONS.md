# Phase 54 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 54)

- Splitting characterization: relative Kummer–Dedekind Lemma R
  (Phase 46 audit §3.5, est. 250–400 lines) + conductor Lemma C1
  (§3.6) ⇒ `splitCompletely (KMN m n k) p ↔ Level_{m,n,k}(p)`
  outside an enlarged finite exception set.
- Degree closed form `[K_{m,n}:ℚ] = φ(2l)·l_odd·gcd_odd·d_2`
  (audit gaps G4–G8; only the tower factorization is proved).
- `ζ_K` continuation/nonvanishing/PIT (Phase 44 roadmap (ii)).
- Intermediates: abc (`AbcPow10`), eventual `ω₂ ≥ 1`, HT-AD.

## 3. Recorded defects / housekeeping

1. Phase 54 to be committed (follow-up to `f662806`).
2. `phase53_verify_suite.py` exact-count check relaxed `==21` → `>=21`
   (Phase 54 appended to the same Lean file).
3. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
