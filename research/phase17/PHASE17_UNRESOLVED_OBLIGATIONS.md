# Phase 17 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`; equivalently the master supply.
**Status: OPEN.** No `k` solved; G1–G4 not achieved.

## 2. Exact missing statements (after Phase 17)

1. **Master supply** for any fixed `k` (both tracks).
2. **`HDPrimeHalf` / `HDPrimeHalfTwo`**: divergence + eventual half-bound. Phase 17 adds:
   bounded hits + half-error ⟹ bounded main (`bounded_main*_of_bounded_hits`), so
   divergence is necessary. The remaining content is exactly: (a) `Main → ∞`, which by the
   smoothness reformulation needs `ω(p) ≥ 1` often enough plus `Σ 1/φ(d_p) = ∞` over those
   `p`; (b) the equidistribution error clause.
3. **Eventual non-smoothness**: `ω(p) = 0` (i.e. `4^p − k` `p`-smooth) occurs in data only
   at (`k=10,p=3`) for `p ≤ 500000` (72,002 admissible primes). No proof that it is
   eventually absent; S5 proved the primitive-divisor route cannot supply it
   unconditionally.
4. **Nested tower gcd supply** (Phase 15 criterion; max depth 1 in searches).
5. **Odd-square transfer** for `k = c²`, `c` odd.

## 3. Recorded defects / housekeeping

1. Phase 13 census prose and Phase 14 coherent-pool prose qualifications (S5, Phase 16)
   remain as documented limitations.
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
3. Phases 10–17 remain uncommitted on `erdos-479-phase9`.
4. HD′ divergence extension track (S2) was still running at final-report time; its JSON
   and report are integrated when it lands.
