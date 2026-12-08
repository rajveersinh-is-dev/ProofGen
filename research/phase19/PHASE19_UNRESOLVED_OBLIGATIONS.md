# Phase 19 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`; equivalently the master
supply. **Status: OPEN.** No `k` solved; G1–G4 not achieved.

## 2. Exact missing statements (after Phase 19)

1. **Master supply** for any fixed `k` (both tracks).
2. **Eventual non-smoothness, unconditional**: now proved *conditional on
   `AbcPow10`* (`omegaFour_pos_eventually_of_abcPow10`, base 4, admissible `p`).
   Open unconditionally; the base-2 analogue `omegaTwo` version was not
   formalized in Phase 19 (paper proof in S3 covers the idea; the Lean port
   is the analogous ~200-line exercise, not done).
3. **rpow bridge**: full abc (`AbcConjecture`, ∀ε>0 rpow form) ⇒ `AbcPow10`
   is paper-proved (S3) but **not formalized** in Lean. Until then the
   formalized implication starts from `AbcPow10`, not from abc itself.
4. **Reciprocal-totient divergence** `Σ 1/φ(d_p) = ∞` (both tracks): finite
   log-log-like evidence to `X = 10^6`; no proof.
5. **Error clause** of `HDPrimeHalf`/`HDPrimeHalfTwo`: untouched analytically.
   Note (S5): abc does **not** supply this or item 4; the chain
   `abc ⇒ HDPrimeHalf` would be a scope error.
6. **Nested tower gcd supply** (max depth 1 in searches).

## 3. Recorded defects / housekeeping

1. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
2. Phases 10–19 remain uncommitted on `erdos-479-phase9`.
3. The Phase 19 main theorem's docstring was written before the final
   sign-case code settled; the *proved statement* is authoritative
   (all `k ≠ 0`, admissible `p`).
