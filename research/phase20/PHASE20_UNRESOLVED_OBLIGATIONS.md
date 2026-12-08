# Phase 20 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 20)

1. **Master supply** for any fixed `k` (both tracks).
2. **abc / `AbcPow10`** — now the *only* hypothesis between the named
   conjecture and eventual base-4 non-smoothness
   (`omegaFour_pos_eventually_of_abcConjecture`). Unproved (major open problem).
3. **Base-2 non-smoothness**: abc + primorials provably insufficient
   (`no_primorial_constant_for_base_two`). Needs a new idea (e.g. order-based
   large-prime-divisor argument) or a stronger-than-abc hypothesis.
4. **Reciprocal-prime divergence** `Σ_{p∈P_k} 1/p = ∞` (either track):
   reduced to this in Phase 20; proof needs positive Dirichlet density of
   `P_k` (Chebotarev for Kummer extensions — not in Mathlib). Finite data:
   slopes 0.19–0.40 vs log log X to `X = 10^6`.
5. **Error clauses** of `HDPrimeHalf`/`HDPrimeHalfTwo`: untouched.
6. **Nested tower gcd supply**.

## 3. Recorded defects / housekeeping

1. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
2. Phases 10–20 remain uncommitted on `erdos-479-phase9`.
3. S3 left scratch helper files (`_ap_detail.py` etc.) in
   `research/phase20/computational/`; harmless, flagged here.
