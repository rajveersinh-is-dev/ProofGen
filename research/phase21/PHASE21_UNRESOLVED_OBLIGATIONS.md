# Phase 21 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 21)

The complete chains reduce everything to, per track:

1. **abc** (`AbcConjecture`) — base 4 only; major open problem.
2. **Reciprocal-prime divergence** `Σ_{p∈P_k} 1/p = ∞` — Chebotarev-strength.
3. **Signed equidistribution** `νSum → ∞` (the replacement for the
   heuristically false `err ≤ main/2`; Parseval bound formalized) —
   Chebotarev-strength in varying moduli; GRH insufficient/wrong shape.
4. **Base 2 only:** eventual `ω₂ ≥ 1` for general k by some
   non-primorial argument (abc route proved impossible; Bang classes
   k=−2^m, k=2^m even now unconditional in Lean; m odd needs Stewart F8).
5. **Master supply / nested tower gcd** — subsumed by the chains above.

## 3. Recorded defects / housekeeping

1. Commit `eef260a` (branch `erdos-479-phase9`) contains Phases 9–20 plus
   Phase 21 Lean/reports-partial; >1MB regenerable JSONs remain untracked
   on disk by design (scripts included). Untracked Conjecture 84 files
   (`Conjecture84Rad4Ecc4Part1.lean`, `Conjecture84Rad5Ecc6.lean`) untouched.
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
3. Phase 21 completion (Parseval, signed repair, Bang classes, S1–S3
   reports) committed in follow-up to `eef260a`. Note corrected status:
   `HDPrimeHalf` clause (ii) as stated in Phase 15 is heuristically false;
   the signed νSum clause is the operative replacement.
