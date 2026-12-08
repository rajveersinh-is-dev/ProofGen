# Phase 35 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `9dc64cb`.
**Mandate:** attack HT-AD's top dyadic block directly: averaged character
sums over admLe primes with d_p=(p−1)/2 (t_p=1 regime) from an explicitly
stated uniform Chebotarev/large-sieve hypothesis, deriving TopBlockHyp.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8348` jobs |
| Axiom audit | exit 0, `615` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-35 baseline was 8346 jobs / 606 declarations; Phase 35 added
9 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase35TopT1.lean`

- `filter_top_eq_t1Four`: top filter = {2·ord=p−1 ∧ X<4·ord} on admLe
  (from `ordFour_eq_half_of_gt`, Phase 34).
- `TopT1CharSumFour/Two`: character sums over t_p=1-filtered top primes
  (base 2 via `X < 4·ordTwo` predicate).
- `TopCharSum*_eq_TopT1`: identities with Phase 34 TopCharSum.
- `UTCHyp1Four/Two`: t_p=1-filtered uniform top Chebotarev hypothesis.
- `UTCHyp*_of_UTCHyp1*`: derivations (filter identity).
- `norm_topMovingSum*_sq_le`: CS bounds `‖top‖² ≤ N_top·Σ_{top}pairs`.
- Complete UTCHyp1 chains both tracks.

## 3. Scope

Touched `Phase35TopT1.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase35/`, indexes. `Statement.lean` untouched.
