# Phase 72 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.
> Scout-verified: no quartic reciprocity/biquadratic results in
> Mathlib; none needed — Galois obstruction argument used instead.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `exists_gal_neg_of_sq_eq_mem_cycloAdj` | **1** | Galois negation of √d in cyclotomic adjoin (new). |
| `linearIndependent_one_I_s_Is`, `four_le_finrank_adjoin_I_s` | **1** | ℚ(i,√d) degree bound (new). |
| `false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one` | **1** | Quartic obstruction for d∉{±1} (new). |
| `exists_sq_sqrt_or_neg_cycloAdj_iff` | **1** | ℂ quartic criterion (new). |
| `dep1_iff_dep1Arith_undecided` | **3** | Dep₁ ↔ arithmetic predicate (new packaging). |
| `finrank_KMN_eq_arith_dep1Arith_uncond` | **1** | Single-valued d₂ headline (new). |
| `dep1Arith_iff_of_sqfInt_eq_one/_neg_one` | **3** | ±1 unfoldings to (T-sq) (new glue). |
| ℚ(i) representation helpers (4) | **3** | `quadI` membership characterisation (new glue). |

## Outcome

**G1–G4: NOT ACHIEVED.** Degree formula complete (squarefree,
`hr`); conditional infinitude under PIT + PIT itself remain
open. No infinitude claim.
