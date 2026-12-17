# Phase 70 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.
> Novelty relative to this repository/Mathlib (local-source
> census + Phase 43 §3.4 transcription).

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `exists_pow_four_eq_sq_iff` | **1** | Fourth-power vs square criterion (new). |
| `finrank_adjoin_radical_pow_four` | **1** | D1 at N=4, values 1/2/4 (new). |
| `exists_sq_algebraMap_*` (3) | **3** | Square-descent packaging (new glue). |
| `finrank_adjoin_pair_sq` | **1** | Prime-2 pairing (new). |
| `exists_pow_four_eq_of_mem_adjoin_sq` | **1** | Descent at 2 via eigenvalues (new; Phase 64 needs no odd hyp). |
| `finrank_adjoin_pair_four` | **1** | Pair-four assembly (new). |
| `not_exists_pow_four_mul_algebraMap_of_not_exists_sq` | **3** | (T-4)(i) boundary (new). |
| `exists_pow_four_algebraMap_four_pow_iff` | **1** | First-factor 4th-power test (new). |
| `finrank_two_step_eq_*` (3) | **1** | s=1 unconditional; s=2 formula; decided corollary (new). |
| `factorization_two_mul_lcm_cases` | **3** | 2-adic case split packaging. |
| `finrank_KMN_eq_twoPart_closed` (+_of_not_exists_sq) | **1** | Full closed form modulo named predicates (headline). |

## Process novelty

The computational explorer's census identified the undecided
regime of §3.4 (5.59% of combos) mid-flight; the prover routed
around it honestly (named `Dep₁` predicate, proved boundary)
instead of forcing a value — the subagent workflow working as
designed.

## Outcome

**G1–G4: NOT ACHIEVED.** Closed form modulo (T-sq)/D4; PIT
remains open. No infinitude claim.
