# Phase 69 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.
> Novelty is relative to this repository/Mathlib (local-source
> scout pass over `.lake/packages/mathlib` + ProofGen phases).

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `finrank_adjoin_radical_dvd` | **1** | Generalized sInf∣N order lemma (new). |
| `exists_sum_mul_eq_gcd` | **3** | Finset Bézout packaging of `Nat.gcdA/gcdB` (new glue). |
| `prod_odd_primeFactors_erase_two_eq` | **1** | Odd-product arithmetic identity (new). |
| `gcd_two_mul_lcm_exponents_eq_one` | **1** | Bézout exponent gcd = 1 (new). |
| `finrank_two_step_dvd_pow_two` | **1** | d₂∣2^(2s) bound (new). |
| `adjoin_fcyc_alphaK_betaK_eq_top` | **3** | Generation transport packaging (new glue). |
| `finrank_fcyc_KMN_eq_d2_mul_odd_prod` | **1** | Odd product assembly (headline). |

## Process novelty

First phase executed under the OpenCode math-research stack:
parallel subagents (lean-prover / mathlib-scout /
computational-explorer) with disjoint scopes; the scout's
verified signatures (e.g. absence of `Finset.gcd_eq_one_iff`,
no `alphaK_ne_zero` lemma) were forwarded mid-flight.

## Outcome

**G1–G4: NOT ACHIEVED.** Odd assembly discharged; 2-part closed
form, full closed form, PIT remain open. No infinitude claim.
