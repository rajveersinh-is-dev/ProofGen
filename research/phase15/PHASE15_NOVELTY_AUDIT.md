# Phase 15 — Novelty Audit

Taxonomy: **1** standard/formalization; **2** known solved family; **3**
reformulation/extraction; **4** candidate-new theorem; **5** candidate-new obstruction;
**6** conditional reduction; **7** finite computational witness; **8** refuted claim.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH. "Not found" means not
> found in the local corpus.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `two_pow_sub_dvd_iff_modEq_discreteLog` | **3** | Base-2 analogue of the Phase 12 dictionary; elementary. |
| `admissibleTwoPrimes`, `mem_admissibleTwoPrimes_of_pair`, `gcd_two_discreteLog_orderOf` | **3** | Odd-track analogues of Phase 9/12 facts. |
| `reciprocalTwoPrimeSupply_iff_trackF` | **6** | Exact equivalence (for `k` not a power of two) between a supply statement and `TrackFPairHypothesis`. A dictionary, not existence. |
| `nested_order_adjoin_mem_A`, `nested_two_pow_order_adjoin_mem_A` | **4\*** | Nested-order adjoining criterion; hypotheses only on the new prime's order. Not found in searched sources as a statement; priority unverified. Still needs `r ∣ 2^n − k` supply. |
| `orderOf_two_eq_two_pow_succ_of_dvd_fermat` | **1** | Standard exact order for Fermat prime divisors. |
| `mainTermFour_sub_errFour_le`, `hdPerPrimeBound_all` | **1/3** | Dirichlet-character orthogonality formalized; standard finite character theory. |
| `hdPrimeHalf_reciprocalFourPrimeSupply`, `hdPrimeHalf_solutionSet_infinite` | **6** | Conditional bridge from the analytic hypothesis `HDPrimeHalf` (open) to the master supply/infinitude. |
| `eventually_errSumFour_le_half_of_isLittleO` | **3** | Little-o form implies the half-bound clause. |

## Computational / research outputs

| Output | Class | Assessment |
|---|---|---|
| Coherent-pool extension (`E ≤ 500`) | **7** | No size ≥ 4 on complete `E`; 1,214 unsplit cofactors recorded. Finite negative evidence only. |
| `k = −3` census extension (`p ≤ 250`) | **7** | Sharp counts per prime are 0 or 1; no growth. 7 unsplit primes recorded. |
| `PHASE15_MECHANISM_INNOVATION.md` | **5/6** | Nested tower is the surviving mechanism; several alternatives refuted. |
| `PHASE15_HD_BRIDGE_DESIGN.md` | **6** | Corrected sharp form `HD′½`; flags insufficiency of the Phase 12 statement without `Main → ∞`. |
| `PHASE15_REDTEAM_AUDIT.md` | **8** | 44 items: 34 confirmed, 5 scope errors, 4 unsupported, 1 false reading, 0 circular. |

## Outcome

**G1–G4: NOT ACHIEVED.** No new seed, no new infinite class, no unconditional
named-conjecture equivalence, no disproof. Phase 15 completed the odd dictionary, added a
new nested-step criterion, and formalized the conditional averaged bridge including its
character-orthogonality step.
