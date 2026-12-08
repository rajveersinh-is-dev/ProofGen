# Phase 16 — Novelty Audit

Taxonomy: **1** standard/formalization; **2** known solved family; **3**
reformulation/extraction; **4** candidate-new theorem; **5** candidate-new obstruction;
**6** conditional reduction; **7** finite computational witness; **8** refuted claim.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH. "Not found" means not
> found in the local corpus.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `admissibleTwoPrimes_infinite`, `..._iff` | **4\*** | Base-2 Dirichlet infinitude, ported from Phase 9. The statement is the exact analogue; the proof adaptation (tight `a+1 ≤ q` step) is new work, priority unverified. |
| `exists_discreteLog_two_of_orderOf_dvd` | **3** | Cyclic-group existence ported from the base-4 proof. |
| `mainTermTwo_sub_errTwo_le`, `hdPerPrimeBoundTwo_all` | **1/3** | Orthogonality formalized for base 2; standard finite character theory. |
| `hdPrimeHalfTwo_reciprocalTwoPrimeSupply`, `hdPrimeHalfTwo_solutionSet_infinite` | **6** | Conditional bridge; `HDPrimeHalfTwo` is open. |
| `eventually_errSumTwo_le_half_of_isLittleO` | **3** | Little-o ⇒ half-bound, base-2 form. |

## Computational / research outputs

| Output | Class | Assessment |
|---|---|---|
| Nested-tower search (`E ≤ 500` via Fermat levels) | **7** | Max strict depth 1; no length ≥ 3 chain; 477 gcd records. Finite negative evidence; 1,214 unsplit cofactors in the coherent extension are a separate track. |
| HD′ divergence data (`X ≤ 200000`) | **7** | Rigorous lower bound for Main grows log-log-like; `ω(p) ≥ 1` for all admissible `p ≤ 200000` except `k=10,p=3` (finite range). Heuristic support for `HDPrimeHalfTwo` divergence only. |
| `PHASE16_BASE2_INFINITUDE_DESIGN.md` | **3** | Adaptation map; correctly scoped (auxiliary prime ≠ supply partner). |
| `PHASE16_REDTEAM_EARLY_AUDIT.md` | **8** | 51 rows: 39 confirmed, 2 scope errors, 3 unsupported, 7 false readings, 0 circular. Top finding (auxiliary prime) repaired by docstring warning. |

## Outcome

**G1–G4: NOT ACHIEVED.** No new seed, no new infinite class, no unconditional
named-conjecture equivalence, no disproof. Phase 16's contribution is completion: both
tracks now have exact dictionaries, unconditional admissible infinitude, and a conditional
averaged bridge reduced to the single analytic hypothesis `HDPrimeHalf`/`HDPrimeHalfTwo`.
