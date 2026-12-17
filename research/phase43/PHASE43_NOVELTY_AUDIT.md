# Phase 43 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation; **5** obstruction; **6** conditional reduction; **7** finite data.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `radCondEquiv`, `prod_one_sub_eq_sum_powerset` | **1** | Radical/Bad equivalence; powerset expansion. |
| `finPassCard_eq_sum_split` | **1** | Exact finite FinPass identity (no tail). |
| `SectorSplitHypFour` | **3** | Complete-splitting densities + uniform δ positivity. |
| `finPass_lower_bound_of_SectorSplitHypFour` | **6** | Split densities ⟹ FinPass density (finite ε-management). |
| `SectorDensityHypFour_of_SectorChebUBHypFour` | **6** | Split+UB ⟹ sector density (Phase 42 tail). |

## Research outputs

| Output | Class | Assessment |
|---|---|---|
| S1 split theory | **5/8** | Identity proved; degree formula [K:Q]; δ(y₀) explicit, uniform positivity; K nonabelian correction; Dedekind-zeta route scoped (Mathlib gaps itemized). |
| S2 split census | **7** | Identity exact 100/100; empirical c_{m,n}, δ(y₀)↓δ_{k,2}. |
| S3 formalization red team | **5** | PASS (all identities + derivation scratch-compiled exit 0); flag adopted: 0≤c_{m,n} (strict falsified at k=0, unused). |

## Outcome

**G1–G4: NOT ACHIEVED.** Phase 43 eliminates FinPassHyp as a separate
input (replaced by split densities) with exact finite identity; split
densities remain open (identity-class Frobenius density, Mathlib-absent
ζ_K infrastructure).
