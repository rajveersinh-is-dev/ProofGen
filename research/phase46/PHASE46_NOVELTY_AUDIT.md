# Phase 46 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation; **5** obstruction; **6** conditional reduction; **7** finite data.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `idealCount`, `dedekindZeta_eq_tsum` | **3** | Ideal-count Dirichlet series in tsum form. |
| `idealCount_mul` | **1** | Multiplicativity via unique-factorization Equiv. |
| `summable_norm_idealCount_term` | **1/6** | Re s>1 summability by partial summation (Mathlib ideal counting). |
| `dedekindZeta_eq_eulerProduct` | **1** | Rational Euler product via Mathlib EulerProduct API. |

## Research outputs

| Output | Class | Assessment |
|---|---|---|
| S1 K_{m,n} audit | **5/8** | ℂ-adjoin construction scratch-verified; Galois via normality; splitting characterization feasible ≤1 phase (one new relative Kummer–Dedekind lemma); conductor exceptions enlarge finite set; degree formula gaps G4–G8. |
| S2 Euler numerics | **7** | Local factor identity + multiplicativity verified (ℚ(i), ℚ(√−3), 181 prime powers exact). |
| S3 red team | — | Did not complete (provider usage limit); lead-only formalization. |

## Outcome

**G1–G4: NOT ACHIEVED.** Phase 46 proves the rational Euler product
for ζ_K in Lean; prime-ideal local factors, continuation, PIT, and
K_{m,n} construction remain open (roadmap itemized).
