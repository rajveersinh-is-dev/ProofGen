# Phase 61 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.
> Novelty is relative to this repository/Mathlib (Mathlib's Kummer
> file is single-generator irreducible-only; D1 handles the
> reducible case via minpoly roots).

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `exists_algebraMap_eq_pow_of_exists_pow` | **1** | Root-of-unity adjustment identification (new). |
| `exists_algebraMap_eq_pow_minpoly` | **1** | `α^d ∈ F` via split-minpoly coefficients (new). |
| `finrank_adjoin_radical` (D1) | **1** | Degree = Kummer order (headline, G4). |

## Outcome

**G1–G4: NOT ACHIEVED.** G4 discharged; G5–G8, PIT remain open.
No infinitude claim.
