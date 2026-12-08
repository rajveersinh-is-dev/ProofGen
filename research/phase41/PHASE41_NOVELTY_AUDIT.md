# Phase 41 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation; **5** obstruction; **6** conditional reduction; **7** finite data.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `moebius_indicator_eq`, `sectorCard_eq_moebius` | **1** | Unconditional double-Möbius expansion of sector count. |
| `levelCountFour`, `bad4SetFour`/`badkSetFour`, `finPassFour` | **3** | Elementary level/bad/finite-pass definitions (no Galois fields). |
| `mem_finPassFour_cases`, `finPass_card_le` | **1/6** | FinPass ⊇ sector decomposition, union bound. |
| `sum_inv_sq_le` | **1** | Σ_{ℓ>y₀}1/ℓ² ≤ 1/y₀ telescoping. |
| `SectorUBHypFour` + derivation | **6** | UB package ⟹ sector density ⟹ Σ1/p→∞. |

## Research outputs

| Output | Class | Assessment |
|---|---|---|
| S1 UB theory | **5/8** | TailAbs route refuted (multiplicity countermodel); corrected FinPass route; weighted-UB alternative; FinMain unconditional mod Chebotarev. |
| S2 boundary update | **5** | Routes 17–26 + 13-hypothesis strength table appended to Phase 30 map. |
| S3 Möbius red team | **5** | PASS: identity section independently scratch-compiled end-to-end (Fix A `Icc 3 X` mandatory — range version counts p=2, disproved at k=1,X=3); correct names `ArithmeticFunction.moebius`, `abs_moebius_le_one`; no Mathlib Σμ lemma (derived here). |

## Outcome

**G1–G4: NOT ACHIEVED.** Phase 41 proves the Möbius identity and the
FinPass derivation in Lean; UB remains open at averaged-Chebotarev
strength, with the previously-planned TailAbs target refuted.
