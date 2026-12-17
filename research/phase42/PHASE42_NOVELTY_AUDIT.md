# Phase 42 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation; **5** obstruction; **6** conditional reduction; **7** finite data.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `card_primeFactors_le_log2` | **1** | ω(N)≤log₂N (no Mathlib lemma; S3-supplied proof adopted). |
| `card_smallOrder_le` | **1** | Bounded-order prime counting by elementary divisor bound. |
| `largeBadSetFour_subset` | **1** | Large bad ⟹ small order (√X/logX scale). |
| `LargeTailHypFour_of_ne` | **1** | **Unconditional discharge** of a Phase 41 hypothesis (k∉{±1}). |
| `SectorUBHypFour'` + derivation | **6** | UB weakened by one input. |

## Research outputs

| Output | Class | Assessment |
|---|---|---|
| S1 tail theory | **5/8** | Elementary bound sufficient; Φ_d unnecessary; k=±1 exceptions exact (falsity at Dickman-sketch level). |
| S2 tail census | **7** | card=0 to 10⁶, ≤3 at 10⁷ (k∉±1); ±1 ratios rising — exceptions sharp. |
| S3 formalization red team | **5** | Counterexamples a=±1 (hypothesis necessity ✓); log-power substitute verified; names table. |

## Outcome

**G1–G4: NOT ACHIEVED.** Phase 42 eliminates LargeTailHypFour as an
open input for all k∉{±1} — the first UB component discharged
unconditionally. SectorUBHypFour' (FinPass + intermediate UB) remains.
