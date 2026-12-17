# Phase 26 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation; **5** obstruction; **7** finite data.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `parseval_sum_norm_sq_*` | **1** | Identity extracted from Phase 21 bulk proof. |
| `sum_norm_sq_erase_*` | **1** | Erased form φ·pairs−ω². |
| `pairsCard*`, `OffDiag*`, `LSQHyp*` | **3** | Precise second-moment hypothesis named. |
| `norm_sum_sq_le_card_mul_sum_norm_sq` | **1** | Generic complex CS (re/im split via Chebyshev). |
| `defectSq*_term_le`, `defectSq*_le` | **5** | Corrected (φ−1) bound ≤ pairs; false sharper forms documented. |
| `norm_AvgCharSum*_sq_le` | **5** | CS barrier ‖ΣD‖²≤N·PairsSum — √N loss formalized. |

## Research outputs

| Output | Class | Assessment |
|---|---|---|
| S1 LSQ design | **5/8** | LSQ plausibly TRUE (Poisson (ω−1)/φ→0); insufficiency countermodels CM1/CM2/CM4 checked at triple level; prompt's constant-δ model invalid, corrected. |
| S2 offdiag computation | **7** | OffDiag_Q/Main_Q declining (0.19/0/0 @10⁶); one collision total; bias decomposition exact; ratio not rigorous either direction. |
| S3 LSQ red team | **5/8** | Parseval CONFIRMED; W/W̄ conflation fatal gap identified in naive plan; CS √N real; no natural second moment implies HT-AD. |

## Outcome

**G1–G4: NOT ACHIEVED.** Phase 26 closes the large-sieve-strength route
honestly: LSQHyp formalized, plausibly true, and proved insufficient —
the remaining input is first-moment cancellation (HT-AD equivalents).
