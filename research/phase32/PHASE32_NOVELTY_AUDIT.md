# Phase 32 — Novelty Audit

Taxonomy: **1** formalization; **5** obstruction; **6** conditional reduction; **7** finite data.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `smallMovingSum*`/`topMovingSum*` + identities | **1** | Moving-threshold split formalized. |
| `smallMovingSum*_sq_le` | **5** | CS bound with exact constants (card × pairs). |
| `SmallMovingBoundHyp*` | **5** | CS-route requirement named; heuristic-false by ~10⁶ factor (S3). |
| `smallMovingSum*_isLittleO_of_bound` | **6** | Sqrt transfer (sufficient, not necessary). |
| `TopBlockHyp*`, `HTAD*_of_top_small`, chains | **6** | Top-block regime isolated; complete chains. |

## Research outputs

| Output | Class | Assessment |
|---|---|---|
| S1 top-block audit | **5** | t_p∈{1,2} regime = singleton fibres; no averaging available (pending integration). |
| S2 top-block computation | **7** | Truncated TopSum trends (pending integration). |
| S3 split red team | **5/8** | Pieces scratch-confirmed; CSH heuristic-false verified (3.1×10⁶ ratio); logic relations corrected ((B∧Tp)⟺(A∧B)⟺(A∧Tp)). |

## Outcome

**G1–G4: NOT ACHIEVED.** Phase 32 formalizes the moving split with
CS-optimal bounds and proves (at audit+theorem level) that the CS route
to the small part is dead by six orders of magnitude.
