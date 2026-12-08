# Phase 21 — Novelty Audit

Taxonomy: **3** reformulation; **5** obstruction; **6** conditional reduction; **8** refuted claim.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `errFour_le_totient_mul_mainTermFour` | **5/8** | Formalized per-prime barrier: err/main ≤ φ−1, sharp at ω=1. Refutes any per-prime route to the half bound. |
| `solutionSet_infinite_of_abcConjecture_..._of_isLittleO_errFour` | **6** | Complete base-4 chain: abc + Σ1/p-divergence + err=o(main) ⟹ infinite (even k). |
| `solutionSet_infinite_of_eventually_omegaTwo_...` | **6** | Base-2 chain with ω₂≥1 explicit (abc insufficient there). |
| `sqrt_mainTermFour_sub_sq_le_errFour` | **5/8** | Formalized Parseval obstruction: err ≥ √(main−main²); literal err½ heuristically false. |
| `solutionSet_infinite_of_tendsto_nuSumFour` (+supply) | **6** | Signed repair: νSum→∞ alone ⟹ infinite, bypassing err clause. |
| `omegaTwo_pos_eventually_neg_two_pow`, `..._two_pow_even` | **6** | Unconditional base-2 ω₂≥1 for Bang classes k=−2^m, k=2^m (m even). |

## Research outputs

| Output | Class | Assessment |
|---|---|---|
| S1 error audit | **5/8** | FALSE-per-prime/averaged-OPEN verdict; Parseval obstruction ω≥(4/5)φ; Errδ weakening suffices logically; full Mathlib gap list. |
| S2 base-2 routes | **6/8** | Bang classes PROVED (formalized); m odd REFUTED for Bang-only (Stewart F8 needed); general OPEN. |
| S3 equidistribution audit + proxy | **7/5** | Chebotarev/GRH/BV absent; proxy ratios (dev 0.42–1.61, L² 5.8–8.3); GRH ⇏ err½; signed repair proposed (formalized). |

## Outcome

**G1–G4: NOT ACHIEVED.** Phase 21 closes the conditional architecture
(three named inputs per track, one theorem each) and permanently rules out
per-prime error bounds and primorial base-2 ports. Phases 10–20 committed
(`eef260a`); large regenerable JSON excluded.
