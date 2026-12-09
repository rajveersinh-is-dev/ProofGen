# Phase 47 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation; **5** obstruction; **6** conditional reduction; **7** finite data.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.
> "New" below means: not previously formalized as a named/nested proof in
> this repository (word-boundary checked). Mathematical priority for the
> numerical witnesses themselves is not claimed.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| 51 × `mem_A_<k>_<n>` witnesses | **1** | Kernel-verified new elements of `A k` (47 newly covered `k`, plus new elements for `k = 12, 14, 20`). |
| Structured `ZMod` reduction proof (`2817889 ∈ A (-62)`) | **1** | Reusable pattern for large-exponent pair divisibilities. |

## Research outputs

| Output | Class | Assessment |
|---|---|---|
| S1 direct census (746 hits to NMAX ≥ 20M) | **7** | Complete hit/factorization data for 87 `k`; validation sets recovered. |
| Pair-candidate extraction (138) | **7/3** | Routes most census hits into existing self-log pair theorems. |
| S2 verify-routes audit | — | Not delivered at commit time (pending); not relied on. |

## Outcome

**G1–G4: NOT ACHIEVED.** Phase 47 delivers verified finite witnesses and
a larger census; infinitude for every `k` remains open. The witnesses
extend the seed inventory (useful inputs for adjoin/iteration studies)
but Phase 33 showed iteration does not close from seeds alone.
