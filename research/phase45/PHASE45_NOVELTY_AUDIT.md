# Phase 45 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation; **5** obstruction; **6** conditional reduction; **7** finite data.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `splitCompletely`, `splitPrimesLe`, `thetaSplitK` | **3** | Membership-form complete splitting; θ_split. |
| `sum_ef_eq_finrank`, `card_fiber_*` | **1** | Fiber cardinalities via Σef=finrank (Galois-free ≤, split =). |
| `psiFiber_eq_of_split`, `splitError_*`, `psiFiber_eq_zero_of_nonsplit` | **1/6** | Per-fiber Ψ analysis; Galois uniformity essential at nonsplit vanishing. |
| `psiK_decomp_bound`, `thetaSplit_div_tendsto_of_PIT` | **6** | |ψ_K−nθ_split|≪√x log x; θ_split~x/n from PIT. |
| `tendsto_split_density` | **6** | PIT+Galois ⟹ π_split/π→1/[K:ℚ]. |

## Research outputs

| Output | Class | Assessment |
|---|---|---|
| S1 isolation theory | **5/8** | Decomposition verified; Galois essential exactly at f-uniformity; instance chain compiled. |
| S2 isolation numerics | **7** | E/(√x log x)≤0.42 decreasing; densities within 0.5% of targets (cyclotomic). |

## Outcome

**G1–G4: NOT ACHIEVED.** Phase 45 completes split-prime isolation
conditional on PIT — the isolation step is proved in Lean. PIT(K_{m,n})
itself remains open (ζ_K continuation, Phase 44 S1 roadmap).
