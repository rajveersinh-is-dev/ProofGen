# Phase 71 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.
> Scout-verified absence in Mathlib: ℚ(√p)⊆ℚ(ζ_p) results,
> quadratic-subfield classification of ℚ(ζ_N), (T-sq) criterion,
> conductor(quad char)=|disc|, Kronecker–Weber — all built here
> from Gauss sums, QuadraticAlgebra discriminants, ramification.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `sqfNat`/`sqfInt`/`quadDisc` API (defs + ~25 lemmas) | **1** | Squarefree kernel + fundamental discriminant (new). |
| `exists_sq_eq_chi4_mul_prime_mem_cycloAdj` | **1** | Gauss-sum √p* ∈ ℚ(ζ_p) (new; Mathlib absent). |
| `discr_adjoin_sqrt` | **3** | ℚ(√d) discriminant formula assembled from QuadraticAlgebra (new packaging). |
| `exists_sq_mem_cycloAdj_iff` | **1** | (T-sq) over ℂ⟮ζ⟯ (new). |
| `exists_sq_fcyc_iff_*_uncond` | **1** | (T-sq) over Fcyc, unconditional (headline criterion). |
| `twoPartSqNecessity_proved` | **1** | D4 by ζ_{4m} descent (new; Phase 46 §4.6 hard case). |
| `exists_sq_neg_one/two/neg_two_fcyc_iff` (+not_exists) | **1** | ±1, ±2 tests decided (new). |
| `dep1_iff_exists_sq_sqrt_or_neg`, `undecided_regime_dep1` | **1** | Dep₁ reduction to √√k membership (new). |
| `finrank_KMN_eq_arith_uncond` | **1** | Arithmetic closed form (headline). |

## Process novelty

Two prover sessions died (harness `tool_choice` error); work
recovered from on-disk drafts by lead compile-checks + a fresh
finisher session. The D4 descent (`ℚ(ζ_{4m}) = ℚ(ζ_m)(i)`)
closed what Phase 46 flagged as the hardest sublemma.

## Outcome

**G1–G4: NOT ACHIEVED.** (T-sq) discharged; `Dep₁` quartic test
+ PIT remain open. No infinitude claim.
