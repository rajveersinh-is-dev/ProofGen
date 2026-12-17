# Phase 43 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `8916755`.
**Mandate:** formalize finite-field Chebotarev main term for FinPass
density (complete-splitting densities in fixed fields K_{m,n}),
eliminating the second SectorUBHypFour' input.

Outcome: the FinPassHyp input is reduced in Lean to ONE clean
hypothesis — `SectorSplitHypFour` (complete-splitting densities
c_{m,n}=1/[K_{m,n}:Q] uniform + δ(y₁)≥δ>0 uniform) — with the finite
inclusion–exclusion identity proved unconditionally. Split densities
themselves remain open: identity-class Frobenius density for fixed
fields K_{m,n} (Dedekind-zeta route; Mathlib lacks ζ_K continuation/
nonvanishing and the prime ideal theorem). The reduction is exact and
the hypothesis is now minimal.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8364` jobs |
| Axiom audit | exit 0, `651` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-43 baseline was 8362 jobs / 647 declarations; Phase 43 added
4 audited theorems (plus supporting lemmas).

## 2. New Lean module `ProofGen/Erdos479/Phase43Split.lean`

Unconditional:
- `radCondEquiv`: (∀ℓ∈S Bad_ℓ) ⟺ (rad(S)∣t ∧ a^{t/rad}=1) given a^t=1.
- `prod_one_sub_eq_sum_powerset`: ∏(1-f) expansion.
- `finPass_indicator_eq`, **`finPassCard_eq_sum_split`**: FinPass(X) =
  Σ_{S₄,Sₖ}(-1)^{|S₄|+|Sₖ|} levelCount(rad,rad) — finite, exact, no tail.

Conditional:
- `SectorSplitHypFour` (c_{m,n}>0 uniform limits + δ(y₁)≥δ uniform).
- `finPass_lower_bound_of_SectorSplitHypFour` (finite ε-management).
- `SectorChebUBHypFour` package + **`SectorDensityHypFour_of_SectorChebUBHypFour`**
  (split + intermediate UB ⟹ sector density; large tail Phase 42).

S1 corrections: K_{m,n} generally NONABELIAN (metabelian; e.g. K_{3,3}
for k=36) — abelian framing was wrong; identity-class density needs
only prime ideal theorem for K via Dedekind zeta+Wiener–Ikehara.
δ(y₀)≥δ∞/2 for ALL y₀ (uniform δ exists). k=−30: δ∞=0.182786
(correction of Phase 40's 0.18419; missed (2,15) joint).
S2: identity exact in 100/100 (k,X,y₀) combinations (integer diff 0).

## 3. Scope

Touched `Phase43Split.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase43/`, indexes. `Statement.lean` untouched.
