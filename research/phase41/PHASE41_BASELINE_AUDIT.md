# Phase 41 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `f8c8fcc`.
**Mandate:** formalize intermediate-range averaged Chebotarev input (UB)
deriving SectorDensityHypFour; update Phase 30 boundary map (Phases 31–40).

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8360` jobs |
| Axiom audit | exit 0, `643` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-41 baseline was 8358 jobs / 639 declarations; Phase 41 added
4 audited theorems (plus supporting lemmas).

## 2. New Lean module `ProofGen/Erdos479/Phase41UB.lean`

Unconditional:
- `sum_divisors_moebius_eq`, `moebius_indicator_eq` (per-element indicator).
- `sectorCard_eq_moebius`: sector count = Σ_{m,n} μ(m)μ(n)·levelCountFour.
- `levelCountFour`, `bad4SetFour`/`badkSetFour`/`badFour`, `largeBadSetFour`,
  `finPassFour`, `mem_finPassFour_cases`, `finPass_card_le`,
  `sum_inv_sq_le` (Σ_{ℓ>y₀}1/ℓ² ≤ 1/y₀).

Conditional (open inputs, packaged):
- `UBPerPrimeHypFour`: BadFour(k,X,ℓ) ≤ C·π(X)/ℓ² for y₀<ℓ≤√X·log X.
- `FinPassHypFour`: finite-pass density ≥ δ (finite Chebotarev).
- `LargeTailHypFour`: large bad set density → 0 (Φ_d counting).
- `SectorUBHypFour` package; **`SectorDensityHypFour_of_SectorUBHypFour`**
  and `tendsto_sumInvPrimeFour_of_SectorUBHyp` proved.

S1 correction adopted: absolute-tail (TailAbs) route is obstructed by
divisor multiplicity (countermodel proved in PHASE41_UB_THEORY.md);
FinPass route used instead. Boundary map: Phases 31–40 appended to
`research/phase30/PHASE30_BOUNDARY_MAP.md` (S2 survey).

## 3. Scope

Touched `Phase41UB.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase41/`, `research/phase30/PHASE30_BOUNDARY_MAP.md`,
indexes. `Statement.lean` untouched.
