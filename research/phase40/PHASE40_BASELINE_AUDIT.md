# Phase 40 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `f96d506`.
**Mandate:** fixed-index (j=2) sector of P_k — formalize sector density
chain to reciprocal divergence; audit unconditionality (Hooley budget).

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8358` jobs |
| Axiom audit | exit 0, `639` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-40 baseline was 8356 jobs / 632 declarations; Phase 40 added
4 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase40Sector.lean`

- `sectorTwoFour k p`: admissible ∧ 2·ordFour p = p−1 (j=2 sector;
  gcd(a_p,d_p)=1 automatic from admissibility).
- `sectorLeFour`, `sectorSumFour`, `SectorDensityHypFour`.
- `sectorLeFour_subset_admLeFour`, `card_sectorLeFour_le_primeCounting`.
- `DensityHypFour_of_SectorDensityHypFour` (same constants).
- `tendsto_sumInvPrimeFour_of_SectorDensityHypFour` (Phase 39 chain).
- Corollaries: divMain divergence, existence with DivEquid.

## 3. Scope

Touched `Phase40Sector.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase40/`, indexes. `Statement.lean` untouched.
