# Phase 18 — Baseline Audit

**Date:** 2026-12-08
**Branch:** `erdos-479-phase9`, **HEAD** `1b954d1` (Phases 10–18 uncommitted).
**Mandate:** Phase 18 "Divergence Packaging + Base-2 Data".

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8272` jobs |
| Axiom audit | exit 0, `441` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-18 baseline was 8272 jobs / 433 declarations; Phase 18 added 8 audited entries.

## 2. New Lean theorems (both tracks, 4 per track)

Base 4 (`Phase15HDBridge.lean`):
- `invTotientFour_le_mainTermFour`
- `disjoint_admLeFour_filter_gt`, `admLeFour_split`
- `sumInvTotientFour_le_mainFour_add_prefix`
- `tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient`

Base 2 (`Phase16HDBridgeTwo.lean`): the four `Two` analogues.

New definitions (both tracks): `invTotientFour/Two`, `sumInvTotientFour/Two`.

## 3. Repairs

- Phase 15 HD′ docstrings corrected (per-prime bound is a theorem, not assumed).
- Host-factor guard `c ≤ 2^p` (Phase 13 file; from Phase 16 S5).
- Name collision `hdPrimeHalfTwo_unbounded` resolved.

## 4. Mathematical content

Divergence packaging: eventual `ω(p) ≥ 1` plus divergence of
`Σ_{p∈P_k} 1/φ(d_p)` implies divergence of `mainFour` (resp. `mainTwo`), hence
(one clause of) `HDPrimeHalf` / `HDPrimeHalfTwo`. The remaining analytic inputs are
exactly eventual non-smoothness and reciprocal-totient divergence; the error clause
remains separate.

## 5. Scope

Touched `Phase15HDBridge.lean`, `Phase16HDBridgeTwo.lean`, `AxiomAudit.lean`,
`research/phase18/`, `README.md`, `STATUS.md`, `reports/README.md`.
