# Phase 37 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `5e842e0`.
**Mandate:** relax composite filter Carmichael→exact sharpness (ord_r(k)∣M−1
per Phase 36 S2), formalize sharpened compHitDivsFour + infinitude chain,
census sharp-composite hits beyond Carmichael box.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8352` jobs |
| Axiom audit | exit 0, `623` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-37 baseline was 8350 jobs / 619 declarations; Phase 37 added
4 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase37Sharp.lean`

- `sharpCompHitDivsFour`: divisors M>1 odd, coprime p, CompositeSharp p M,
  class a_p — no Squarefree requirement (sharpness covers prime powers).
- `mem_A_of_sharpCompHit`: via `composite_spectrum_mem_A` (Phase 11).
- `compHitDivsFour_subset_sharpCompHitDivsFour`: Carmichael ⊆ sharp
  (via `compositeSharp_of_squarefree_carmichael`, Phase 13).
- `SharpCompSupplyHypFour` + `sharpCompSupplyHypFour_of_compSupplyHypFour`.
- `solutionSet_infinite_of_SharpCompSupplyHypFour`: infinitude chain.

## 3. Scope

Touched `Phase37Sharp.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase37/`, indexes. `Statement.lean` untouched.
