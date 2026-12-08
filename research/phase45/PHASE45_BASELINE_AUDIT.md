# Phase 45 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `083e4f8`.
**Mandate:** split-prime isolation: PrimeIdealTheoremHyp + IsGalois ℚ K
⟹ split-prime density 1/[K:ℚ], via inertiaDeg API (Phase 44 S3 pieces).

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8778` jobs |
| Axiom audit | exit 0, `659` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-45 baseline was 8698 jobs / 655 declarations; Phase 45 added
4 audited theorems (plus supporting lemmas).

## 2. New Lean module `ProofGen/Erdos479/Phase45Isolation.lean`

- `splitCompletely K p` (e=f=1 membership form), `splitPrimesLe`,
  `thetaSplitK`, fiber machinery (`sum_ef_eq_finrank`,
  `natCard_primesOver_le_finrank`, `mem_of_fiber`,
  `card_fiber_le`, **`card_fiber_eq_of_split`**).
- `psiFiber_eq_of_split` (Ψ_p = n·log p + R_p), `splitError_*_bounds`,
  `psiFiber_eq_zero_of_nonsplit` (Galois uniformity, f≥2, p>√x).
- **`psiK_decomp_bound`**: |ψ_K(x) − n·θ_split(x)| ≤ (2n√x+n|D|)·log x.
- `thetaSplit_div_tendsto_of_PIT`: θ_split(x)/x → 1/n (squeeze via
  log x/√x → 0).
- **`tendsto_split_density`**: PIT + IsGalois ⟹ π_split/π → 1/[K:ℚ]
  (Chebyshev subset little-o + PNT π·logX/X→1).

PIT itself remains open (Phase 44 S1: ζ_K continuation blocked).

## 3. Scope

Touched `Phase45Isolation.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase45/`, indexes. `Statement.lean` untouched.
