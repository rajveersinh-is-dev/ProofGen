# Phase 42 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `e51ec6e`.
**Mandate:** formalize the large-level Φ_d tail bound (LargeTailHypFour)
unconditionally in Lean, eliminating one of three SectorUBHypFour inputs.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8362` jobs |
| Axiom audit | exit 0, `647` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-42 baseline was 8360 jobs / 643 declarations; Phase 42 added
4 audited theorems (plus supporting lemmas).

## 2. New Lean module `ProofGen/Erdos479/Phase42LargeTail.lean`

Unconditional:
- `card_primeFactors_le_log2`: ω(N) ≤ log₂N (2^ω ≤ ∏p ∣ N).
- `log2_pow_le`, `natAbs_pow_sub_one_le`, `pow_ne_one_of_ne` (k≠±1 ⟹ k^d≠1).
- `card_smallOrder_le`: #{p≤X: 1≤ord_p(a)≤Y} ≤ (log₂(|a|+1)+1)(Y+1)²
  (partition by exact order d, p∣a^d−1, ω bound).
- `largeBadSetFour_subset`: large bad primes have ord₄ or ord_k ≤ Y.
- **`LargeTailHypFour_of_ne`**: ∀ε>0 ∃X₀∀X≥X₀, |largeBadSet| ≤ επ(X),
  for k∉{1,−1} — asymptotics via (logX)⁻¹→0, logX/X→0, PNT lower π bound.
- `SectorUBHypFour'` (package without large tail) +
  `SectorDensityHypFour_of_SectorUBHypFour'`.

Exceptions sharp: k=±1 falsify the tail (positive density, S1/S2).

## 3. Scope

Touched `Phase42LargeTail.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase42/`, indexes. `Statement.lean` untouched.
