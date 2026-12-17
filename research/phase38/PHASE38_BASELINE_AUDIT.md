# Phase 38 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `926c067`.
**Mandate:** new analytic attack — first-moment cancellation theorem for
divisor-class sums in varying moduli (all-squarefree divisor hits), formalized.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8354` jobs |
| Axiom audit | exit 0, `628` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-38 baseline was 8352 jobs / 623 declarations; Phase 38 added
4 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase38DivEquid.lean`

- `allSqfreeDivsFour`: squarefree divisors in class a_p (no Odd requirement;
  even M allowed; unit-class hits automatically coprime to d_p).
- `omegaCoprimeFour`: #{q∣4^p−k : q∤d_p} (correct main-term exponent ω').
- `nuAllFour`, `divMainFour` (Σ2^{ω'}/φ), `nuAllSumFour`.
- `DivEquidHypFour`: Σν^{all} − divMain = o(divMain).
- `tendsto_divMainFour_of_eventually_omega`: divMain→∞ from eventual
  ω≥1 + Σ_{P_k}1/p→∞ (per-term 2^{ω'}/φ ≥ 2/p).
- `exists_gt_of_DivEquid`: DivEquid + those inputs ⟹ arbitrarily large
  admissible p with a squarefree-divisor hit.
- `compHitDivsFour_subset_allSqfreeDivsFour`: Carmichael hits ⊆ all hits.

**Honest scope:** divisor hits do NOT give A(k) elements (sharpness missing);
DivEquidHyp remains open at HT-AD strength in divisor form (audits pending).

## 3. Scope

Touched `Phase38DivEquid.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase38/`, indexes. `Statement.lean` untouched.
