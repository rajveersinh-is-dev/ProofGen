# Phase 46 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `0d5a698`.
**Mandate:** formalize ζ_K Euler product over prime ideals + K_{m,n}
construction with levelCount=split identification, toward PIT.

Outcome: rational-prime Euler product PROVED in Lean (multiplicativity
+ summability + Mathlib eulerProduct_tprod). Local factor over prime
ideals + continuation/nonvanishing remain (Phase 47+). K_{m,n}
construction audited: ℂ-adjoin route recommended, scratch-verified
(S1); splitting characterization feasible ≤1 phase with enlarged
finite exceptions (conductor primes).

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8780` jobs |
| Axiom audit | exit 0, `663` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-46 baseline was 8778 jobs / 659 declarations; Phase 46 added
4 audited theorems (plus supporting lemmas).

## 2. New Lean module `ProofGen/Erdos479/Phase46Euler.lean`

- `idealCount K n`: #{ideals of norm n} as ℂ.
- `dedekindZeta_eq_tsum`: ζ_K(s) = Σ' a(n)n^{-s} (if-form).
- `prod_factors_eq`, `factors_prime`, `hfac_absNorm`,
  `factorization_multiset_prod`, `absNorm_part_dvd` (factorization
  divisibility of partial norms), `multiset_sum_factorization_apply`.
- **`idealCount_mul`**: a(mn)=a(m)a(n) for coprime m,n, via Equiv from
  unique factorization splitting by rational primes below
  (factors count API: irreducible_of_factor → prime ideals).
- `card_le_eq_one_add_sum`: #{absNorm≤n} = 1 + Σ_{k=1}^n a(k).
- `summable_norm_idealCount_term`: Re s>1 via
  LSeriesSummable_of_sum_norm_bigO_and_nonneg + ideal counting
  asymptotics (NumberField.Ideal.tendsto_norm_le_div_atTop).
- **`dedekindZeta_eq_eulerProduct`**: ζ_K(s) = ∏'_p Σ'_e a(p^e)(p^e)^{-s}.

## 3. Scope

Touched `Phase46Euler.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase46/`, indexes. `Statement.lean` untouched.
