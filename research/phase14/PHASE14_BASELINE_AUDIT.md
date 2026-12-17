# Phase 14 — Baseline Audit

**Date:** 2026-12-08
**Branch:** `erdos-479-phase9`, **HEAD** `1b954d1` (Phases 10–14 uncommitted).
**Mandate:** Phase 14 "Operation Coherent Pool".

## 1. Verified state

| Check | Pre-Phase-14 | Post-Phase-14 |
|---|---|---|
| `lake build` | exit 0, `8260` jobs | exit 0, `8262` jobs |
| Axiom audit | exit 0, `406` declarations, 0 non-standard | exit 0, `410` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes | 0 bytes |
| Forbidden markers | 0 code hits | 0 code hits |

## 2. New Lean module

`ProofGen/Erdos479/Phase14CoherentPool.lean`, 4 theorems:
`coherent_pool_mem_A`, `finite_pool_of_ne_two_pow`,
`dvd_c_mul_c_sub_one_of_mem_sq`, `dvd_c_mul_c_add_one_of_mem_sq`.
Integrated in `ProofGen.lean`, `Main.lean`, and `AxiomAudit.lean` (4 audit entries).

## 3. Starting mathematical state

Erdős 479 is open on `K_remaining`. The frontier is the master supply: unbounded
`p ∈ P_k` with a prime `q ∣ 4^p − k` and `q ≡ a_p (mod d_p)`. Prior phases established
the exact dictionaries, the parity and norm-form obstructions, Carmichael sharpness,
`3·A(5) ⊆ A(125)`, and the odd-track composite criterion. The `k = −3` exact census
(`p ≤ 130`) found the sharp semigroup sparse with no growth signal.

## 4. Scope

Touched: `ProofGen/Erdos479/Phase14CoherentPool.lean`, `ProofGen.lean`, `Main.lean`,
`AxiomAudit.lean`, `research/phase14/`, plus the reversion of the aborted census
constants in `research/phase13/computational/phase13_k_neg_three_exact.py`
(`P_MAX` back to `130`, rho budget `400_000`). Unrelated Conjecture 84/199 work was
not touched.
