# Phase 15 — Baseline Audit

**Date:** 2026-12-08
**Branch:** `erdos-479-phase9`, **HEAD** `1b954d1` (Phases 10–15 uncommitted in the working tree).
**Mandate:** Phase 15 "Operation Odd Dictionary and Averaged Bridge".

## 1. Verified state

| Check | Pre-Phase-15 | Current |
|---|---|---|
| `lake build` | exit 0, `8262` jobs | exit 0, `8268` jobs |
| Axiom audit | exit 0, `410` declarations, 0 non-standard | exit 0, `427` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes | 0 bytes |
| Forbidden markers | 0 code hits | 0 code hits |

## 2. New Lean modules

- `ProofGen/Erdos479/Phase15OddSupply.lean` (8 theorems): base-2 discrete-log
  uniqueness, supply dictionary, admissibleTwoPrimes, admissible smaller-prime lemma,
  gcd lemma, and `ReciprocalTwoPrimeSupply` equivalence with `TrackFPairHypothesis`.
- `ProofGen/Erdos479/Phase15NestedTower.lean` (3 theorems): general nested-order step,
  2-power specialization, Fermat prime-divisor order.
- `ProofGen/Erdos479/Phase15HDBridge.lean` (16 theorems): concrete HD′ definitions,
  character orthogonality bound, summed inequality, and conditional bridge
  `hdPrimeHalf_reciprocalFourPrimeSupply`.

17 representative declarations were added to `AxiomAudit.lean` (410 -> 427).

## 3. Repairs carried into Phase 15

- Host-factor criterion now has the guard `c ≤ 2 ^ p` and an explicit truncated-`ℕ`
  warning (S5 TOP-1).
- `mem_admissibleTwoPrimes_of_pair` docstring corrected: only `p ∣ 2^q − k` is needed.

## 4. Scope

Touched Phase 15 Lean modules, `ProofGen.lean`, `Main.lean`, `AxiomAudit.lean`,
`research/phase15/`, `README.md`, `STATUS.md`, `reports/README.md`, and the host-factor
repair in `Phase13FactorizedTarget.lean`. Unrelated Conjecture 84/199 work untouched.
