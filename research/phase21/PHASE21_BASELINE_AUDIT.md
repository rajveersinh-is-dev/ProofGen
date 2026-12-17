# Phase 21 — Baseline Audit

**Date:** 2026-12-08
**Branch:** `erdos-479-phase9`, **HEAD** `1b954d1` (Phases 10–21 uncommitted; see commit step).
**Mandate:** attack the `HDPrimeHalf` error/equidistribution clause directly;
search for a non-primorial base-2 non-smoothness argument; commit Phases 10–20.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8320` jobs |
| Axiom audit | exit 0, `474` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-21 baseline was 8316 jobs / 463 declarations; Phase 21 added
3 audited theorems in one new module.

## 2. New Lean module `ProofGen/Erdos479/Phase21ErrorBridge.lean`

- `errFour_le_totient_mul_mainTermFour`: per-prime barrier
  `err ≤ (φ(d_p) − 1)·main` (from `|T_χ| ≤ ω` via
  `DirichletCharacter.norm_le_one` and card = totient). Sharp at ω=1
  concentrated: ratio `φ−1` unbounded — **no per-prime half bound exists**;
  the error clause is irreducibly averaged.
- `solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour`:
  even `k≠0`, abc + `Σ_{P_k}1/p=∞` + `errSumFour = o(mainFour)` ⟹ infinite.
  The complete base-4 conditional chain with exactly three named open inputs.
- `solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_isLittleO_errTwo`:
  base-2 analogue with eventual `ω₂≥1` kept as an explicit hypothesis
  (abc provably cannot supply it there — Phase 20).

## 3. Scope

Touched `Phase21ErrorBridge.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase21/`, status indexes, and a git commit of
Phases 10–20 (Erdős-479 paths only; untracked Conjecture 84 files excluded).
`Statement.lean` untouched.
