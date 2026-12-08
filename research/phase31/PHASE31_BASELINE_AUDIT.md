# Phase 31 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `927e718`.
**Mandate:** attack HT-AD via averaged character sums over admLe primes with
d_p in short (dyadic) intervals; formalize smallest unresolved analytic
sub-statement (uniformity in d_p across the Phase 30 split).

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8340` jobs |
| Axiom audit | exit 0, `583` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-31 baseline was 8338 jobs / 573 declarations; Phase 31 added
10 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase31Dyadic.lean`

- `dyadicSumFour/Two`: defect sums over `Nat.log 2 (ord p) = j` blocks.
- `nuSum*_sub_main*_eq_sum_dyadic`: dyadic partition identities
  (fiberwise over log2∘ord, range log₂X+2; ord≤p via orderOf_dvd_card_sub_one).
- `exactOrdHyp*_of_tendsto_main*`: per-fixed-d free finiteness
  (ord = d ⇒ p | 4^d−1 ⇒ p≤4^d; finite sum, o(Main) given Main→∞).
- `UniDyadicHypFour/Two`: uniform rate
  `‖block_j‖·(log₂X+2) ≤ ε·Main` ∀j — smallest unresolved analytic
  sub-statement from Phase 30 split.
- `HTAD*_of_UniDyadicHyp`: derivation (sum uniform bound over blocks).
- Complete UniDyadic chains both tracks.

## 3. Scope

Touched `Phase31Dyadic.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase31/`, indexes. `Statement.lean` untouched.
