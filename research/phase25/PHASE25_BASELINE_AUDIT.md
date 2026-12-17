# Phase 25 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `0fe4ef4`.
**Mandate:** derive AvgCharHyp/HT-AD from an explicitly stated averaged
mean-value hypothesis over admLe primes; widen seed census to k=27.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8328` jobs |
| Axiom audit | exit 0, `524` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-25 baseline was 8326 jobs / 515 declarations; Phase 25 added
9 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase25MV.lean`

- `AvgCharDoubleSumFour/Two`: double-sum over (p,q) pairs.
- `MVHypFour/Two`: double sum = o(Main) — the explicit mean-value form.
- `avgCharSum*_per_prime`: finite rearrangement (mul_sum/sum_comm).
- `AvgCharSum*_eq_double`: summed rearrangement.
- `MVHyp*_iff_AvgCharHyp*`: equivalence (hence ⟺ HT-AD).
- Complete MV chains both tracks.
- `mem_A_27_174934013`: k=27 seed alias (already Phase 9 witness;
  census recertified — exactly 1 pair seed in box).

**Honest labeling:** MVHyp ≡ AvgCharHyp ≡ HT-AD — identical repackaging,
zero analytic weakening (S2/S3). The derivation is rearrangement; all
difficulty remains in MVHyp.

## 3. Scope

Touched `Phase25MV.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase25/`, indexes. `Statement.lean` untouched.
