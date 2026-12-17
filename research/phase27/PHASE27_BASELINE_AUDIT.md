# Phase 27 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `a33d3e8`.
**Mandate:** explicit large-sieve-strength first-moment hypothesis over admLe
primes deriving HT-AD (honest conditional layer); widen seed census to k=6.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8332` jobs |
| Axiom audit | exit 0, `544` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-27 baseline was 8330 jobs / 535 declarations; Phase 27 added
9 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase27BM.lean`

- `bmSumFour/Two`: bilinear double sums with coefficient system β:ℕ→ℂ.
- `BMHypFour/Two`: ∀β bounded by 1, double sum = o(Main) — uniform
  first-moment hypothesis over admLe primes.
- `bmSum*_one_per_prime`: inner sum at β≡1 equals ν_p−main_p (cast).
- `bmSum*_one`: summed specialization = cast(νSum−Main).
- `HTAD*_of_BMHyp*`: specialization derivation.
- Complete BM chains both tracks.
- `mem_A_6_6611474`: k=6 census alias (Phase 9 witness, recertified).

**Honest labeling:** BMHyp is stronger than HT-AD (uniform over β);
heuristic truth doubtful under adversarial phases (S2/S3 audits).
Derivation is specialization; analytic content ≥ HT-AD.

## 3. Scope

Touched `Phase27BM.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase27/`, indexes. `Statement.lean` untouched.
