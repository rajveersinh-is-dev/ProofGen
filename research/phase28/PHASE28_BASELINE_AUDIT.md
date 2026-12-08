# Phase 28 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `2de690c`.
**Mandate:** explicit large-sieve-strength first-moment hypothesis over admLe
primes deriving HT-AD (honest conditional layer) — periodic-coefficient form.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8334` jobs |
| Axiom audit | exit 0, `550` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-28 baseline was 8332 jobs / 544 declarations; Phase 28 added
6 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase28BMResp.lean`

- `BMRespHypFour/Two`: ∀ f:ZMod M→ℂ bounded, bilinear sum with
  β(q)=f(q mod M) is o(Main) — fixed-modulus periodic coefficients.
- `BMRespHyp*_of_BMHyp*`: hierarchy (uniform BMHyp ⟹ BMRespHyp).
- `HTAD*_of_BMRespHyp*`: specialization at f≡1 (β≡1 exactly).
- Complete BMResp chains both tracks.

**Strength ordering (proved):** BMHyp ⊃ BMRespHyp(M) ⊃ HT-AD (M=1 collapses
to HT-AD; M>1 strictly stronger in general). BMResp plausibility:
conditional on Main→∞ + gcd(d_p,M) bias vanishing (S1 audit, pending).

## 3. Scope

Touched `Phase28BMResp.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase28/`, indexes. `Statement.lean` untouched.
