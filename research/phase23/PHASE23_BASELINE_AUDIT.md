# Phase 23 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `3975f8b`.
**Mandate:** finite-seed hunt at k=−3 with conditional-on-supply statements;
formalize uniform averaged character-sum (HT-AD) hypothesis deriving signed.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8324` jobs |
| Axiom audit | exit 0, `502` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-23 baseline was 8322 jobs / 481 declarations; Phase 23 added
21 audited theorems (HT-AD package + six explicit witnesses).

## 2. New Lean module `ProofGen/Erdos479/Phase23HTAD.lean`

- `HTADFour`/`HTADTwo`: `νSum − Main = o(Main)` (IsLittleO form).
- `signedEquidHyp*_of_HTAD` (+ general-δ `eventually_le_nuSum*_of_HTAD`):
  HT-AD ⟹ signed at every δ<1.
- `abs_nu*_sub_mainTerm*_le_err*` + summed `abs_nuSum*_sub_main*_le_errSum*`:
  two-sided orthogonality bound (extracted; Phase 15/16 exported one side).
- `HTAD*_of_isLittleO_err`: err=o(main) ⟹ HT-AD (strictly weaker input).
- Complete HT-AD chains both tracks; k=−3 corollaries
  (`solutionSet_infinite_neg_three_of_supply`, base-2 HT-AD chain at −3).
- **Explicit witnesses** (first `∈ A (-3)` theorems in the project):
  `5, 917, 3223, 62911, 326329, 395819 ∈ A (-3)`, kernel-`decide` proofs.

## 3. Scope

Touched `Phase23HTAD.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase23/`, indexes. `Statement.lean` untouched.
