# Phase 24 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `496558a`.
**Mandate:** derive HT-AD from an explicit averaged character-sum hypothesis;
extend certified seed census to k=36.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8326` jobs |
| Axiom audit | exit 0, `515` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-24 baseline was 8324 jobs / 502 declarations; Phase 24 added
13 audited theorems (identity extractions, AvgChar package, 2 witnesses).

## 2. New Lean module `ProofGen/Erdos479/Phase24AvgChar.lean`

- `nu*_sub_mainTerm*_eq`: per-prime orthogonality **identity**
  `(ν_p − main_p : ℂ) = φ⁻¹Σ_{χ≠1}χ(a_p⁻¹)T_p(χ)` (extracted from
  Phase 15/16 proofs at `hdiffC`; they previously exported only bounds).
- `AvgCharSumFour/Two`, `AvgCharHypFour/Two`: averaged first-moment
  character-sum hypothesis (ℂ-valued little-o against Main).
- `cast_nuSum*_sub_main*_eq`: summed identities.
- `HTAD*_iff_AvgCharHyp*`: **equivalence** — HT-AD is exactly first-moment
  averaged character cancellation (no Main→∞ needed for the equivalence).
- `AvgCharHyp*_of_isLittleO_err`: err=o ⟹ AvgCharHyp (strictly weaker input).
- Complete AvgChar chains both tracks.
- **k=36 witnesses**: `1738 ∈ A 36` (Phase 11 witness recertified),
  `21338 ∈ A 36` (new, self-log pair route; direct decide infeasible).

## 3. Scope

Touched `Phase24AvgChar.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase24/`, indexes. `Statement.lean` untouched.
