# Phase 30 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `955101d`.
**Mandate:** boundary-map consolidation of Phases 21–29 obstructions; attack
HT-AD via small/large order split over admLe primes in varying moduli.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8338` jobs |
| Axiom audit | exit 0, `573` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-30 baseline was 8336 jobs / 564 declarations; Phase 30 added
9 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase30Split.lean`

- `small_add_largeOrdFour/Two`: split identities (filter_add_filter_not).
- `smallOrdHyp*_of_tendsto_main*`: **free fixed-Y small part** — ord≤Y
  forces p | 4^ord−1 (resp. 2^ord−1), hence p≤4^Y (resp. 2^Y): finitely
  many primes, bounded sum, little-o of diverging Main. PROVED.
- `HTAD*_of_largeOrdHyp` + converses + `largeOrdHyp*_iff_HTAD`:
  fixed-Y LargeOrdHyp ⟺ HT-AD given Main→∞ (vacuous restructuring,
  machine-checked — S3 recommendation adopted).
- `signed_not_implies_HTAD_abstract`: Main=X, ν=X/2 countermodel proved.
- Boundary-map survey: `PHASE30_BOUNDARY_MAP.md` (730 lines, S1).

Also fixed: stale Phase 26 docstring claiming `≤ pairs/φ` (false bound).

## 3. Scope

Touched `Phase30Split.lean` (new), `Phase26LSQ.lean` (docstring only),
`Main.lean`, `ProofGen.lean`, `AxiomAudit.lean`, `research/phase30/`,
indexes. `Statement.lean` untouched.
