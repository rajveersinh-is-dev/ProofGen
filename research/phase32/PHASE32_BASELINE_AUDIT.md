# Phase 32 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `5073521`.
**Mandate:** attack the top dyadic block directly (d_p near X via moving
threshold X/4) with averaged character sums over admLe primes in varying
moduli; formalize the smallest unresolved sub-statement.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8342` jobs |
| Axiom audit | exit 0, `593` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-32 baseline was 8340 jobs / 583 declarations; Phase 32 added
10 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase32TopBlock.lean`

- `smallMovingSumFour/Two`, `topMovingSumFour/Two`: moving-threshold
  (X/4) split sums.
- `small_add_topMovingFour/Two`: split identities.
- `PairsSumSmallFour/Two` definitions.
- `smallMovingSum*_sq_le`: CS bound `‖small‖² ≤ card·Σ_{small} pairs_p`
  (via sq_sum_le_card_mul_sum_sq + Phase 26 defect bound).
- `SmallMovingBoundHypFour/Two`: `(card · PairsSum_small) = o(Main²)` —
  heuristically FALSE by factor ≍X/log X (S3: truncated lower bound
  8.48×10⁷ vs Main²≈27 at k=36,X=10⁶); formalized as exact CS-route req.
- `smallMovingSum*_isLittleO_of_bound`: sqrt transfer.
- `TopBlockHypFour/Two`: top-moving sum = o(Main) (singleton regime).
- `HTAD*_of_top_small` + complete top-block chains both tracks.

## 3. Scope

Touched `Phase32TopBlock.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase32/`, indexes. `Statement.lean` untouched.
