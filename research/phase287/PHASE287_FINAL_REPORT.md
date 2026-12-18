# Phase 287 — Final Report

**Module:** [`Phase287DedekindNZRefuted.lean`](../../ProofGen/Erdos479/Phase287DedekindNZRefuted.lean)
**Plan:** `DedekindNZ223` scout Move 1 (NO-GO refinement).

## What was done

```lean
theorem not_dedekindNZ223_one : ¬ DedekindNZ223 (1 : ℤ) (by norm_num)

theorem not_smallTranche221_one : ¬ SmallTranche221 (1 : ℤ)
```

plus the supporting facts `mk_sdiff_card_one287`, `dev_Mk_one287`,
`exists_X_log_gt287`, `three_lt_rpow_one_div_four287`.

At `k = 1` and `ℓ = 3` the split filter of `Mk 3 1` is `(1 : ZMod p)^e = 1`,
which is vacuous, so the split count equals the whole AP count `A`; the
`Mk` main term is `A/(2ℓ) = A/6`, leaving the deviation `5A/6`.  With the
Phase 249 lower bound `A ≥ (49/200)·X/log X`, `DedekindNZ223 1` would force

`(49/240)·√3·(log X)^(9/8) ≤ C`, impossible as `X → ∞`;

`SmallTranche221 1` likewise forces `(49/240)·log X ≤ C`.

Mechanism: the `Mk` main term `A/(2ℓ)` is the Chebotarev main term only when
`[Mk ℓ k : Fcyc 1 ℓ k] = 2ℓ`, which fails at `k = 1`.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase287DedekindNZRefuted.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19312 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27750 declarations, 0 non-standard.
- Marker scan on the file: 0 hits.

## Notes

The analogue at `k = −1` is **not** refutable with in-tree tools: the filter
selects one residue class mod 12 and only the full-AP lower bound exists.
Downstream terminal masters use `Even k`, so this documents a real defect of
`DedekindNZ223` as stated without necessarily breaking the even-`k` route.
Erdős 479 remains OPEN.
