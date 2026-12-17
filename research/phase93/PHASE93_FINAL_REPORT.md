# Phase 93 — HTAD Capstone Batch (k=18, 36, −6, 30)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 93 extends the signed
capstones:

- Generic helper `A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit`:
  SectorSplitHypFour k + UBAveragedHypFour k + AbcConjecture +
  HTADFour k ⟹ (A k).Infinite (k≠1,−1,0, Even k).
- Capstones `A_{18,36,-6,30}_infinite_of_UBAvg_abc_HTAD` under
  exactly those three named open hypotheses each, via
  Phase90 counting ⟹ ∀-PIT ⟹ Phase82 sector splits ⟹
  Phase80 density ⟹ Phase40 divergence ⟹ Phase23 HTAD bridge.

HTAD coverage now complete for all six capstone values:
k∈{−6,6,10,18,30,36}, each conditional on the same three
named hypotheses (per-k instances).

Remaining walls (all hard open problems): averaged UB
(ℓ-uniform effective Chebotarev to √X log X), abc, HTADFour
(signed equidistribution of prime divisors of 4^p−k).
Phase 94 scouts UB uniformity obstructions precisely.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase93MoreHTAD.lean`, 5 theorems)

Key: `A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit` (generic),
`A_eighteen_infinite_of_UBAvg_abc_HTAD`,
`A_thirtysix_infinite_of_UBAvg_abc_HTAD`,
`A_neg_six_infinite_of_UBAvg_abc_HTAD`,
`A_thirty_infinite_of_UBAvg_abc_HTAD`.

Audit total: **1984 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8926 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **1984** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase93_verify_suite.py`: **exit 0**, `PASS` (11 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; averaged UB; abc; HTADFour.

## 5. Honest assessment

All algebraic/analytic reductions are complete and
kernel-checked; the three remaining hypotheses are each
GRH-strength-or-beyond open problems with no Mathlib input.
Further progress needs either effective Chebotarev uniformity
formalization (multi-phase) or new ideas.

## 6. Recommendation

Commit Phase 93. Next: Phase 94 UB-uniformity scout.
