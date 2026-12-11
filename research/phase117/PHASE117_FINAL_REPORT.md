# Phase 117 — Batch (k=188, 190, 192, 194, 196, −70)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 117 extends master
corollary coverage to one hundred one values:

Per k (yB=|k|; Python mirror validated vs Phase102-116 bases):
- witnesses: 188→47(1), 192→3(1), 194→97(1), 190→5(1),
  −70→7(1), 196→7(2) ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 47, 3, 194, 190, −70, 1 — obstruction pattern
  except k=196 (sqfInt=1): taken branch via Phase108 pattern
  (positive quarticArith at l=7,14 via t-values 14,28);
- DeltaBasePosFour exact values (base/full in file; all >0):
  188: 126971/406456; 192: 5/18; 194: 1128887/3613056;
  190: 1469711/5198400 ({2,5,19} 64-pair); −70: 63869/235200
  ({2,5,7} 64-pair); 196: 29/49;
- `A_{188,190,192,194,196,-70}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.
  (Slug for 188 is `hundredeightyeight188` — `hundredeightyeight`
  already used by k=178 in Phase 116.)

Coverage: one hundred one values (95 prior + these six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 118: batch k=198,200,202,204,206,−74 (same template).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase117MoreK17.lean`, 770 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (117-infix families).

Audit total: **13794 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8972 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **13794** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase117_verify_suite.py`: **exit 0**, `PASS` (776 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤196 incl. sqf=1 taken branch at
196 and 44-prime full sum. Remaining gaps are exclusively the
three named analytic hypotheses, now instantiated at one
hundred one concrete k.

## 6. Recommendation

Commit Phase 117. Next: Phase 118 batch (198,200,202,204,206,−74).
