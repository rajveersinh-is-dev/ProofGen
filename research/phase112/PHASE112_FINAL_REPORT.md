# Phase 112 — Batch (k=134, 136, 138, 140, 144, −46)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 112 extends master
corollary coverage to seventy-one values:

Per k (yB=|k|; Python mirror validated vs Phase102-111 bases):
- witnesses: 134→67(1), 136→17(1), 138→3(1), 140→5(1),
  144→3(2), −46→23(1) ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 134, 34, 138, 35, 1, −46 — obstruction pattern
  except k=144 (sqfInt=1): taken branch via Phase108 pattern
  (positive quarticArith at l=3,6 via t=12 witness);
- DeltaBasePosFour exact values (base/full in file; all >0):
  134: 740419/2370192; 136: 5747/18496; −46: 29005/93104;
  138: 94165/418968 ({2,3,23} 64-pair); 140: 7969/29400
  ({2,5,7} 64-pair); 144: 35/72;
- `A_{134,136,138,140,144,-46}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: seventy-one values (65 prior + these six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 113: batch k=146,148,150,152,154,−50 (same template).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase112MoreK12.lean`, 770 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (112-infix families).

Audit total: **9717 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8962 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **9717** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase112_verify_suite.py`: **exit 0**, `PASS` (776 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤144 incl. sqf=1 taken branch at
144 and 34-prime full sum (maxRecDepth bumps needed at this
scale for decide-based totient/primeSetUpTo lemmas). Remaining
gaps are exclusively the three named analytic hypotheses, now
instantiated at seventy-one concrete k.

## 6. Recommendation

Commit Phase 112. Next: Phase 113 batch (146,148,150,152,154,−50).
