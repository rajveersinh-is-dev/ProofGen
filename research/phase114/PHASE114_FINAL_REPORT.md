# Phase 114 — Batch (k=156, 158, 160, 164, 166, −58)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 114 extends master
corollary coverage to eighty-three values:

Per k (yB=|k|; Python mirror validated vs all Phase 113 values):
- witnesses (all val 1): 156→13, 158→79, 160→5, 164→41,
  166→83, −58→29 ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 39, 158, 10, 41, 166, −58 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  160: 29/100; 158: 1216681/3894384; 164: 33539/107584;
  166: 1411915/4519184; −58: 14689/47096;
  156: 32455/146016 ({2,3,13} 64-pair);
- `A_{156,158,160,164,166,-58}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: eighty-three values (77 prior + these six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 115: batch k=168,170,172,174,176,−62 (same template).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase114MoreK14.lean`, 605 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (114-infix families).

Audit total: **11078 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8966 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **11078** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase114_verify_suite.py`: **exit 0**, `PASS` (611 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤166 incl. 38-prime full sum.
Remaining gaps are exclusively the three named analytic
hypotheses, now instantiated at eighty-three concrete k.

## 6. Recommendation

Commit Phase 114. Next: Phase 115 batch (168,170,172,174,176,−62).
