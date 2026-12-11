# Phase 121 — Batch (k=232, 234, 236, 238, 240, −86)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 121 extends master
corollary coverage to one hundred twenty-five values:

Per k (yB=|k|; Python mirror validated vs Phase102-120 bases):
- witnesses (all val 1): 232→29, 234→13, 236→59, 238→7,
  240→3, −86→43 ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 58, 26, 59, 238, 15, −86 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  232: 14689/47096; 236: 126157/403796; −86: 193975/621264;
  234: 1255/5616 ({2,3,13} 64-pair); 238: 460709/1553664
  ({2,7,17} 64-pair); 240: 289/1440 ({2,3,5} 64-pair);
- `A_{232,234,236,238,240,-86}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: one hundred twenty-five values (119 prior + six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 122: batch k=242,244,246,248,252,−90 (same template;
250 avoided: odd part 5³, HrAll false).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase121MoreK21.lean`, 908 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (121-infix families).

Audit total: **17770 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8980 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **17770** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase121_verify_suite.py`: **exit 0**, `PASS` (914 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤240 incl. 52-prime full sum.
Remaining gaps are exclusively the three named analytic
hypotheses, now instantiated at one hundred twenty-five
concrete k.

## 6. Recommendation

Commit Phase 121. Next: Phase 122 batch (242,244,246,248,252,−90).
