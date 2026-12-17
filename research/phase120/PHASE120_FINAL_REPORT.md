# Phase 120 — Batch (k=222, 224, 226, 228, 230, −82)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 120 extends master
corollary coverage to one hundred nineteen values:

Per k (yB=|k|; Python mirror validated vs Phase102-119 bases):
- witnesses (all val 1): 222→3, 224→7, 226→113, 228→3,
  230→5, −82→41 ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 222, 14, 226, 57, 230, −82 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  224: 709/2352; 226: 1787435/5720512; −82: 83969/268960;
  222: 1599175/7096896 ({2,3,37} 64-pair); 228: 210445/935712
  ({2,3,19} 64-pair); 230: 527441/1862080 ({2,5,23} 64-pair);
- `A_{222,224,226,228,230,-82}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: one hundred nineteen values (113 prior + these six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 121: batch k=232,234,236,238,240,−86 (same template).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase120MoreK20.lean`, 900 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (120-infix families).

Audit total: **16862 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8978 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **16862** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase120_verify_suite.py`: **exit 0**, `PASS` (906 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤230 incl. 50-prime full sum.
Remaining gaps are exclusively the three named analytic
hypotheses, now instantiated at one hundred nineteen concrete k.

## 6. Recommendation

Commit Phase 120. Next: Phase 121 batch (232,234,236,238,240,−86).
