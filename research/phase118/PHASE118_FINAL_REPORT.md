# Phase 118 — Batch (k=198, 200, 202, 204, 206, −74)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 118 extends master
corollary coverage to one hundred seven values:

Per k (yB=|k|; Python mirror validated vs Phase102-117 bases):
- witnesses: 198→11(1), 200→5(2), 202→101(1), 204→3(1),
  206→103(1), −74→37(1) ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 22, 2, 202, 51, 206, −74 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  200: 91/400; 202: 318731/1020100; 206: 2704885/8656944;
  −74: 15383/49284; 198: 38779/174240 ({2,3,11} 64-pair);
  204: 4655/20808 ({2,3,17} 64-pair);
- `A_{198,200,202,204,206,-74}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: one hundred seven values (101 prior + these six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 119: batch k=208,210,212,214,220,−78 (same template;
210 has {2,3,5,7} 256-pair base — first 4-odd-prime case).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase118MoreK18.lean`, 758 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (118-infix families).

Audit total: **14552 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8974 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **14552** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase118_verify_suite.py`: **exit 0**, `PASS` (764 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤206 incl. 46-prime full sum.
Remaining gaps are exclusively the three named analytic
hypotheses, now instantiated at one hundred seven concrete k.

## 6. Recommendation

Commit Phase 118. Next: Phase 119 batch (208,210,212,214,220,−78).
