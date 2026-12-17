# Phase 122 — Batch (k=242, 244, 246, 248, 252, −90)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 122 extends master
corollary coverage to one hundred thirty-one values:

Per k (yB=|k|; Python mirror validated vs Phase102-121 bases):
- witnesses: 242→11(2), 244→61(1), 246→3(1), 248→31(1),
  252→7(1), −90→5(1) ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 2, 61, 246, 62, 7, −10 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  244: 111509/357216; 248: 71953/230640; 242: 1189/4840;
  246: 436493/1936512 ({2,3,41} 64-pair); 252: 4693/21168
  ({2,3,7} 64-pair); −90: 377/1800 ({2,3,5} 64-pair);
- `A_{242,244,246,248,252,-90}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: one hundred thirty-one values (125 prior + six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 123: batch k=254,258,260,262,264,−94 (same template).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase122MoreK22.lean`, 912 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (122-infix families).

Audit total: **18682 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8982 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **18682** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase122_verify_suite.py`: **exit 0**, `PASS` (918 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤252 incl. 54-prime full sum.
Remaining gaps are exclusively the three named analytic
hypotheses, now instantiated at one hundred thirty-one
concrete k.

## 6. Recommendation

Commit Phase 122. Next: Phase 123 batch (254,258,260,262,264,−94).
