# Phase 113 — Batch (k=146, 148, 150, 152, 154, −50)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 113 extends master
corollary coverage to seventy-seven values:

Per k (yB=|k|; Python mirror validated vs Phase102-112 bases):
- witnesses: 146→73(1), 148→37(1), 150→3(1), 152→19(1),
  154→7(1), −50→5(2) ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 146, 37, 6, 38, 154, −2 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  146: 479465/1534752; 148: 122845/394272; 152: 16171/51984;
  −50: 91/400; 150: 637/2880 ({2,3,5} 64-pair);
  154: 26098/88935 ({2,7,11} 64-pair);
- `A_{146,148,150,152,154,-50}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: seventy-seven values (71 prior + these six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 114: batch k=156,158,160,164,166,−58 (same template;
162/−54 would be HrAll-false, p^e odd part — avoided).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase113MoreK13.lean`, 756 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (113-infix families).

Audit total: **10473 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8964 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **10473** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase113_verify_suite.py`: **exit 0**, `PASS` (762 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤154 incl. 35-prime full sum.
Remaining gaps are exclusively the three named analytic
hypotheses, now instantiated at seventy-seven concrete k.

## 6. Recommendation

Commit Phase 113. Next: Phase 114 batch (156,158,160,164,166,−58).
