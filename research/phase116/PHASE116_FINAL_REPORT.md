# Phase 116 — Batch (k=178, 180, 182, 184, 186, −66)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 116 extends master
corollary coverage to ninety-five values:

Per k (yB=|k|; Python mirror validated vs Phase102-115 bases):
- witnesses (all val 1): 178→89, 180→5, 182→7, 184→23,
  186→3, −66→3 ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 178, 5, 182, 46, 186, −66 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  178: 871133/2788192; 184: 29005/93104;
  180: 533/2880 ({2,3,5} 64-pair); 182: 1406945/4769856
  ({2,7,13} 64-pair); 186: 23371/103788 ({2,3,31} 64-pair);
  −66: 3859/17424 ({2,3,11} 64-pair);
- `A_{178,180,182,184,186,-66}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: ninety-five values (89 prior + these six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 117: batch k=188,190,192,194,196,−70 (same template).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase116MoreK16.lean`, 1045 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (116-infix families).

Audit total: **13024 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8970 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **13024** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase116_verify_suite.py`: **exit 0**, `PASS` (1051 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤186 incl. four 64-pair bases and
42-prime full sum. Remaining gaps are exclusively the three
named analytic hypotheses, now instantiated at ninety-five
concrete k.

## 6. Recommendation

Commit Phase 116. Next: Phase 117 batch (188,190,192,194,196,−70).
