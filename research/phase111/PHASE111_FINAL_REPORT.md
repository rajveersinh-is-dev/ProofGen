# Phase 111 — Batch (k=122, 124, 126, 130, 132, −42)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 111 extends master
corollary coverage to sixty-five values:

Per k (yB=|k|; Python mirror validated vs Phase102-110 bases):
- witnesses (all val 1): 122→61, 124→31, 126→7, 130→5, 132→3,
  −42→3 ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 122, 31, 14, 130, 33, −42 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  122: 139477/446520; 124: 36007/115320; 126: 9217/42336
  ({2,3,7} 64-pair); 130: 45557/162240 ({2,5,13} 64-pair);
  132: 7781/34848 ({2,3,11} 64-pair); −42: 325/1512
  ({2,3,7} 64-pair);
- `A_{122,124,126,130,132,-42}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: sixty-five values (59 prior + these six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 112: batch k=134,136,138,140,144,−46 (same template;
144 has sqfInt=1 taken branch, v3=2 witness).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase111MoreK11.lean`, 1045 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (111-infix families).

Audit total: **8947 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8960 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **8947** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase111_verify_suite.py`: **exit 0**, `PASS` (1051 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤132 incl. four 64-pair bases and
32-prime full sum. Remaining gaps are exclusively the three
named analytic hypotheses, now instantiated at sixty-five
concrete k.

## 6. Recommendation

Commit Phase 111. Next: Phase 112 batch (134,136,138,140,144,−46).
