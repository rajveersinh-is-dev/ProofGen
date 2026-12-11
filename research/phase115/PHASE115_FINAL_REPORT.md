# Phase 115 — Batch (k=168, 170, 172, 174, 176, −62)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 115 extends master
corollary coverage to eighty-nine values:

Per k (yB=|k|; Python mirror validated vs Phase102-114 bases):
- witnesses (all val 1): 168→3, 170→17, 172→43, 174→3,
  176→11, −62→31 ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 42, 170, 43, 174, 11, −62 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  172: 48515/155316; 176: 751/2420; −62: 71953/230640;
  168: 325/1512 ({2,3,7} 64-pair); 170: 65269/231200
  ({2,5,17} 64-pair); 174: 109045/484416 ({2,3,29} 64-pair);
- `A_{168,170,172,174,176,-62}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: eighty-nine values (83 prior + these six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 116: batch k=178,180,182,184,186,−66 (same template).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase115MoreK15.lean`, 901 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (115-infix families).

Audit total: **11979 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8968 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **11979** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase115_verify_suite.py`: **exit 0**, `PASS` (907 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤176 incl. 40-prime full sum
(maxHeartbeats bump needed at this scale). Remaining gaps are
exclusively the three named analytic hypotheses, now
instantiated at eighty-nine concrete k.

## 6. Recommendation

Commit Phase 115. Next: Phase 116 batch (178,180,182,184,186,−66).
