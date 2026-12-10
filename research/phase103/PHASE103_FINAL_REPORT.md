# Phase 103 — Batch (k=20, 24, 28, 34, 38, 40)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 103 extends master
corollary coverage to eighteen values:

Per k (yB=|k|, base {2,p}, 16 pairs; Python-mirror validated
vs Phase102 bases beforehand):
- witnesses val=1: 20→5, 24→3, 28→7, 34→17, 38→19, 40→5
  ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 20→5, 24→6, 28→7, 34→34, 38→38, 40→10 (all ∉{±1}:
  quartic conditions always false, Phase72/73 obstruction);
- DeltaBasePosFour exact values (base/full in file; all >0 by
  norm_num; k=34/38 arguments incl. 34¹⁷, 38¹⁹ compiled fine);
- `A_{20,24,28,34,38,40}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: k∈{−14,−10,−6,6,10,12,14,18,20,22,24,26,28,30,34,36,38,40}.
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 104: batch k=42,44,46,48,50,52 (42 has base {2,3,7}, 64 pairs).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase103MoreK3.lean`, 462 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus ~450 numeral/support lemmas (sqfInt103_/disc103_/
d2arith_<kw>_m_n/arithC_<kw>_m_n families).

Audit total: **2987 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8944 jobs)`;
  0 errors, 0 `sorry` warnings (rebuilt after final Main edit).
- Axiom audit: **exit 0**, **2987** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase103_verify_suite.py`: **exit 0**, `PASS` (468 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Batch template is robust (two minor generator fixes, both
resolved in-file). Coverage expansion is mechanical; the
three analytic hypotheses remain the sole gaps.

## 6. Recommendation

Commit Phase 103. Next: Phase 104 batch (42,44,46,48,50,52).
