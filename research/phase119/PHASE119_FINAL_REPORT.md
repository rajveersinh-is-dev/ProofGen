# Phase 119 — Batch (k=208, 210, 212, 214, 220, −78)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 119 extends master
corollary coverage to one hundred thirteen values:

Per k (yB=|k|; Python mirror validated vs Phase102-118 bases):
- witnesses (all val 1): 208→13, 210→3, 212→53, 214→107,
  220→5, −78→3 ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 13, 210, 53, 214, 55, −78 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  208: 4945/16224; 212: 364645/1168544; 214: 3033559/9708752;
  220: 135107/484000 ({2,5,11} 64-pair); −78: 65035/292032
  ({2,3,13} 64-pair); 210: 16627/84672 ({2,3,5,7} 256-pair —
  first four-odd-prime base, compiled without explosion);
- `A_{208,210,212,214,220,-78}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: one hundred thirteen values (107 prior + these six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 120: batch k=222,224,226,228,230,−82 (same template).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase119MoreK19.lean`, 1410 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (119-infix families).

Audit total: **15962 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8976 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **15962** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase119_verify_suite.py`: **exit 0**, `PASS` (1416 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template now handles up to four odd prime factors (256-pair
base at k=210) and |k|≤220 with 48-prime full sums. Remaining
gaps are exclusively the three named analytic hypotheses, now
instantiated at one hundred thirteen concrete k.

## 6. Recommendation

Commit Phase 119. Next: Phase 120 batch (222,224,226,228,230,−82).
