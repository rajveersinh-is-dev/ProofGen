# Phase 107 — Batch (k=78, 82, 84, 88, 90, −26)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 107 extends master
corollary coverage to forty-two values:

Per k (yB=|k|; Python mirror validated vs Phase102-106 bases
incl. 66's {2,3,11} and 70's {2,5,7} before generation):
- witnesses: 78→3(1), 82→41(1), 84→3(1), 88→11(1), 90→3(2),
  −26→13(1) ⟹ HrAll via HrAll_of_val_mem (val2 at 90 via
  Or.inr; brief's val1 for 90 was false, corrected in-file);
- sqfInt: 78, 82, 21, 22, 10, −26 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  82: 83969/268960; −26: 1255/4056; 88: 2983/9680;
  78: 65035/292032 ({2,3,13} 64-pair); 84: 9295/42336
  ({2,3,7} 64-pair); 90: 377/1800 ({2,3,5} 64-pair);
- `A_{78,82,84,88,90,-26}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: k∈{−26,−22,−18,−14,−12,−10,−6,6,10,12,14,18,20,22,24,26,28,30,34,36,38,40,42,44,46,48,50,52,56,58,60,62,66,68,70,74,76,78,82,84,88,90}.
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 108: batch k=92,94,96,98,100,−30 (same template).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase107MoreK7.lean`, 900 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus ~880 numeral/support lemmas (107-infix families).

Audit total: **5851 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8952 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **5851** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase107_verify_suite.py`: **exit 0**, `PASS` (906 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Template robust through |k|≤90 incl. three 64-pair bases and
24-prime full sum at 90. One brief valuation error caught by
the prover and corrected (k=90 val 2). Remaining gaps are
exclusively the three named analytic hypotheses, now
instantiated at forty-two concrete k.

## 6. Recommendation

Commit Phase 107. Next: Phase 108 batch (92,94,96,98,100,−30).
