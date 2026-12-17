# Phase 109 — Batch (k=102, 104, 106, 110, −34; 108 excluded)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 109 extends master
corollary coverage to fifty-three values:

Per k (yB=|k|; Python mirror validated vs Phase102-108 bases):
- witnesses (all val 1): 102→3, 104→13, 106→53, 110→5, −34→17
  ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 102, 26, 106, 110, −34 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  104: 1255/4056; 106: 11405/36517; −34: 5747/18496;
  102: 149125/665856 ({2,3,17} 64-pair); 110: 270403/968000
  ({2,5,11} 64-pair);
- `A_{102,104,106,110,-34}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.
- **k=108 excluded, documented in-file**: HrAll 108 is FALSE
  (108=2²·3³; at q=3 every candidate r₀ has 3∣v_{r₀}(108)),
  so the Phase100 master route cannot apply. (Its delta base
  {2,3}→5/18 is positive, but HrAll is the blocker.)

Coverage: 53 values (48 prior + 102,104,106,110,−34).
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 110: batch k=112,114,116,118,120,−38 (same template;
avoid odd-part p^e, e≥3 single-prime k where HrAll fails).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase109MoreK9.lean`, 673 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (109-infix families).

Audit total: **7148 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8956 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **7148** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase109_verify_suite.py`: **exit 0**, `PASS` (679 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.
- HrAll 108 (false — not a gap, a refutation).

## 5. Honest assessment

Template robust through |k|≤110. The k=108 exclusion is a
genuine mathematical finding: HrAll fails exactly when the
odd part is a prime power p^e (e≥3) — such k need a different
route (none currently). Remaining gaps otherwise are the
three named analytic hypotheses at fifty-three concrete k.

## 6. Recommendation

Commit Phase 109. Next: Phase 110 batch (112,114,116,118,120,−38).
