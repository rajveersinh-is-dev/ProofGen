# Phase 123 — Batch (k=254, 258, 260, 262, 264, −94) [final batch]

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 123 extends master
corollary coverage to one hundred thirty-seven values:

Per k (yB=|k|; Python mirror validated vs Phase102-122 bases):
- witnesses (all val 1): 254→127, 258→3, 260→5, 262→131,
  264→3, −94→47 ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 254, 258, 65, 262, 66, −94 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- DeltaBasePosFour exact values (base/full in file; all >0):
  254: 5080129/16258032; 262: 5576803/17847440;
  −94: 253849/812912; 258: 180065/798768 ({2,3,43} 64-pair);
  260: 91249/324480 ({2,5,13} 64-pair); 264: 3859/17424
  ({2,3,11} 64-pair);
- `A_{254,258,260,262,264,-94}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: one hundred thirty-seven values (131 prior + six).
Remaining walls unchanged: uniform split bound, abc, HTADFour.

**Programmatic note (user-directed pivot, 2026-12-11):** per-k
batch expansion since Phase 102 discharges only finite checks;
it does not advance the three analytic hypotheses. Phase 123
is the final batch. Next: attack/weaken the hypotheses
(Phase 124 scout).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase123MoreK23.lean`, 900 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus numeral/support lemmas (123-infix families).

Audit total: **19582 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8984 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19582** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase123_verify_suite.py`: **exit 0**, `PASS` (906 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Batch program closed at 137 values. The finite side (HrAll +
DeltaBasePosFour) is now extensively validated; the analytic
side is untouched and is the sole obstruction. See Phase 124.

## 6. Recommendation

Commit Phase 123 (final batch). Next: hypothesis-attack scout.
