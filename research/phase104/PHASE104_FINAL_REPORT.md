# Phase 104 — Batch (k=42, 44, 46, 48, 50, 52)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 104 extends master
corollary coverage to twenty-four values:

Per k (yB=|k|; base {2}∪odd\{p∣k}; Python mirror validated
against all Phase102/103 cases before generation):
- witnesses: 44→11(1), 42→3(1), 46→23(1), 48→3(1), 50→5(2),
  52→13(1) ⟹ HrAll via HrAll_of_val_mem;
- sqfInt: 11, 42, 46, 3, 2, 13 — all ∉{±1} ⟹ quartic
  conditions always false (Phase72/73 obstruction pattern);
- deltaSumOver exact values (base/full in file; all >0):
  44: 751/2420 base; 42: 325/1512 ({2,3,7} 64-pair base);
  46: 29005/93104; 48: 5/18; 50: 91/400; 52: 4945/16224;
- `A_{42,44,46,48,50,52}_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Coverage: k∈{−14,−10,−6,6,10,12,14,18,20,22,24,26,28,30,34,36,38,40,42,44,46,48,50,52}.
Remaining walls unchanged: uniform split bound, abc, HTADFour.
Phase 105: batch k=56,58,60,−12,−18,−22 (same template).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase104MoreK4.lean`, 608 theorems)

Per k: padicValRat_<r>_<kw>, hrAll_<kw>, deltaSumOver_<kw>_...,
deltaBasePosFour_<kw>, A_<kw>_infinite_of_uniformSplit_abc_HTAD,
plus ~590 numeral/support lemmas (104-infix families).

Audit total: **3595 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8946 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **3595** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase104_verify_suite.py`: **exit 0**, `PASS` (614 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

Batch template robust at |k|≤52 incl. 64-pair base (k=42)
after removing one spurious expansion block. Remaining gaps
are exclusively the three named analytic hypotheses.

## 6. Recommendation

Commit Phase 104. Next: Phase 105 batch (56,58,60,−12,−18,−22).
