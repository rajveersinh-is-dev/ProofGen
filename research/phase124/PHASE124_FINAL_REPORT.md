# Phase 124 — Weakened Master Reduction (hypothesis attack, step 1)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 124 pivots from per-k
batches to the hypotheses themselves, per user direction.

Scout findings (literature + Mathlib):
- `UniformSplitPrimeUpperHypFour` in full range ℓ≤√X·logX is
  beyond GRH-Chebotarev (error swamps main for ℓ≳X^{1/4}); no
  unconditional uniformity in ℓ exists in literature or Mathlib.
- `HTADFour` is not a corollary of GRH/PV/BV by any known route
  (divisor-supported character sums, varying moduli).
- Mathlib lacks: Chebotarev, ζ_K analytic package, character-sum
  bounds, large sieve, effective PNT uniformity. Only the abstract
  Selberg-sieve framework exists.

Formalized weakening (`Phase124WeakMaster.lean`, 8 theorems + 1 def):
- `UniformSplitPlusOneHypFour k`: per-ℓ bound with `+1`
  (integrality-safe); implies `UBAveragedHypFour k` by the
  Phase 98 assembly with CE = 6+ω(k) absorbing the two +1s.
- `tendsto_mainFour_of_abcPow10_...`: main divergence from
  `AbcPow10` directly (Phase 19 omega-positivity).
- `A_infinite_of_UBAvg_abcPow10_signed_of_sectorSplit`: generic
  helper consuming `SignedEquidHypFour` (one-sided:
  eventually νSum ≥ main/2) instead of `HTADFour`.
- **Weakened master** `A_infinite_of_uniformSplitPlusOne_abcPow10_signed`:
  `(A k).Infinite` from HrAll + DeltaBasePosFour +
  UniformSplitPlusOne + AbcPow10 + SignedEquid.
- Implications back: strong hyps ⇒ weak hyps
  (`uniformSplitPlusOne_of_uniformSplit`, `abcConjecture_imp_abcPow10`,
  `signedEquidHypFour_of_HTAD`), assembled as
  `A_infinite_of_strong_of_weak_master`.
- Weak-form corollaries at k=6,10.

All three weak hypotheses remain **open and unproved**. This is a
strict weakening of the reduction (genuine progress on the
statement side), not a discharge. Erdős 479 remains OPEN;
`Statement.lean` byte-identical.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8986 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19590** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase124_verify_suite.py`: **exit 0**, `PASS` (14 checks).

## Recommendation

Commit Phase 124. Next genuine targets (in order of feasibility):
(1) Brun–Titchmarsh-style instantiation of Mathlib's Selberg sieve
framework toward `UBAveragedHypFour` for a fixed k (large);
(2) computational evidence for `SignedEquidHypFour` at small k;
(3) any unconditional construction bypassing the hypotheses.
None is quick; none should be relabelled as progress unless proved.
