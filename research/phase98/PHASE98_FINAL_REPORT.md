# Phase 98 — Corrected Uniform Split-Prime Hypothesis

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 98 corrects the
uniform hypothesis shape on the UB side:

- Phase95's `UniformPrimeIdealUpperHypFour` bounds
  π_K(X)=#primeIdealsLe ≤ C·X/logX uniformly in ℓ. This is
  wrong-shaped: degree≥2 prime ideals over small primes swamp
  π_K(X) (e.g. X≍ℓ²: ≳[K]·π(√X)≫X/logX heuristically), so the
  hypothesis is expected false and Phase95/97 assemblies via
  it are vacuous. (No formal disproof claimed.)
- Corrected `UniformSplitPrimeUpperHypFour k`: split primes
  directly ≤ C·X/(ℓ²·logX) uniformly for ℓ≤√X·logX — the
  Chebotarev-density shape (1/[K_ℓ]≍1/ℓ²).
- `UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour`:
  assembly from Phase97 E′ bridges (exceptions discharged)
  with split bound used directly (no degree/hkpow steps).
- Capstones `A_six/ten_infinite_of_uniformSplit_abc_HTAD`
  under UniformSplitPrimeUpperHypFour + abc + HTADFour.

Deliverable (4) from the phase plan (π_K-form ⟹ split-form
implication, ~124 lines found compiling in-session) was
dropped for budget; scheduled as Phase 99 lemma file.

Remaining walls: uniform split-prime upper bound (effective
Chebotarev, GRH-strength range), abc, HTADFour.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase98SplitUniform.lean`, 3 theorems + 1 def)

Key: `UniformSplitPrimeUpperHypFour` (def),
`UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour` (headline),
`A_six_infinite_of_uniformSplit_abc_HTAD`,
`A_ten_infinite_of_uniformSplit_abc_HTAD`.

Audit total: **2063 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8934 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **2063** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase98_verify_suite.py`: **exit 0**, `PASS` (9 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split-prime bound;
  abc; HTADFour. (π_K-form hypothesis: documented wrong-shaped.)

## 5. Honest assessment

The UB-side input is now stated in its correct, weakest
shape. Its truth is effective Chebotarev uniformity in the
ℓ-family to ℓ≤√X·logX — GRH-strength, no Mathlib input.
Phase 99 closes the implication-loop documentation lemma.

## 6. Recommendation

Commit Phase 98. Next: Phase 99 implication lemma + HTAD scout.
