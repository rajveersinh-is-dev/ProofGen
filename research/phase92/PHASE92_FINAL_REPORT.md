# Phase 92 — Signed (HTAD) Capstone Rewiring

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 91 scout showed the
absolute error hypothesis `errSumFour = o(mainFour)` is
heuristically false (Parseval: err_p ≥ √(main_p(1−main_p)) on
sector primes with ω≤φ; per-prime barrier sharp at ω=1) and
not derivable from density/UB inputs (disjoint objects:
badFour vs character sums over divisors of 4^p−k).

Phase 92 rewires the capstones to the signed route:
`A_six/ten_infinite_of_UBAvg_abc_HTAD` under exactly
`UBAveragedHypFour k` + `AbcConjecture` + `HTADFour k`
(`nuSumFour − mainFour = o(mainFour)`, signed equidistribution,
OPEN), via Phase23 bridge
`solutionSet_infinite_..._of_HTADFour` (counting discharged
Phase90, sector density Phase80, divergence Phase40).
Phase90 err-route capstones remain as strictly-stronger variants
(absolute ⟹ signed via Phase23 `HTADFour_of_isLittleO_err`).

Obstruction lemma `sum_sector_errFour_ge_sqrt`: on sector primes
with ω(p)≤φ(d_p), ΣerrFour ≥ Σ√(main(1−main)) (Phase21 per-prime
Parseval bound summed) — machine-checked documentation of why
absolute err=o(main) fails on the sector subsequence. Does NOT
disprove the averaged clause (ω≤φ assumed; exceptional weight
open).

Remaining walls: averaged UB (ℓ-uniform effective density),
abc, HTADFour (signed equidistribution of prime divisors of
4^p−k). Phase 93: HTAD capstone batch for k=18,36,−6,30.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase92SignedCapstone.lean`, 3 theorems)

Key: `A_six_infinite_of_UBAvg_abc_HTAD`,
`A_ten_infinite_of_UBAvg_abc_HTAD`, `sum_sector_errFour_ge_sqrt`.

Audit total: **1979 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8924 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **1979** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase92_verify_suite.py`: **exit 0**, `PASS` (9 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; averaged UB; abc; HTADFour
  (signed equidistribution); err=o(main) (heuristically false).

## 5. Honest assessment

Hypothesis quality improved: HTAD is plausible (signed
cancellation) where err-o was likely false. Remaining inputs
are each GRH-strength-or-beyond open problems; no algebraic
gaps remain anywhere in the chain.

## 6. Recommendation

Commit Phase 92. Next: Phase 93 HTAD batch for remaining k.
