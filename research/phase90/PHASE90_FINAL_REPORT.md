# Phase 90 — IdealCountingHyp Proved for All Number Fields

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 90 assembles the
counting estimate:

`idealCountingHyp_proved : IdealCountingHyp K (1 − (finrank ℚ K)⁻¹)`
for every [Field K][NumberField K] — unconditional, θ=1−1/d.

Route (mixedSpace-direct, no realSpace comap): class reduction
(aux₁ replicated: card_mk_eq_card_principal_dvd), summatory =
Σ_classes (idealSummatory_eq_sum_class), per-class count via
card_isPrincipal_dvd_norm_le + Phase88 sandwich
(zlat_abs_ncard_smul_mul_covolume_sub_le at t=(x·N(J))^{1/d})
+ Phase89 tube bound (B=F₀−F₀): error O(x^{1−1/d}) per class;
κ = Σ_C classCoeff > 0 termwise (volume_normLeOne>0 via
regulator_pos). KMN corollary in Phase80 binder form; bonus
capstones `A_six/ten_infinite_of_UBAvg_abc` with counting
discharged (remaining: UBAveragedHypFour, AbcConjecture, err).

Remaining walls: averaged UB (GRH-strength uniform Chebotarev),
abc, error-term IsLittleO. Degree formula + counting + PIT
chain are all unconditional now.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase90IdealCounting.lean`, 12 theorems + 1 def)

Key: `card_mk_eq_card_principal_dvd`,
`idealSummatory_eq_sum_class`, `volumeReal_normLeOne_pos`,
`class_abs_sub_le`, `idealCountingHyp_proved` (headline),
`idealCountingHyp_KMN`, `A_six_infinite_of_UBAvg_abc`,
`A_ten_infinite_of_UBAvg_abc`.

Audit total: **1976 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8922 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **1976** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase90_verify_suite.py`: **exit 0**, `PASS` (18 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; averaged UB; abc; error bound.
  (Counting estimate: DONE, all fields.)

## 5. Honest assessment

The PIT side is fully discharged: continuation, nonvanishing,
and counting all proved. Remaining hypotheses for k=6,10
capstones: averaged UB (ℓ-uniform effective density to
√X log X), abc, err IsLittleO — each a hard open problem.
Phase 91 scouts whether err IsLittleO follows from UBavg +
sector density already in hand.

## 6. Recommendation

Commit Phase 90. Next: Phase 91 err-term derivability scout.
