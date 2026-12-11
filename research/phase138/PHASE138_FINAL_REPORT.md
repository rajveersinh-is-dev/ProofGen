# Phase 138 — SignedEquid Second Moment (reduction + barrier)

**Outcome: reduction proved; SignedEquidHypFour NOT discharged.**

New file `Phase138SignedMoment.lean` (23 theorems):
- Route (A) assessed/blocked: regrouping by (ℓ,a) groups makes
  coefficients χ-independent but still (ℓ,a)-dependent; per-group
  sharp-sieve bound pays 8(N+Q²) per group with cross-collision
  moment left — no gain. Group pieces proved
  (`group_double_sum_eq_coeff_sum` etc.).
- Route (B): `SecondMomentHypFour k` (eventually
  `N_X · weightedCharSecondMoment ≤ (main/2)²`) and
  `PairsSecondMomentHypFour k` defined;
  `signedEquidFour_of_secondMomentHypFour` and
  `..._of_pairsSecondMomentHypFour` proved. CS steps exact:
  per-prime `|err_p|² ≤ (φ_p−1)·SM_p` with
  `SM_p = pairs_p/φ_p − main_p²` (Parseval); over-p factor N_X
  absorbed into hypothesis (documented: at natural scale
  weighted moment ≳ main, so hypothesis needs ≤ main²/(4N_X)
  — far beyond natural scale; repackaging, not discharge).
- Route (C): `signedEquidFour_of_defectSq_le_of_eventual`,
  isLittleO variant, CS-equality barrier lemma, and
  `card_le_mainFour_div_four_of_pairs_bound` quantifying the
  √N_X loss precisely.

Walls now: AveragedChebotarev, AbcPow10, SecondMomentHypFour
(equivalent-strength repackaging of SignedEquid). Erdős 479 open.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9050 jobs)`;
  0 errors, 0 `sorry` warnings (1 style linter on haveI).
- Axiom audit: **exit 0**, **19823** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase138_verify_suite.py`: **exit 0**, `PASS` (29 checks).

## Recommendation

Commit Phase 138. Next: Phase 139 AbcPow10 bypass attempt (k=4^a).
