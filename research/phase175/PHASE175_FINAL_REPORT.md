# Phase 175 — π↔ψ Components (tier C+)

**Outcome: conversion components proved; main theorem not completed.**

New file `Phase175PiPsi.lean` (13 theorems):
- `thetaAP_le_psiAP`; exact
  `psiAP_eq_thetaAP_add_ppCorr175` (`ψ=θ+Σ_{p^k≤X,k≥2,p^k≡a}log p`);
  `ppCorr175_nonneg`, `ppCorr175_le_sqrt_mul_log` (≤√X·logX).
- **Exact AP Abel identity** `piAP_eq_thetaAP_div_log_add_integral175`
  (`X≥2`): `π(X;q,a)=θ(X;q,a)/logX+∫₂^X θ(⌊t⌋₊;q,a)/(t·log²t)dt`
  via Mathlib `sum_mul_eq_sub_integral_mul₁`.
- `integral_one_div_mul_log_sq_le175` (≤1/log2);
  `intervalIntegrable_abelStep175`.
- Named input `PsiAPDevBound175 X q a E`.
- Trivial pieces `sum_Icc_zero_thetaAP175`, `sum_Icc_zero_psiAP175`,
  `thetaAP_nonneg`, `lam_zero175`, `log_two_ge_half175`,
  `log_ten_ge_two175`.

Not completed: main two-sided conversion
`|π−X/(φlogX)| ≤ E/logX+E/log2+4X/log²X+6√X` under
`PsiAPDevBound175 X q a E` (technical blockers: integral additivity
across √X split; HAdd/LE instance gluing). No APDevSmall claim:
per-level residuals are ℓ-independent, 1/ℓ-weighted sum X/log.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9216 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20915** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase175_verify_suite.py`: **exit 0**, `PASS` (19 checks).

## Recommendation

Commit Phase 175. Next: Phase 176 completion of the two-sided
conversion (technical: split integral by additivity lemma applied
explicitly; avoid instance-heavy gluing by stating intermediate
identities separately), then APDevSmall assessment.
