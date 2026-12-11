# Phase 176 — Two-Sided Conversion Completed (tier A)

**Outcome: two-sided π↔ψ conversion proved with explicit
constants. APDevSmall not claimed (ℓ-independent residuals).**

New file `Phase176PiPsiConv.lean` (10 theorems):
- θ from ψ-rate: `thetaAP_sub_div_totient_le176`,
  `thetaAP_floor_sub_div_totient_le176` (ψ=θ+ppCorr, ppCorr≤√n·logn).
- `intervalIntegrable_log_sq_inv176` (1/log²t on [a,b], endpoints>1);
  **blocker (i) fixed**: `integral_log_sq_split176` via
  `integral_add_adjacent_intervals` with explicit a=2,b=√x,c=x and
  justified integrability.
- `integral_log_sq_le176`: `∫_2^x dt/log²t ≤ 4x/log²x+4√x`;
  `integral_sqrt_mul_log_div_log_sq_le176`: `∫√t·logt/(t log²t)≤4√x`
  (FTC on 1/√t).
- **blocker (ii) fixed**: `intervalIntegrable_thetaAP_abel176` via
  `funext` rewrite into Phase 175's syntactic form.
- `integral_abel_dev_le176`: `|∫(θ−t/φ)/(tlog²t)| ≤ E/log2+4√X+2`.
- **Headline** `piAP_sub_main_le176`: `{X q a} (hX:2≤X) (hq:1≤q)
  {E} (hE:PsiAPDevBound175 X q a E)`:
  `|π(X;q,a)−X/(φ(q)logX)| ≤ E/logX+E/log2+4X/log²X+11√X`.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9218 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20925** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase176_verify_suite.py`: **exit 0**, `PASS` (16 checks).

## Recommendation

Commit Phase 176. Next: Phase 177 sharp zero-free width attempt
(1/log|t|, classical 3-4-1 + Borel–Carathéodory) with honest tiers;
a scout of Mathlib BC/log-derivative APIs first.
