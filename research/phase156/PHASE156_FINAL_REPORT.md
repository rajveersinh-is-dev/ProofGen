# Phase 156 — Left Interpolation + MV Discharge (tier A)

**Outcome: unconditional ZFR width improved; sharp width open.
No unconditional infinitude proved.**

New file `Phase156Interp01.lean` (12 theorems):
- A priori G bound on `[0,1]`: `∃A≥480e³, ‖G‖≤A(|Im|+2)⁷(4+log)`
  (Phase 153 strip pieces ×‖z−1‖; compactness for |Im|≤2).
- Re=0 boundary: `‖G(it)‖≤A0(|t|+2)²(4+log)` (k₀=2 used).
- Localized Hadamard on `[0,1]` ⟹
  `‖ζ(z)‖≤C(|Im|+2)^{1−Re}(4+log(|Im|+2))` (0≤Re≤1, |Im|≥1);
  on `[3/4,1]` exponent ≤1/4.
- **Derivative bound:** `∃Cd≥1, ‖ζ'(w)‖≤Cd(|Im|+3)^{5/16}(4+log(|Im|+3))`
  on `3/4≤Re≤5/4`, `|Im|≥2` (Cauchy radius 1/16; θ=5/16 proved).
- **`mvBoundHyp_of_deriv_bound_interp01`**: discharges Phase 151
  `MVBoundHyp D`, `D(t)=Cd(|t|+3)^{5/16}(4+log(|t|+3))`.
- **Headline ZFR:** `exists_riemannZeta_ne_zero_interp01`:
  ζ(s)≠0 for |Im|≥2, Re s ≥ 1 − 1/(1536·log(|Im|+2)·D(Im)⁴),
  width ≍1/(|t|^{5/4}(log|t|)⁵) — improvement factor
  ≍|t|^{24−5/4}/(log|t|)⁴ over Phase 153 (constants aside).

Constants Cd, A, A0 are existential (compactness-derived, as in
Phase 155); D and the width are explicit functions of Cd.
Sharp `1/log|t|` width still needs `D≪log|t|` (open).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9176 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20565** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase156_verify_suite.py`: **exit 0**, `PASS` (18 checks).

## Recommendation

Commit Phase 156. Next (roadmap Track Z): Phase 157 quantitative
Mertens rate by contour shift from the improved ZFR (needs
ζ'/ζ bounds on the shifted contour; width (log T)^{−5/4}·|t|^{-5/4}...
state the proved width honestly in the contour bookkeeping).
