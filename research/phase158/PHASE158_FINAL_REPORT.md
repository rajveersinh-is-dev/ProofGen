# Phase 158 — Sharper ZFR Width (tier A, β=5/8)

**Outcome: ZFR width exponent sharpened below the contour
threshold. No Mertens rate yet (Phase 159).**

New file `Phase158SharpWidth.lean` (8 theorems):
- Gaussian sup for 3/2: `((|t|+2)√(|t|+2))(4+log)exp(−(t−t₀)²) ≤ 48·[same at t₀]`.
- **Exact Re=0 boundary:** `‖G(it)‖≤A0·((|t|+2)√(|t|+2)(4+log(|t|+2)))`.
- Hadamard on [0,1] v2 ⟹ `‖ζ‖≤C(|Im|+2)^{(1−σ)/2}(4+log)` —
  θ(σ)=(1−σ)/2, exponent 1/8 on [3/4,1] (log exponent exactly 1).
- **Derivative θ=5/32:** `∃Cd2≥1, ‖ζ'(w)‖≤Cd2(|Im|+3)^{5/32}(4+log(|Im|+3))`
  on [3/4,5/4], |Im|≥2 (Cauchy radius 1/16, mirroring Phase 156;
  variable-radius optimization to θ=1/8 unnecessary).
- `mvBoundHyp_of_deriv_bound_interp01_v2` discharges
  `MVBoundHyp D2`, `D2(t)=Cd2(|t|+3)^{5/32}(4+log(|t|+3))`.
- **Headline ZFR v2** `exists_riemannZeta_ne_zero_interp01_v2`:
  width `1/(1536·log(|t|+2)·(D2 t)⁴)`, polynomial part
  `(|t|+3)^{−5/8}` ⇒ **β=5/8<1** (vs Phase 156 β=5/4).

With β<1 the Phase 157 balance closes in principle: choose
`logN≪T≪(logN)^{1/β}` (e.g. `T=(logN)^{4/3}`) so Perron term
`NlogN/T=o(N)` and vertical term `NTN^{−δ(T)}=o(N)`
(`δ(T)logN≍(logN)^{1/6}/polylog→∞`). Phase 159 formalizes this
under the Phase 157 named hypotheses (adapted δ₂).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9180 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20593** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase158_verify_suite.py`: **exit 0**, `PASS` (14 checks).

## Recommendation

Commit Phase 158. Next: Phase 159 conditional quantitative
Mertens rate at β=5/8 (balance lemma + rate under
`ZetaInvBoundHyp`/`PerronHyp`-type named hypotheses).
