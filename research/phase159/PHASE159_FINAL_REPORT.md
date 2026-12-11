# Phase 159 — Conditional Mertens Rate at β=5/8 (tier A conditional)

**Outcome: quantitative Mertens rate proved under named
hypotheses; unconditional rate still open.**

New file `Phase159MertensRate2.lean` (14 theorems):
- δ₂/ZFR rectangle v2: `delta159≍T^{−5/8}`-type lower bound
  `delta159 ≥ 1/((1536·50·54⁴·Cd2⁴)(T+3)^{29/40})` (crude log
  absorption), `delta159·logN ≥ c0·(logN)^{1/30}` at
  `T=(logN)^{4/3}` (exponent `1−(4/3)(29/40)=1/30>0`).
- Named hyp `ZetaInvBoundHyp159 Cd2 A K` (strip `1/ζ` bound on
  `[1−width159,2]`); `PerronHyp157 Cp` reused verbatim
  (δ-independent, verified).
- Assembly `mertensReal_abs_le_contourErr159` (Phase 157
  rectangle lemmas reused, σ₀=1−delta159(T)).
- Balance `exists_contourErr159_le_div_log_rpow` at
  `T(N)=(logN)^{4/3}`: Perron ≲N/(logN)^{1/3}, vertical squeeze
  via `tendsto_pow_mul_exp_neg_atTop_nhds_zero 60` composed with
  `δ·logN→∞`, horizontals o(1) relative.
- **Headline:** `exists_mertensReal_abs_le_div_log_rpow`:
  under `ZetaInvBoundHyp159 Cd2 A K` + `PerronHyp157 Cp`,
  `∃C N0, ∀N≥N0, |mertensReal N| ≤ C·N/(logN)^{1/3}` (rpow 1/3).

Remaining named inputs: strip `1/ζ` lower bound
(`ZetaInvBoundHyp159`, Borel–Carathéodory target, Phase 160)
and truncated Perron (`PerronHyp157`, Mathlib-absent).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9182 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20607** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase159_verify_suite.py`: **exit 0**, `PASS` (20 checks).

## Recommendation

Commit Phase 159. Next: Phase 160 discharge
`ZetaInvBoundHyp159` via Borel–Carathéodory lower bound for
`|(s−1)ζ(s)|` in the ZFR strip (upper bounds Phase 155/156/158
+ zero-free Phase 158 v2), leaving only `PerronHyp157` named.
