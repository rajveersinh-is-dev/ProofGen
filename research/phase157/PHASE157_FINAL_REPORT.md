# Phase 157 — Mertens Contour Shift (tier B/C: obstruction proved)

**Outcome: conditional assembly proved; quantitative rate
refuted at Phase 156 width. No rate claimed.**

New file `Phase157MertensRate.lean` (20 theorems):
- ZFR rectangle form: ζ≠0 for `2≤|Im|≤T`, `Re≥1−delta157 Cd T`,
  `delta157≍1/(T^{5/4}(log T)⁵)`, `delta157≤1/4`.
- `‖ζ(s)⁻¹‖≤2/(Re s−1)` for `1<Re≤2` (Phase 150 lower bound).
- Perron integrand `F(s)=x^s·s⁻¹·ζ(s)⁻¹` (Phase 149 extension at
  s=1): norm formula, differentiability off s=1, continuity on
  rectangle, rectangle Cauchy–Goursat bounds (vertical
  `≤2T x^{σ₀}K/σ₀`, horizontal `≤(c−σ₀)x^cK/T`).
- **Conditional assembly** `mertensReal_abs_le_contourErr157`
  under named `ZetaInvBoundHyp157` (strip `1/ζ` bound) +
  `PerronHyp157` (truncated Perron; both absent from Mathlib).
- **Obstruction** `contourErr157_ge`: for `log N≥1`,
  `(log N)^{4/5}≥2`, every `T≥2`:
  `contourErr157 ≥ min(Cp,(2π)⁻¹2K/e)·N·(log N)^{1/5}`.
  Balance at `T₀=(log N)^{4/5}`: Perron term `≳N(logN)^{1/5}`
  below, vertical term `≳N(logN)^{4/5}` above (since
  `δ(T)≤1/log N ⟹ N^{1−δ}≥N/e`). With width `≍T^{−5/4}`,
  `N logN/T` and `NTN^{−δ(T)}` cannot both be `o(N)`.

Mathlib inventory: no Perron/explicit formula, no quantitative
Wiener–Ikehara (Tendsto only), Borel–Carathéodory exists but no
holomorphic-log-ζ strip lower-bound API, no ψ(x)−x error term.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9178 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20585** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase157_verify_suite.py`: **exit 0**, `PASS` (26 checks).

## Recommendation

Commit Phase 157 (negative result recorded honestly). Next:
Phase 158 sharpen ZFR width exponent from 5/4 to <1 (exact
k₀=3/2 Re=0 boundary + optimized Cauchy radius ⟹ derivative
θ=1/8-type, width `≍1/(T^{1/2}polylog)`), after which the
Phase 157 contour balance closes (choose `logN≪T≪(logN)^{1/β}`).
