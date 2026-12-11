# Phase 162 — Small-Im Transfer (tier A: Perron-only rate)

**Outcome: quantitative Mertens rate under `PerronHyp157` only.
Unconditional rate still needs truncated Perron (Phase 163).**

New file `Phase162SmallIm.lean` (11 theorems):
- `exists_norm_riemannZeta₁_ge_of_mem_rectangle`: ∃c₁>0,
  c₁≤‖G‖ on `[1,2]×[−2,2]` (extracted from Phase 161 proof).
- `exists_norm_deriv_riemannZeta₁_le_of_mem_rectangle`: ∃CG>0,
  ‖G'‖≤CG on `[1/2,3/2]×[−2,2]` (ContDiff.continuous_deriv_one).
- `delta159≤1/(1536·log(T+2))`; explicit
  `T0=max 2 (exp(CG/(768c₁)))` with `CG·delta159 Cd2 T≤c₁/2`, T≥T0.
- **Transfer (rectangle form):** ∃T0≥2 K0>0, ∀T≥T0, ∀s with
  `1−delta159 Cd2 T≤Re≤2`, `|Im|<2`: ζ(s)≠0 ∧ ‖invZeta‖≤K0
  (MVT on convex rectangle: ‖G(s)−G(1+it)‖≤CG·δ(T)≤c₁/2;
  ‖invZeta‖=(‖s−1‖/‖G‖)≤3/(c₁/2)). Segment form as corollary.
  Rectangle form needed: Phase 157 rectangle lemma requires
  ζ≠0 on whole rectangle, not only σ₀ segment (documented).
- Assembly v4 `mertensReal_abs_le_contourErr162` (T≥T0) +
  balance (Phase 161, T(N)≥T0 absorbed in N0).
- **Headline** `exists_mertensReal_abs_le_div_log_rpow_v3_of_perron`:
  `(hP : PerronHyp157 Cp) ⟹ ∃Cd2 K C N0, ∀N≥N0,
  |mertensReal N| ≤ C·N/(log N)^{1/3}` — **PerronHyp157 only**.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9188 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20639** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase162_verify_suite.py`: **exit 0**, `PASS` (17 checks).

## Recommendation

Commit Phase 162. Next: Phase 163 discharge `PerronHyp157`
(truncated Perron for μ) ⟹ unconditional Mertens rate; fallbacks
honest tiers (kernel identity/bounds, Dirichlet-series input).
