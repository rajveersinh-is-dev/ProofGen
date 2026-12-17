# Phase 173 — Principal ψ-Rate (tier B+C)

**Outcome: G1 not proved; contour obstruction proved; μ-transfer
insufficiency documented (analysis only).**

New file `Phase173PsiRate.lean` (22 theorems):
- Λ-Perron kernel error series ≤ `200·X(1+logX)²/T`
  (Phase 163 kernel with μ→Λ, |Λ(n)|≤log n).
- **Contour obstruction** `psiContourErr173_lower173`: for every
  T≥2 (X large), `psiContourErr173 Cd2 X T ≥ c·X·(logX)^{2/5}`.
  Case split: small T ⟹ Perron term `X(logX)²/T` large; large T
  ⟹ `δ(T)·logX ≤ 1` so `X^{1−δ}≥X/e` and the vertical term is
  `≳T·X·polylog` with `T ≳ (logX)^{8/5}`. Hence the requirement
  `T≫(logX)²` (Perron) and `T≪(logX)^{8/5}` (vertical) is
  incompatible at β=5/8: **this contour route cannot yield G1**
  (honest route-bound negative result, not falsity of the rate).
- **μ-transfer identity** `lam_eq_sum_log_mul_mu173`
  (Λ(n)=Σ_{d|n} log d·μ(n/d) via `log_mul_moebius_eq_vonMangoldt`)
  and `psiNat173_eq_sum_mu173`
  (`ψ(X)=Σ_{e≤X} μ(e)·Σ_{m≤X/e} log m`); with Stirling-type sums
  the transfer from the Mertens rate `(logX)^{−1/3}` costs
  `≍X(logX)^{5/3}`, far above `X/(logX)²` (insufficiency recorded).
- **Conditional sharp-width route: documented analysis only,
  NOT formalized** (the prover was cut off before this section;
  no `SharpWidth173`/`LogDerivBoundHyp173` declarations exist).
  Planned argument: rectangle zero-free `1−c/log(T+2)` + ζ'/ζ
  polylog ⟹ ψ-rate `O(X/(logX)²)` at `T=exp(√(logX))`. Header
  corrected to match the formalized content exactly.

G1 remains OPEN; no ψ-rate is claimed unconditionally.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9212 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20880** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase173_verify_suite.py`: **exit 0**, `PASS` (28 checks).

## Recommendation

Commit Phase 173. Next: Phase 174 (G2 conductor grouping
induced↔primitive for psiChi mod 2ℓ, via Gauss-sum/primitive
decomposition lemmas), then G3 two-sided π↔ψ.
