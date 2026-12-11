# Phase 178 — ψ-Rate from Sharp Package (tier B)

**Outcome: `psiRate_of_sharp178` proved conditional; Perron-rectangle
derivation remains (Phase 179).**

New file `Phase178PsiRateSharp.lean` (33 theorems):
- Named hyps: `SharpWidth173 c'` (0<c' ∧ rectangle zero-free),
  `SmallLogDerivHyp178 Cpp Bs` (|Im|≤2 compact piece),
  `PerronRectHyp178 c'` (Perron inversion + shifted-rectangle bound
  stated with actual integrals), `LogDerivBound177 c A B`.
- `exists_sharpWidth173`: Phase 177 LogDeriv + ZeroPrincipalPart
  ⟹ SharpWidth173 (bridge).
- Quantitative pieces PROVED:
  - `vertical_integral_bound178`: vertical segment bounded via
    sharp ZFR + logDeriv.
  - `horizontal_integral_bound178` (+ `horizontal_integral_one178`):
    horizontal segments.
  - `exp_decay_mul_pow_le178`: exp(−u)·u^k bounded.
  - `exists_psiSharpErr178_le`: all three terms ≤ C·X/log²X at
    `T(X)=exp(η√logX)` (η=min(c'/4,1/2); `four_le_div_eta178`:
    c'/η≥4>2; δ·logX≥2√logX).
  - `tendsto_residue178`: `(s−1)·X^s/s·(−ζ'/ζ)(s)→X`.
- **Headline** `psiRate_of_sharp178`:
  `(hLD)(hZFR)(hSmall)(hPerron) ⟹ psiRate173`
  (`∃C X0, ∀X≥X0, |ψ(X)−X| ≤ C·X/(logX)²`).

Gap (pinned): `PerronRectHyp178` not derived in Lean: needs
(a) Λ Perron inversion (L-series interchange for −ζ'/ζ, mirroring
`perron_integral_eq_tsum163`) and (b) rectangle identity for
`X^s/s·(−ζ'/ζ)` (residue X at s=1 formalized; s=0 outside since
σ₀>0).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9262 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20970** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase178_verify_suite.py`: **exit 0**, `PASS` (39 checks).

## Recommendation

Commit Phase 178. Next: Phase 179 derive `PerronRectHyp178` from
existing Phase 163/173 machinery (Λ inversion + rectangle identity)
⟹ `psiRate_of_sharp` unconditional in its three remaining named
inputs only.
