# Phase 179 — Perron Rectangle (tier B)

**Outcome: ψ-rate now from three named inputs only.**

New file `Phase179PerronRect.lean` (21 theorems):
- **Λ Perron inversion:** `hasSum_lamC179` (HasSum of Λ terms =
  −ζ'/ζ for Re>1), `perronIntegrand_eq_tsum179`,
  `perron_integral_eq_tsum179` (interchange),
  `perron_corrected179`: `‖(ψ(X)−Λ(X)/2) − (2π)⁻¹∫_{c−iT}^{c+iT}F‖ ≤
  200·X(1+logX)²/T` at `c=1+1/logX` (Phase 173 kernel bound).
- **Rectangle identity:** `boundary_inv_rect_general179`
  (`∫_∂ 1/s = 2πi` for a<0<b), `boundary_inv_shift179` (1/(s−1)),
  `G179` (pole removed: `X^s/s·(−ζ'/ζ) − X/(s−1)`, continuity at 1
  via `ζ'/ζ=−1/(s−1)+ζ₁'/ζ₁`), `boundary_perronIntegrand179`
  (`bottom−top+i·right−i·left = 2πi·X` under `0<σ₀<1<c` and
  rectangle zero-freeness, Cauchy–Goursat), `norm_perron_edge179`.
- **Assembly:** `perronRectAux179` (PerronRect inequality for
  `c'/log(T+2)≤1/2` plus extra `Λ(X)/2`);
  **headline** `psiRate_of_sharp179`: `psiRate173` from
  `SharpWidth173` + `LogDerivBound177` + `SmallLogDerivHyp178`
  (+ `c'≤c`, nonnegativities).

Blockers: (1) `δ>1/2` rectangle reaches `Re<1/2,|Im|<2` (ζ≠0
beyond Mathlib; first zero |Im|>14 not formalized); (2) jump
`Λ(X)/2` absorbed in rate constant (`≤logX` vs `2X` eventually).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9264 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20991** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase179_verify_suite.py`: **exit 0**, `PASS` (27 checks).

## Recommendation

Commit Phase 179. Remaining walls (need direction): `SharpWidth173`/
`LogDerivBound177` discharges (Hadamard factorization; polynomial
1/ζ circularity), APDevSmall averaging (BDH), Kummer remainder,
SignedEquid, AbcPow10.
