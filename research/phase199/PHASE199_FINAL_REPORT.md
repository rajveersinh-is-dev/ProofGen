# Phase 199 — ψ-rate assembly and local-count audit

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `bf25be2` (Phase 198,
18790 jobs, 21502 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase199PsiRateAssembly.lean` | **B** | Named `VerticalLogDerivBound199 Cv` (Phase-197 ZFR at `c` + vertical `∫‖ζ'/ζ‖ ≤ Cv·T·log²`); balance core `exp(−εL/log²L)·(1+L)^k ≤ C/L²` proved; vertical piece `≤ 2X^{σ₀}·Cv·T·log²`, left-edge balance `≤ K·X/log²X` at `T=log⁴X`; Perron term `≤800X/log²X`; rectangle zero-free off `s=1`; contour error balance proved. |
| `Phase199LocalCountAudit.lean` | **A/B/C** | Product-based local count audited: tail lower bound `exp(−(15/2)‖z‖²K)` (separation `‖ρ‖ ≥ 2` named as `ZeroNormTwo189`), local-unit two-sided estimates, Jensen gives `count(ρ₀,R/2) ≤ w₀ + (w₀/T + 15(T+1)²K)/log 2`; formalized obstruction `localZeroCount184_not_from_jensen199`: the `T²K` error is radius-independent and cannot reach `h log T` for `h ≤ 1`. |

## Key verdicts

- The Hadamard-product/Jensen route **cannot** prove
  `LocalZeroCountHyp184` (proved obstruction, not a gap).
- The ψ-rate assembly now has the full balance arithmetic and all
  contour pieces except: (i) `|Im| ≤ 2` rectangle zero-freeness
  (first zero not formalized), (ii) horizontal-edge strip bound
  (= the local-count wall), (iii) final wiring.

## Verification evidence

- `lake build`: **exit 0**, **18794 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21539** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase199_verify_suite.py`: **exit 0**, PASS (13 checks).

## Wall-1 assessment after this phase

Every route to the sharp `1/log` width now bottoms out at the same
two mathematically deep inputs: zero repulsion / a lower bound for
`‖Ξ‖` near zeros (equivalently the local count), and `|Im| ≤ 2`
nonvanishing (first zero). Both are classical-hard, not
Mathlib-missing. The tree nevertheless contains, unconditionally:
Hadamard factorization of Ξ, partial fractions for ζ'/ζ, the
principal part, and a `(log)²`-width zero-free region.
