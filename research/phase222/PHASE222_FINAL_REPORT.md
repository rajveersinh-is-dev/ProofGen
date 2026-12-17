# Phase 222 — Kummer round 4: named-input attacks

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `bf51de7` (Phase 221).

## Results (Muse Ember 1.1 Max subagents)

| File | Tier | Key content |
|---|---|---|
| `Phase222ChiSq.lean` | **A** | Exact `χ² = diag + offDiag` (`diag = ((2ℓ−1)/(2ℓ))N_ℓ`); diagonal `Σ diag ≤ 4XlogX` hence eventually `≤ X^{3/2}/(logX)⁶`; `DyadicChiSqHyp221 ⟺ OffDiagChiSqHyp222` (both directions, trivial baseline `X²/2+…`). Large sieve inapplicable (documented). |
| `Phase222BDH.lean` | **B** | Exact regrouping `Σ_ℓ w_ℓ Σ_{d|2ℓ} F_d = Σ_d (Σ w_ℓ)F_d`; inner weights `≤ 2H/d` (medium `≤ (1+½loglogX)/d`); medium BDH sum reduced to a single-d sum under named `GroupedSqHyp222`; `KummerBDHHyp221` from `SingleDSumHyp222` + diagonal; sharp width restated (Riemann only); large-sieve single-d bound proved but at wrong scale `(logX)^{A+2}loglogX`. |
| `Phase222Dedekind.lean` | **A/B** | **R4 proved unconditionally**: `#ramifiedPrimes(M4 ℓ k) ≤ 32·ℓ⁴` via discriminant exponent bounds (tower formula), needing the trap `ramifiedPrimes = all divisors`; `DedekindNZHyp222D` assembly for `0<A<1/4` conditional on named `UniformZetaInputs222D` + `NewmanBridge222D`. |
| `Phase222Tranches.lean` | **A/B** | Multiple unconditional bounds (`dev ≤ X/ℓ+2`, `#smallRange ≤ 2(logX)^{1/4}`, large-range trivial sum with quantified gap); two sketched implications checked and REFUTED as stated; `KummerSignedRemainder220_of_tranches222` from 3 named inputs (+BDH variant). |
| `Phase222Shortcut.lean` | **A** (conditional on named pair hyp) | Exact pair orthogonality `Σ_{j≠0}‖S_j‖² = Σ_{p,p'}(2ℓ[z_p=z_{p'}]−1)`; exact `χ² = OffEq − Harm + Diag`; `bdhTerm ≤ 2ℓχ²`; harmonic bound `≤ 4X²/log²(1+loglog/2)`; `EqualValuePairHyp222 ⟹ KummerBDHHyp221` and `⟹ KummerSignedRemainder220`. |

## Verification evidence

- `lake build`: **exit 0**, **18898 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **23125** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase222_verify_suite.py`: **exit 0**, PASS (31 checks).

## Kummer state

`KummerSignedRemainder220` now follows from each of several single named inputs:
`OffDiagChiSqHyp222` (≡ `DyadicChiSqHyp221`), `EqualValuePairHyp222`,
`SingleDSumHyp222` (+ `GroupedSqHyp222`), or the three-tranche package.
All remain open; the recurring wall is ℓ-orthogonality across the fields
`ℚ(ζ_{2ℓ})`. Erdős 479 remains open.
