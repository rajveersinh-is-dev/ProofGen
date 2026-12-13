# Phase 226 — Kummer round 8: χ² reductions, Hecke rate audit, Eisenstein domain

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `6324755` (Phase 225).

## Results (Muse Ember 1.1 Max subagents)

| File | Tier | Key content |
|---|---|---|
| `Phase226KChiSq.lean` | **A/B** | Exact `χ²_{k,ℓ} = OffEq − Harm + diag` (no principal floor for a=k), `χ² = EP − N²/(2ℓ)`, and **`KChiSqOnly225 ⟺ EqualValueKHyp226`**; documented that the uncentered bound is NOT equivalent (centering essential per truth gate); trivial bounds `Σχ² ≤ X²/2+7XlogX+…` with exact gap identities. |
| `Phase226FourPart.lean` | **A** | `μ_ℓ` Parseval `Σ_{0<j<ℓ}‖S_j‖² = ℓ·Σ_v(N_v−N/ℓ)²`; ℓ=3 exact `= (3/2)(N₁−N/3)² + D²/2`; **`FourPartHyp225 ⟺ FourCubicSumHyp226`** (same C, X₀); master via both. Corrections: the `j=1`-only form is false as an iff; `CubicCharSumSmall225` alone is not FourPart at ℓ=3. |
| `Phase226HeckeRate.lean` | **A (Re>1) + cond.** | `χ₃` constructed with Mathlib instantiations; split/inert classification; local-factor identity; **`ζ_ℚ(ω)(s) = ζ(s)·L(s,χ₃)` for Re s>1** proved; sharp-width discharges the ZFR conjunct of the Phase 199 input. GAP proved: χ₃ cannot separate ω,ω² (counterexample p=7), so `HeckeThreeRate225` needs a cubic ray-class rate (named `CubicHeckePsiRate226`), not implied by the factorization. |
| `Phase226Reciprocity.lean` | **A** | **`EuclideanDomain ℤ[ω]` instance built in Lean** (ring via `CommRing.ofMinimalAxioms`, rounded-division Euclidean property `N_Q(error) ≤ 3/4`), hence PID/UFD; norm multiplicative; **2 is inert and prime** (correcting the λ-speculation); `λ²=−3ω`, `3=−ω²λ²`; primary elements; cubic symbol defined with **full supplementary law at 2 proved**; bridge to `CubicReciprocityHyp224` from 3 named inputs (`CubicReciprocityHyp226`, `SplitPrimaryHyp226`, `CubicSymbolTwoResidueHyp226`). |
| `Phase226Shortcut3.lean` | **A + C** | The fixed-modulus shortcut REFUTED at three points (modulus does not determine the symbol: 7 vs 31 mod 24; periodicity is a coherence assumption; type-wrong for ℓ>φ(4|k|)). Exact threshold split proved; BV range cannot close at any B; a WideBV-strength input would close `KChiSqOnly225` (conclusion-strength). |

Lead integration: two rounds of shifting "failed to read file" errors were again stale `lean` processes (~17 GB); killed and the build passed (18,936 jobs).

## Verification evidence

- `lake build`: **exit 0**, **18936 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **23707** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase226_verify_suite.py`: **exit 0**, PASS (31 checks).

## Kummer state

Still open. Named set: `KChiSqOnly225 ⟺ EqualValueKHyp226`, `FourPartHyp225 ⟺ FourCubicSumHyp226`,
plus the ℓ=3 reciprocity/Hecke-rate inputs (cubic reciprocity itself, the cubic ray-class rate).
The Eisenstein `EuclideanDomain` and the supplementary law at 2 are now formalized. Erdős 479 remains open.
