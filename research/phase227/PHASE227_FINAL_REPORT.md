# Phase 227 — Kummer round 9: reciprocity progress, exact reductions

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `fee4a85` (Phase 226).

## Results (Muse Ember 1.1 Max subagents)

| File | Tier | Key content |
|---|---|---|
| `Phase227CubicReciprocity.lean` | **B+** | **`SplitPrimaryHyp226` PROVED** (existence of a prime above `p` via Cauchy in `F_p`, then `p` non-irreducible, factor norm `p`; primary associate via mod-3 unit table). **`CubicSymbolTwoResidueHyp226` is FALSE as stated** (junk at `π=2`) and a corrected version is PROVED (`cubicSymbol_two_eq_zero_iff_cubicResidue227`). The full `(π/2)₃` criterion is PROVED (`=0/1/2` trichotomy). Cubic reciprocity itself: value at `π=2` proved, split case reduced to named `CubicReciprocityZero227` + `CubicReciprocityOne227`, and the bridge to `CubicReciprocityHyp224` proved from them. |
| `Phase227EqualValueK.lean` | **A** | Correction: fixed-ℓ PIT gives only `o(N²)`; the needed `χ²_ℓ ≤ C·N_ℓ` is GRH-strength. Heuristic identities proved; `Σ N_ℓ ≤ 8X logX`; exact reduction `UniformEquidK227 ⟹ EqualValueKHyp226 ⟹ KChiSqOnly225`; fixed-ℓ qualitative implication from a named hypothesis; Parseval chain. |
| `Phase227FourCubic.lean` | **A** | `[M4 ℓ k : ℚ] = ℓ(ℓ−1)` for every prime ℓ (exact, generalizing ℓ=3); fixed-ℓ PIT ⟹ `(N₁−N/ℓ)·logX/X → 0`; exact reduction `UniformChi227 ⟹ FourCubicSumHyp226`; adversarial-family obstruction `χ² ≥ c·X²/log²X` for all ℓ. |
| `Phase227CubicPsiRate.lean` | **A/B** | CM identification corrected and refuted at Euler factors (`a₇(E)=−4` vs pair trace `−1`); unconditional `p mod 3` table, `x²+3y²` norm facts, separation witness 7 vs 43, `Re S = (3/2)(F−A/3)`; conditional `CubicHeckePsiRate226 4` from reciprocity + named sector rates; named theta correspondence with local-factor instantiation. |
| `Phase227APDensity.lean` | **A + B** | New reduction `N_ℓ ≤ π(X;ℓ,1)` (monotonicity) brings prime-modulus theory in; Phase 164 three-term bound transported with exact loss `≍ X^{1/4}√logX` at `ℓ≍√X`; conditional uniform density from `UniformPsiMeanHyp164`; named `SelbergAPUpper227`; audit that `SharpWidth173` alone does not yield density. |

## Verification evidence

- `lake build`: **exit 0**, **18946 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **23828** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase227_verify_suite.py`: **exit 0**, PASS (31 checks).

## Kummer state

Still open. Newly proved: `SplitPrimaryHyp226`, the corrected symbol-at-2 residue criterion, the full `(π/2)₃` criterion, `[M4 ℓ k:ℚ]=ℓ(ℓ−1)` for all ℓ, and several exact reductions. Remaining named: `KChiSqOnly225` (⟺ `EqualValueKHyp226` ⟸ `UniformEquidK227`), `FourCubicSumHyp226` (⟸ `UniformChi227`), `CubicReciprocityZero227`/`One227`, `CubicHeckePsiRate226`, `SelbergAPUpper227`. Erdős 479 remains open.
