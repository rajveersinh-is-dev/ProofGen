# Phase 224 — Kummer round 6: reciprocity, Hecke uniformity, single-d, truth gate

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `40fbec0` (Phase 223).

## Results (Muse Ember 1.1 Max subagents)

| Output | Tier | Key content |
|---|---|---|
| `Phase224CubicReciprocity.lean` | **A** | Exact `n = x²+27y² ⟺ n = N(a,b)` with **`6 ∣ b`** (sharp: `N(2,3)=N(−1,2)=7` not represented); prime primary form `p=x²+27y² ⟺ ∃ab, p=N(a,b) ∧ a≡2 mod 3 ∧ 6∣b`; `CubicReciprocityHyp224` proved *equivalent* to `EisensteinCubicFormInput223`; ℓ=3 bridge. |
| `Phase224HeckeUniform.lean` | **B/A-impl** | Hecke API audit (definitional only); fixed-ℓ qualitative results (degree ℓ−1, Galois, PIT, split density 1/(ℓ−1)) proved; `UniformHeckeHyp224 + reciprocity ⟹ summed NP χ² ≤ 2C²X²√X/(logX)³` (audited `X(logX)³` short of the dyadic target). |
| `Phase224SingleDPieces.lean` | **B/C** | Type I₂ bilinear identity with cut; `\|h(m)\| ≤ 12v`; `Σ a_n² ≤ 144v²X²(1+logX)`; weighted sieve bound `≤ F·1152·(X+Q²)v²X²(1+logX)`; exact quantified loss `23040·v²·X·(logX)^{B+2}`. Type II: **proved obstruction**: coprime support is vacuous for Q≥2, M≥1 (`not_coprimeBox224`), so the central bound applies to no nonempty dyadic box; named `TypeIIBoxDecomp224`. |
| `Phase224Shortcut2.lean` | **A** | `PrincipalPairHyp223 0 k` **proved unconditionally** (C=16) for all k; `EqualValuePairHyp222 0 k` from reciprocity + medium BV with the principal input removed; scale gap `(logX)^A` proved (needs Siegel–Walfisz-strength AP bound). |
| `research/phase224/computational/` | evidence | Truth gate (exact Fractions): `OffDiagChiSqHyp222` structurally FALSE for a=4 (principal `j=ℓ` term forces `χ² ≥ N²/(2ℓ)`; ratio grows like `√X(logX)⁴`); a=k undecidable at X≤1000; `EqualValuePairHyp222` literal medium range empty and truncated ratio grows like `(logX)³`. |

## Verification evidence

- `lake build`: **exit 0**, **18916 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **23326** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase224_verify_suite.py`: **exit 0**, PASS (25 checks).

## Kummer state

Named inputs have been reduced/repaired further: `PrincipalPairHyp223 0` is now proved; `OffDiagChiSqHyp222` is numerically structural-false in its `a=4` form (needs the `j=ℓ` exclusion that the Phase 220 signed split already carries); Type II coprime support is provably vacuous at medium Q. `KummerSignedRemainder220` remains open. Erdős 479 remains open.
