# Phase 223 — Kummer round 5: direct attacks on the named inputs

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `655bbd2` (Phase 222).

## Results (Muse Ember 1.1 Max subagents)

| File | Tier | Key content |
|---|---|---|
| `Phase223Orthogonality.lean` | **A** (implications) | Pair orthogonality, choice-free `d∣dlog ↔ u^{(p−1)/d}=1`, a=4 norm/χ² halving, off-diagonal identity `2ℓ·OffEq = Σ_{j≠0}‖S_j‖²+N²−2ℓN`; `KummerReciprocityHyp223 + SummedFixedModulusBVHyp223 ⟹ DyadicChiSqHyp221 ⟹ KummerSignedRemainder220`. Corrections: equality not spec-determined; `z_p(4)^ℓ=1` (mod 4/8 claim false); equal-value needs the principal term. |
| `Phase223SingleD.lean` | **B** | Vaughan three-piece decomposition, Type I₁ weighted bound (wrong scale), weighted ζ-free dyadic boxes under coprime support, full-range obstruction `≤960X²log⁴X` (too large by `log^{A+5}`); `SingleDSumHyp222` from named `TypeI1/TypeI2/TypeIIHyp223`. |
| `Phase223SmallTranche.lean` | **B** + A bricks | Weaker `DedekindNZ223` (gain `(logX)^{-1/8}`) sufficient for `SmallTranche221`, and `DedekindNZ222 ⟹ DedekindNZ223`; uniform gain shown insufficient by counting; unconditional trivial bound `X(1+loglogX/4)+…` with exact gap factor `(logX)²`. |
| `Phase223UniformDedekind.lean` | **B** | Main ANT result: `κ_K = ζ_K` residue (representative-independent), `κ ≤ h·R·(2π)^d`, Minkowski class-number bound, explicit `C` modulo tube constants, new quantitative lower bound `‖H_K(1+it)‖ ≥ (4A)⁻¹(|t|+3)^{-6}`, abstract transfer to the `(log)^{-B}` shape. |
| `Phase223Reciprocity.lean` | **A** | CRT decomposition `z = (a/p)(z²)^{(ℓ+1)/2}`, `kummerSum_eq_hecke223` from named `KummerReciprocityHyp223`, exact ℓ=3 mod-9 facts, named `EisensteinCubicFormInput223` (`(2/p)₃=1 ↔ p=x²+27y²`, evidence p<500). |

Lead integration: `KummerReciprocityHyp223` collided between two parallel files; the Reciprocity copy renamed `…RC`. Recurring full-build failures were again traced to **stale `lean` processes holding ~17 GB** and fixed by killing them.

## Verification evidence

- `lake build`: **exit 0**, **18908 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **23235** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase223_verify_suite.py`: **exit 0**, PASS (31 checks).

## Kummer state

`KummerSignedRemainder220` remains open but is now reachable from each of several
named inputs, all with the full downstream chain proved. The recurring hard wall is
ℓ-orthogonality across ℚ(ζ_2ℓ) (needs ℓ-th power reciprocity + uniform Hecke-sum
bounds). Erdős 479 remains open.
