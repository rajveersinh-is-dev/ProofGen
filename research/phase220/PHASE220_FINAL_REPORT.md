# Phase 220 — Kummer round 2: canonical signed remainder and downstream

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `81f4378` (Phase 219 indexes;
build 18868 jobs).
**Source:** round-1 Kummer hunt (5 reports in `research/kummer_hunt/`),
consensus: the norm form is choice-dependent; the canonical object is
the signed split deviation.

## Round-1 consensus (5 hunters)
- A/B/C independently found the character choice-dependence
  (`powResidueVal169` determined only up to per-`(p,ℓ,a)` powering by
  units mod `2ℓ`): the norm sums `‖S_j‖` are not canonical, the signed
  split deviations are.
- D: stale-blocker table, equivalences, `PPowHyp219` now the easiest terminal input.
- E: no averaged Kummer bound in the literature; signed/Hooley restatement recommended.

## Round-2 results

| File | Tier | Content |
|---|---|---|
| `Phase220Canonical.lean` | **A** | Choice-dependence countermodel on the actual terms (`z↦z^u` twist, ℓ=3, X=13; `‖S₁‖` changes); signed sums canonical `(2ℓ)⁻¹Σ_{j≠0,ℓ}S_j = N₁−N/ℓ`, `(2ℓ)⁻¹Σ_{j≠0}S_j = N_k−N/(2ℓ)`; `KummerSignedRemainder220` def; norm ⇒ signed; signed+AP ⇒ `CorrectedAveragedChebotarev169` ⇒ `UBAveragedHypFour` (bypassing the norm-form `KMNCharRemainder169`). |
| `Phase220SignedMaster.lean` | **A** (+stretch) | Exact identities with corrections: `S_{j+ℓ}=S_j` (a=4; the `−` guess is false), per-prime `z_p³=ε_p` at ℓ=3, `Σ_{j∈{1,2,4,5}}S_j = 4·Re S₁`; signed master `A_infinite_of_APDevSmall_KummerSigned_SignedEquid_abc220` + k=6,10; stretch proved: `[M4 3 k:ℚ]=6`, split density 1/6, **`¬AveragedChebotarevHypFour k` ∀k≠0 unconditionally** (no cubic reciprocity). |
| `Phase220Quadratic.lean` | **B** | Canonical family with `z^ℓ = (a/p)` (`pow_l_eq_quadratic220`; the spec alone is insufficient); `S_ℓ` = Legendre sum over AP; ψ-level lift bound via Phase 174 grouping; per-level BV bound under `BVChi166` + named `QuadGrouping220`/`HasKroneckerChar220`. |
| `Phase220Cubic.lean` | **B** | Splitting = mod-6 congruence + cubic condition outside exceptions; no mod-9 predicate decides cubic residuacity (witnesses 7 vs 43); `[M4 3 k:ℚ]=6` exact; PIT for the fixed field; split density 1/6; qualitative cubic count; `Re S₁ = o(X/logX)`; `ℓ3SplitLowerHyp170 k` and `¬AveragedChebotarevHypFour k` unconditional. Norm-form obstruction proved (choice-dependent always-ω family violates any `X/log²X` bound). |
| `Phase220SmallL.lean` | **B** | Uniformity audit for `ζ_{K_ℓ}` (qualitative PIT only; no `ζ_K(1+it)` growth bound; no quantitative nonvanishing; discriminant control prime-divisors only). Unconditional fixed finite tranche `≤ 4·#S·X/log X` (one log short); named three-tranche assembly `KummerCharRemainder172_of_tranches220`; rate-gap lemma. |

Lead integration: 7 colliding names in SignedMaster and 4 in Cubic renamed
with per-file suffixes (statements unchanged); full build and audit re-run.

## Verification evidence

- `lake build`: **exit 0**, **18878 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **22911** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase220_verify_suite.py`: **exit 0**, PASS (31 checks).

## Kummer-remainder state

The canonical signed remainder is now the well-posed target
(`KummerSignedRemainder220`), with the downstream chain to the corrected
master and `UBAveragedHypFour` proved. It remains open; the per-ℓ pieces
(quadratic stratum, ℓ=3 qualitative) are partial. Erdős 479 remains open.
