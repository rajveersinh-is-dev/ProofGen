# Phase 235 Final Report

**Phase:** 235 (two parts: commit `994022b`, then continuation commit `072ab21`)
**Branch:** `erdos-479-phase9`
**Classification:** discovery class 2 (the `HadamardRest231` discharge) / class 3 (the
remaining component files) · problem difficulty 4
**Verdict:** Phase complete as a *component* phase. Erdős 479 remains **OPEN**; no
infinitude is claimed and every conditional result names its hypotheses.

## 1. What was proved

### 1.1 `Phase235HadamardRest.lean` + `Phase235OrbitKummer.lean` (commit `994022b`)

* `hadamardRest231_proved235` / `hadamardXiChi231_proved235`: the named
  `HadamardRest231` rest bound is proved from the unconditional Ξχ entire-log
  factorization (`logDeriv_tprod_eq_tsum`) and the Phase 196 nonnegativity argument.
* `exists_principalPartChi230_235`: `PrincipalPartChi230` derived.
* `exists_Lchi3_zfr_log_width235`, `exists_zetaOmega_ne_zero_log_width235`: `1/log`
  zero-free regions for `L(χ₃)` and `ζ_{ℚ(ω)}`, unconditional.
* Orbit invariance (`Phase235OrbitKummer`): twist invariance of `χ²`
  (`chiSq221_twist_invariant235`), the exact sum `‖S_j‖² = 2l·χ² + N²`
  (`sum_norm_sq_eq_two_mul_chiSq_add_card_sq235`), raw-normalized floor cancellation
  (`raw_normalized_twist_sub_floor235`), and twist-invariance of the orbit Pearson
  statistics (`orbitPearson235_twist_eq235`).

### 1.2 Continuation `072ab21`: the three files that had never compiled

All three were type-checked standalone, then wired into `Main.lean` / `ProofGen.lean`;
the full build is green with them.

* **`Phase235HorizontalEdge.lean`** (tier C). `exists_good_height235`: for every
  `T ≥ 3` there is `T' ∈ [T, 2T]` at distance `≥ c₁/log(T+2)` from every zero height,
  with `c₁ = 1/(32·C+1)` from the Phase 182 zero count. `riemannZeta_ne_zero_on_ball235`
  / `exists_good_height_ball235`: the disc of radius `r < c₁/log(T+2)` around
  `σ + iT'`, `σ ∈ [1/2,2]`, is zero-free. `horizontalEdgeBound200_at_normalized235`
  and the corrected named predicate `HorizontalEdgeBoundGoodHeight235`.
  `not_horizontalEdgeBound200_of_zero`: the *literal* `HorizontalEdgeBound200 Ch`
  is false for every `Ch` once a zero with `|Im ρ| ≥ 3`, `Re ρ ≥ 1/2` exists.
  **This refutation is conditional**: no nontrivial zero of `ζ` is known to exist
  in the tree or Mathlib, so it is not unconditional.
* **`Phase235VerticalL1.lean`** (tier B). The ingredients of the corrected vertical
  L¹ bound for `‖ζ'/ζ‖` on the range the Perron contour uses, `σ₀ ∈ [1/2,1)`:
  per-zero integrals (`integral_one_div_sqrt_sq_add_sq_le235`,
  `integral_norm_zeroTerm_le235`), comparisons with the Phase 234 weighted zero sums
  (`sum_weight_le_weightedZeroCount235`, `sum_weight_div_norm_le_weightedInvNormPartial235`,
  `sum_weight_div_im_sq_le235`), the Tonelli exchange
  (`integral_tsum_norm_zeroTerm235`), and the zero-sum constants
  (`zeroCountConst235`, `zeroSumConst235`, both nonnegative).
  **Remaining gaps** (stated in the file header): the final arithmetic summation and
  the Perron assembly. The corrected named predicate itself is not yet defined.
* **`Phase235LogDeriv177.lean`**. Ingredients of the `LogDerivBound177`
  Borel–Carathéodory route: `exists_norm_riemannZeta_le_ball235` (polynomial upper
  bound on the BC strip) and `exists_riemannZeta_pow_four_lower_at_one_add235`
  (3-4-1 lower bound at `1+δ`). **Statement-integrity correction:** the file header
  originally claimed three tier-A theorems (`exists_logDerivBoundDist235`,
  `exists_logDerivBound177_largeIm`, `not_logDerivBound177_of_exists_zero`) that are
  *not* in the file; the header now says explicitly that the BC assembly and the
  separation discharge are not proved. `LogDerivBoundDist235` (the definition) is in
  the file.

## 2. What remains open

1. `LogDerivBoundDist235` (BC assembly) and `LogDerivBound177` separation discharge.
2. The corrected vertical L¹ bound: final summation + Perron assembly.
3. `HorizontalEdgeBoundGoodHeight235` (tier B: the actual pointwise bound at a good
   height via BC propagation across `[1/2,1]`).
4. The named terminal hypotheses (`MixedWeak229`, `APDevSmallHyp172`,
   `WeakSignedEquidFour168`, `PPowHyp219`, `HrAll`, `DeltaBasePosFour`).
5. Erdős 479 itself.

## 3. Verification (non-negotiable gate)

| Check | Command | Result |
|---|---|---|
| Full build | `lake build` | exit 0, **19014 jobs**, zero errors, zero `sorry` warnings |
| Axiom audit | `lake env lean erdos-479-research/formal/AxiomAudit.lean` | exit 0, **24754 declarations**, **0** non-standard axioms (`propext`, `Classical.choice`, `Quot.sound` only) |
| Statement integrity | `git diff -- ProofGen/Erdos479/Statement.lean` | 0 lines |
| Marker scan | `rg` for `sorry\|admit\|axiom\|native_decide\|ofReduceBool\|trustCompiler` in the three files | only the docstring sentences "No `sorry`/... is used"; 0 code hits |

## 4. Honesty notes

* The literal `HorizontalEdgeBound200` refutation is conditional (zero existence).
* `Phase235VerticalL1`'s header describes a predicate `VerticalLogDerivBoundCorrected235`
  that is not yet defined in the file; only its ingredients are proved.
* The `1/log` zero-free regions are classical-strength results (de la Vallée Poussin /
  Hadamard), not new mathematics; the formalization is the contribution.
