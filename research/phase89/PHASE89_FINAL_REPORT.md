# Phase 89 — normLeOne Frontier-Tube Bound

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 89 proves the
frontier-tube bound for the normLeOne region (namespace
`ProofGen.Erdos479.Phase89`):

Headline `normLeOne_frontier_tube_bound`: for arbitrary bounded
B ⊆ mixedSpace K, ∃C≥0, ∀t≥1,
`volume.real (frontier (t • normLeOne K) + B) ≤ C * t^(finrank ℚ K − 1)`.

Proof structure:
- Scaling reduction (unconditional): frontier_smul_set,
  measureReal_smul_set (Haar scaling), one-scale ⟹ t-form with
  same constant; smul_normLeOne identification
  (t•normLeOne = cone ∩ {norm ≤ t^d}).
- Grid tube lemma: Lipschitz image of box face has O(δ) tube
  volume (`volume_boxFace_image_add_closedBall_le`, explicit grid).
- Decomposition: normAtAllPlaces '' frontier(normLeOne) ⊆
  norm-1 slice Σ ∪ cone faces ∪ {0} (Mathlib closure_paramSet /
  compactSet_eq_union machinery).
- Cone walls parametrized radially (`coneParam`: y_{w₀}•expMapBasis
  with w₀-coordinate set 0) — Lipschitz across the apex, avoiding
  the expMapBasis y_{w₀}→−∞ singularity (the scout-flagged risk).
- Assembly via `normLeOneFrontierTubeHyp_of_isBounded`.

Remaining: Phase 90 assembly into
`IdealCountingHyp K (1 − 1/finrank)` (Asymptotics skeleton +
Phase88 sandwich + this tube bound); averaged UB, abc.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase89TubeBound.lean`, 20 theorems + 5 defs)

Key: `frontier_smul_set`, `measureReal_frontier_smul_add_le_of_one_scale`,
`volume_boxFace_image_add_closedBall_le`, `coneParam` (def),
`normAtAllPlaces_image_frontier_subset`,
`normLeOneFrontierTubeHyp_of_isBounded`,
`normLeOne_frontier_tube_bound` (headline).

Audit total: **1964 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8920 jobs)`;
  0 errors, 0 `sorry` warnings (rebuilt after final Main edit).
- Axiom audit: **exit 0**, **1964** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase89_verify_suite.py`: **exit 0**, `PASS` (26 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; IdealCountingHyp (assembly Phase 90);
  averaged UB; abc.

## 5. Honest assessment

Ingredient 2 of 3 done with no residuals — notably the
expMapBasis apex singularity was circumvented by radial
parametrization. Phase 90 assembly is now mechanical
(scout §2.4.3), after which PIT-side wall is fully discharged
and only UB/abc/error remain.

## 6. Recommendation

Commit Phase 89. Next: Phase 90 IdealCountingHyp assembly.
