# Phase 86 — Degree Formula Complete (No Residuals)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 86 closes the last
algebraic gap in the degree formula:

- Prim-root maximality (`two_pow_dvd_of_isPrimitiveRoot_mem_cycloAdj86`):
  primitive 2^t-th root in ℚ(ζ_N) (t≥2) ⟹ 2^t∣N, via
  ramification indices in the tower (e₂(ℚ(η))=2^{t−1} divides
  e₂(ℚ(ζ_N))=2^{v₂(N)−1}).
- Tower descent (`false_of_pow_two_pow_neg_rpow_four_mem_cycloAdj86`):
  x^{2^L}=−r⁴ impossible in ℚ(ζ_{2^L}m) all L≥2 (coefficient
  recursion coeffPair86; early vanishing ⟹ IH descent, late
  vanishing ⟹ ξ∈E contradiction).
- |sqfRat B|=2 eighth-power impossibility all levels ≥3
  (`false_of_pow_eight_neg_sq_two_mem_cycloAdj86`).
- Residual-free criterion `exists_pow_two_pow_rat_iff_powTwoArith86`
  (all j) and headline `finrank_KMN_eq_arithComplete_final`:
  `[K_{m,n}:ℚ] = φ(2l)·oddPart(m)·oddPart(n)·d2arithAll86`
  for ALL m,n≠0, k≠0 under hr — no residuals, no s₂ splits.
  Regressions: = d2arithAll (Phase85), pow2Arith83 (level 2),
  powThreeArith84 (level 3 at s₂=3).

The K_{m,n} degree theory is now COMPLETE. Remaining obstructions
to Erdős 479 are exactly the named analytic hypotheses:
IdealCountingHyp(θ<1), UBAveragedHypFour, AbcConjecture, err
IsLittleO (capstone hyps for k∈{−6,6,10,18,30,36}).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase86LevelResiduals.lean`, 23 theorems + 3 defs)

Key: `two_pow_dvd_of_isPrimitiveRoot_mem_cycloAdj86`,
`false_of_pow_two_pow_neg_rpow_four_mem_cycloAdj86`,
`false_of_pow_eight_neg_sq_two_mem_cycloAdj86`,
`pow_two_pow_neg_sq_iff86_cycloAdj`,
`exists_pow_two_pow_rat_iff_powTwoArith86` (main iff),
`finrank_KMN_eq_arithComplete_final` (headline),
`d2arithAll86_eq_d2arithAll`.

Audit total: **1926 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8916 jobs)`;
  0 errors, 0 `sorry` warnings (rebuilt after final Main edit).
- Axiom audit: **exit 0**, **1926** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase86_verify_suite.py`: **exit 0**, `PASS` (29 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; IdealCountingHyp; averaged UB;
  abc; error bound. (Degree formula itself: DONE.)

## 5. Honest assessment

Algebraic side of the road map is finished: degree formula
arithmetic for all m,n; sector density + δ (conditional on
analytic inputs); capstones for six k. Phase 87 scouts the
counting-estimate attack (geometry of numbers / Dirichlet-L
factorization for cyclotomic subfields).

## 6. Recommendation

Commit Phase 86. Next: Phase 87 counting-estimate scoping.
