# Phase 80 — Averaged UB Rewiring; Weaker Capstones

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 80 replaces the
pointwise `UBPerPrimeHypFour` consumption with the averaged
form (Phase 40 §4.5) throughout the sector-density chain:

- `UBAveragedHypFour k`: ∀ε>0 ∃y₀ X₀, Σ_{y₀<ℓ≤√X log X prime}
  badFour k X ℓ ≤ ε·π(X) (verbatim finPass filtered-Icc shape).
- `UBAveragedHypFour_of_UBPerPrimeHypFour`: pointwise ⟹ averaged
  (cutoff max y₀ ⌈C/ε⌉, Σ_{ℓ>y₀}C/ℓ² ≤ C/y₀) — averaged is
  provably weaker.
- `SectorDensityHypFour_of_SectorSplitHypFour_UBAvg`:
  SectorSplitHypFour + averaged UB ⟹ SectorDensityHypFour
  (budget δ/2 FinPass − δ/8 bad − δ/8 large tail).
- Capstone variants `A_six/ten_infinite_of_idealCountingHyp_UBAvg_abc`
  under: per-field ∃θ<1 IdealCountingHyp (∀ KMN fields) +
  UBAveragedHypFour k + AbcConjecture + err IsLittleO.

Scout-verified context: pointwise UB needs ℓ-uniform effective
Chebotarev (GRH-strength, absent from Mathlib: no Brun–
Titchmarsh/large sieve/BV/Chebotarev theorems). Averaged form
is the standard Hooley-type weakest sufficient input.

Remaining walls: IdealCountingHyp(θ<1) itself; averaged UB;
abc; error bound. Non-squarefree steps and general k open.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase80AvgUB.lean`, 8 theorems + 2 defs)

Key: `UBAveragedHypFour_of_UBPerPrimeHypFour`,
`SectorDensityHypFour_of_SectorSplitHypFour_UBAvg`,
`SectorChebAvgHypFour` (def),
`A_six_infinite_of_idealCountingHyp_UBAvg_abc`,
`A_ten_infinite_of_idealCountingHyp_UBAvg_abc`.

Audit total: **1420 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8904 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **1420** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase80_verify_suite.py`: **exit 0**, `PASS` (14 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; IdealCountingHyp; averaged UB;
  abc; error bound; non-squarefree case.

## 5. Honest assessment

Hypotheses in the k=6 capstone are now the weakest known
sufficient shapes at every link: counting error θ<1 (any θ),
averaged (not pointwise) UB. Each remains a hard open problem;
none is implied by the others' presence. The algebraic/
combinatorial chain is complete and kernel-checked.

## 6. Recommendation

Commit Phase 80. Next: Phase 81 non-squarefree completion.
