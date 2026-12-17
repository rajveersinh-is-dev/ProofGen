# Phase 73 — Arithmetic `d₂` Complete in All Cases

**Outcome: FAILED to achieve G1–G4. No infinitude proved.**
Phase 73 closes the last `∃`-residuals of the degree formula.
Headline `finrank_KMN_eq_arithComplete`: for squarefree
`m, n ≠ 0`, `k ≠ 0` under `hr`,
`[K_{m,n}:ℚ] = φ(2l) · oddPart(l) · oddPart(gcd) · d2arith m n k`,
where `d2arith` is built only from `Even/Odd (l/m), (l/n)`,
factorization-2 values, `|disc(sqfInt a)| ∣ 2l` tests, and the
ℤ-quantified `quarticArith` — no existence over `Fcyc`, no
residual hypotheses beyond squarefree + `hr`.

Case table at `s=2` (completed this phase):
- `(0,1)` without `hkdvd`: Dep₁=false when √k∉Fcyc via (T-4)(i);
  Dep₂ by (T-4)(ii) on a₂. Second factor 1/2/4.
- `(1,0)`: roles swap; a₂ has rational root `v=k^{l/2n}`;
  Dep₁ = `D(v)∨D(−v)∨D(J)∨D(−J)`, Dep₂ always true. Factor 1/2.
- `(1,1)`: Dep₁ = `quarticArith l k ∨ quarticArith l (4k)`;
  Dep₂ = `D(k)∨D(−k)∨D(J₂)∨D(−J₂)`. Factor 1/2/4.

Remaining for infinitude: the `SectorSplitHypFour` assembly
(density uniformity over m,n≤M from ∀-PIT + split↔level
counting bridge, Phase 74), δ-positivity of the alternating
sum with `c(m,n)=1/(φ·oddPart·oddPart·d2arith)` (Phase 75),
intermediate UB, abc/error bridge (existing conditional
theorems), and PIT itself (deepest blocker).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase73ArithComplete.lean`, 24 theorems + 3 defs)

Key: `dep1_iff_quarticArith_of_even_odd`,
`dep2_iff_dvd_or_dvd_of_even_odd`, `dep2_of_even`,
`dep1_iff_dvd_of_odd_even`, `dep2_iff_dvd_of_odd_odd`,
`dep1_iff_quarticArith_or_of_odd_odd`,
`finrank_KMN_eq_arithComplete` (headline),
`finrank_KMN_eq_arithComplete_of_factorization_two_eq_two`.
Defs: `quarticArith`, `d2SecondArith`, `d2arith`.

Audit total: **1129 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8890 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **1129** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase73_verify_suite.py`: **exit 0**, `PASS` (30 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude (conditional or not);
  `SectorSplitHypFour`; PIT; ζ_K continuation; non-squarefree case.

## 5. Honest assessment

The degree formula `[K_{m,n}:ℚ]` is now a closed arithmetic
expression for squarefree (m,n) under `hr` — the exact input
the δ-positivity computation (Phase 75) needs. The analytic
wall (PIT for all KMN fields) is untouched and remains the
deepest blocker; Phase 74 builds the conditional bridge.

## 6. Recommendation

Commit Phase 73. Next: Phase 74 split-density assembly.
