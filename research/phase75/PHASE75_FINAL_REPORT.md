# Phase 75 — δ-Positivity modulo Finite Base Check

**Outcome: FAILED to achieve G1–G4. No infinitude proved.**
Phase 75 proves the δ clause of `SectorSplitHypFour`
(Phase43Split:373-376, transcribed verbatim) modulo the single
finite residual `DeltaBasePosFour k` — positivity of one
alternating sum `deltaSumOver k (primeSetUpTo yB)`:

- Arithmetic specialization: on positive squarefree pairs under
  `HrAll`, Phase74's c(m,n)=1/finrank equals Phase73's
  `arithC` (`finC_eq_arithC_of_sqf`).
- d₂-invariance PROVED (not assumed): for odd prime r ∤ k,
  `d2arith` unchanged under m↦r·m, n↦r·n, both
  (`d2InvAtPrime_of_not_dvd`) — disc tests transfer since
  r ∤ disc(sqfInt X) when r ∤ k.
- Local factor `L_r = 1−2/((r−1)r)+1/((r−1)r²)` with
  `1−L_r ≤ 3/r²`; tail `∏_{q>Y} L_q ≥ 1/2` for Y ≥ 6
  (`prod_localFactor_ge_half` via `∏(1−a) ≥ 1−Σa`).
- Headlines: `sectorSplitHypFour_of_hrOne_deltaBasePosFour`
  (= SectorSplitHypFour k from hk + HrOne + ∀-PIT + base).

`HrOne k`: ∃ odd prime r₀∣k with `padicValRat r₀ k = 1`
(implies `HrAll`, hence Phase73 `hr` for every pair).

Explorer [VERIFIED within bounds]: S_k(y₁) > 0 decreasing to
S∞ ≈ 0.15–0.34 for k ∈ {±6,10,30,18,36} at y₁ ≤ 60 (factorized
computation validated vs brute force y₁≤30); hr fails for ±2.

Remaining: discharge `DeltaBasePosFour` for concrete k
(Phase 76: k=6 finite computation), assembly to conditional
`(A 6).Infinite` under ∀-PIT + UB + abc + error hypotheses,
intermediate UB, PIT itself (deepest blocker).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase75Delta.lean`, 65 theorems + 13 defs)

Key: `finC_eq_arithC_of_sqf`, `d2InvAtPrime_of_not_dvd`,
`deltaSumOver_insert_prime`, `prod_localFactor_ge_half`,
`deltaPosFour_of_deltaTailHypFour`,
`sectorSplitHypFour_of_hrOne_deltaBasePosFour`.
Defs: `arithC`, `finC`, `HrAll`, `HrOne`, `deltaSumOver`,
`DeltaBasePosFour`, `DeltaTailHypFour`, `localFactor`, …

Audit total: **1202 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8894 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **1202** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase75_verify_suite.py`: **exit 0**, `PASS` (71 checks).
- `delta_check.py`: exit 0 (numeric sanity; evidence only).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude; `DeltaBasePosFour`
  for any specific k (finite check pending); PIT; UB; abc.

## 5. Honest assessment

δ-positivity is reduced to a finite computation per k — the
analytic tail is proved. Combined with Phase 74, the full
`SectorSplitHypFour` now follows from ∀-PIT + HrOne + one
finite check. Phase 76 discharges the check for k=6 and
assembles the conditional infinitude capstone.

## 6. Recommendation

Commit Phase 75. Next: Phase 76 base check + capstone.
