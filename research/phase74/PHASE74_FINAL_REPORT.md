# Phase 74 — Sector Density Assembly under ∀-PIT

**Outcome: FAILED to achieve G1–G4. No infinitude proved.**
Phase 74 proves `SectorSplitDensityFour k` (clauses 1–2 of
`SectorSplitHypFour`, verbatim def match) from the hypothesis
`∀ m n (hm : m ≠ 0) (hn : n ≠ 0), PrimeIdealTheoremHyp (KMN m n k)`:

1. KMN split density: Phase 45 `tendsto_split_density` at KMN
   via `isGalois_KMN` — ratio → `1/finrank ℚ (KMN m n k)`.
2. Counting bridge: `|levelCountFour k X m n − #(splitPrimesLe)| ≤ C`
   with `C` = cardinality of exceptional primes dividing
   `2·lcm(m,n) · k · norms · discr` (Phase 60
   `splitCompletely_KMN_iff_level` outside finitely many).
3. Ratio limit for `levelCountFour/π(X)` by squeeze (`C/π(X)→0`).
4. Uniformity over `1≤m,n≤M` by finite max
   (`Finset.eventually_all` over the product box); axes
   `m=0`/`n=0` counts vanish, `c=0` there.
5. Headline `sectorDensityUniform_of_forall_primeIdealTheoremHyp_KMN`.

Remaining: δ-positivity clause (Phase 75, needs Phase 73
arithmetic finrank + `hr` control over all squarefree pairs),
intermediate UB, abc/error bridge (existing conditional
theorems), PIT itself (deepest blocker).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase74SectorDensity.lean`, 8 theorems + 1 def)

Key: `tendsto_split_density_KMN`,
`exists_abs_levelCountFour_sub_split_card_le`,
`tendsto_levelCountFour_div_primeCounting`,
`sectorDensityUniform_of_forall_primeIdealTheoremHyp_KMN`.
Def: `SectorSplitDensityFour` (clauses 1–2 verbatim).

Audit total: **1137 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8892 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **1137** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase74_verify_suite.py`: **exit 0**, `PASS` (14 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude; δ-positivity;
  `SectorSplitHypFour` full (δ clause open); PIT; continuation.

## 5. Honest assessment

The conditional chain now reads: ∀-PIT ⟹ sector density
uniformity (this phase) — δ-positivity (next) would give
`SectorSplitHypFour`, thence via EXISTING Phase 40/43/20/21
conditional theorems + abc + error hypothesis, infinitude.
Two analytic hypotheses (PIT, abc/error) remain load-bearing
and unproved; the Kummer/algebraic side is complete.

## 6. Recommendation

Commit Phase 74. Next: Phase 75 δ-positivity.
