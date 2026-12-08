# Phase 12 — Novelty Audit

Taxonomy (same as Phase 10): **1** standard mathematics/formalization only; **2** known
solved family; **3** reformulation/extraction of existing arguments; **4** candidate-new
theorem statement not found in searched literature; **5** candidate-new obstruction;
**6** conditional reduction/hypothesis; **7** finite computational witness; **8** refuted
conjecture.

> **Search caveat.** Web search is unavailable (HTTP 402) and there is no MathSciNet/zbMATH
> access. "Not found" below means not found in Tang's note, `erdosproblems.com/479`, the
> local OEIS snapshots, or the repository. It is not a priority claim.

## 1. Lean results (`Phase12SupplyEquivalence.lean`)

| Declaration | Class | Assessment |
|---|---|---|
| `orderOf_four_dvd_half` | **1** | Elementary: `4^((p−1)/2) = 2^(p−1) = 1`. Standard; the contribution is the Lean formalization. |
| `four_pow_sub_dvd_iff_modEq_discreteLog` | **3** | Exact dictionary assembled from Phase 9's `four_pow_sub_dvd_iff_discreteLog` plus `four_discreteLog_unique`. Mathematically a reformulation, not a new theorem. |
| `gcd_pow_discreteLog_orderOf` | **1** | Elementary: `orderOf (4^a) = orderOf 4 / gcd(orderOf 4, a)` and admissibility cancels the gcd. |
| `prime_dvd_four_pow_sub_dichotomy` | **3/5** | Structural split `q ∈ P_k ∨ p ∣ q − 1` for a prime divisor `q` of `4^p − k`; assembled from `orderOf_pow'` and the order divisibility. Useful organization, not a new existence statement. |
| `SelfLogSupplyOdd` (def) + `selfLogSupplyOdd_implies_infinite` | **6** | Conditional reduction mirroring Phase 11's even-`k` bridge. The supply itself is unproved. |

**No class-4 or class-5 result was produced in Phase 12.** The Fermat-on-base transfer
from Phase 11 remains the only class-4 candidate of the recent work, and it reaches no
new target from the known infinite seeds.

## 2. Computational and research outputs

| Output | Class | Assessment |
|---|---|---|
| `PHASE12_SPECTRUM_SUBGROUP.md` (58 validated composite witnesses; `a_p ∈ H_p` for 5534/10171 admissible pairs) | **7** | Finite search only. Shows subgroup membership is common and `CompositeSharp` is the binding constraint; proves no infinitude. |
| `PHASE12_PRESEED_CHAINS.md` (longest chains length 2; no repeatable step) | **7** | Finite search; negative observation only. |
| `PHASE12_ANALYTIC_CONDITIONAL.md` (HD′ weakest sufficient hypothesis; Bateman–Horn insufficient; GRH+Artin no help) | **6** | Conditional analysis, not a proof. Its "insufficient" claims are proved or precisely argued, not conjectural. |
| `PHASE12_SQUARE_POWER.md` | **3/5** | Structural analysis of perfect-power targets; see the file for the per-claim labels. |
| `PHASE12_REDTEAM_AUDIT.md` | **8** | Adversarial audit of prior claims: 58 items, 51 CONFIRMED, 2 FALSE, 4 UNSUPPORTED, 1 SCOPE ERROR, 0 CIRCULAR. The invalid `R4PS ⇒ H2♯` bridge and the false `log_2 p ≤ d_p` bound are withdrawn. |

## 3. Phase outcome

**G1–G4: NOT ACHIEVED.** No first seed (G1), no new infinite class (G2), no named-conjecture
equivalence (G3), no disproof (G4). The phase is honestly classified as a failure with
respect to its mandate, while delivering kernel-checked dictionaries and a reproducible
computational map of the remaining frontier.

## 4. What is genuinely reusable

1. The supply dictionary is now a single Lean `iff`, so future work can manipulate the
   bottleneck as a congruence rather than as a vague "prime supply".
2. The `d_p ∣ (p−1)/2` bound and `gcd(a_p, d_p) = 1` normalize every future argument.
3. The finite-search data identifies `CompositeSharp` (not class membership) as the binding
   constraint for composite partners, and finds no repeatable pre-seed step.
