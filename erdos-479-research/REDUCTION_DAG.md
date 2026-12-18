# Reduction DAG from `Erdos479Statement` to the named open inputs

Status snapshot, 2026-12-18 (HEAD `ab33f10`).  Erdős 479 is **OPEN**; this file
records the verified reduction structure, not a proof.

## 1. Verified in source (re-read by the lead)

- `Erdos479Statement` (`ProofGen/Erdos479/Statement.lean:42`):
  `∀ᵉ (k : ℤ) (k ≠ 1), (solutionSet k).Infinite`; canonical form
  `Erdos479Canonical` (`:46`) and `erdos479Statement_iff` (`:49`).
- `H_pair_implies_infinite` (`ClosingReductions.lean:72`):
  the coupled two-prime condition implies `(solutionSet k).Infinite`.
- `erdos_479_reduced_to_remaining` (`ClosingReductions.lean:138`):
  if for every remaining `k` (k ≠ 0, 1, −1, ±2^i) either `H_adjoin k` or
  `H_pair k` holds, then `Erdos479Statement`.  The proof discharges
  `k = 0, −1, ±2^i` with `erdos_479_zero/neg_one/two_pow/neg_two_pow`.
- `H_multi_pair_iff_solutionSet_infinite` (`WeakenedReductions.lean:602`):
  `H_multi_pair k ↔ (solutionSet k).Infinite` for `k ≠ 1` (exact equivalence).
- `H_analytic_iff_H_pair` (`WeakenedReductions.lean:794`):
  `H_analytic k ↔` the `H_pair` shape.
- `erdos_479_reduced_to_weakened` (`WeakenedReductions.lean:984`):
  remaining `k` satisfying `H_seeded_noncoprime_adjoin ∨ H_multi_pair ∨
  H_analytic_anchored` gives `Erdos479Statement`.
- `erdos_479_reduced_to_H_alt_or_ExpFamAP` (`ReductionAudit.lean:929`):
  remaining `k` satisfying `H_alt ∨ H_analytic_anchored ∨ ExpFamAP` gives
  `Erdos479Statement`.

## 2. Scout-reported (NOT re-verified line by line; treat as pointers)

Analytic masters and their explicit hypotheses (per-k, no global assembly):

| Master | file:line | Hypotheses |
|---|---|---|
| `A_infinite_of_uniformSplitPlusOne_abcPow10_signed` | `Phase124WeakMaster.lean:362` | `HrAll`, `DeltaBasePosFour`, `UniformSplitPlusOneHypFour`, `AbcPow10`, `SignedEquidHypFour` |
| `A_infinite_of_KMNCharRemainder_SignedEquid_PPowHyp219` | `Phase219AbcReplace.lean:281` | `HrAll`, `DeltaBasePosFour`, `KMNCharRemainder169`, `SignedEquidHypFour`, `PPowHyp219` |
| `A_infinite_of_KummerSignedGeoConst230_SignedEquid_PPowHyp219` | `Phase230GeoConst.lean:910` | `APDevSmallHyp172`, `KummerSignedRemainderGeoConst230`, `SignedEquidHypFour`, `PPowHyp219` |
| `terminal_package231` | `Phase231CanonicalChain.lean:335` | `HrAll`, `DeltaBasePosFour`, `KummerSignedRemainderC231`, `APDevSmallHyp172`, `WeakSignedEquidFour168 k c`, `PPowHyp219` |

Scout-reported supersessions: the Phase 141 master is dead (`SecondMomentHypFour`
refuted in the good regime, `AveragedChebotarevHypFour` incompatible with the
corrected main terms); `KummerSignedRemainderC231` is definitionally the
Phase 220 object (`Phase231:241`); `GeoConst230` is weaker than `GeoConst229`.

## 3. Leaf status (from the phase records in `STATUS.md`)

- Proved for all fields: `PrimeIdealTheoremHyp K` (`primeIdealTheoremHyp_all220`).
- Proved: `MersenneMaxPrimeFacHyp` and its consumers; `PPowHyp219` for
  `k ∈ {0, ±1, ±2^i, ±4^a}`; `SignedEquidHypFour` only for `k = 0, ±1`;
  `SectorSplitHypFour` for every `k` with `HrAll`+`DeltaBasePosFour`;
  `DeltaBasePosFour` at 138 even values plus families and the odd `3..15`.
- Open: `AbcPow10`, `SignedEquidHypFour k` (general), `PPowHyp219 k` (general),
  `UniformSplitPlusOneHypFour`, primitive mass `PsiMeanSqHyp166`,
  `APDevSmallHyp172`, `KummerSignedRemainder*`, `AvgOmega267`,
  `BadSetPointwise257 c`, `H_adjoin`/`H_pair` (every remaining `k`),
  `DeltaBasePosFour` (general), and `HrAll` at `k = 108, 216, 250, −54` (false).

## 4. Honest verdict

The three verified reducers all land on open leaves.  No Lean theorem
assembles the per-`k` analytic masters into the global statement, and the main
problem remains OPEN.  Some remaining `k` (e.g. `108`) are outside the analytic
masters because `HrAll` is false there, so the closing reduction's
`H_adjoin ∨ H_pair` is the only route in tree for them.
