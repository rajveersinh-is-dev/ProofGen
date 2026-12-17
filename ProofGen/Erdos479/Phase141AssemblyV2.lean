module

public import ProofGen.Erdos479.Phase134AvgChebotarev
public import ProofGen.Erdos479.Phase138SignedMoment
public import ProofGen.Erdos479.Phase140Delta162

/-!
# Erdős Problem 479: Phase 141 — Assembly v2 (weakest terminal form)

This phase composes the proved chain into one terminal master theorem
with the weakest hypotheses currently consumed anywhere in the tree.
It proves no analytic hypothesis; all three analytic hypotheses below
remain **OPEN** and unproved, and Erdős 479 remains open.

Terminal package (`A_infinite_of_terminal`):

- `HrAll k`, `DeltaBasePosFour k`: finite checks (discharged at the
  corollary values `k = 6, 10, 162` below);
- `AveragedChebotarevHypFour k` (Phase 134): summed absolute split-count
  errors `≤ C·X/(log X)²` over prime levels `3 ≤ ℓ ≤ √X·log X`
  (GRH-strength averaged input, open);
- `AbcPow10` (Phase 19, `ε = 1/10` form, open);
- `SecondMomentHypFour k` (Phase 138): eventually
  `N_X · weightedCharSecondMomentFour ≤ (mainFour/2)²`, at exactly the
  strength the proved Cauchy–Schwarz steps consume.  Phase 138's honest
  labelling applies: this repackages `SignedEquidHypFour` at CS-needed
  strength and is far stronger than the natural second-moment scale;
  it is **not** a discharge and not claimed plausible at natural scale.

Composition: Phase 138 `signedEquidFour_of_secondMomentHypFour` supplies
`SignedEquidHypFour k` to the Phase 134 master
`A_infinite_of_averagedChebotarev_abcPow10_signed`.

Strong variant (`A_infinite_of_terminal_of_strong`): proved, but **not**
by deriving `AveragedChebotarevHypFour` from the per-level uniform bound.
That derivation is not claimed: from the per-level bound alone,
`|split − main| ≤ split + main` sums only to `O(X/log X)`, which exceeds
the `X/(log X)²` error budget of `AveragedChebotarevHypFour`, so the
per-level bound does not yield the averaged hypothesis by that estimate.
Instead the strong variant is the Phase 124 strong master
`A_infinite_of_strong_of_weak_master` (strong hypotheses imply the
Phase 124 weak package `UniformSplitPlusOneHypFour` + `AbcPow10` +
`SignedEquidHypFour`), restated here for a parallel terminal surface.

Ledger note: no implication `UniformSplitPrimeUpperHypFour ⟹
AveragedChebotarevHypFour` (or the `+1` variant) is stated or claimed,
for the budget reason above.  The true cheap ledger implication proved
here is `PairsSecondMomentHypFour ⟹ SecondMomentHypFour` (Phase 138
`weightedCharSecondMomentFour_le_pairsSumFour`), i.e. the PairsSum form
is the stronger of the two second-moment packages.

Conditional only; no infinitude is proved unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Terminal master (assembly v2, weakest current package):**
`(A k).Infinite` from exactly the named hypotheses `HrAll k`,
`DeltaBasePosFour k`, `AveragedChebotarevHypFour k` (Phase 134, open
GRH-strength averaged input), `AbcPow10` (Phase 19 `ε = 1/10` form,
open), and `SecondMomentHypFour k` (Phase 138, open; at exactly the
strength the proved Cauchy–Schwarz steps consume — see the Phase 138
honest labelling: a repackaging, not a discharge), together with the
elementary side conditions `k ≠ 0`, `k ≠ 1`, `k ≠ -1`, `Even k`.
Proof: the Phase 134 master
`A_infinite_of_averagedChebotarev_abcPow10_signed` with
`SignedEquidHypFour k` supplied by Phase 138
`signedEquidFour_of_secondMomentHypFour`.  This is the weakest terminal
form in the current tree: each analytic hypothesis is consumed at the
strength the proved reductions actually use.  Conditional only;
Erdős 479 remains open. -/
theorem A_infinite_of_terminal {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hC : AveragedChebotarevHypFour k) (habc : AbcPow10)
    (hM : SecondMomentHypFour k) :
    (A k).Infinite :=
  A_infinite_of_averagedChebotarev_abcPow10_signed hk0 hk1 hkm1 hkeven
    hHr hDelta hC habc (signedEquidFour_of_secondMomentHypFour hM)

/-- **Terminal master, strong-hypotheses form:** `(A k).Infinite` from
the original strong named hypotheses
`UniformSplitPrimeUpperHypFour k` (Phase 98), `AbcConjecture`, and
`HTADFour k` (Phase 23), together with `HrAll k`,
`DeltaBasePosFour k`, and the elementary side conditions `k ≠ 0`,
`k ≠ 1`, `k ≠ -1`, `Even k`.  Proved via the Phase 124 strong master
`A_infinite_of_strong_of_weak_master` (the strong hypotheses compose
to the Phase 124 weak package), **not** via any claimed derivation of
`AveragedChebotarevHypFour` from the per-level uniform split bound:
that derivation is not available from the per-level bound alone (its
summed estimate is `O(X/log X)`, exceeding the averaged hypothesis'
`X/(log X)²` budget), and it is not claimed here.  The strong
hypotheses themselves remain open and unproved. -/
theorem A_infinite_of_terminal_of_strong {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hU : UniformSplitPrimeUpperHypFour k) (habc : AbcConjecture)
    (hhtad : HTADFour k) :
    (A k).Infinite :=
  A_infinite_of_strong_of_weak_master hk0 hk1 hkm1 hkeven hHr hDelta
    hU habc hhtad

/-- **Ledger (true implication):** the PairsSum second-moment package
implies the weighted second-moment package, since eventually-control
of `N_X · PairsSumFour` bounds `N_X · weightedCharSecondMomentFour`
(Phase 138 `weightedCharSecondMomentFour_le_pairsSumFour`, with the
nonnegative factor `N_X`).  Both packages remain open; this only
orders them. -/
theorem pairsSecondMomentHypFour_imp_secondMomentHypFour {k : ℤ}
    (h : PairsSecondMomentHypFour k) : SecondMomentHypFour k := by
  obtain ⟨X₀, hX₀⟩ := h
  refine ⟨X₀, fun X hX => ?_⟩
  refine le_trans
    (mul_le_mul_of_nonneg_left
      (weightedCharSecondMomentFour_le_pairsSumFour k X) (by positivity)) ?_
  exact hX₀ X hX

/-- **Terminal corollary at `k = 6`:** `(A 6).Infinite` from the named
hypotheses `AveragedChebotarevHypFour 6` (Phase 134, open),
`AbcPow10` (open), and `SecondMomentHypFour 6` (Phase 138, open), all
three unproved, with the finite checks discharged by
`HrAll_of_HrOne hrOne_six` (Phases 75/76) and `deltaBasePosFour_six`
(Phase 76).  Direct application of `A_infinite_of_terminal`.
Conditional only. -/
theorem A_six_infinite_terminal
    (hC : AveragedChebotarevHypFour (6 : ℤ))
    (habc : AbcPow10)
    (hM : SecondMomentHypFour (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_terminal (by norm_num) (by norm_num) (by norm_num)
    ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six) deltaBasePosFour_six
    hC habc hM

/-- **Terminal corollary at `k = 10`:** `(A 10).Infinite` from the named
hypotheses `AveragedChebotarevHypFour 10` (Phase 134, open),
`AbcPow10` (open), and `SecondMomentHypFour 10` (Phase 138, open), all
three unproved, with the finite checks discharged by
`HrAll_of_HrOne hrOne_ten` (Phases 75/76) and `deltaBasePosFour_ten`
(Phase 76).  Direct application of `A_infinite_of_terminal`.
Conditional only. -/
theorem A_ten_infinite_terminal
    (hC : AveragedChebotarevHypFour (10 : ℤ))
    (habc : AbcPow10)
    (hM : SecondMomentHypFour (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_terminal (by norm_num) (by norm_num) (by norm_num)
    ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten) deltaBasePosFour_ten
    hC habc hM

/-- **Terminal corollary at `k = 162`:** `(A 162).Infinite` from the
named hypotheses `AveragedChebotarevHypFour 162` (Phase 134, open),
`AbcPow10` (open), and `SecondMomentHypFour 162` (Phase 138, open),
all three unproved, with the finite checks discharged by `hrAll_162`
(Phase 137) and `deltaBasePosFour_hundredsixtytwo` (Phase 140).
Direct application of `A_infinite_of_terminal`.  Conditional only. -/
theorem A_hundredsixtytwo_infinite_terminal
    (hC : AveragedChebotarevHypFour (162 : ℤ))
    (habc : AbcPow10)
    (hM : SecondMomentHypFour (162 : ℤ)) :
    (A (162 : ℤ)).Infinite :=
  A_infinite_of_terminal (by norm_num) (by norm_num) (by norm_num)
    ⟨81, by norm_num⟩ hrAll_162 deltaBasePosFour_hundredsixtytwo
    hC habc hM

end ProofGen.Erdos479
