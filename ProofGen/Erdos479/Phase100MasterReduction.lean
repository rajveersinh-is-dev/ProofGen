module

public import ProofGen.Erdos479.Phase99Implication
public import ProofGen.Erdos479.Phase93MoreHTAD
public import ProofGen.Erdos479.Phase75Delta

/-!
# Erdős Problem 479: Phase 100 — Master Reduction (general even `k`)

Consolidation only: no new mathematics. This file assembles every
proved link of the chain into a single reduction theorem for general
even `k`, with exactly the remaining named hypotheses.

Route of the headline `A_infinite_of_uniformSplit_abc_HTAD`:

- `idealCountingHyp_KMN` (Phase 90, proved for all `k ≠ 0`):
  per-field ideal counting `∃ θ < 1, IdealCountingHyp (KMN m n k) θ`
  in the `@IdealCountingHyp … (numberField_KMN hm hn hk) θ` binder form;
- `forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp`
  (Phase 80 bridge over the Phase 79 counting⟹PIT step):
  the counting form implies `∀`-PIT for `KMN m n k`;
- `sectorSplitHypFour_of_deltaBasePosFour` (Phase 75, HrAll base form):
  under `k ≠ 0`, `HrAll k`, `∀`-PIT (in the exact
  `@PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk)` form),
  and `DeltaBasePosFour k`, conclude `SectorSplitHypFour k`
  (the Phase 75 chain uses the proved degree formula and the
  Phase 74 sector-density derivation; neither is assumed here);
- `UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour` (Phase 98):
  under `k ≠ 0`, `k ≠ 1`, `k ≠ -1`, the uniform split-prime upper bound
  implies `UBAveragedHypFour k`;
- `A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit` (Phase 93 generic
  helper): under `k ≠ 1`, `k ≠ -1`, `k ≠ 0`, `Even k`,
  `SectorSplitHypFour k`, `UBAveragedHypFour k`, `AbcConjecture`, and
  `HTADFour k`, conclude `(A k).Infinite` (via Phase 80 sector density,
  Phase 40 reciprocal divergence, and the Phase 23 HT-AD bridge).

Discharged (proved inputs, not hypotheses of the headline): ideal
counting (Phase 90, all number fields, hence all `KMN m n k`),
the `∀`-PIT derivation from counting (Phases 79–80), the degree
formula and sector-split/sector-density derivations (Phases 74–75, 80).

Remaining named inputs of the headline, all open where applicable:
`UniformSplitPrimeUpperHypFour k`, `AbcConjecture`, `HTADFour k`, and —
for general `k` — the finite-check hypotheses `HrAll k` and
`DeltaBasePosFour k` (discharged at specific values, e.g. `k = 6, 10`
in Phase 76 and `k = 18, 36, -6, 30` in Phase 82).  The side conditions
`k ≠ 0`, `k ≠ 1`, `k ≠ -1`, `Even k` are elementary.

Conditional only; Erdős 479 remains open.  No infinitude is claimed
unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Master reduction (general even `k`, consolidation of Phases
75–99):** `(A k).Infinite` from exactly the named hypotheses
`HrAll k`, `DeltaBasePosFour k`, `UniformSplitPrimeUpperHypFour k`,
`AbcConjecture`, and `HTADFour k`, together with the elementary side
conditions `k ≠ 0`, `k ≠ 1`, `k ≠ -1`, `Even k`.

Remaining open inputs are plainly:
`UniformSplitPrimeUpperHypFour k` (Phase 98, open),
`AbcConjecture` (open), and `HTADFour k` (Phase 23, open);
plus, for general `k`, the finite-check hypotheses `HrAll k` and
`DeltaBasePosFour k` (discharged at particular values in
Phases 76/82, assumed here for general `k`).

Discharged proved inputs (not hypotheses): ideal counting for all
`KMN m n k` (Phase 90 `idealCountingHyp_KMN`, `k ≠ 0`), whence
`∀`-PIT (Phase 80 bridge
`forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp`,
over Phase 79), the degree formula used inside the Phase 74–75
sector-split derivation, and the Phase 80 sector-density derivation.
Composition:
Phase 75 `sectorSplitHypFour_of_deltaBasePosFour` ⟹
`SectorSplitHypFour k`; Phase 98
`UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour` ⟹
`UBAveragedHypFour k`; Phase 93 generic helper
`A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit` ⟹ `(A k).Infinite`.
Conditional only; Erdős 479 remains open. -/
theorem A_infinite_of_uniformSplit_abc_HTAD {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hU : UniformSplitPrimeUpperHypFour k) (habc : AbcConjecture) (hhtad : HTADFour k) :
    (A k).Infinite := by
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hUBAvg : UBAveragedHypFour k :=
    UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour hk0 hk1 hkm1 hU
  exact A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit hk1 hkm1 hk0 hkeven hsplit hUBAvg
    habc hhtad

/-- **Master-route corollary at `k = 6`** (primed to distinguish it
from the Phase 98 capstone `A_six_infinite_of_uniformSplit_abc_HTAD`):
same conclusion and same three open hypotheses
`UniformSplitPrimeUpperHypFour 6`, `AbcConjecture`, `HTADFour 6`,
now obtained by direct application of the master theorem with the
finite checks discharged by `HrAll_of_HrOne hrOne_six` (Phase 75,
Phase 76) and `deltaBasePosFour_six` (Phase 76).  A one-line
instantiation check that the master theorem subsumes the per-`k`
capstones.  Conditional only. -/
theorem A_six_infinite_of_uniformSplit_abc_HTAD'
    (hU : UniformSplitPrimeUpperHypFour (6 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six) deltaBasePosFour_six hU habc hhtad

/-- **Master-route corollary at `k = 10`** (primed to distinguish it
from the Phase 98 capstone `A_ten_infinite_of_uniformSplit_abc_HTAD`):
same conclusion and same three open hypotheses
`UniformSplitPrimeUpperHypFour 10`, `AbcConjecture`, `HTADFour 10`,
now obtained by direct application of the master theorem with the
finite checks discharged by `HrAll_of_HrOne hrOne_ten` (Phase 75,
Phase 76) and `deltaBasePosFour_ten` (Phase 76).  Conditional only. -/
theorem A_ten_infinite_of_uniformSplit_abc_HTAD'
    (hU : UniformSplitPrimeUpperHypFour (10 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten) deltaBasePosFour_ten hU habc hhtad

end ProofGen.Erdos479
