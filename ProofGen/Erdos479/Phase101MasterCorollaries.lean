module

public import ProofGen.Erdos479.Phase100MasterReduction
public import ProofGen.Erdos479.Phase82MoreK

/-!
# Erdős Problem 479: Phase 101 — Master corollaries at `k = 18, 36, -6, 30`

Consolidation only: no new mathematics. This file instantiates the
Phase 100 master reduction theorem `A_infinite_of_uniformSplit_abc_HTAD`
at each of `k = 18, 36, -6, 30`, mirroring verbatim the Phase 100
`k = 6, 10` corollaries (`A_six_infinite_of_uniformSplit_abc_HTAD'`,
`A_ten_infinite_of_uniformSplit_abc_HTAD'`).

For each of these values the finite-check hypotheses of the master
theorem are discharged unconditionally by the Phase 82 results
`hrAll_<k>` (`HrAll k`, via the generic valuation criterion
`HrAll_of_val_mem`) and `deltaBasePosFour_<k>` (`DeltaBasePosFour k`),
and the elementary side conditions `k ≠ 0`, `k ≠ 1`, `k ≠ -1`, `Even k`
are discharged by `norm_num` (with explicit `Even` witnesses
`9, 18, -3, 15` respectively, as in Phase 93).

Remaining named inputs of each corollary, all open: the corrected
uniform split-prime upper bound `UniformSplitPrimeUpperHypFour k`
(Phase 98), `AbcConjecture`, and `HTADFour k` (Phase 23).  Nothing
further is assumed: ideal counting, `∀`-PIT, the degree formula and
the sector-split/sector-density derivations are the proved inputs
already packaged inside the Phase 100 master theorem.

Conditional only; Erdős 479 remains open.  No infinitude is claimed
unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Master-route corollary at `k = 18`:** `(A 18).Infinite` from
exactly the three open named hypotheses
`UniformSplitPrimeUpperHypFour 18`, `AbcConjecture`, and `HTADFour 18`,
by direct application of the Phase 100 master theorem
`A_infinite_of_uniformSplit_abc_HTAD`, with `HrAll 18` discharged by
Phase 82's `hrAll_eighteen` and `DeltaBasePosFour 18` by Phase 82's
`deltaBasePosFour_eighteen`.  Conditional only. -/
theorem A_eighteen_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (18 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (18 : ℤ)) :
    (A (18 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨9, by norm_num⟩ hrAll_eighteen deltaBasePosFour_eighteen hU habc hhtad

/-- **Master-route corollary at `k = 36`:** `(A 36).Infinite` from
exactly the three open named hypotheses
`UniformSplitPrimeUpperHypFour 36`, `AbcConjecture`, and `HTADFour 36`,
by direct application of the Phase 100 master theorem
`A_infinite_of_uniformSplit_abc_HTAD`, with `HrAll 36` discharged by
Phase 82's `hrAll_thirtysix` and `DeltaBasePosFour 36` by Phase 82's
`deltaBasePosFour_thirtysix`.  Conditional only. -/
theorem A_thirtysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (36 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (36 : ℤ)) :
    (A (36 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨18, by norm_num⟩ hrAll_thirtysix deltaBasePosFour_thirtysix hU habc hhtad

/-- **Master-route corollary at `k = -6`:** `(A (-6)).Infinite` from
exactly the three open named hypotheses
`UniformSplitPrimeUpperHypFour (-6)`, `AbcConjecture`, and `HTADFour (-6)`,
by direct application of the Phase 100 master theorem
`A_infinite_of_uniformSplit_abc_HTAD`, with `HrAll (-6)` discharged by
Phase 82's `hrAll_neg_six` and `DeltaBasePosFour (-6)` by Phase 82's
`deltaBasePosFour_neg_six`.  Conditional only. -/
theorem A_neg_six_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-6 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-6 : ℤ)) :
    (A (-6 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-3, by norm_num⟩ hrAll_neg_six deltaBasePosFour_neg_six hU habc hhtad

/-- **Master-route corollary at `k = 30`:** `(A 30).Infinite` from
exactly the three open named hypotheses
`UniformSplitPrimeUpperHypFour 30`, `AbcConjecture`, and `HTADFour 30`,
by direct application of the Phase 100 master theorem
`A_infinite_of_uniformSplit_abc_HTAD`, with `HrAll 30` discharged by
Phase 82's `hrAll_thirty` and `DeltaBasePosFour 30` by Phase 82's
`deltaBasePosFour_thirty`.  Conditional only. -/
theorem A_thirty_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (30 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (30 : ℤ)) :
    (A (30 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨15, by norm_num⟩ hrAll_thirty deltaBasePosFour_thirty hU habc hhtad

end ProofGen.Erdos479
