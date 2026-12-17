module

public import ProofGen.Erdos479.Phase230Consolidate
public import ProofGen.Erdos479.Phase231CanonicalChain
public import ProofGen.Erdos479.Phase230GeoConst
public import ProofGen.Erdos479.Phase237PsiRateCorrected
public import ProofGen.Erdos479.Phase249RectangleShift
public import ProofGen.Erdos479.Phase249TypeIIL2
public import ProofGen.Erdos479.Phase239APDevSmallDirect

/-!
# Erdős Problem 479: Phase 249 — rewiring the terminal masters onto
`TypeIIPieceL2Remaining249`

## What this file does

`psiRate173` is now a theorem (`psiRate173_proved249`, `Phase249RectangleShift.lean`),
so the AP-deviation input `APDevSmallHyp172 k` depends on exactly one analytic
input: the Bombieri–Vinogradov-strength Type-II `ℓ²` piece, named
`TypeIIPieceL2Remaining249` (`Phase249TypeIIL2.lean:66`).  This file composes

* `apDevSmallHyp172_of_psiRate_bvLevelSum239` (`Phase239APDevSmallDirect.lean`),
* `psiRate173_proved249` (`Phase249RectangleShift.lean`),
* `bvLevelSum_of_typeIIPieceL2Remaining249` (`Phase249TypeIIL2.lean`),

into `apDevSmallHyp172_of_typeIIPieceL2Remaining249`, and substitutes it into the
three terminal masters of the even-`k` chain:

1. `terminal_package230_geoConst` (`Phase230Consolidate.lean:372`) — the shortest
   chain, Kummer input in the bundled `GeoConst229` form;
2. `terminal_package231` (`Phase231CanonicalChain.lean:335`) — the canonical
   chain, Kummer input `KummerSignedRemainderC231`;
3. `A_infinite_of_KummerSignedGeoConst230_weakSigned_PPowHyp219`
   (`Phase230GeoConst.lean:888`) — the sharp-constant `GeoConst230` form,
   together with the canonical abc master
   `A_infinite_of_APDevSmall_KummerSignedC231_SignedEquid_abc231`
   (`Phase231CanonicalChain.lean:381`).

## Named inputs that remain (each still open in the tree)

After this rewiring the even-`k` masters still take, as named inputs:

* `TypeIIPieceL2Remaining249` (BV-strength analytic input; not proved),
* `KummerSignedRemainderGeoConst229 k` or `KummerSignedRemainderC231 k`
  (Kummer wall),
* `WeakSignedEquidFour168 k d` with `0 < d` (or `SignedEquidHypFour k` in the
  sharp forms; Signed wall),
* `PPowHyp219 k` (or `AbcPow10` in the abc forms; PPow wall),
* and, for the canonical masters only, `HrAll k` and `DeltaBasePosFour k`
  (both discharged for 137 even `k`).

No statement below is unconditional: nothing here proves an infinitude without
naming its hypotheses.  Erdős 479 remains **OPEN**; no Bombieri–Vinogradov
estimate is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The AP-deviation node with the BV input in place -/

/-- **`APDevSmallHyp172 k` from the Type-II `ℓ²` remainder** (`k ≠ 0`): compose
the Phase 239 direct assembly (`apDevSmallHyp172_of_psiRate_bvLevelSum239`)
with the now-unconditional `psiRate173_proved249` and the BV level sum obtained
from `TypeIIPieceL2Remaining249` (`bvLevelSum_of_typeIIPieceL2Remaining249`). -/
theorem apDevSmallHyp172_of_typeIIPieceL2Remaining249 {k : ℤ} (hk : k ≠ 0)
    (h : TypeIIPieceL2Remaining249) : APDevSmallHyp172 k :=
  apDevSmallHyp172_of_psiRate_bvLevelSum239 hk psiRate173_proved249
    (bvLevelSum_of_typeIIPieceL2Remaining249 h)

/-- **`APDevSmallHyp172 k` from an explicit BV level sum** (`k ≠ 0`): the same
composition with the BV input supplied directly. -/
theorem apDevSmallHyp172_of_bvLevelSum249 {k : ℤ} (hk : k ≠ 0)
    (hBV : ∃ CBV : ℝ, BVLevelSum183 CBV primT219) : APDevSmallHyp172 k :=
  apDevSmallHyp172_of_psiRate_bvLevelSum239 hk psiRate173_proved249 hBV

/-- **`APDevSmallHyp172 k` from a single Type-II `ℓ²` estimate**
(`k ≠ 0`, any constant `K`): the `∃ K` of `TypeIIPieceL2Remaining249` is
witnessed by `K`. -/
theorem apDevSmallHyp172_of_typeIIPieceL2Hyp238_249 {k : ℤ} {K : ℝ} (hk : k ≠ 0)
    (h : TypeIIPieceL2Hyp238 K 2) : APDevSmallHyp172 k :=
  apDevSmallHyp172_of_typeIIPieceL2Remaining249 hk ⟨K, h⟩

/-! ## 2. Shortest chain: the `GeoConst229` terminal package -/

/-- **`terminal_package230_geoConst` with the AP input supplied by
`TypeIIPieceL2Remaining249`** (Phase 249 rewiring).  Same finite side
(`k ≠ 0, ±1`, `Even k`) and same downstream Kummer/Signed/PPow inputs; the only
change is that `APDevSmallHyp172 k` is no longer a hypothesis but derived from
the Type-II `ℓ²` remainder. -/
theorem terminal_package230_geoConst_typeII249 {k : ℤ} {d : ℝ} (hd : 0 < d)
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
    (hTypeII : TypeIIPieceL2Remaining249)
    (hS : KummerSignedRemainderGeoConst229 k)
    (hsigned : WeakSignedEquidFour168 k d) (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  terminal_package230_geoConst hd hk1 hkm1 hk0 hkeven
    (apDevSmallHyp172_of_typeIIPieceL2Remaining249 hk0 hTypeII)
    hS hsigned hppow

/-- **`terminal_package230_geoConst` with an explicit BV level sum** in place of
the AP input (Phase 249 rewiring, BV form). -/
theorem terminal_package230_geoConst_bvLevelSum249 {k : ℤ} {d : ℝ} (hd : 0 < d)
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
    (hBV : ∃ CBV : ℝ, BVLevelSum183 CBV primT219)
    (hS : KummerSignedRemainderGeoConst229 k)
    (hsigned : WeakSignedEquidFour168 k d) (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  terminal_package230_geoConst hd hk1 hkm1 hk0 hkeven
    (apDevSmallHyp172_of_bvLevelSum249 hk0 hBV) hS hsigned hppow

/-! ## 3. Canonical chain: `terminal_package231` and the abc master -/

/-- **`terminal_package231` with the AP input supplied by
`TypeIIPieceL2Remaining249`** (Phase 249 rewiring, canonical Kummer form). -/
theorem terminal_package231_typeII249 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hTypeII : TypeIIPieceL2Remaining249) (hS : KummerSignedRemainderC231 k)
    (hsigned : WeakSignedEquidFour168 k c) (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  terminal_package231 hc hk0 hk1 hkm1 hkeven hHr hDelta hS
    (apDevSmallHyp172_of_typeIIPieceL2Remaining249 hk0 hTypeII) hsigned hppow

/-- **`terminal_package231` with an explicit BV level sum** in place of the AP
input (Phase 249 rewiring, canonical BV form). -/
theorem terminal_package231_bvLevelSum249 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hBV : ∃ CBV : ℝ, BVLevelSum183 CBV primT219)
    (hS : KummerSignedRemainderC231 k)
    (hsigned : WeakSignedEquidFour168 k c) (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  terminal_package231 hc hk0 hk1 hkm1 hkeven hHr hDelta hS
    (apDevSmallHyp172_of_bvLevelSum249 hk0 hBV) hsigned hppow

/-- **Canonical abc master with the AP input supplied by
`TypeIIPieceL2Remaining249`:** rewiring of
`A_infinite_of_APDevSmall_KummerSignedC231_SignedEquid_abc231`
(`Phase231CanonicalChain.lean:381`). -/
theorem A_infinite_of_KummerSignedC231_SignedEquid_abc_typeII249 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hTypeII : TypeIIPieceL2Remaining249) (hS : KummerSignedRemainderC231 k)
    (hsigned : SignedEquidHypFour k) (habc : AbcPow10) :
    (A k).Infinite :=
  A_infinite_of_APDevSmall_KummerSignedC231_SignedEquid_abc231 hk0 hk1 hkm1
    hkeven hHr hDelta (apDevSmallHyp172_of_typeIIPieceL2Remaining249 hk0 hTypeII)
    hS hsigned habc

/-! ## 4. Sharp-constant chain: `KummerSignedRemainderGeoConst230` -/

/-- **`GeoConst230` from `GeoConst229`:** the `δ/4` threshold of the Phase 229
bundle is stronger than the `δ/2` threshold of the Phase 230 bundle, with the
same FinPass margin and the same geometric constant form. -/
theorem geoConst230_of_geoConst229_249 {k : ℤ}
    (h : KummerSignedRemainderGeoConst229 k) :
    KummerSignedRemainderGeoConst230 k := by
  obtain ⟨δ, c, hδ, hc0, hcδ, hfin, hAt⟩ := h
  exact ⟨δ, c, hδ, hc0, by linarith, hfin, hAt⟩

/-- **`A_infinite_of_KummerSignedGeoConst230_weakSigned_PPowHyp219` with the AP
input supplied by `TypeIIPieceL2Remaining249`** (Phase 249 rewiring, sharp
`GeoConst230` form). -/
theorem A_infinite_of_KummerSignedGeoConst230_typeII249 {k : ℤ} {d : ℝ}
    (hd : 0 < d) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0)
    (hkeven : Even k) (hTypeII : TypeIIPieceL2Remaining249)
    (hS : KummerSignedRemainderGeoConst230 k)
    (hsigned : WeakSignedEquidFour168 k d) (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  A_infinite_of_KummerSignedGeoConst230_weakSigned_PPowHyp219 hd hk1 hkm1 hk0
    hkeven (apDevSmallHyp172_of_typeIIPieceL2Remaining249 hk0 hTypeII)
    hS hsigned hppow

/-- **Sharp-constant form from the `GeoConst229` bundle:** the same master with
the Phase 229 Kummer input, upgraded through `geoConst230_of_geoConst229_249`.
This is `terminal_package230_geoConst_typeII249` re-derived through the Phase 230
sharp-constant master. -/
theorem A_infinite_of_KummerSignedGeoConst229_typeII249 {k : ℤ} {d : ℝ}
    (hd : 0 < d) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0)
    (hkeven : Even k) (hTypeII : TypeIIPieceL2Remaining249)
    (hS : KummerSignedRemainderGeoConst229 k)
    (hsigned : WeakSignedEquidFour168 k d) (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  A_infinite_of_KummerSignedGeoConst230_typeII249 hd hk1 hkm1 hk0 hkeven
    hTypeII (geoConst230_of_geoConst229_249 hS) hsigned hppow

end ProofGen.Erdos479
