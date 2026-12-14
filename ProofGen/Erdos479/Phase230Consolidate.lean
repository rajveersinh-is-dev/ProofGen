module

public import ProofGen.Erdos479.Phase229WeakKummer
public import ProofGen.Erdos479.Phase229Geo
public import ProofGen.Erdos479.Phase228Discover2
public import ProofGen.Erdos479.Phase219AbcReplace
public import ProofGen.Erdos479.Phase171CorrectedMaster

/-!
# Erdős Problem 479: Phase 230 — Consolidated terminal package

One reference file pinning down the current terminal package after
Phases 219/220/225/228/229.  Every theorem below is a composition of
already-proved implications in the tree (cited by exact name); no new
mathematical input is introduced and no hypothesis is discharged.
Erdős 479 remains **open**; every master here is conditional on the
named open hypotheses it lists.

## Inventory of live named hypotheses (exact defs, by terminal wall)

### Wall K — Kummer / corrected-averaged-Chebotarev remainder

The `KMNCharRemainder169` complex and its successive weakenings.  The
chain consumed by the terminal masters is, in the direction of
weakening (each arrow is a proved implication in the tree):

```
KMNCharRemainder169 ──(220SM:630, concludes the SM variant)──▶ 220SM
KummerCharRemainder172 ──(220Canonical:716)──▶ KummerSignedRemainder220
WeakKummerHyp228 ──(229WeakKummer:713 mixed, then 721)──▶ KummerSignedRemainder220
MixedWeak229 ──(228Discover2:301)──▶ KummerSignedRemainderGeo228
Geo228 ──(229Geo:167/186)──▶ GeoConstAt229 c (every c>0) / GeoConst229 (bundled)
```

Definitions (file:line of the `def`):

- `KMNCharRemainder169` — `Phase169AvgCheb.lean:722`.  (The copy at
  `Phase172RemainderSplit.lean:13` is inside that file's header
  comment quoting the def, not a second definition.)
- `KummerCharRemainder172` (norm form) — `Phase172RemainderSplit.lean:160`.
- `APDeviationHyp172` (full-range AP part) — `Phase172RemainderSplit.lean:170`;
  `APDevSmallHyp172` (small-range AP part) — `:185`.  Both are the AP
  sub-part of the `KMNCharRemainder169` decomposition, hence grouped
  under Wall K here; `APDevSmallHyp172 → APDeviationHyp172` is proved
  (`APDeviationHyp172_of_small172`, Phase172) via the unconditional tail.
- `KummerSignedRemainder220` (canonical signed form) —
  `Phase220Canonical.lean:682`.
- `KummerSignedRemainder220SM` (earlier signed variant, same scale) —
  `Phase220SignedMaster.lean:510`.  Note the naming trap:
  `KummerSignedRemainder220_of_KMNCharRemainder169`
  (`Phase220SignedMaster.lean:630`) concludes the **220SM** form, not
  `KummerSignedRemainder220`.
- `CorrectedAveragedChebotarev169` — `Phase169AvgCheb.lean:703`
  (the corrected statement the signed forms feed; its incompatibility
  with the dead Phase 134 original is `not_corrected_and_original169`).
- `KummerSignedRemainderGeo228` (geometric little-o) —
  `Phase228Discover2.lean:292`; `CorrectedGeoLittleO228` — `:334`;
  `UBAveragedGeo228` — `:351`; `SectorGeo228` — `:365` (the last three
  are intermediate packaging forms on the proved chain, not
  independent open inputs).
- `KummerSignedRemainderGeoConstAt229` (fixed-constant geometric) —
  `Phase229Geo.lean:120`; `CorrectedGeoConstAt229` — `:131`;
  `KummerSignedRemainderGeoConst229` (bundled with the FinPass margin
  `δ` and `c < δ/4`) — `:153`.
- `WeakKummerHyp228` (both centered sums `O(X·log X)`) —
  `Phase228Discover4.lean:382`.
- `WeakK229` (`a = k` conjunct alone) — `Phase229WeakKummer.lean:231`;
  `WeakFour229` (`a = 4` conjunct alone) — `:238`;
  `SummedChiSqK229` — `:287`; `SummedChiRepFour229` — `:296`;
  `UniformEquidFour229` — `:477`; `MixedWeak229` — `:707`;
  `CubicChiThreeWeak229` — `:837`; `CubicAdevWeak229` — `:845`;
  `CubicDiffWeak229` — `:855` (the three cubic forms are the `ℓ = 3`
  sub-inputs of the `a = 4` side).
- `KChiSqOnly225` — `Phase225SignedAssembly.lean:315`;
  `FourRepChiSq225` — `:325`; `SignedKummerInput225` — `:338`;
  `FourPartHyp225` — `:984` (definitionally `FourRepChiSq225`,
  `fourPartHyp225_iff225`, `:990`).
- `UniformEquidK227` — `Phase227EqualValueK.lean:302`;
  `EqualValueKHyp226` — `Phase226KChiSq.lean:325`.

### Wall S — signed equidistribution

- `SignedEquidHypFour` (sharp constant `1/2`) —
  `Phase22SignedEquid.lean:36`.  (The copy at
  `Phase168TerminalRepair.lean:14` is inside that file's header
  comment quoting the def.)
- `WeakSignedEquidFour168 k c` (any `c > 0` suffices downstream) —
  `Phase168TerminalRepair.lean:145`; bridge
  `signedEquidHypFour_iff_weakHalf168` — `:149`.
- `SignedEquidHypTwo` — `Phase22SignedEquid.lean:101` is the base-2
  parallel track and is **not** consumed by the base-4 terminal chain
  below.

### Wall P — greatest prime factor (`PPow`)

- `PPowHyp219` — `Phase219AbcReplace.lean:122` (proved equivalent to
  the consumed eventual-positivity statement L and to the
  `Nat.maxPrimeFac` shape; see the graph theorems below).
- `AbcPow10` — `Phase19ABC.lean:40`: retired upstream.  It is no
  longer a hypothesis of any master below; it survives only as a
  sufficient condition for `PPowHyp219` (`ppow219_of_abcPow10_230`
  below, via L at `Phase19ABC.lean:102`).

### Finite side (not a wall; discharged where stated)

- `HrAll` — `Phase75Delta.lean:72`; `DeltaBasePosFour` — `:1940`;
  they yield `SectorSplitHypFour` (`Phase43Split.lean:368`) through
  the proved Phase 90 counting hypothesis in every finite-side master
  below.  `UBAveragedHypFour` is `Phase80AvgUB.lean:56`;
  `DensityHypFour` is `Phase39Density.lean:33`.

## Equivalence / implication graph among the weak forms (proved here as wrappers)

Kummer wall:

- `WeakKummerHyp228 ↔ WeakK229 ∧ WeakFour229`
  (`weak228_iff_split230`, = `weakKummerHyp228_iff229`, Phase229:277).
- `WeakK229 ↔ SummedChiSqK229` (`k ≠ 0`, Phase229:388);
  `WeakFour229 ↔ SummedChiRepFour229` (Phase229:450);
  hence `WeakKummerHyp228 ↔ SummedChiSqK229 ∧ SummedChiRepFour229`
  (`k ≠ 0`, Phase229:458).
- `MixedWeak229 ↔ WeakK229 ∧ FourRepChiSq225` (definitional, Phase229:707);
  `WeakKummerHyp228 → MixedWeak229` (Phase229:713) and
  `WeakFour229 → FourRepChiSq225` (Phase229:663), so the split pair
  implies the mixed pair, strictly weaker at scale level
  (`masterScale_not_O_scale228229`, Phase229:733).
- `MixedWeak229 → KummerSignedRemainder220 → KummerSignedRemainderGeo228
  → KummerSignedRemainderGeoConstAt229 k c` (any `c > 0`), and with
  `SectorSplitHypFour` the bundled `KummerSignedRemainderGeoConst229`
  (Phase229Geo:186).  No converse is proved at any of these steps.
- `UniformEquidK227 ∧ UniformEquidFour229 → WeakKummerHyp228`
  (Phase229:587); `CubicChiThreeWeak229 ↔ CubicAdevWeak229 ∧
  CubicDiffWeak229` (Phase229:864).
- Norm-to-signed: `KummerCharRemainder172 → KummerSignedRemainder220`
  (`k ≠ 0`, Phase220Canonical:716).

Signed wall: `SignedEquidHypFour ↔ WeakSignedEquidFour168 k (1/2)`
(Phase168:149); downstream only `c > 0` is consumed.

PPow wall: `PPowHyp219 ↔` eventual `omegaFour`-positivity (L) `↔`
`Nat.maxPrimeFac` shape (Phase219:198); `AbcPow10 → PPowHyp219`
(`k ≠ 0`, new wrapper below).

## The masters

- `terminal_package230` (below): the weakest *upstream-named*
  Kummer package in the proved chain, as requested —
  `WeakK229 + FourRepChiSq225` (i.e. `MixedWeak229`), with
  `APDevSmallHyp172`, `WeakSignedEquidFour168 k c` (`c > 0`),
  `PPowHyp219`, and the finite side, concluding `(A k).Infinite`.
  Proof: `MixedWeak229 → KummerSignedRemainder220` (Phase229:721)
  `→ KummerSignedRemainderGeo228` (Phase228:301), then the Phase 228
  weak-signed master (`Phase228Discover2.lean:883`).
- `terminal_package230_geoConst` (below): the weakest proved
  downstream Kummer *form* — the bundled small-constant geometric
  input `KummerSignedRemainderGeoConst229` in place of the whole
  `WeakK229`/`FourRep`/`220`/`Geo228` stack, and no separate finite
  side (its FinPass-margin conjunct is the finite side's output,
  bundled).  This is exactly the Phase 229Geo master
  (`Phase229Geo.lean:680`).  `terminal_package230`'s hypotheses imply
  its Kummer hypothesis (via the chain above plus `SectorSplitHypFour`
  from the finite side), so the former is the upstream-named face of
  the latter; no implication from the constant form back to
  `MixedWeak229`/`Geo228` is proved or claimed (scale separation:
  `scale_const_not_littleO229`, Phase229Geo:773).
- Corollaries: sharp-signed and split-pair/`WeakKummerHyp228` variants
  of `terminal_package230`, and the `k = 6`, `k = 10` specializations
  with the finite side discharged.

**Honest labelling:** `WeakK229`, `WeakFour229`, `WeakKummerHyp228`,
`MixedWeak229`, `KummerSignedRemainder220`,
`KummerSignedRemainderGeo228`, `KummerSignedRemainderGeoConst229` and
its `At` form, `APDevSmallHyp172`, `SignedEquidHypFour` /
`WeakSignedEquidFour168`, and `PPowHyp219` are all open/named; none is
proved here.  Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Equivalence graph: Kummer wall -/

/-- **Split equivalence (wrapper):** `WeakKummerHyp228` is exactly the
pair `WeakK229 ∧ WeakFour229`.  = `weakKummerHyp228_iff229`
(`Phase229WeakKummer.lean:277`). -/
theorem weak228_iff_split230 {k : ℤ} :
    WeakKummerHyp228 k ↔ WeakK229 k ∧ WeakFour229 k :=
  weakKummerHyp228_iff229

/-- **Summed-χ² equivalence at `a = k` (wrapper, `k ≠ 0`):**
`WeakK229 ↔ SummedChiSqK229`.  = `weakK229_iff_summedChiSqK229`
(`Phase229WeakKummer.lean:388`). -/
theorem weakK229_iff_summed230 {k : ℤ} (hk : k ≠ 0) :
    WeakK229 k ↔ SummedChiSqK229 k :=
  weakK229_iff_summedChiSqK229 hk

/-- **Summed-χ² equivalence at `a = 4` (wrapper):**
`WeakFour229 ↔ SummedChiRepFour229`.  =
`weakFour229_iff_summedChiRepFour229` (`Phase229WeakKummer.lean:450`). -/
theorem weakFour229_iff_summed230 {k : ℤ} :
    WeakFour229 k ↔ SummedChiRepFour229 k :=
  weakFour229_iff_summedChiRepFour229

/-- **Capstone summed equivalence (wrapper, `k ≠ 0`):**
`WeakKummerHyp228 ↔ SummedChiSqK229 ∧ SummedChiRepFour229`.  =
`weakKummerHyp228_iff_summed229` (`Phase229WeakKummer.lean:458`). -/
theorem weak228_iff_summed230 {k : ℤ} (hk : k ≠ 0) :
    WeakKummerHyp228 k ↔ SummedChiSqK229 k ∧ SummedChiRepFour229 k :=
  weakKummerHyp228_iff_summed229 hk

/-- **Mixed pair unfolding (wrapper, definitional):** `MixedWeak229`
is `WeakK229 ∧ FourRepChiSq225` by definition
(`Phase229WeakKummer.lean:707`). -/
theorem mixedWeak229_iff230 {k : ℤ} :
    MixedWeak229 k ↔ WeakK229 k ∧ FourRepChiSq225 k :=
  Iff.rfl

/-- **`WeakFour229 → FourRepChiSq225` (wrapper):** the weak-scale
`a = 4` bound implies the master-scale repaired bound.  =
`FourRepChiSq225_of_weakFour229` (`Phase229WeakKummer.lean:663`). -/
theorem fourRep230_of_weakFour229 {k : ℤ} (h : WeakFour229 k) :
    FourRepChiSq225 k :=
  FourRepChiSq225_of_weakFour229 h

/-- **Split pair implies the mixed pair (wrapper):**
`WeakK229 ∧ WeakFour229 → MixedWeak229`, via
`FourRepChiSq225_of_weakFour229`.  Composes `weakK229_of_weak228229`/
`weakFour229_of_weak228229` inverses with Phase229:663. -/
theorem mixedWeak230_of_weakPair230 {k : ℤ}
    (hK : WeakK229 k) (h4 : WeakFour229 k) : MixedWeak229 k :=
  ⟨hK, fourRep230_of_weakFour229 h4⟩

/-- **`MixedWeak229 → KummerSignedRemainder220` (wrapper, `k ≠ 0`).**
= `KummerSignedRemainder220_of_mixedWeak229`
(`Phase229WeakKummer.lean:721`). -/
theorem signed220_230_of_mixedWeak229 {k : ℤ} (hk : k ≠ 0)
    (h : MixedWeak229 k) : KummerSignedRemainder220 k :=
  KummerSignedRemainder220_of_mixedWeak229 hk h

/-- **`KummerSignedRemainder220 → KummerSignedRemainderGeo228`
(wrapper).** = `KummerSignedRemainderGeo228_of_KummerSignedRemainder220`
(`Phase228Discover2.lean:301`). -/
theorem geo228_230_of_signed220 {k : ℤ}
    (h : KummerSignedRemainder220 k) : KummerSignedRemainderGeo228 k :=
  KummerSignedRemainderGeo228_of_KummerSignedRemainder220 h

/-- **`KummerSignedRemainderGeo228 →` constant form at every `c > 0`
(wrapper).** = `geoConstAt229_of_geo228` (`Phase229Geo.lean:167`). -/
theorem geoConstAt230_of_geo228 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (h : KummerSignedRemainderGeo228 k) :
    KummerSignedRemainderGeoConstAt229 k c :=
  geoConstAt229_of_geo228 hc h

/-- **Bundled constant form from sector split + geometric little-o
(wrapper).** = `geoConst229_of_sectorSplit_geo228`
(`Phase229Geo.lean:186`). -/
theorem geoConst230_of_sectorSplit_geo228CO {k : ℤ}
    (hsplit : SectorSplitHypFour k) (hgeo : KummerSignedRemainderGeo228 k) :
    KummerSignedRemainderGeoConst229 k :=
  geoConst229_of_sectorSplit_geo228 hsplit hgeo

/-- **Norm remainder implies signed remainder (wrapper, `k ≠ 0`).**
= `KummerSignedRemainder220_of_KummerCharRemainder172`
(`Phase220Canonical.lean:716`). -/
theorem signed220_230_of_norm172 {k : ℤ} (hk : k ≠ 0)
    (h : KummerCharRemainder172 k) : KummerSignedRemainder220 k :=
  KummerSignedRemainder220_of_KummerCharRemainder172 hk h

/-- **Uniform pair implies `WeakKummerHyp228` (wrapper, `k ≠ 0`).**
= `WeakKummerHyp228_of_uniformEquidPair229`
(`Phase229WeakKummer.lean:587`). -/
theorem weak228_230_of_uniformPair229 {k : ℤ} (hk : k ≠ 0)
    (hK : UniformEquidK227 k) (h4 : UniformEquidFour229 k) :
    WeakKummerHyp228 k :=
  WeakKummerHyp228_of_uniformEquidPair229 hk hK h4

/-- **Cubic `ℓ = 3` split at the weak scale (wrapper).** =
`cubicChiThreeWeak229_iff229` (`Phase229WeakKummer.lean:864`). -/
theorem cubicWeak230_iff230 {k : ℤ} :
    CubicChiThreeWeak229 k ↔ CubicAdevWeak229 k ∧ CubicDiffWeak229 k :=
  cubicChiThreeWeak229_iff229

/-- **`FourPartHyp225 ↔ FourRepChiSq225` (wrapper, definitional).**
= `fourPartHyp225_iff225` (`Phase225SignedAssembly.lean:990`). -/
theorem fourPart225_iff230 {k : ℤ} :
    FourPartHyp225 k ↔ FourRepChiSq225 k :=
  fourPartHyp225_iff225

/-! ## Equivalence graph: signed and PPow walls -/

/-- **Signed bridge (wrapper):** `SignedEquidHypFour` is the
`c = 1/2` case of `WeakSignedEquidFour168`.  =
`signedEquidHypFour_iff_weakHalf168` (`Phase168TerminalRepair.lean:149`). -/
theorem signedEquid_iff_weakHalf230 (k : ℤ) :
    SignedEquidHypFour k ↔ WeakSignedEquidFour168 k (1 / 2) :=
  signedEquidHypFour_iff_weakHalf168 k

/-- **`PPowHyp219` is exactly eventual `omegaFour`-positivity
(new consolidation, `k ≠ 0`):** forward is
`omegaFour_pos_eventually_of_PPowHyp219` (`Phase219AbcReplace.lean:150`),
backward is `PPowHyp219_of_omegaFour_pos_eventually` (`:175`). -/
theorem ppow219_iff_omegaFour_eventual230 {k : ℤ} (hk : k ≠ 0) :
    PPowHyp219 k ↔ ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      p ∈ admissibleFourPrimes k → 0 < omegaFour k p :=
  ⟨fun h => omegaFour_pos_eventually_of_PPowHyp219 hk h,
    fun h => PPowHyp219_of_omegaFour_pos_eventually h⟩

/-- **`PPowHyp219` in `Nat.maxPrimeFac` shape (wrapper).** =
`PPowHyp219_iff_maxPrimeFac219` (`Phase219AbcReplace.lean:198`). -/
theorem ppow219_iff_maxPrimeFac230 {k : ℤ} :
    PPowHyp219 k ↔ ∃ B : ℕ, ∀ p : ℕ, B ≤ p →
      p ∈ admissibleFourPrimes k →
      p < Nat.maxPrimeFac (((4 : ℤ) ^ p - k).natAbs) :=
  PPowHyp219_iff_maxPrimeFac219

/-- **`AbcPow10 → PPowHyp219` (`k ≠ 0`; new wrapper):** abc gives the
eventual positivity L (`omegaFour_pos_eventually_of_abcPow10`,
`Phase19ABC.lean:102`), which is `PPowHyp219` by the backward
direction above.  This is the only surviving role of `AbcPow10` in
the terminal package. -/
theorem ppow219_of_abcPow10_230 {k : ℤ} (hk : k ≠ 0) (habc : AbcPow10) :
    PPowHyp219 k :=
  PPowHyp219_of_omegaFour_pos_eventually
    (omegaFour_pos_eventually_of_abcPow10 hk habc)

/-! ## Terminal masters (Phase 230) -/

/-- **Consolidated terminal master, weakest upstream-named Kummer
package (Phase 230):** finite side (`k ≠ 0, ±1`, `Even k`, `HrAll k`,
`DeltaBasePosFour k`) + `WeakK229 k` + `FourRepChiSq225 k` (together
`MixedWeak229 k`) + `APDevSmallHyp172 k` +
`WeakSignedEquidFour168 k c` with `0 < c` + `PPowHyp219 k` imply
`(A k).Infinite`.

Proof: `MixedWeak229 → KummerSignedRemainder220`
(`KummerSignedRemainder220_of_mixedWeak229`, Phase229) `→
KummerSignedRemainderGeo228` (`Phase228Discover2:301`), then the
Phase 228 weak-signed master
`A_infinite_of_KummerSignedGeo228_weakSigned_PPowHyp219`
(`Phase228Discover2.lean:883`), which discharges `SectorSplitHypFour`
from the finite side.  Conditional on the named open hypotheses; no
infinitude is claimed unconditionally. -/
theorem terminal_package230 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hWeakK : WeakK229 k) (hFourRep : FourRepChiSq225 k)
    (hAP : APDevSmallHyp172 k) (hsigned : WeakSignedEquidFour168 k c)
    (hppow : PPowHyp219 k) :
    (A k).Infinite := by
  have hMixed : MixedWeak229 k := ⟨hWeakK, hFourRep⟩
  have h220 : KummerSignedRemainder220 k :=
    KummerSignedRemainder220_of_mixedWeak229 hk0 hMixed
  have hGeo : KummerSignedRemainderGeo228 k :=
    KummerSignedRemainderGeo228_of_KummerSignedRemainder220 h220
  exact A_infinite_of_KummerSignedGeo228_weakSigned_PPowHyp219 hc hk1 hkm1
    hk0 hkeven hHr hDelta hAP hGeo hsigned hppow

/-- **Consolidated terminal master, weakest proved downstream Kummer
form (Phase 230):** `APDevSmallHyp172 k` +
`KummerSignedRemainderGeoConst229 k` (bundled small-constant
geometric signed remainder, `c < δ/4` for its FinPass margin `δ`) +
`WeakSignedEquidFour168 k d` with `0 < d` + `PPowHyp219 k` imply
`(A k).Infinite`.  No separate finite side: the FinPass-margin
conjunct bundled into the Kummer input is exactly the finite side's
output (`SectorSplitHypFour`-derived).  = the Phase 229Geo master
`A_infinite_of_KummerSignedGeoConst229_weakSigned_PPowHyp219`
(`Phase229Geo.lean:680`). -/
theorem terminal_package230_geoConst {k : ℤ} {d : ℝ} (hd : 0 < d)
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeoConst229 k)
    (hsigned : WeakSignedEquidFour168 k d) (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  A_infinite_of_KummerSignedGeoConst229_weakSigned_PPowHyp219 hd hk1 hkm1
    hk0 hkeven hAP hS hsigned hppow

/-- **Sharp-signed variant of `terminal_package230`:** the same
master with `SignedEquidHypFour k` in place of
`WeakSignedEquidFour168 k c` (the `c = 1/2` bridge, Phase168:149). -/
theorem terminal_package230_signed {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hWeakK : WeakK229 k) (hFourRep : FourRepChiSq225 k)
    (hAP : APDevSmallHyp172 k) (hsigned : SignedEquidHypFour k)
    (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  terminal_package230 (by norm_num) hk0 hk1 hkm1 hkeven hHr hDelta hWeakK
    hFourRep hAP ((signedEquidHypFour_iff_weakHalf168 k).mp hsigned) hppow

/-- **`WeakKummerHyp228` variant of `terminal_package230`:** the
split-pair (hence, by `weak228_iff_split230`, the full weak
hypothesis) in place of the mixed pair, via
`WeakFour229 → FourRepChiSq225` (Phase229:663). -/
theorem terminal_package230_of_weak228 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hWeak : WeakKummerHyp228 k)
    (hAP : APDevSmallHyp172 k) (hsigned : WeakSignedEquidFour168 k c)
    (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  terminal_package230 hc hk0 hk1 hkm1 hkeven hHr hDelta
    (weakK229_of_weak228229 hWeak)
    (FourRepChiSq225_of_weakFour229 (weakFour229_of_weak228229 hWeak))
    hAP hsigned hppow

/-- **`terminal_package230` at `k = 6`:** finite side discharged
(`HrAll_of_HrOne hrOne_six`, `deltaBasePosFour_six`); conditional on
`WeakK229 6`, `FourRepChiSq225 6`, `APDevSmallHyp172 6`,
`WeakSignedEquidFour168 6 c` (`c > 0`), and `PPowHyp219 6` (all
open/named). -/
theorem A_six_infinite_terminal_package230 {c : ℝ} (hc : 0 < c)
    (hWeakK : WeakK229 (6 : ℤ)) (hFourRep : FourRepChiSq225 (6 : ℤ))
    (hAP : APDevSmallHyp172 (6 : ℤ))
    (hsigned : WeakSignedEquidFour168 (6 : ℤ) c) (hppow : PPowHyp219 (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  terminal_package230 hc (by norm_num) (by norm_num) (by norm_num)
    ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six) deltaBasePosFour_six
    hWeakK hFourRep hAP hsigned hppow

/-- **`terminal_package230` at `k = 10`:** finite side discharged
(`HrAll_of_HrOne hrOne_ten`, `deltaBasePosFour_ten`); conditional on
`WeakK229 10`, `FourRepChiSq225 10`, `APDevSmallHyp172 10`,
`WeakSignedEquidFour168 10 c` (`c > 0`), and `PPowHyp219 10` (all
open/named). -/
theorem A_ten_infinite_terminal_package230 {c : ℝ} (hc : 0 < c)
    (hWeakK : WeakK229 (10 : ℤ)) (hFourRep : FourRepChiSq225 (10 : ℤ))
    (hAP : APDevSmallHyp172 (10 : ℤ))
    (hsigned : WeakSignedEquidFour168 (10 : ℤ) c)
    (hppow : PPowHyp219 (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  terminal_package230 hc (by norm_num) (by norm_num) (by norm_num)
    ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten) deltaBasePosFour_ten
    hWeakK hFourRep hAP hsigned hppow

end ProofGen.Erdos479
