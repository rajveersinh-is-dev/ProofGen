module

public import ProofGen.Erdos479.Phase230WeakFour
public import ProofGen.Erdos479.Phase230Consolidate
public import ProofGen.Erdos479.Phase228Discover3
public import ProofGen.Erdos479.Phase225EqualPair

/-!
# Erdős Problem 479: Phase 231 — harvest of Phases 220–230

## New positive combinations proved here (Tier A)

Grep-verified novelty: before this file, `WeakFour230` and
`FourChiSqLogFive230` occur only in `Phase230WeakFour.lean`, and no
theorem in the tree concludes `MixedWeak230` from
`FourChiSqLogFive230`, or `CubicCharSumSmall225` from either of them
(the previously proved conclusions with hyp `MixedWeak230` are
`mixedWeak230_of_mixedWeak229`, Phase230WeakFour:283, and
`mixedWeak230_of_weakPair230`, Phase230Consolidate:233, both through
`WeakFour229`/`FourRepChiSq225`).

1. **`harvest231_mixedWeak230`:** `WeakK229 k ∧ FourChiSqLogFive230 k →
   MixedWeak230 k` — the `a = k` conjunct verbatim, the `a = 4`
   conjunct by `WeakFour230_of_fourChiSqLogFive230`
   (Phase230WeakFour:199).  Hence `harvest231_master`:
   `… → KummerSignedRemainder220 k` (`k ≠ 0`), and the headline
   **`harvest231`**: the Phase 230 consolidated terminal master
   (`terminal_package230`, Phase230Consolidate:347) with
   `FourChiSqLogFive230 k` in place of `FourRepChiSq225 k` — a strict
   weakening of the `a = 4` input as a scale scheme
   (`logFive_not_O_master230`, Phase230WeakFour:570), plus `k = 6, 10`
   specialisations.  All other hypotheses are exactly those of
   `terminal_package230`; nothing is discharged unconditionally.
2. **`harvest231_cubicChar_of_weakFour230`:** `WeakFour230 k →
   CubicCharSumSmall225 3 k`.  New edge: `√χ²₃` is one nonnegative
   summand of the summed square roots, so `χ²₃ ≤ (C·X/(logX)²)² =
   C²X²/(logX)⁴`, and `D² ≤ 2χ²₃`
   (`cubeDiffSq_le_two_chiRepThree228`, Phase228Discover3:490, from
   the exact identity `chiRepFour225_three_eq_adev_diff226`,
   Phase226FourPart:504).  Corollary
   `harvest231_equalPairThree_of_weakFour230` by the iff
   `equalPair_three_reduced225` (Phase225EqualPair:410).
3. **`harvest231_cubicChar_of_fourChiSqLogFive230`:** for every `A`,
   `FourChiSqLogFive230 k → CubicCharSumSmall225 A k`.  The `ℓ = 3`
   term of the summed bound gives `D² ≤ 2C·X√X/(logX)⁵`, and
   `(logX)^{A+1} ≤ (logX)^{A+7} ≤ √X ≤ √X·(logX)⁵` eventually
   (`eventually_log_pow_le_sqrt172`, Phase172RemainderSplit:307), so
   the bound fits the `X²/(logX)^{A+1}` cubic scale at every `A`.
   Previously `CubicCharSumSmall225 A` was reached only from the
   stronger-scale `CubicDiffWeak229` (Phase229WeakKummer:944),
   `CubicDiffFourScale226` (Phase226FourPart:680) or `CubicChiThree226`
   (:699) — all single-level-at-strong-scale inputs.

## Harvest table: does any pair of proved facts now jointly close each named hyp?

Verdicts after this file.  "Jointly closed (conditional)" means a
proved implication in the tree discharges the hyp from named open
inputs; "closed unconditionally" means proved outright.  File:line
are the defining / key-implication sites.

* `MixedWeak230` — **yes (conditional, NEW)**: `WeakK229 ∧
  FourChiSqLogFive230` (this file); previously `WeakK229 ∧ WeakFour229`
  (Phase230Consolidate:233).  Def Phase230WeakFour:278.
* `KummerSignedRemainder220` — **yes (conditional, NEW form)**: via
  `MixedWeak230` above (`harvest231_master`); previously via
  `MixedWeak229` (Phase229WeakKummer:721), `WeakKummerHyp228`, dyadic
  χ² hyps, or BDH + tranches.
* Terminal `(A k).Infinite` — **yes (conditional, NEW form)**:
  `harvest231` with the one-log-weaker `a = 4` input; cf.
  `terminal_package230` (Phase230Consolidate:347).
* `CubicCharSumSmall225 A` — **yes (conditional, NEW edges)**:
  from `FourChiSqLogFive230` at every `A` and from `WeakFour230` at
  `A = 3` (this file).  **Not** closed unconditionally: no proved
  bound on `D = cubeDiff225` exists; the proved
  `(N₁−N/3)² = o(X²/(logX)²)` (Phase229WeakKummer:918) controls only
  the real part of the identity
  `χ²₃ = (3/2)(N₁−N/3)² + D²/2`.  Def Phase225EqualPair:399.
* `EqualPairThreeCentered225 A` — **yes (conditional)**: iff
  `CubicCharSumSmall225 A` (`equalPair_three_reduced225`,
  Phase225EqualPair:410); hence from `WeakFour230` at `A = 3` (NEW).
  Def Phase225EqualPair:388.
* `WeakK229` (↔ `SummedChiSqK229`, Phase229WeakKummer:388) — **no**:
  implied by `UniformEquidK227` (:488) only; the `a = k` side has no
  single-term trick, and no unconditional summed bound exists.
  Def Phase229WeakKummer:231.
* `WeakFour229` (↔ `SummedChiRepFour229`, Phase229WeakKummer:450) —
  **no**: implied by `UniformEquidFour229` (:539) only.  Def :238.
* `FourRepChiSq225` ↔ `FourPartHyp225` ↔ `FourCubicSumHyp226` —
  **no**: implied by `UniformChi227` (Phase227FourCubic:553), which
  is open; §6 of Phase 227 proves the spec-only symbol cannot give
  it (adversarial admissible choice has `χ² ≳ c·X²/(logX)²`,
  `advFourChi227_lower_eventually227`, Phase227FourCubic:778).
  Canonical Frobenius identification + uniform-in-`ℓ` rate absent.
* `CubicAdevFourScale226` / `CubicAdevWeak229` — **no**: the proved
  qualitative `(N₁−N/3)² = o(X²/(logX)²)`
  (`cubeAdevSq_littleO_principal229`, Phase229WeakKummer:918, from
  `tendsto_dev_one227`, Phase227FourCubic:495) is weaker than the
  four-part scale by `√X·(logX)⁴` and than the weak scale by
  `X/(logX)³` (`xSq_div_logSq_eq_mul_scale228229`,
  Phase229WeakKummer:930).  Qualitative PIT gives no rate.
* `CubicChiThree226` — **no**: iff adev ∧ diff at the four-part scale
  (`cubicChiThree226_iff226`, Phase226FourPart:576); the adev half
  already fails from proved facts (previous row).
* `KummerBDHHyp221` + `SmallTranche221` + `LargeTranche221` —
  **no**: `KummerSignedRemainder220_of_BDH221`
  (Phase221MediumL:551) is proved conditional on all three; the
  tranches are open and fixed-`ℓ` PIT (Phase 227) does not uniformise
  over `ℓ < (logX)^{1/4}` or `ℓ > (logX)^{1/2}`.  Defs
  Phase221MediumL:147,155,164.
* `DyadicChiSqHyp221` / `DyadicChiSqRepairedHyp225` —
  **no**: conditional chain proved (`KummerSignedRemainder220_of_dyadicChiSq221`,
  Phase221DyadicCS:787; `kummerSignedRemainder_of_repaired225`,
  Phase225ChiSqRepair:748), inputs open; trivial summed bounds miss
  by log powers (audit Phase230WeakFour:82–93; gap Phase226KChiSq:602).
* `APCountRate225` / `CubicCountRate225` / `HeckeThreeRate225` —
  **no**: jointly they give the `ℓ = 3` signed term
  (`threeSignedFour225_le_of_countRates225`, Phase225ThreeExact:642;
  `threeTerm_reduced225`, :902) — already integrated — but the rates
  themselves are open: only qualitative densities are proved
  (`apThree_tendsto225`, :460; `tendsto_apFinset227`,
  Phase227FourCubic:379).  Defs Phase225ThreeExact:621,632,801.
* `SectorGeo228` / `CorrectedGeoPiConstAt230` /
  `CorrectedGeoConstAt229` — **no unconditional joint closure**:
  the Geo implication chain is fully integrated
  (`KummerSignedRemainderGeo228_of_KummerSignedRemainder220`,
  Phase228Discover2:301; `correctedGeoPiConst230_of_correctedGeoConst229`,
  Phase230GeoConst:373; `sectorGeo230_of_correctedPiConst230`, :457),
  but the proved fixed-`ℓ` densities (Phase 227: `finrank_M4_eq_mul_sub_one227`
  :111, `primeIdealTheoremHyp_M4_227` :197,
  `tendsto_splitM4_mul_log_div227` :212) are per-fixed-`ℓ`, while
  `sectorDev230` (Phase230GeoConst:109) sums over `ℓ ≤ √X·logX`.
  Phase 174 conductor grouping (`psiAP_two_mul_prime_eq_grouped174`,
  Phase174ConductorGroup:649; correction bound :662) is fixed-modulus
  qualitative grouping over ℚ, already consumed in the APDev172
  chain; combining two qualitative statements yields no uniformity
  or rate.  Defs Phase228Discover2:365, Phase230GeoConst:122.
* `PrimeIdealTheoremHyp (M4 ℓ k)` (prime `ℓ ≥ 3`) — **yes,
  unconditionally, already integrated**: `primeIdealTheoremHyp_M4_227`
  (Phase227FourCubic:197) from the degree formula (:111) + Phase 90
  counting + Phase 79 continuation.  It propagates only to
  qualitative fixed-field densities, not to any χ² rate above.
* `WeightedFour230` — **no edge to the master, refuted route**: the
  `(2ℓ)⁻¹` weights shrink the sum in the wrong direction and the
  `X²/(logX)⁴` scale is not `O` of the master scale
  (`xSq_logFour_not_O_master230`, Phase230WeakFour:503).
* `PPowHyp219` — **no**: `AbcPow10 → PPowHyp219` is integrated
  (`ppow219_of_abcPow10_230`, Phase230Consolidate:325); `PPowHyp219`
  itself remains open.

## Tier summary

* Tier A (new proved combinations): `harvest231_mixedWeak230`,
  `harvest231_master`, `harvest231` (+ `k = 6, 10`),
  `harvest231_cubicChar_of_weakFour230`,
  `harvest231_cubicChar_of_fourChiSqLogFive230`,
  `harvest231_equalPairThree_of_weakFour230`.
* Tier B (harvest table above): every other named hyp of
  Phases 220–230 audited; each is either already integrated as a
  conditional implication or provably not closable from the proved
  facts for the stated reason.
* Open/named: everything listed; Erdős 479 remains open.  No
  infinitude is claimed unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. `WeakK229 ∧ FourChiSqLogFive230 → MixedWeak230` and the terminal master -/

/-- **`WeakK229 ∧ FourChiSqLogFive230 → MixedWeak230` (Phase 231,
Tier A; new):** the `a = k` conjunct verbatim; the `a = 4` conjunct is
`WeakFour230_of_fourChiSqLogFive230` (Phase230WeakFour:199), consuming
the summed χ² bound at the one-log-weaker `(logX)⁵` scale directly,
with no passage through `FourRepChiSq225`/`WeakFour229`. -/
theorem harvest231_mixedWeak230 {k : ℤ} (hK : WeakK229 k)
    (h4 : FourChiSqLogFive230 k) : MixedWeak230 k :=
  ⟨hK, WeakFour230_of_fourChiSqLogFive230 h4⟩

/-- **`WeakK229 ∧ FourChiSqLogFive230 → KummerSignedRemainder220`
(Phase 231, Tier A; new):** `harvest231_mixedWeak230` composed with
`KummerSignedRemainder220_of_mixedWeak230` (Phase230WeakFour:293). -/
theorem harvest231_master {k : ℤ} (hk : k ≠ 0) (hK : WeakK229 k)
    (h4 : FourChiSqLogFive230 k) : KummerSignedRemainder220 k :=
  KummerSignedRemainder220_of_mixedWeak230 hk (harvest231_mixedWeak230 hK h4)

/-- **Terminal master with the `(logX)⁵` `a = 4` input (Phase 231,
Tier A; new):** exactly `terminal_package230`
(Phase230Consolidate:347) with `FourChiSqLogFive230 k` in place of
`FourRepChiSq225 k`.  Proof: `harvest231_master` `→`
`KummerSignedRemainderGeo228` (Phase228Discover2:301), then the
Phase 228 weak-signed master, as in Phase 230.  Conditional on the
named open hypotheses; no infinitude is claimed unconditionally. -/
theorem harvest231 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hWeakK : WeakK229 k) (hFourLog5 : FourChiSqLogFive230 k)
    (hAP : APDevSmallHyp172 k) (hsigned : WeakSignedEquidFour168 k c)
    (hppow : PPowHyp219 k) :
    (A k).Infinite := by
  have h220 : KummerSignedRemainder220 k :=
    harvest231_master hk0 hWeakK hFourLog5
  have hGeo : KummerSignedRemainderGeo228 k :=
    KummerSignedRemainderGeo228_of_KummerSignedRemainder220 h220
  exact A_infinite_of_KummerSignedGeo228_weakSigned_PPowHyp219 hc hk1 hkm1
    hk0 hkeven hHr hDelta hAP hGeo hsigned hppow

/-- **`harvest231` at `k = 6` (Phase 231):** finite side discharged;
conditional on `WeakK229 6`, `FourChiSqLogFive230 6`,
`APDevSmallHyp172 6`, `WeakSignedEquidFour168 6 c` (`c > 0`), and
`PPowHyp219 6` (all open/named). -/
theorem harvest231_six {c : ℝ} (hc : 0 < c)
    (hWeakK : WeakK229 (6 : ℤ)) (hFourLog5 : FourChiSqLogFive230 (6 : ℤ))
    (hAP : APDevSmallHyp172 (6 : ℤ))
    (hsigned : WeakSignedEquidFour168 (6 : ℤ) c) (hppow : PPowHyp219 (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  harvest231 hc (by norm_num) (by norm_num) (by norm_num)
    ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six) deltaBasePosFour_six
    hWeakK hFourLog5 hAP hsigned hppow

/-- **`harvest231` at `k = 10` (Phase 231):** finite side discharged;
conditional on `WeakK229 10`, `FourChiSqLogFive230 10`,
`APDevSmallHyp172 10`, `WeakSignedEquidFour168 10 c` (`c > 0`), and
`PPowHyp219 10` (all open/named). -/
theorem harvest231_ten {c : ℝ} (hc : 0 < c)
    (hWeakK : WeakK229 (10 : ℤ)) (hFourLog5 : FourChiSqLogFive230 (10 : ℤ))
    (hAP : APDevSmallHyp172 (10 : ℤ))
    (hsigned : WeakSignedEquidFour168 (10 : ℤ) c) (hppow : PPowHyp219 (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  harvest231 hc (by norm_num) (by norm_num) (by norm_num)
    ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten) deltaBasePosFour_ten
    hWeakK hFourLog5 hAP hsigned hppow

/-! ## 2. The `ℓ = 3` single term: `WeakFour230` and `FourChiSqLogFive230` give the cubic bound -/

/-- **`WeakFour230 → CubicCharSumSmall225 3` (Phase 231, Tier A;
new):** `√(chiRep₄)₃` is one nonnegative summand of the summed square
roots in `WeakFour230`, hence `chiRep₃ ≤ (C·X/(logX)²)² =
C²X²/(logX)⁴` eventually (constant `2C²` after `D² ≤ 2·chiRep₃`,
`cubeDiffSq_le_two_chiRepThree228`).  The `A = 3` cubic scale
`X²/(logX)⁴` is exactly the square of the `WeakFour230` scale. -/
theorem harvest231_cubicChar_of_weakFour230 {k : ℤ} (h : WeakFour230 k) :
    CubicCharSumSmall225 3 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨2 * C ^ 2, mul_pos (by norm_num) (pow_pos hC 2), max X₀ 36,
    fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 36).trans hX
  have hX36 : 36 ≤ X := (le_max_right X₀ 36).trans hX
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hmem3 : 3 ∈ levelRange169 X :=
    mem_levelRange169.mpr ⟨by norm_num, by omega, by norm_num,
      three_le_sqrt_mul_log225 hX36⟩
  have hsingle : Real.sqrt (chiRepFour225 X 3 k) ≤
      ∑ ℓ ∈ levelRange169 X, Real.sqrt (chiRepFour225 X ℓ k) :=
    Finset.single_le_sum (f := fun ℓ => Real.sqrt (chiRepFour225 X ℓ k))
      (fun ℓ _ => Real.sqrt_nonneg _) hmem3
  have hsqrt_le : Real.sqrt (chiRepFour225 X 3 k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    le_trans hsingle (hb X hX₀)
  have hchi : chiRepFour225 X 3 k ≤
      (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
    rw [← Real.sq_sqrt (chiRepFour225_nonneg X 3 k)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have heq : (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 =
      C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
    rw [div_pow, mul_pow, ← pow_mul]
  rw [heq] at hchi
  have hD := cubeDiffSq_le_two_chiRepThree228 (X := X) (k := k)
  show (cubeDiff225 X k) ^ 2 ≤
    (2 * C ^ 2) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4
  calc (cubeDiff225 X k) ^ 2 ≤ 2 * chiRepFour225 X 3 k := hD
    _ ≤ 2 * (C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left hchi (by norm_num)
    _ = (2 * C ^ 2) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by ring

/-- **`WeakFour230 → EqualPairThreeCentered225 3` (Phase 231, Tier A;
new):** through `harvest231_cubicChar_of_weakFour230` and the exact
iff `equalPair_three_reduced225` (Phase225EqualPair:410). -/
theorem harvest231_equalPairThree_of_weakFour230 {k : ℤ} (h : WeakFour230 k) :
    EqualPairThreeCentered225 3 k :=
  equalPair_three_reduced225.mpr (harvest231_cubicChar_of_weakFour230 h)

/-- **`FourChiSqLogFive230 → CubicCharSumSmall225 A` for every `A`
(Phase 231, Tier A; new):** the `ℓ = 3` term of the summed bound
gives `D² ≤ 2C·X√X/(logX)⁵` eventually, and
`2C·X√X/(logX)⁵ ≤ 2C·X²/(logX)^{A+1}` once
`(logX)^{A+1} ≤ √X·(logX)⁵`, which holds eventually since
`(logX)^{A+1} ≤ (logX)^{A+7} ≤ √X` (`logX ≥ 1`,
`eventually_log_pow_le_sqrt172`). -/
theorem harvest231_cubicChar_of_fourChiSqLogFive230 {k : ℤ}
    (h : FourChiSqLogFive230 k) (A : ℕ) : CubicCharSumSmall225 A k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  obtain ⟨X₁, hX₁⟩ := eventually_log_pow_le_sqrt172 (n := A + 7) (by omega)
    (ε' := (1 : ℝ)) (by norm_num)
  refine ⟨2 * C, by linarith, max (max X₀ 36) X₁, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := le_trans (le_max_left X₀ 36) (le_trans (le_max_left _ _) hX)
  have hX36 : 36 ≤ X := le_trans (le_max_right X₀ 36) (le_trans (le_max_left _ _) hX)
  have hX₁X : X₁ ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hlog1, hpow7⟩ := hX₁ X hX₁X
  have hpow7' : (Real.log (X : ℝ)) ^ (A + 7) ≤ Real.sqrt (X : ℝ) := by
    simpa using hpow7
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hmem3 : 3 ∈ levelRange169 X :=
    mem_levelRange169.mpr ⟨by norm_num, by omega, by norm_num,
      three_le_sqrt_mul_log225 hX36⟩
  have hsingle : chiRepFour225 X 3 k ≤
      ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k :=
    Finset.single_le_sum (f := fun ℓ => chiRepFour225 X ℓ k)
      (fun ℓ _ => chiRepFour225_nonneg X ℓ k) hmem3
  have hchi : chiRepFour225 X 3 k ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
    le_trans hsingle (hb X hX₀)
  have hkey : (Real.log (X : ℝ)) ^ (A + 1) ≤
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 5 := by
    calc (Real.log (X : ℝ)) ^ (A + 1)
        ≤ (Real.log (X : ℝ)) ^ (A + 7) :=
          pow_le_pow_right₀ hlog1 (by omega)
      _ ≤ Real.sqrt (X : ℝ) := hpow7'
      _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 5 :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hlog1)
  have hscale : (2 * C) * (X : ℝ) * Real.sqrt (X : ℝ) /
        (Real.log (X : ℝ)) ^ 5 ≤
      (2 * C) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
    rw [div_le_div_iff₀ (pow_pos hlogpos 5) (pow_pos hlogpos (A + 1))]
    have hSS : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg X)
    have hnn : (0 : ℝ) ≤ (2 * C) * (X : ℝ) * Real.sqrt (X : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
        (Nat.cast_nonneg X)) (Real.sqrt_nonneg _)
    calc ((2 * C) * (X : ℝ) * Real.sqrt (X : ℝ)) *
            (Real.log (X : ℝ)) ^ (A + 1)
        ≤ ((2 * C) * (X : ℝ) * Real.sqrt (X : ℝ)) *
            (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 5) :=
          mul_le_mul_of_nonneg_left hkey hnn
      _ = ((2 * C) * (X : ℝ) ^ 2) * (Real.log (X : ℝ)) ^ 5 := by
          calc ((2 * C) * (X : ℝ) * Real.sqrt (X : ℝ)) *
                (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 5)
              = (2 * C) * (X : ℝ) *
                  (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
                  (Real.log (X : ℝ)) ^ 5 := by ring
            _ = ((2 * C) * (X : ℝ) ^ 2) * (Real.log (X : ℝ)) ^ 5 := by
                rw [hSS]; ring
  have hD := cubeDiffSq_le_two_chiRepThree228 (X := X) (k := k)
  calc (cubeDiff225 X k) ^ 2 ≤ 2 * chiRepFour225 X 3 k := hD
    _ ≤ 2 * (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) :=
        mul_le_mul_of_nonneg_left hchi (by norm_num)
    _ = (2 * C) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
        ring
    _ ≤ (2 * C) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := hscale

end ProofGen.Erdos479
