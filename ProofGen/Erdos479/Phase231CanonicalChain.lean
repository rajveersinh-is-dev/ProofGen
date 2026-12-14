module

public import ProofGen.Erdos479.Phase220Canonical
public import ProofGen.Erdos479.Phase220Quadratic
public import ProofGen.Erdos479.Phase220SignedMaster
public import ProofGen.Erdos479.Phase228Discover2
public import ProofGen.Erdos479.Phase171CorrectedMaster

/-!
# Erdős Problem 479: Phase 231 — Terminal chain for the canonical family `C220`

## Why the canonical family is the honest terminal statement

The 169 family `powResidueVal169 p ℓ a` is `Classical.choose` of a spec
with only three clauses (`z^(2ℓ) = 1`, `z = 1 ↔ a^((p-1)/(2ℓ)) = 1`, and
`a = 4 → z^ℓ = 1`).  That spec is **not** strong enough to support the
old terminal forms:

* **Unit-twist ambiguity (Phase 220Canonical §2):** replacing each value
  by `z^u` with `gcd(u, 2ℓ) = 1` (possibly depending on `(p, ℓ, a)`)
  preserves every spec clause (`admissible220_twist`), yet changes the
  individual norms `‖S_j‖` (`norm_kummerCharSum169_thirteen_twist_ne220`
  at `ℓ = 3, a = 4, X = 13`).  Hence every norm-sum input built on the
  169 values (`KMNCharRemainder169`, `KummerCharRemainder172`,
  `KChiSqOnly225`) has a choice-dependent integrand: its truth value is
  not determined by the proved spec.
* **Quadratic stratum undetermined (Phase 220Quadratic §1):** at a
  triple with `a` a quadratic nonresidue but `a^((p-1)/(2ℓ)) ≠ 1`, both a
  primitive `2ℓ`-th root (`z^ℓ = -1`) and a primitive `ℓ`-th root `≠ 1`
  (`z^ℓ = 1`) satisfy all three clauses, so
  `(powResidueVal169 p ℓ a)^ℓ = (a/p)` is not provable from the 169
  spec.  The strengthened existential `exists_powResidueValC220` adds
  the fourth clause `z^ℓ = (quadVal220 p a : ℂ)`, and its chosen value
  `powResidueValC220` satisfies it by construction
  (`powResidueValC220_spec`, `pow_l_eq_quadratic220`).
* **Dyadic chi-square obstructions (Phases 225/226):** the old dyadic
  input is false at the `a = 4` principal exponent `j = ℓ`
  (`not_DyadicChiSqHyp221_of_225`), and at `a = k` only the *centered*
  collision statistic `OffEq − Harm` is at the dyadic scale
  (`kChiSqOnly225_iff_equalValueKHyp226`); the uncentered sums are
  heuristically of order `X²/(log X)²`.  These are statements about
  169 norms, hence about the ambiguous choice.

What *is* determined by the common three-clause spec is every
**signed** combination: for every admissible family `z`
(`Admissible220`, Phase 220Canonical), the signed sums equal the
canonical real split-count deviations (`signedSumFour_eq220`,
`signedSumMk_eq220`, `kummerSignedDevZ220_eq_canonical220`).  This file
restates the terminal chain with the **canonical** family `C220`
(`powResidueValC220`, the Phase 220 value carrying the quadratic
clause) in place of `169`.  The 169-form masters remain in the tree as
*conditional* statements named with their 169 hypotheses; they are not
the honest terminal statement, because their Kummer hypotheses are
spec-ambiguous in the senses above, whereas the `C220` signed
hypothesis below is choice-free: it equals the Phase 220 canonical
signed remainder outright (proved here, §3).

## Generic-`z` check (the refactor actually performed)

Checking the three source files:

* `Phase220Canonical` is **generic in `z`**: `signedSumFour_eq220` /
  `signedSumMk_eq220` / `kummerSignedDevZ220_eq_canonical220` are stated
  for an arbitrary admissible `z`, and `corrected169_of_APDev_signed220`
  consumes the canonical (choice-free) remainder.  No redo needed.
* `Phase220SignedMaster` is **169-specific**: its per-level bounds
  (`abs_splitM4_sub_main_signed220SM` etc.) go through
  `elemSplit_M4/Mk_complex169`, stated with `kummerCharSum169`.  The
  small piece redone here is the identification of the `C220` signed
  deviation with the canonical deviation (§3), after which the
  Phase 220Canonical downstream (`corrected169_of_APDev_signed220`,
  `UBAveragedHypFour_of_APDev_signed220`) and the Phase 228/171
  masters are reused verbatim.  The `169` signed deviation
  `kummerSignedDev220SM` is likewise identified with the canonical
  deviation, so the `C231`, `220`, and `220SM` signed remainders are
  equivalent for `k ≠ 0`.

## What is proved here (Tier A)

1. **Canonical signed remainder (mirrors Phase 220SM exactly, with
   `C220` sums in place of 169 sums):** `kummerSignedDevC231` and
   `KummerSignedRemainderC231` (§2), same index sets, weights
   `(2ℓ)⁻¹`, level range `levelRange169 X`, and scale
   `C·X/(logX)²` as `KummerSignedRemainder220SM`.
2. **Choice-free identification (§3):** `powResidueValC220` is
   admissible (`admissible220_powResidueValC220`), its signed deviation
   equals the canonical real deviation
   (`kummerSignedDevC231_eq_canonical231`), hence for `k ≠ 0`
   `KummerSignedRemainderC231 k ↔ KummerSignedRemainder220 k` and
   `↔ KummerSignedRemainder220SM k`, with identical constant and
   threshold.  The norm remainder `KummerCharRemainder172 k` still
   implies it, via the canonical bridge.
3. **Downstream (§4):**
   `APDeviationHyp172 k + KummerSignedRemainderC231 k ⟹
   CorrectedAveragedChebotarev169 k` (and the small-range AP variant),
   hence `⟹ UBAveragedHypFour k`.
4. **Masters (§5):**
   * `terminal_package231`: finite side + `APDevSmallHyp172 k` +
     `KummerSignedRemainderC231 k` + `WeakSignedEquidFour168 k c`
     (`0 < c`) + `PPowHyp219 k` ⟹ `(A k).Infinite`, the exact
     Phase 230 shape with the canonical signed remainder in place of
     the `WeakK229/FourRepChiSq225` pair (via
     `220 → Geo228 →` Phase 228 master).  Corollaries at `k = 6, 10`.
   * `A_infinite_of_APDevSmall_KummerSignedC231_SignedEquid_abc231`:
     finite side + `APDevSmallHyp172 k` + `KummerSignedRemainderC231 k`
     + `SignedEquidHypFour k` + `AbcPow10` ⟹ `(A k).Infinite`, the
     Phase 220SM/171 shape.  Corollaries at `k = 6, 10`.

All Kummer/AP/signed/PPow/abc inputs remain **open named hypotheses**
(`KummerSignedRemainderC231` is proved *equivalent* to the open
canonical remainder, not proved); no infinitude is claimed
unconditionally and Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. The canonical family is admissible -/

/-- `powResidueValC220` is admissible (Phase 220Canonical's
`Admissible220`): its spec (`powResidueValC220_spec`) consists of the
three Phase 169 clauses plus the quadratic clause, so the first three
components of the spec are exactly admissibility. -/
theorem admissible220_powResidueValC220 : Admissible220 powResidueValC220 := by
  intro p ℓ a hℓp _ hp hdvd ha
  have h := powResidueValC220_spec p ℓ a hℓp.pos hp hdvd ha
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The generalised sum at `z = powResidueValC220` is the canonical
Phase 220 sum `kummerCharSumC220` (definitional). -/
theorem kummerCharSumZ220_powResidueValC220 (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ)
    (j : ℕ) :
    kummerCharSumZ220 powResidueValC220 X ℓ a E j =
      kummerCharSumC220 X ℓ a E j := rfl

/-! ## 2. Canonical signed deviation and remainder (mirror of Phase 220SM) -/

/-- **Canonical signed Kummer deviation at level `ℓ` (Phase 231):**
`kummerSignedDev220SM` (Phase 220SignedMaster) with the canonical sums
`kummerCharSumC220` in place of `kummerCharSum169`: the sum of norms
is replaced by the norm of the signed sum, index sets and weights
exactly as in `kummerDev172`. -/
noncomputable def kummerSignedDevC231 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
      kummerCharSumC220 X ℓ (4 : ℤ) (E4' ℓ k) j‖ +
    ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
      kummerCharSumC220 X ℓ k (Ek' ℓ k) j‖

/-- **Canonical signed Kummer remainder (Phase 231; open, choice-free):**
the canonical signed deviation summed over `levelRange169 X` is
`O(X/(logX)²)`.  Mirrors `KummerSignedRemainder220SM` exactly, with
`C220` in place of `169`; §3 proves it equivalent to the Phase 220
canonical remainder for `k ≠ 0`. -/
def KummerSignedRemainderC231 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, kummerSignedDevC231 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-! ## 3. Identification with the canonical (choice-free) deviation -/

/-- **Canonical signed deviation = canonical real deviation:**
`kummerSignedDevC231 = kummerSignedDev220` at prime levels `ℓ ≥ 3`,
`k ≠ 0`.  Proof is the Phase 220Canonical generic-`z` identity
(`signedSumFour_eq220`/`signedSumMk_eq220`) at `z = powResidueValC220`,
the `C220` sums being definitionally the `Z220` sums. -/
theorem kummerSignedDevC231_eq_canonical231 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDevC231 X ℓ k = kummerSignedDev220 X ℓ k := by
  have h4 := signedSumFour_eq220 admissible220_powResidueValC220 hℓp hℓ3 hk X
  have hk' := signedSumMk_eq220 admissible220_powResidueValC220 hℓp hℓ3 hk X
  simp only [kummerCharSumZ220_powResidueValC220] at h4 hk'
  unfold kummerSignedDevC231 kummerSignedDev220
  rw [h4, hk', Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- **169 signed deviation = canonical real deviation (Phase 231,
for comparison):** the same generic-`z` identity at
`z = powResidueVal169`.  Hence the `169` signed deviation is also
choice-free; it is the *norm* forms that are spec-ambiguous. -/
theorem kummerSignedDev220SM_eq_canonical231 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDev220SM X ℓ k = kummerSignedDev220 X ℓ k := by
  have h4 := signedSumFour_eq220 admissible220_powResidueVal169 hℓp hℓ3 hk X
  have hk' := signedSumMk_eq220 admissible220_powResidueVal169 hℓp hℓ3 hk X
  simp only [kummerCharSumZ220_powResidueVal169] at h4 hk'
  unfold kummerSignedDev220SM kummerSignedDev220
  rw [h4, hk', Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- **Canonical and 169 signed deviations coincide** at prime levels
`ℓ ≥ 3`, `k ≠ 0` (both equal the canonical real deviation). -/
theorem kummerSignedDevC231_eq_kummerSignedDev220SM {ℓ : ℕ} (hℓp : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDevC231 X ℓ k = kummerSignedDev220SM X ℓ k := by
  rw [kummerSignedDevC231_eq_canonical231 hℓp hℓ3 hk X,
    kummerSignedDev220SM_eq_canonical231 hℓp hℓ3 hk X]

/-- Summed form of the canonical identification (`k ≠ 0`). -/
theorem sum_kummerSignedDevC231_eq_canonical231 {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (∑ ℓ ∈ levelRange169 X, kummerSignedDevC231 X ℓ k) =
      ∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k := by
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
  exact kummerSignedDevC231_eq_canonical231 hℓp h3 hk X

/-- Summed form of the 169 identification (`k ≠ 0`). -/
theorem sum_kummerSignedDev220SM_eq_canonical231 {k : ℤ} (hk : k ≠ 0)
    (X : ℕ) :
    (∑ ℓ ∈ levelRange169 X, kummerSignedDev220SM X ℓ k) =
      ∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k := by
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
  exact kummerSignedDev220SM_eq_canonical231 hℓp h3 hk X

/-- **Canonical remainder ⟹ Phase 220 canonical remainder** (`k ≠ 0`;
same constant and threshold). -/
theorem KummerSignedRemainder220_of_C231 {k : ℤ} (hk : k ≠ 0)
    (h : KummerSignedRemainderC231 k) : KummerSignedRemainder220 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  rw [← sum_kummerSignedDevC231_eq_canonical231 hk X]
  exact hb X hX

/-- **Phase 220 canonical remainder ⟹ canonical remainder** (`k ≠ 0`;
same constant and threshold). -/
theorem KummerSignedRemainderC231_of_220 {k : ℤ} (hk : k ≠ 0)
    (h : KummerSignedRemainder220 k) : KummerSignedRemainderC231 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  rw [sum_kummerSignedDevC231_eq_canonical231 hk X]
  exact hb X hX

/-- **Equivalence of the canonical remainders** (`k ≠ 0`): the `C220`
signed remainder is exactly the Phase 220 choice-free remainder. -/
theorem KummerSignedRemainderC231_iff_220 {k : ℤ} (hk : k ≠ 0) :
    KummerSignedRemainderC231 k ↔ KummerSignedRemainder220 k :=
  ⟨KummerSignedRemainder220_of_C231 hk, KummerSignedRemainderC231_of_220 hk⟩

/-- **Canonical remainder ⟹ 169 signed remainder (220SM)** (`k ≠ 0`). -/
theorem KummerSignedRemainder220SM_of_C231 {k : ℤ} (hk : k ≠ 0)
    (h : KummerSignedRemainderC231 k) : KummerSignedRemainder220SM k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  rw [sum_kummerSignedDev220SM_eq_canonical231 hk X,
    ← sum_kummerSignedDevC231_eq_canonical231 hk X]
  exact hb X hX

/-- **169 signed remainder (220SM) ⟹ canonical remainder** (`k ≠ 0`). -/
theorem KummerSignedRemainderC231_of_220SM {k : ℤ} (hk : k ≠ 0)
    (h : KummerSignedRemainder220SM k) : KummerSignedRemainderC231 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  rw [sum_kummerSignedDevC231_eq_canonical231 hk X,
    ← sum_kummerSignedDev220SM_eq_canonical231 hk X]
  exact hb X hX

/-- **Equivalence of the canonical and 169 signed remainders**
(`k ≠ 0`): only the *norm* 169 forms are spec-ambiguous; the signed
forms coincide. -/
theorem KummerSignedRemainderC231_iff_220SM {k : ℤ} (hk : k ≠ 0) :
    KummerSignedRemainderC231 k ↔ KummerSignedRemainder220SM k :=
  ⟨KummerSignedRemainder220SM_of_C231 hk, KummerSignedRemainderC231_of_220SM hk⟩

/-- **Norm remainder ⟹ canonical signed remainder** (`k ≠ 0`), via the
Phase 220Canonical bridge `KummerCharRemainder172 → 220`. -/
theorem KummerSignedRemainderC231_of_KummerCharRemainder172 {k : ℤ}
    (hk : k ≠ 0) (h : KummerCharRemainder172 k) :
    KummerSignedRemainderC231 k :=
  KummerSignedRemainderC231_of_220 hk
    (KummerSignedRemainder220_of_KummerCharRemainder172 hk h)

/-! ## 4. Downstream: corrected averaged Chebotarev and averaged UB -/

/-- **Tier A assembly, canonical form:** `APDeviationHyp172 k` +
`KummerSignedRemainderC231 k` ⟹ `CorrectedAveragedChebotarev169 k`
(`k ≠ 0`), via the equivalence to the Phase 220 canonical remainder
and `corrected169_of_APDev_signed220`. -/
theorem corrected169_of_APDev_C231 {k : ℤ} (hk : k ≠ 0)
    (hAP : APDeviationHyp172 k) (hS : KummerSignedRemainderC231 k) :
    CorrectedAveragedChebotarev169 k :=
  corrected169_of_APDev_signed220 hk hAP (KummerSignedRemainder220_of_C231 hk hS)

/-- **Small-range AP variant:** `APDevSmallHyp172 k` +
`KummerSignedRemainderC231 k` ⟹ `CorrectedAveragedChebotarev169 k`
(`k ≠ 0`), via the unconditional Phase 172 tail
(`APDeviationHyp172_of_small172`). -/
theorem corrected169_of_APDevSmall_C231 {k : ℤ} (hk : k ≠ 0)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderC231 k) :
    CorrectedAveragedChebotarev169 k :=
  corrected169_of_APDev_signed220 hk (APDeviationHyp172_of_small172 hAP)
    (KummerSignedRemainder220_of_C231 hk hS)

/-- **Canonical signed remainder ⟹ averaged UB (full AP range):**
`APDeviationHyp172 k` + `KummerSignedRemainderC231 k` ⟹
`UBAveragedHypFour k`, via `corrected169_of_APDev_C231` and Phase 169's
`UBAveragedHypFour_of_corrected169`. -/
theorem UBAveragedHypFour_of_APDev_C231 {k : ℤ}
    (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hAP : APDeviationHyp172 k) (hS : KummerSignedRemainderC231 k) :
    UBAveragedHypFour k :=
  UBAveragedHypFour_of_corrected169 hk hk1 hkm1
    (corrected169_of_APDev_C231 hk hAP hS)

/-- **Canonical signed remainder ⟹ averaged UB (small AP range).** -/
theorem UBAveragedHypFour_of_APDevSmall_C231 {k : ℤ}
    (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderC231 k) :
    UBAveragedHypFour k :=
  UBAveragedHypFour_of_corrected169 hk hk1 hkm1
    (corrected169_of_APDevSmall_C231 hk hAP hS)

/-! ## 5. Terminal masters with the canonical remainder -/

/-- **Consolidated terminal master, canonical `C220` form
(Phase 231):** finite side (`k ≠ 0, ±1`, `Even k`, `HrAll k`,
`DeltaBasePosFour k`) + `KummerSignedRemainderC231 k` +
`APDevSmallHyp172 k` + `WeakSignedEquidFour168 k c` with `0 < c` +
`PPowHyp219 k` imply `(A k).Infinite`.

This is `terminal_package230` (Phase 230) with the weakest
upstream-named Kummer package replaced by the single canonical signed
remainder.  Proof: `C231 → 220`
(`KummerSignedRemainder220_of_C231`) `→ Geo228`
(`KummerSignedRemainderGeo228_of_KummerSignedRemainder220`, Phase 228),
then the Phase 228 weak-signed master
`A_infinite_of_KummerSignedGeo228_weakSigned_PPowHyp219`
(`Phase228Discover2.lean:883`).  Conditional on the named open
hypotheses; no infinitude is claimed unconditionally. -/
theorem terminal_package231 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hS : KummerSignedRemainderC231 k)
    (hAP : APDevSmallHyp172 k) (hsigned : WeakSignedEquidFour168 k c)
    (hppow : PPowHyp219 k) :
    (A k).Infinite := by
  have h220 : KummerSignedRemainder220 k :=
    KummerSignedRemainder220_of_C231 hk0 hS
  have hGeo : KummerSignedRemainderGeo228 k :=
    KummerSignedRemainderGeo228_of_KummerSignedRemainder220 h220
  exact A_infinite_of_KummerSignedGeo228_weakSigned_PPowHyp219 hc hk1 hkm1
    hk0 hkeven hHr hDelta hAP hGeo hsigned hppow

/-- **`terminal_package231` at `k = 6`:** finite side discharged
(`HrAll_of_HrOne hrOne_six`, `deltaBasePosFour_six`); conditional on
`KummerSignedRemainderC231 6`, `APDevSmallHyp172 6`,
`WeakSignedEquidFour168 6 c` (`c > 0`), and `PPowHyp219 6`. -/
theorem A_six_infinite_terminal_package231 {c : ℝ} (hc : 0 < c)
    (hS : KummerSignedRemainderC231 (6 : ℤ))
    (hAP : APDevSmallHyp172 (6 : ℤ))
    (hsigned : WeakSignedEquidFour168 (6 : ℤ) c) (hppow : PPowHyp219 (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  terminal_package231 hc (by norm_num) (by norm_num) (by norm_num)
    ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six) deltaBasePosFour_six
    hS hAP hsigned hppow

/-- **`terminal_package231` at `k = 10`:** finite side discharged
(`HrAll_of_HrOne hrOne_ten`, `deltaBasePosFour_ten`); conditional on
`KummerSignedRemainderC231 10`, `APDevSmallHyp172 10`,
`WeakSignedEquidFour168 10 c` (`c > 0`), and `PPowHyp219 10`. -/
theorem A_ten_infinite_terminal_package231 {c : ℝ} (hc : 0 < c)
    (hS : KummerSignedRemainderC231 (10 : ℤ))
    (hAP : APDevSmallHyp172 (10 : ℤ))
    (hsigned : WeakSignedEquidFour168 (10 : ℤ) c) (hppow : PPowHyp219 (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  terminal_package231 hc (by norm_num) (by norm_num) (by norm_num)
    ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten) deltaBasePosFour_ten
    hS hAP hsigned hppow

/-- **Corrected terminal master with the canonical signed remainder
(Phase 231, abc form):** finite side + `APDevSmallHyp172 k` +
`KummerSignedRemainderC231 k` + `SignedEquidHypFour k` + `AbcPow10`
imply `(A k).Infinite`, by the Phase 171 chain with
`corrected169_of_APDevSmall_C231` in place of the 169-norm input.
Conditional on the named open hypotheses; no infinitude is claimed. -/
theorem A_infinite_of_APDevSmall_KummerSignedC231_SignedEquid_abc231 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderC231 k)
    (hsigned : SignedEquidHypFour k) (habc : AbcPow10) :
    (A k).Infinite := by
  have hUBAvg : UBAveragedHypFour k :=
    UBAveragedHypFour_of_corrected169 hk0 hk1 hkm1
      (corrected169_of_APDevSmall_C231 hk0 hAP hS)
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hweak : WeakSignedEquidFour168 k (1 / 2) :=
    (signedEquidHypFour_iff_weakHalf168 k).mp hsigned
  exact A_infinite_of_UBAvg_abcPow10_weakSigned168 (by norm_num) hk1 hkm1 hk0
    hkeven hsplit hUBAvg habc hweak

/-- **Canonical abc master at `k = 6`:** finite side discharged;
conditional on `APDevSmallHyp172 6`, `KummerSignedRemainderC231 6`,
`SignedEquidHypFour 6`, and `AbcPow10` (all open). -/
theorem A_six_infinite_of_APDevSmall_KummerSignedC231_SignedEquid_abc231
    (hAP : APDevSmallHyp172 (6 : ℤ))
    (hS : KummerSignedRemainderC231 (6 : ℤ))
    (hsigned : SignedEquidHypFour (6 : ℤ)) (habc : AbcPow10) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_APDevSmall_KummerSignedC231_SignedEquid_abc231 (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩
    (HrAll_of_HrOne hrOne_six) deltaBasePosFour_six hAP hS hsigned habc

/-- **Canonical abc master at `k = 10`:** finite side discharged;
conditional on `APDevSmallHyp172 10`, `KummerSignedRemainderC231 10`,
`SignedEquidHypFour 10`, and `AbcPow10` (all open). -/
theorem A_ten_infinite_of_APDevSmall_KummerSignedC231_SignedEquid_abc231
    (hAP : APDevSmallHyp172 (10 : ℤ))
    (hS : KummerSignedRemainderC231 (10 : ℤ))
    (hsigned : SignedEquidHypFour (10 : ℤ)) (habc : AbcPow10) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_APDevSmall_KummerSignedC231_SignedEquid_abc231 (by norm_num)
    (by norm_num) (by norm_num) ⟨5, by norm_num⟩
    (HrAll_of_HrOne hrOne_ten) deltaBasePosFour_ten hAP hS hsigned habc

end ProofGen.Erdos479
