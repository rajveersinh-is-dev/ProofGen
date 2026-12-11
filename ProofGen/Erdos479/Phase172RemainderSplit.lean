module

public import ProofGen.Erdos479.Phase171CorrectedMaster

/-!
# Erdős Problem 479: Phase 172 — Decomposition of `KMNCharRemainder169`

## Exact target decomposed (quoted)

`KMNCharRemainder169` (`Phase169AvgCheb.lean:722-733`):

```
def KMNCharRemainder169 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
      ((ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
            (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) +
        (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
            (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖))) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
```

with `levelRange169 X = (Finset.Icc 3 X).filter (fun ℓ => ℓ.Prime ∧
(ℓ:ℝ) ≤ √X·logX)` (`Phase169AvgCheb.lean:686-688`). Per level the
summand is the sum of an **AP-deviation part** (the two
`|APcount − X/((ℓ−1)logX)|` terms, weights `ℓ⁻¹` resp. `(2ℓ)⁻¹`) and a
**Kummer part** (the two `(2ℓ)⁻¹`-weighted sums of norms of
`kummerCharSum169`, index sets `((range (2ℓ)).erase 0).erase ℓ` for
`a = 4` and `(range (2ℓ)).erase 0` for `a = k`). This phase splits the
hypothesis into exactly those two named parts, discharges the large-ℓ
tail of the AP part unconditionally, and records precisely why the
small-ℓ AP part does not follow from `BVChi166` in the current tree.

## What is proved

1. **Named Kummer hypothesis** `KummerCharRemainder172 k`: the Kummer
   part alone, summed over `levelRange169 X`, is `O(X/(logX)²)`, with
   index sets/factors exactly as in the def above (`kummerDev172`).
2. **Named AP-deviation hypotheses**: `APDeviationHyp172 k` (full
   range, `apDev172`) and the sharper-range `APDevSmallHyp172 k`
   (levels `ℓ ≤ levelCut172 X := ⌊√X/(logX)³⌋₊` only).
3. **Unconditional tail**: for `ℓ > levelCut172 X` the AP part is
   negligible by trivial counting (`apFinset169_card_le172`:
   `#apFinset ≤ X/(2ℓ) + 1`, injection `p ↦ (p−1)/(2ℓ)`), the per-level
   bound `apDev172 ≤ 5X/ℓ² + 2/ℓ`, and
   `Σ_{ℓ>L₀} 1/ℓ² ≤ 1/L₀` (`sum_inv_sq_le`, Phase 41). Hence
   `APDevSmallHyp172 k → APDeviationHyp172 k`
   (`APDeviationHyp172_of_small172`), with no hypothesis on `k`
   (exceptions only shrink `apFinset169`).
4. **Assembly**: `APDeviationHyp172 k + KummerCharRemainder172 k →
   KMNCharRemainder169 k`, and the small-range variant
   (`KMNCharRemainder169_of_APDevSmall_Kummer172`).
5. **BV component at the cutoff**: under
   `UniformVaughanPieceMeanHyp166 K 2` (`0 ≤ K`), Phase 166's
   `bvChi166_of_uniformVaughanPieceMeanHyp166` gives
   `primAbsSum166 (levelCut172 X) X ≤ 3√K·X/(logX)²` whenever
   `1 ≤ levelCut172 X` and `2 ≤ X` — the primitive-character BV bound
   in exactly the small-ℓ range (`Q = √X/(logX)³ = √X/(logX)^{A+1}`
   for `A = 2`). Also `φ(2ℓ) = ℓ − 1` for odd prime `ℓ`
   (`totient_two_mul_prime172`), so the AP main term
   `X/((ℓ−1)logX)` is `X/(φ(2ℓ)·logX)`.
6. **Corrected master variant**:
   `A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172` (finite side
   `HrAll`, `DeltaBasePosFour`, `k ≠ 0, ±1`, `Even k`) and the
   `k = 6, 10` corollaries, via Phase 171's
   `A_infinite_of_KMNCharRemainder_SignedEquid_abc171`.

## Why Tier A (AP part from BVChi166) is blocked — precise gaps

`BVChi166 A C` (`Phase166BV.lean:593-596`) bounds
`primAbsSum166 Q X = Σ_{2≤q≤Q} Σ^*_χ ‖psiChi X χ‖/φ(q)` — **primitive**
characters only, `ψ`-type. The small-ℓ AP deviation is a `π`-type
statement about `apFinset169` (primes `p ≤ X`, `p ∉ E'`, `2ℓ ∣ p−1`).
Three conversions are missing in the tree:

- **(G1) Principal character / ψ-rate.** `psiAP_eq_sum_char`
  (Phase 135) sums over **all** characters mod `2ℓ`. The principal
  term contributes `|ψ(X;2ℓ,1) − X|/φ(2ℓ)`; `ψ(X;2ℓ,1) = ψ(X) −
  O(log X)` (only the primes `2, ℓ` removed), so this needs a
  quantitative prime-number-theorem rate `ψ(X) = X + O(X/(logX)²)`.
  Mathlib's PNT (`Nat.isEquivalent_primeCounting`) carries no such
  rate, and the tree's only ψ bound is Chebyshev's `ψ(X) ≤ 12X`
  (Phase 135 `sum_vonMangoldt_Icc_le`). Phase 166 excluded `q = 1`
  precisely for this reason (`Phase166BV.lean:115-126`).
- **(G2) Conductor grouping.** Non-principal characters mod `2ℓ` are
  induced from primitive characters of conductor `ℓ` (there are no
  primitive characters of conductor `2ℓ` for odd prime `ℓ`), and
  `psiChi` of an induced character differs from that of its primitive
  associate by `O(log X)`. No induced-character comparison for
  `psiChi` exists in the tree.
- **(G3) Two-sided π↔ψ conversion.** Phase 135's
  `piAP_le_of_psiAP_le` is one-sided and loses a factor `2` (split at
  `√X`, `log p ≥ (1/2)log X`), which by itself produces an
  `O(X/logX)` error after summation — useless at the `(logX)⁻²`
  scale. A usable conversion (threshold `Y_ℓ = X/(ℓ(logX)²)`-type,
  AP-aware small-prime counting, prime-power error `O(√X logX)`) is
  not in the tree.

So the small-ℓ AP part is named (`APDevSmallHyp172`), exactly the
range `ℓ ≤ √X/(logX)³` that `BVChi166` at `A = 2` reaches; the
large-ℓ tail is discharged unconditionally here. `KummerCharRemainder172`,
`APDevSmallHyp172`, `SignedEquidHypFour`, and `AbcPow10` all remain
open. Erdős 479 remains open; no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Level summand split: AP-deviation part and Kummer part -/

/-- **AP-deviation part at level `ℓ` (Phase 172):** the two
`|APcount − X/((ℓ−1)logX)|` terms of `KMNCharRemainder169`, with
weights `ℓ⁻¹` (for `E4'`) and `(2ℓ)⁻¹` (for `Ek'`), exactly as in the
Phase 169 def. -/
noncomputable def apDev172 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
      (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
    (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
      (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))|

/-- **Kummer part at level `ℓ` (Phase 172):** the two
`(2ℓ)⁻¹`-weighted sums of norms of nonprincipal Kummer character
sums of `KMNCharRemainder169`, index sets exactly as in the Phase 169
def. -/
noncomputable def kummerDev172 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
      ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) +
    (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
      ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖)

/-- The `KMNCharRemainder169` summand at level `ℓ` is the AP-deviation
part plus the Kummer part (definitional rearrangement). -/
theorem kmnSummand172_eq (X ℓ : ℕ) (k : ℤ) :
    ((ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
      (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) +
      (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
      (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖)) =
    apDev172 X ℓ k + kummerDev172 X ℓ k := by
  unfold apDev172 kummerDev172
  ring

/-! ## Named hypotheses (Phase 172) -/

/-- **Named Kummer character remainder (Phase 172; open):** the
Kummer part `kummerDev172` summed over `levelRange169 X` is
`O(X/(logX)²)`. Index sets/factors exactly as in
`KMNCharRemainder169`. -/
def KummerCharRemainder172 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, kummerDev172 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Named AP-deviation hypothesis, full range (Phase 172; open):**
the AP-deviation part `apDev172` summed over `levelRange169 X` is
`O(X/(logX)²)`. This is the cyclotomic/AP half of
`KMNCharRemainder169`; its small-ℓ part is BV-strength (see header,
gaps G1–G3), its large-ℓ tail is discharged unconditionally below. -/
def APDeviationHyp172 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, apDev172 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Cutoff level (Phase 172):** `L₀(X) = ⌊√X/(logX)³⌋₊`, the BV
range at `A = 2` (`Q ≤ √X/(logX)^{A+1}` in `BVChi166`). -/
noncomputable def levelCut172 (X : ℕ) : ℕ :=
  ⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3⌋₊

/-- **Named AP-deviation hypothesis, small range (Phase 172; open):**
the AP-deviation part summed over levels `ℓ ≤ levelCut172 X` only is
`O(X/(logX)²)`. Together with the unconditional tail bound
(`tailAPDev172_le`, below) this is equivalent in strength to
`APDeviationHyp172`. -/
def APDevSmallHyp172 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ levelCut172 X),
        apDev172 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-! ## Assembly: AP part + Kummer part ⟹ `KMNCharRemainder169` -/

/-- **Assembly (Phase 172):** `APDeviationHyp172 k` and
`KummerCharRemainder172 k` imply `KMNCharRemainder169 k` (constants
and thresholds add; the level summand splits by `kmnSummand172_eq`). -/
theorem KMNCharRemainder169_of_APDev_Kummer172 {k : ℤ}
    (hAP : APDeviationHyp172 k) (hKum : KummerCharRemainder172 k) :
    KMNCharRemainder169 k := by
  obtain ⟨C₁, hC₁, X₁, hAPb⟩ := hAP
  obtain ⟨C₂, hC₂, X₂, hKumb⟩ := hKum
  refine ⟨C₁ + C₂, by linarith, max X₁ X₂, fun X hX => ?_⟩
  have hX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX₂ : X₂ ≤ X := le_trans (le_max_right _ _) hX
  calc (∑ ℓ ∈ levelRange169 X,
        ((ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
              (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
          (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
            ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) +
          (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
              (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
          (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖)))
      = (∑ ℓ ∈ levelRange169 X, apDev172 X ℓ k) +
          (∑ ℓ ∈ levelRange169 X, kummerDev172 X ℓ k) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ℓ _ => kmnSummand172_eq X ℓ k
    _ ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (hAPb X hX₁) (hKumb X hX₂)
    _ = (C₁ + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-! ## BV component at the cutoff, and `φ(2ℓ) = ℓ − 1` -/

/-- `φ(2ℓ) = ℓ − 1` for an odd prime `ℓ` (so the AP main term
`X/((ℓ−1)logX)` is `X/(φ(2ℓ)·logX)`). -/
theorem totient_two_mul_prime172 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    (2 * ℓ).totient = ℓ - 1 := by
  have hcop : Nat.Coprime 2 ℓ := by
    rw [Nat.coprime_primes Nat.prime_two hℓ]
    omega
  rw [Nat.totient_mul hcop, Nat.totient_two, Nat.totient_prime hℓ, one_mul]

/-- **BV at the cutoff (Phase 172 component):** under
`UniformVaughanPieceMeanHyp166 K 2` with `0 ≤ K`, Phase 166's BV gives
`primAbsSum166 (levelCut172 X) X ≤ 3√K·X/(logX)²` whenever
`1 ≤ levelCut172 X` and `2 ≤ X`, since
`levelCut172 X ≤ √X/(logX)³ = √X/(logX)^{2+1}`. This is the
primitive-character input in exactly the small-ℓ AP range; the
remaining conversions to the π-type AP deviation are gaps G1–G3 in
the header. -/
theorem primAbsSum166_levelCut_le172 {K : ℝ} (hK : 0 ≤ K)
    (h : UniformVaughanPieceMeanHyp166 K 2) {X : ℕ}
    (hcut : 1 ≤ levelCut172 X) (hX : 2 ≤ X) :
    primAbsSum166 (levelCut172 X) X ≤
      3 * Real.sqrt K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hBV : BVChi166 2 (3 * Real.sqrt K) :=
    bvChi166_of_uniformVaughanPieceMeanHyp166 hK h
  unfold BVChi166 at hBV
  refine hBV X (levelCut172 X) hcut hX ?_
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
    div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hlognn 3)
  have hfloor : ((levelCut172 X : ℕ) : ℝ) ≤
      Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
    Nat.floor_le hnn
  have h23 : (2 + 1 : ℕ) = 3 := rfl
  rw [h23]
  exact hfloor

/-! ## Corrected master variant (Phase 172), via Phase 171 -/

/-- **Corrected master with the split remainder (Phase 172):** for
`k ≠ 0, ±1`, `Even k`, finite side `HrAll k`, `DeltaBasePosFour k`,
the hypotheses `APDeviationHyp172 k`, `KummerCharRemainder172 k`,
`SignedEquidHypFour k`, and `AbcPow10` imply `(A k).Infinite`.
Conditional on those four named open hypotheses plus the finite
side; no infinitude is claimed unconditionally. -/
theorem A_infinite_of_APDev_Kummer_SignedEquid_abc172 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hAP : APDeviationHyp172 k) (hKum : KummerCharRemainder172 k)
    (hsigned : SignedEquidHypFour k) (habc : AbcPow10) :
    (A k).Infinite :=
  A_infinite_of_KMNCharRemainder_SignedEquid_abc171 hk0 hk1 hkm1 hkeven
    hHr hDelta (KMNCharRemainder169_of_APDev_Kummer172 hAP hKum) hsigned habc

/-- **Split-remainder master at `k = 6`:** finite side discharged;
conditional on `APDeviationHyp172 6`, `KummerCharRemainder172 6`,
`SignedEquidHypFour 6`, and `AbcPow10` (all open). -/
theorem A_six_infinite_of_APDev_Kummer_SignedEquid_abc172
    (hAP : APDeviationHyp172 (6 : ℤ))
    (hKum : KummerCharRemainder172 (6 : ℤ))
    (hsigned : SignedEquidHypFour (6 : ℤ)) (habc : AbcPow10) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_APDev_Kummer_SignedEquid_abc172 (by norm_num) (by norm_num)
    (by norm_num) ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six)
    deltaBasePosFour_six hAP hKum hsigned habc

/-- **Split-remainder master at `k = 10`:** finite side discharged;
conditional on `APDeviationHyp172 10`, `KummerCharRemainder172 10`,
`SignedEquidHypFour 10`, and `AbcPow10` (all open). -/
theorem A_ten_infinite_of_APDev_Kummer_SignedEquid_abc172
    (hAP : APDeviationHyp172 (10 : ℤ))
    (hKum : KummerCharRemainder172 (10 : ℤ))
    (hsigned : SignedEquidHypFour (10 : ℤ)) (habc : AbcPow10) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_APDev_Kummer_SignedEquid_abc172 (by norm_num) (by norm_num)
    (by norm_num) ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten)
    deltaBasePosFour_ten hAP hKum hsigned habc

/-! ## Unconditional large-ℓ tail of the AP-deviation part -/

/-- `(log X)^n ≤ ε'·√X` eventually, any fixed `n ≥ 1` (Phase 95's
`eventually_log_cube_le` proof generalized from `3` to `n`, via
`isLittleO_log_rpow_atTop` at exponent `1/(2n)`). -/
theorem eventually_log_pow_le_sqrt172 {n : ℕ} (hn : 0 < n) {ε' : ℝ}
    (hε' : 0 < ε') :
    ∃ X₂ : ℕ, ∀ X ≥ X₂, (1 : ℝ) ≤ Real.log (X : ℝ) ∧
      (Real.log (X : ℝ)) ^ n ≤ ε' * Real.sqrt (X : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ho : (fun x : ℝ => (Real.log x) ^ n) =o[Filter.atTop]
      (fun x => Real.sqrt x) := by
    have h := (isLittleO_log_rpow_atTop
      (show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity)).pow (n := n) hn
    refine h.congr' Filter.EventuallyEq.rfl
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun x hx => ?_)
    show (x ^ (1 / (2 * (n : ℝ)) : ℝ)) ^ n = Real.sqrt x
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
    congr 1
    field_simp
  have hboundℕ : ∀ᶠ X : ℕ in Filter.atTop,
      ‖(Real.log (X : ℝ)) ^ n‖ ≤ ε' * ‖Real.sqrt (X : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually (ho.bound hε')
  have hev := hboundℕ.and ((Filter.eventually_ge_atTop 3).mono fun X hX =>
    one_le_log_of_three_le hX)
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X₂, fun X hX => ?_⟩
  obtain ⟨hb, hlog1⟩ := hX₂ X hX
  refine ⟨hlog1, ?_⟩
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlognn n),
    abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  exact hb

/-- **Trivial AP count:** `#apFinset169 X ℓ E ≤ X/(2ℓ) + 1` for
`0 < ℓ`, any exception finset `E` (injection `p ↦ (p−1)/(2ℓ)` into
`range (X/(2ℓ)+1)`; elements of `apFinset169` satisfy `2ℓ ∣ p−1`). -/
theorem apFinset169_card_le172 {X ℓ : ℕ} (_hℓ : 0 < ℓ) (E : Finset ℕ) :
    ((apFinset169 X ℓ E).card : ℝ) ≤ (X : ℝ) / (2 * (ℓ : ℝ)) + 1 := by
  classical
  have hmaps : ∀ p ∈ apFinset169 X ℓ E,
      (p - 1) / (2 * ℓ) ∈ Finset.range (X / (2 * ℓ) + 1) := by
    intro p hp
    obtain ⟨-, hpX, -, -, -⟩ := mem_apFinset169.mp hp
    rw [Finset.mem_range]
    have h1 : (p - 1) / (2 * ℓ) ≤ X / (2 * ℓ) :=
      Nat.div_le_div_right (by omega)
    omega
  have hinj : Set.InjOn (fun p : ℕ => (p - 1) / (2 * ℓ))
      (apFinset169 X ℓ E : Set ℕ) := by
    intro p hp q hq hfg
    obtain ⟨hp2, -, -, -, hdp⟩ :=
      mem_apFinset169.mp (Finset.mem_coe.mp hp)
    obtain ⟨hq2, -, -, -, hdq⟩ :=
      mem_apFinset169.mp (Finset.mem_coe.mp hq)
    have ep : p - 1 = (2 * ℓ) * ((p - 1) / (2 * ℓ)) :=
      (Nat.mul_div_cancel' hdp).symm
    have eq_ : q - 1 = (2 * ℓ) * ((q - 1) / (2 * ℓ)) :=
      (Nat.mul_div_cancel' hdq).symm
    have hfg' : (p - 1) / (2 * ℓ) = (q - 1) / (2 * ℓ) := hfg
    rw [hfg'] at ep
    omega
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at hcard
  have hR : ((apFinset169 X ℓ E).card : ℝ) ≤
      ((X / (2 * ℓ) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  refine hR.trans ?_
  have hdiv : ((X / (2 * ℓ) : ℕ) : ℝ) ≤
      (X : ℝ) / ((2 * ℓ : ℕ) : ℝ) := Nat.cast_div_le
  push_cast at hdiv ⊢
  linarith [hdiv]

/-- **Per-level trivial AP-deviation bound:** for `3 ≤ ℓ` and
`log X ≥ 1`, `apDev172 X ℓ k ≤ 5X/ℓ² + 2/ℓ` (triangle inequality
`|count − main| ≤ count + main`, the trivial count bound, and
`main = X/((ℓ−1)logX) ≤ 2X/ℓ`). -/
theorem apDev172_le172 {X ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) {k : ℤ}
    (hlog : 1 ≤ Real.log (X : ℝ)) :
    apDev172 X ℓ k ≤ 5 * (X : ℝ) / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) := by
  classical
  have hℓpos : 0 < ℓ := by omega
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hcard4 := apFinset169_card_le172 (X := X) hℓpos (E4' ℓ k)
  have hcardk := apFinset169_card_le172 (X := X) hℓpos (Ek' ℓ k)
  set M : ℝ := (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) with hMdef
  have hMnn : 0 ≤ M := by
    rw [hMdef]
    exact div_nonneg hXnn (mul_nonneg (by linarith) hlognn)
  have hden : (ℓ : ℝ) ≤ 2 * (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) := by
    have hprod : (0 : ℝ) ≤ ((ℓ : ℝ) - 1) * (Real.log (X : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod, hℓR]
  have hMle : M ≤ 2 * (X : ℝ) / (ℓ : ℝ) := by
    rw [hMdef]
    have hstep : (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
        (X : ℝ) / ((ℓ : ℝ) / 2) :=
      div_le_div_of_nonneg_left hXnn (by linarith) (by linarith [hden])
    refine hstep.trans_eq ?_
    field_simp
  have hdev4 : |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) - M| ≤
      (X : ℝ) / (2 * (ℓ : ℝ)) + 1 + M := by
    have h1 : |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) - M| ≤
        (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) + M := by
      have hAnn : (0 : ℝ) ≤ (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) :=
        Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith [hAnn, hMnn]
    refine h1.trans ?_
    linarith [hcard4]
  have hdevk : |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) - M| ≤
      (X : ℝ) / (2 * (ℓ : ℝ)) + 1 + M := by
    have h1 : |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) - M| ≤
        (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) + M := by
      have hBnn : (0 : ℝ) ≤ (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) :=
        Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith [hBnn, hMnn]
    refine h1.trans ?_
    linarith [hcardk]
  have hw : (ℓ : ℝ)⁻¹ + (2 * (ℓ : ℝ))⁻¹ ≤ 2 * (ℓ : ℝ)⁻¹ := by
    have hle : (2 * (ℓ : ℝ))⁻¹ ≤ (ℓ : ℝ)⁻¹ :=
      (inv_le_inv₀ (by linarith) hℓ0).mpr (by linarith)
    linarith
  have hWnn : (0 : ℝ) ≤ (X : ℝ) / (2 * (ℓ : ℝ)) + 1 + M := by
    have h1 : (0 : ℝ) ≤ (X : ℝ) / (2 * (ℓ : ℝ)) :=
      div_nonneg hXnn (by linarith)
    linarith [hMnn]
  unfold apDev172
  rw [← hMdef]
  calc (ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) - M| +
        (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) - M|
      ≤ (ℓ : ℝ)⁻¹ * ((X : ℝ) / (2 * (ℓ : ℝ)) + 1 + M) +
          (2 * (ℓ : ℝ))⁻¹ * ((X : ℝ) / (2 * (ℓ : ℝ)) + 1 + M) :=
        add_le_add (mul_le_mul_of_nonneg_left hdev4 (by positivity))
          (mul_le_mul_of_nonneg_left hdevk (by positivity))
    _ = ((ℓ : ℝ)⁻¹ + (2 * (ℓ : ℝ))⁻¹) *
          ((X : ℝ) / (2 * (ℓ : ℝ)) + 1 + M) := by ring
    _ ≤ (2 * (ℓ : ℝ)⁻¹) * ((X : ℝ) / (2 * (ℓ : ℝ)) + 1 + M) :=
        mul_le_mul hw le_rfl hWnn (by positivity)
    _ ≤ (2 * (ℓ : ℝ)⁻¹) * ((X : ℝ) / (2 * (ℓ : ℝ)) + 1 +
          2 * (X : ℝ) / (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hMle]) (by positivity)
    _ = 5 * (X : ℝ) / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) := by
        field_simp
        ring

/-- **Unconditional tail bound (Phase 172):** summed over levels
`ℓ ∈ levelRange169 X` with `ℓ > levelCut172 X`, the AP-deviation
part is at most `X/(logX)²` eventually. Proof: per-level bound
`5X/ℓ² + 2/ℓ`, `Σ_{ℓ>L₀} 1/ℓ² ≤ 1/L₀` (`sum_inv_sq_le`),
`Σ_{ℓ>L₀} 1/ℓ ≤ #(range)/L₀ ≤ 2√X·logX/L₀`
(`card_levelRange169_le`), and `L₀ ≥ √X/(2(logX)³)`, giving
`O(√X(logX)³ + (logX)⁴) ≤ X/(logX)²` eventually. -/
theorem tailAPDev172_le {k : ℤ} :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ levelCut172 X),
          apDev172 X ℓ k) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  classical
  obtain ⟨X₁, hX₁⟩ := eventually_log_pow_le_sqrt172 (n := 6) (by norm_num)
    (ε' := 1 / 20) (by norm_num)
  refine ⟨max X₁ 16, fun X hX => ?_⟩
  have hX1' : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hlog1, hlog6⟩ := hX₁ X hX1'
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsqrtpos : (0 : ℝ) < Real.sqrt (X : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X))
  set L : ℕ := levelCut172 X with hLdef
  have hy20 : (20 : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hlogpos 3)]
    have hle36 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 6 :=
      pow_le_pow_right₀ hlog1 (by norm_num)
    linarith [hlog6, hle36]
  have hnn3 : (0 : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
    div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hlogpos.le 3)
  have hL1 : 1 ≤ L := by
    rw [hLdef, levelCut172]
    exact (Nat.le_floor_iff hnn3).mpr (by linarith [hy20])
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLR : (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) / 2 ≤ (L : ℝ) := by
    have hlt := Nat.lt_floor_add_one
      (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3)
    have hLeq : (L : ℝ) =
        ((⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3⌋₊ : ℕ) : ℝ) := rfl
    rw [hLeq]
    linarith [hy20, hlt]
  -- per-level bound summed over the tail filter
  have hper : ∀ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
      apDev172 X ℓ k ≤ 5 * (X : ℝ) / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ :=
      (mem_levelRange169.mp (Finset.mem_filter.mp hℓ).1).1
    exact apDev172_le172 hℓ3 hlog1
  have hsum1 : (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
        apDev172 X ℓ k) ≤
      ∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
        (5 * (X : ℝ) / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ)) :=
    Finset.sum_le_sum hper
  have hsum2 : (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
        (5 * (X : ℝ) / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ))) =
      5 * (X : ℝ) * (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
        (1 : ℝ) / (ℓ : ℝ) ^ 2) +
      2 * (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
        (1 : ℝ) / (ℓ : ℝ)) := by
    have heq : ∀ ℓ : ℕ, 5 * (X : ℝ) / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) =
        (5 * (X : ℝ)) * ((1 : ℝ) / (ℓ : ℝ) ^ 2) + 2 * ((1 : ℝ) / (ℓ : ℝ)) := by
      intro ℓ; ring
    rw [Finset.sum_congr rfl (fun ℓ _ => heq ℓ), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hTsub : (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L) ⊆
      Finset.Icc (L + 1) X := by
    intro ℓ hℓ
    obtain ⟨hℓrange, hℓnot⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨-, hℓX, -, -⟩ := mem_levelRange169.mp hℓrange
    exact Finset.mem_Icc.mpr ⟨by omega, hℓX⟩
  have hinv2 : (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
        (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤ 1 / (L : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTsub
      (fun ℓ _ _ => by positivity)).trans (sum_inv_sq_le hL1)
  have hcardT : (((levelRange169 X).filter
        (fun ℓ => ¬ℓ ≤ L)).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have h1 : (((levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L)).card : ℝ) ≤
        ((levelRange169 X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    refine h1.trans (card_levelRange169_le X hX16)
  have hinv1 : (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
        (1 : ℝ) / (ℓ : ℝ)) ≤
      (((levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L)).card : ℝ) *
        (1 / (L : ℝ)) := by
    have hper1 : ∀ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
        (1 : ℝ) / (ℓ : ℝ) ≤ 1 / (L : ℝ) := by
      intro ℓ hℓ
      have hℓnot : ¬ℓ ≤ L := (Finset.mem_filter.mp hℓ).2
      have hLℓ : L ≤ ℓ := by omega
      exact one_div_le_one_div_of_le hLpos (by exact_mod_cast hLℓ)
    have h := Finset.sum_le_card_nsmul
      ((levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L)) (fun ℓ => (1 : ℝ) / (ℓ : ℝ))
      (1 / (L : ℝ)) hper1
    simpa [nsmul_eq_mul] using h
  -- numeric bounds for the two tail pieces
  have hsqrtXnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have hterm1 : 5 * (X : ℝ) / (L : ℝ) ≤
      10 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have h1 : 5 * (X : ℝ) / (L : ℝ) ≤
        5 * (X : ℝ) / ((Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hLR
    refine h1.trans_eq ?_
    have heq1 : 5 * (X : ℝ) /
          ((Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) / 2) =
        10 * ((X : ℝ) / Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by
      rw [div_div, div_div_eq_mul_div]
      ring
    rw [heq1, Real.div_sqrt]
  have hterm2 : 2 * (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
        (1 : ℝ) / (ℓ : ℝ)) ≤ 8 * (Real.log (X : ℝ)) ^ 4 := by
    have hcardL : (((levelRange169 X).filter
          (fun ℓ => ¬ℓ ≤ L)).card : ℝ) * (1 / (L : ℝ)) ≤
        4 * (Real.log (X : ℝ)) ^ 4 := by
      have h1 : (((levelRange169 X).filter
            (fun ℓ => ¬ℓ ≤ L)).card : ℝ) * (1 / (L : ℝ)) ≤
          (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
            (1 / (L : ℝ)) :=
        mul_le_mul_of_nonneg_right hcardT (by positivity)
      refine h1.trans ?_
      rw [mul_one_div, div_le_iff₀ hLpos]
      have h2 : (4 * (Real.log (X : ℝ)) ^ 4) *
            ((Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) / 2) ≤
          (4 * (Real.log (X : ℝ)) ^ 4) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hLR (by positivity)
      have heq : (4 * (Real.log (X : ℝ)) ^ 4) *
            ((Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) / 2) =
          2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
        rw [div_div, ← mul_div_assoc, div_eq_iff (by positivity)]
        ring
      rw [heq] at h2
      exact h2
    have h2 : 2 * (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
          (1 : ℝ) / (ℓ : ℝ)) ≤
        2 * (4 * (Real.log (X : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_left (hinv1.trans hcardL) (by norm_num)
    refine h2.trans_eq (by ring)
  have hfinA : 10 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤
      (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (X : ℝ)) ^ 2)]
    have hlog5 : (Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ 6 :=
      pow_le_pow_right₀ hlog1 (by norm_num)
    have h20 : 20 * (Real.log (X : ℝ)) ^ 5 ≤ Real.sqrt (X : ℝ) := by
      linarith [hlog6, hlog5]
    calc 10 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 *
          (2 * (Real.log (X : ℝ)) ^ 2)
        = Real.sqrt (X : ℝ) * (20 * (Real.log (X : ℝ)) ^ 5) := by ring
      _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left h20 hsqrtXnn
      _ = (X : ℝ) := Real.mul_self_sqrt hXnn
  have hfinB : 8 * (Real.log (X : ℝ)) ^ 4 ≤
      (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (X : ℝ)) ^ 2)]
    have hsqrtle : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
      have h1le : (1 : ℝ) ≤ Real.sqrt (X : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ X))
      calc Real.sqrt (X : ℝ) = 1 * Real.sqrt (X : ℝ) := by ring
        _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_right h1le hsqrtXnn
        _ = (X : ℝ) := Real.mul_self_sqrt hXnn
    calc 8 * (Real.log (X : ℝ)) ^ 4 * (2 * (Real.log (X : ℝ)) ^ 2)
        = 16 * (Real.log (X : ℝ)) ^ 6 := by ring
      _ ≤ Real.sqrt (X : ℝ) := by linarith [hlog6]
      _ ≤ (X : ℝ) := hsqrtle
  have htot : (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ L),
        apDev172 X ℓ k) ≤
      10 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 +
        8 * (Real.log (X : ℝ)) ^ 4 := by
    refine hsum1.trans ?_
    rw [hsum2]
    have hA : 5 * (X : ℝ) * (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ => ¬ℓ ≤ L), (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤
        5 * (X : ℝ) / (L : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hinv2
        (show (0 : ℝ) ≤ 5 * (X : ℝ) by positivity)
      refine h.trans_eq ?_
      ring
    exact add_le_add (hA.trans hterm1) hterm2
  have hgoal_eq : (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) +
        (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) =
      (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    field_simp
    ring
  refine htot.trans ?_
  have h := add_le_add hfinA hfinB
  rw [hgoal_eq] at h
  exact h

/-- **Small range + unconditional tail ⟹ full AP deviation
(Phase 172):** `APDevSmallHyp172 k` implies `APDeviationHyp172 k`
(the tail is `tailAPDev172_le`). -/
theorem APDeviationHyp172_of_small172 {k : ℤ}
    (h : APDevSmallHyp172 k) : APDeviationHyp172 k := by
  obtain ⟨C, hC, X₀, hbound⟩ := h
  obtain ⟨Xt, hXt⟩ := tailAPDev172_le (k := k)
  refine ⟨C + 1, by linarith, max X₀ Xt, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hXtX : Xt ≤ X := le_trans (le_max_right _ _) hX
  have hsplit : (∑ ℓ ∈ levelRange169 X, apDev172 X ℓ k) =
      (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ levelCut172 X),
        apDev172 X ℓ k) +
      (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ levelCut172 X),
        apDev172 X ℓ k) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  calc (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ levelCut172 X),
          apDev172 X ℓ k) +
        (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ levelCut172 X),
          apDev172 X ℓ k)
      ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (hbound X hX₀) (hXt X hXtX)
    _ = (C + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Assembly with the small-range AP hypothesis (Phase 172):**
`APDevSmallHyp172 k + KummerCharRemainder172 k ⟹
KMNCharRemainder169 k`, using the unconditional tail. -/
theorem KMNCharRemainder169_of_APDevSmall_Kummer172 {k : ℤ}
    (hAP : APDevSmallHyp172 k) (hKum : KummerCharRemainder172 k) :
    KMNCharRemainder169 k :=
  KMNCharRemainder169_of_APDev_Kummer172
    (APDeviationHyp172_of_small172 hAP) hKum

/-- **Corrected master with the small-range AP hypothesis
(Phase 172):** finite side + `APDevSmallHyp172 k` +
`KummerCharRemainder172 k` + `SignedEquidHypFour k` + `AbcPow10`
⟹ `(A k).Infinite`. -/
theorem A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hAP : APDevSmallHyp172 k) (hKum : KummerCharRemainder172 k)
    (hsigned : SignedEquidHypFour k) (habc : AbcPow10) :
    (A k).Infinite :=
  A_infinite_of_APDev_Kummer_SignedEquid_abc172 hk0 hk1 hkm1 hkeven
    hHr hDelta (APDeviationHyp172_of_small172 hAP) hKum hsigned habc

/-- **Small-range split master at `k = 6`:** finite side discharged;
conditional on `APDevSmallHyp172 6`, `KummerCharRemainder172 6`,
`SignedEquidHypFour 6`, and `AbcPow10` (all open). -/
theorem A_six_infinite_of_APDevSmall_Kummer_SignedEquid_abc172
    (hAP : APDevSmallHyp172 (6 : ℤ))
    (hKum : KummerCharRemainder172 (6 : ℤ))
    (hsigned : SignedEquidHypFour (6 : ℤ)) (habc : AbcPow10) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172 (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩
    (HrAll_of_HrOne hrOne_six) deltaBasePosFour_six hAP hKum hsigned habc

/-- **Small-range split master at `k = 10`:** finite side discharged;
conditional on `APDevSmallHyp172 10`, `KummerCharRemainder172 10`,
`SignedEquidHypFour 10`, and `AbcPow10` (all open). -/
theorem A_ten_infinite_of_APDevSmall_Kummer_SignedEquid_abc172
    (hAP : APDevSmallHyp172 (10 : ℤ))
    (hKum : KummerCharRemainder172 (10 : ℤ))
    (hsigned : SignedEquidHypFour (10 : ℤ)) (habc : AbcPow10) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172 (by norm_num)
    (by norm_num) (by norm_num) ⟨5, by norm_num⟩
    (HrAll_of_HrOne hrOne_ten) deltaBasePosFour_ten hAP hKum hsigned habc

end ProofGen.Erdos479
