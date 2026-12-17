module

public import ProofGen.Erdos479.Phase259SignedGoodSlack
public import ProofGen.Erdos479.Phase24AvgChar

/-!
# Erdős Problem 479: Phase 261 — the signed character identity at `k = 4`

Implementation of the character identity of `research/wave16/WALL_signed_R2.md` §4.4
(rank 2 of that memo; the memo's provisional suffix `258` is renumbered to `261` here).

## The identity

The Phase-24 orthogonality identity (`nuFour_sub_mainTermFour_eq`) expresses the per-prime
signed deviation as

`ν_p − m_p = φ_p⁻¹ · ∑_{χ ≠ 1} χ(a_p⁻¹) · T_p(χ)`,  `a_p = discLogFour k p`,

where `T_p(χ) = ∑_{q ∈ bigPrimeDivsFour k p} χ(q)` and `φ_p = φ(ord_p(4))`.  At `k = 4` the
discrete log is trivial, `a_p ≡ 1 (mod ord_p(4))` (`discLogFour_four237`), so
`χ(a_p⁻¹) = χ(1) = 1` for every `χ` and the identity collapses to the mean real part of the
nontrivial character sums:

`ν_p − m_p = φ_p⁻¹ · ∑_{χ ≠ 1} Re T_p(χ)`  (`nuFour_four_sub_mainTerm_eq_re_charSum261`).

## Consequences (exact)

* `badNu − badMass = ∑_{p ∈ B_X} φ_p⁻¹ ∑_{χ≠1} Re T_p(χ)`
  (`badNu_sub_badMass_eq_signedCharSum261`), and the same over `admLeFour 4 X`
  (`nuSumFour_sub_mainFour_eq_signedCharSum261`);
* the `c = 1` bad-set budget is the one-sided character statement
  `0 ≤ ∑_{p ∈ B_X} φ_p⁻¹ ∑_{χ≠1} Re T_p(χ)` (`badMass_le_badNu_iff_signedCharSum261`);
  at general `c` the same with `(1 − c)·badMass` added
  (`c_mul_badMass_le_badNu_iff_signedCharSum261`);
* the wall itself: `WeakSignedEquidFour168 4 c` iff eventually
  `0 ≤ ∑_{p ∈ adm} φ_p⁻¹ ∑ Re T_p(χ) + (1 − c)·main`
  (`weakSignedFour168_iff_signedCharSum261`, and the `c = 1` form
  `weakSignedFour168_one_iff_signedCharSum261`).

## Sufficient conditions and the obstruction

The identity turns the budget at `c = 1` into nonnegativity of the character sum, so
pointwise nonnegativity of `∑ Re T_p(χ)` on bad primes implies the wall at a positive
constant (`signedEquidPositive237_four_of_eventually_re_sum_nonneg261`).  This is *not* a
new strength: it is exactly `BadSetPointwise257 1` (`badSetPointwise_one_iff_re_sum_nonneg261`),
which Phase 257 already knew to imply the wall.  The second-moment data controls only the
*magnitude* of the character sum:
`(∑_{p∈B} φ_p⁻¹ ∑ Re T_p(χ))² ≤ #B · weightedCharSecondMomentFour 4 X`
(`sq_signedCharSum_le_card_mul_weighted261`), and a bound on a square can never force
nonnegativity (`not_forall_nonneg_of_sq_le261`).  That is the exact obstruction: the budget
needs the *sign* of the character sum, which every in-tree `L²`/Parseval quantity is blind to.

## What remains open (never claimed here)

`BadSetBudget257 c` and the pointwise character nonnegativity are not proved, no constant
`c > 0` is proved, and Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The per-prime identity at `k = 4`

The character sum is real-part averaged because the discrete logarithm is `1`: every
character weight `χ(a_p⁻¹)` is `χ 1 = 1`. -/

/-- **Signed character identity at `k = 4`:** the per-prime deviation is the mean real part
of the nontrivial character sums,
`ν_p − m_p = φ_p⁻¹ · ∑_{χ ≠ 1} Re T_p(χ)`.

From the Phase-24 identity `nuFour_sub_mainTermFour_eq` and `discLogFour_four237`
(`a_p ≡ 1`, so `χ(a_p⁻¹) = 1`), then take real parts. -/
theorem nuFour_four_sub_mainTerm_eq_re_charSum261 {p : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) :
    (nuFour (4 : ℤ) p : ℝ) - mainTermFour (4 : ℤ) p =
      (Nat.totient (ordFour p) : ℝ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          (charSumFour (4 : ℤ) p χ).re := by
  have h := nuFour_sub_mainTermFour_eq (k := (4 : ℤ)) hp
  have hsum : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour (4 : ℤ) p : ℕ) : ZMod (ordFour p))⁻¹) *
          charSumFour (4 : ℤ) p χ =
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        charSumFour (4 : ℤ) p χ := by
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp only [discLogFour_four237 hp, ZMod.inv_one, MulChar.map_one, one_mul]
  rw [hsum] at h
  have hφ : (Nat.totient (ordFour p) : ℂ)⁻¹ =
      Complex.ofReal ((Nat.totient (ordFour p) : ℝ)⁻¹) := by
    rw [← Complex.ofReal_natCast]
    exact (Complex.ofReal_inv _).symm
  rw [hφ] at h
  have hmul : ∀ S : ℂ,
      (Complex.ofReal ((Nat.totient (ordFour p) : ℝ)⁻¹) * S).re =
        (Nat.totient (ordFour p) : ℝ)⁻¹ * S.re := by
    intro S
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre := congrArg Complex.re h
  rw [hmul, Complex.re_sum] at hre
  simpa using hre

/-! ## 2. Set-level identities and the exact budget equivalences -/

/-- The full signed sum is the summed character mean:
`nuSum − main = ∑_{p ∈ adm} φ_p⁻¹ ∑_{χ≠1} Re T_p(χ)`. -/
theorem nuSumFour_sub_mainFour_eq_signedCharSum261 (X : ℕ) :
    nuSumFour (4 : ℤ) X - mainFour (4 : ℤ) X =
      ∑ p ∈ admLeFour (4 : ℤ) X,
        (Nat.totient (ordFour p) : ℝ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (charSumFour (4 : ℤ) p χ).re := by
  unfold nuSumFour mainFour
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p hp =>
    nuFour_four_sub_mainTerm_eq_re_charSum261 (mem_admLeFour_iff.mp hp).2

/-- The bad-set signed sum is the bad-set character mean:
`badNu − badMass = ∑_{p ∈ B_X} φ_p⁻¹ ∑_{χ≠1} Re T_p(χ)`. -/
theorem badNu_sub_badMass_eq_signedCharSum261 (X : ℕ) :
    badNuFour257 X - badMassFour257 X =
      ∑ p ∈ badSetFour257 X,
        (Nat.totient (ordFour p) : ℝ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (charSumFour (4 : ℤ) p χ).re := by
  unfold badNuFour257 badMassFour257
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p hp =>
    nuFour_four_sub_mainTerm_eq_re_charSum261
      (mem_admLeFour_iff.mp (mem_badSetFour257.mp hp).1).2

/-- **The `c = 1` bad-set budget is a one-sided character-sum statement:**
`badMass ≤ badNu` iff the bad-set character mean is nonnegative. -/
theorem badMass_le_badNu_iff_signedCharSum261 (X : ℕ) :
    badMassFour257 X ≤ badNuFour257 X ↔
      0 ≤ ∑ p ∈ badSetFour257 X,
        (Nat.totient (ordFour p) : ℝ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (charSumFour (4 : ℤ) p χ).re := by
  rw [← badNu_sub_badMass_eq_signedCharSum261 X]
  constructor <;> intro h <;> linarith

/-- **The bad-set budget at general `c` in character form:**
`c·badMass ≤ badNu` iff `0 ≤ ∑_B φ_p⁻¹ ∑ Re T_p(χ) + (1 − c)·badMass`
(the character mean is `badNu − badMass`). -/
theorem c_mul_badMass_le_badNu_iff_signedCharSum261 (c : ℝ) (X : ℕ) :
    c * badMassFour257 X ≤ badNuFour257 X ↔
      0 ≤ (∑ p ∈ badSetFour257 X,
          (Nat.totient (ordFour p) : ℝ)⁻¹ *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
              (charSumFour (4 : ℤ) p χ).re) +
        (1 - c) * badMassFour257 X := by
  rw [← badNu_sub_badMass_eq_signedCharSum261 X]
  constructor <;> intro h <;> linarith

/-- **The wall at `c` in character form:**
`WeakSignedEquidFour168 4 c` iff eventually
`0 ≤ ∑_{p ∈ adm} φ_p⁻¹ ∑ Re T_p(χ) + (1 − c)·main`. -/
theorem weakSignedFour168_iff_signedCharSum261 (c : ℝ) :
    WeakSignedEquidFour168 (4 : ℤ) c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        0 ≤ (∑ p ∈ admLeFour (4 : ℤ) X,
            (Nat.totient (ordFour p) : ℝ)⁻¹ *
              ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
                (charSumFour (4 : ℤ) p χ).re) +
          (1 - c) * mainFour (4 : ℤ) X := by
  unfold WeakSignedEquidFour168
  constructor
  · rintro ⟨X₀, hX⟩
    refine ⟨X₀, fun X hX0 => ?_⟩
    have h1 := hX X hX0
    have h2 := nuSumFour_sub_mainFour_eq_signedCharSum261 X
    linarith
  · rintro ⟨X₀, hX⟩
    refine ⟨X₀, fun X hX0 => ?_⟩
    have h1 := hX X hX0
    have h2 := nuSumFour_sub_mainFour_eq_signedCharSum261 X
    linarith

/-- The `c = 1` wall in character form: eventually the full character mean is nonnegative. -/
theorem weakSignedFour168_one_iff_signedCharSum261 :
    WeakSignedEquidFour168 (4 : ℤ) 1 ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        0 ≤ ∑ p ∈ admLeFour (4 : ℤ) X,
          (Nat.totient (ordFour p) : ℝ)⁻¹ *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
              (charSumFour (4 : ℤ) p χ).re := by
  rw [weakSignedFour168_iff_signedCharSum261]
  constructor
  · rintro ⟨X₀, hX⟩
    exact ⟨X₀, fun X hX0 => by simpa using hX X hX0⟩
  · rintro ⟨X₀, hX⟩
    exact ⟨X₀, fun X hX0 => by simpa using hX X hX0⟩

/-! ## 3. Sufficient conditions and the exact obstruction

The character form of the budget is a *one-sided* statement.  The sufficient condition it
yields (pointwise nonnegativity on bad primes) is exactly the Phase-257 pointwise comparison
at `c = 1`, and the second moment controls only the magnitude, never the sign. -/

/-- Pointwise nonnegativity of the character mean on a bad set gives the `c = 1` budget
at that `X`. -/
theorem badMass_le_badNu_of_forall_re_sum_nonneg261 {X : ℕ}
    (h : ∀ p ∈ badSetFour257 X,
      0 ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        (charSumFour (4 : ℤ) p χ).re) :
    badMassFour257 X ≤ badNuFour257 X := by
  rw [badMass_le_badNu_iff_signedCharSum261]
  refine Finset.sum_nonneg fun p hp => ?_
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (h p hp)

/-- Eventual nonnegativity of the bad-set character mean gives the wall at `c = 1`. -/
theorem weakSignedFour168_one_of_signedCharSumNonneg261
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      0 ≤ ∑ p ∈ badSetFour257 X,
        (Nat.totient (ordFour p) : ℝ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (charSumFour (4 : ℤ) p χ).re) :
    WeakSignedEquidFour168 (4 : ℤ) 1 := by
  obtain ⟨X₀, hX⟩ := h
  refine weakSignedFour168_of_badSetBudget257 le_rfl ⟨X₀, fun X hX0 => ?_⟩
  have h1 := (badMass_le_badNu_iff_signedCharSum261 X).mpr (hX X hX0)
  simpa using h1

/-- Consequently the same character nonnegativity gives
`SignedEquidPositive237 4`. -/
theorem signedEquidPositive237_four_of_signedCharSumNonneg261
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      0 ≤ ∑ p ∈ badSetFour257 X,
        (Nat.totient (ordFour p) : ℝ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (charSumFour (4 : ℤ) p χ).re) :
    SignedEquidPositive237 (4 : ℤ) :=
  ⟨1, one_pos, weakSignedFour168_one_of_signedCharSumNonneg261 h⟩

/-- **No new strength:** the pointwise character nonnegativity is *exactly*
`BadSetPointwise257 1`, the Phase-257 pointwise comparison at `c = 1`. -/
theorem badSetPointwise_one_iff_re_sum_nonneg261 :
    BadSetPointwise257 1 ↔
      ∀ᶠ p : ℕ in Filter.atTop,
        p ∈ admissibleFourPrimes (4 : ℤ) → 1 ≤ mainTermFour (4 : ℤ) p →
          0 ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (charSumFour (4 : ℤ) p χ).re := by
  unfold BadSetPointwise257
  constructor
  · intro h
    filter_upwards [h] with p hp hpadm hm
    have h1 : mainTermFour (4 : ℤ) p ≤ (nuFour (4 : ℤ) p : ℝ) := by
      simpa using hp hpadm hm
    have h2 := nuFour_four_sub_mainTerm_eq_re_charSum261 hpadm
    have hφ : 0 < (Nat.totient (ordFour p) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hpadm)
    have h3 : 0 ≤ (nuFour (4 : ℤ) p : ℝ) - mainTermFour (4 : ℤ) p := by linarith
    rw [h2] at h3
    by_contra hneg
    push Not at hneg
    exact absurd h3 (not_le.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hφ) hneg))
  · intro h
    filter_upwards [h] with p hp hpadm hm
    have h0 := hp hpadm hm
    have h2 := nuFour_four_sub_mainTerm_eq_re_charSum261 hpadm
    have hφ : 0 < (Nat.totient (ordFour p) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hpadm)
    have h3 : 0 ≤ (nuFour (4 : ℤ) p : ℝ) - mainTermFour (4 : ℤ) p := by
      rw [h2]
      exact mul_nonneg (inv_nonneg.mpr hφ.le) h0
    rw [one_mul]
    linarith

/-- Hence eventual pointwise character nonnegativity on bad primes gives the wall at a
positive constant (through the Phase-257 prefix bookkeeping). -/
theorem signedEquidPositive237_four_of_eventually_re_sum_nonneg261
    (h : ∀ᶠ p : ℕ in Filter.atTop,
      p ∈ admissibleFourPrimes (4 : ℤ) → 1 ≤ mainTermFour (4 : ℤ) p →
        0 ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          (charSumFour (4 : ℤ) p χ).re) :
    SignedEquidPositive237 (4 : ℤ) :=
  signedEquidPositive237_four_of_badSetPointwise257 one_pos le_rfl
    (badSetPointwise_one_iff_re_sum_nonneg261.mpr h)

/-- **The second moment controls only the magnitude of the character mean:**
`(∑_{p∈B} φ_p⁻¹ ∑ Re T_p(χ))² ≤ #B · weightedCharSecondMomentFour 4 X`.

Cauchy–Schwarz over the bad set plus the per-prime defect bound
`signed_coord_sq_le_defect237`. -/
theorem sq_signedCharSum_le_card_mul_weighted261 (X : ℕ) :
    (∑ p ∈ badSetFour257 X,
        (Nat.totient (ordFour p) : ℝ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (charSumFour (4 : ℤ) p χ).re) ^ 2 ≤
      ((badSetFour257 X).card : ℝ) *
        weightedCharSecondMomentFour (4 : ℤ) X := by
  have hS : ∑ p ∈ badSetFour257 X,
        (Nat.totient (ordFour p) : ℝ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (charSumFour (4 : ℤ) p χ).re =
      ∑ p ∈ badSetFour257 X,
        ((nuFour (4 : ℤ) p : ℝ) - mainTermFour (4 : ℤ) p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    exact (nuFour_four_sub_mainTerm_eq_re_charSum261
      (mem_admLeFour_iff.mp (mem_badSetFour257.mp hp).1).2).symm
  rw [hS]
  have hcs := sq_sum_le_card_mul_sum_sq (s := badSetFour257 X)
    (f := fun p : ℕ => (nuFour (4 : ℤ) p : ℝ) - mainTermFour (4 : ℤ) p)
  have hle : ∑ p ∈ badSetFour257 X,
        ((nuFour (4 : ℤ) p : ℝ) - mainTermFour (4 : ℤ) p) ^ 2 ≤
      weightedCharSecondMomentFour (4 : ℤ) X := by
    refine le_trans ?_ (sum_sq_dev_le_weightedCharSecondMoment237 (4 : ℤ) X)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => (mem_badSetFour257.mp hp).1) (fun _ _ _ => sq_nonneg _)
  exact hcs.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-- Absolute-value form of `sq_signedCharSum_le_card_mul_weighted261`. -/
theorem abs_signedCharSum_le_sqrt261 (X : ℕ) :
    |∑ p ∈ badSetFour257 X,
        (Nat.totient (ordFour p) : ℝ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (charSumFour (4 : ℤ) p χ).re| ≤
      Real.sqrt (((badSetFour257 X).card : ℝ) *
        weightedCharSecondMomentFour (4 : ℤ) X) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_signedCharSum_le_card_mul_weighted261 X)

/-- **The exact obstruction, formally:** a bound on a square can never force
nonnegativity.  For any positive bound `R` there is `S` with `S² ≤ R` and `S < 0`
(namely `S = −√R`).  Applied to `sq_signedCharSum_le_card_mul_weighted261`: the
second-moment data cannot produce the sign the budget needs. -/
theorem not_forall_nonneg_of_sq_le261 {R : ℝ} (hR : 0 < R) :
    ¬ ∀ S : ℝ, S ^ 2 ≤ R → 0 ≤ S := by
  intro h
  have hmem : (-Real.sqrt R) ^ 2 ≤ R := by
    rw [neg_sq, Real.sq_sqrt hR.le]
  have hnn := h (-Real.sqrt R) hmem
  have hpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  linarith

end ProofGen.Erdos479
