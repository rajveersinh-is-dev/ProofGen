module

public import ProofGen.Erdos479.Phase221SignedCollapse
public import ProofGen.Erdos479.Phase237OrbitWithin
public import ProofGen.Erdos479.Phase237TwistNormalForm

/-!
# Erdős Problem 479: Phase 237 (sub-file) — the signed deviation is the `d = 1` orbit deviation

## What this file does

`Phase237OrbitWithin` splits the Pearson statistic into an orbit part and a
within-orbit part and proves that a bound on the orbit parts alone suffices for
the canonical signed remainder (`kummerSignedRemainder220_of_orbit`).  This file
isolates the *smallest* orbit input that the signed deviation actually
consumes: the `d = 1` summands (the orbit of the root `1`), for both Kummer
halves.

* `signedDev_eq_orbitDev_one237`: the canonical signed deviation is exactly
  `|O₁^{a=4} − N/ℓ| + |O₁^{a=k} − N/(2ℓ)|`, the two `d = 1` orbit deviations
  (`O₁ = orbitCount235 … 1`, `N = #(apFinset169 X ℓ E)`).  This makes the
  residual of `KummerSignedRemainder220` literally a first-moment statement
  about the `{1}` orbit (memo target 3).
* `OrbitOnePairLogFive237 k`: the summed squares of those two `d = 1`
  deviations are `O(X√X/(log X)^5)`.
* `kummerSignedRemainder220_of_orbitPair_d1_237`: that pair bound implies
  `KummerSignedRemainder220 k` (`k ≠ 0`) — per level `|a| + |b| ≤ √2·√(a²+b²)`,
  Cauchy–Schwarz in the level index (`sum_sqrt_le_sqrt_card_mul221`) and
  `orbit_arith237` (memo target 4).
* `orbitOnePairLogFive237_of_orbit237`: the full orbit pair
  (`OrbitKLogFive237 k ∧ OrbitFourLogFive237 k`) implies the `d = 1` pair
  (`Finset.single_le_sum` at `d = 1`, `sq_sub_mean_le_orbitWeighted237`,
  `sq_sub_mean_le_orbitWeightedFour237`), so the pair is the *weakest* consumed
  form of the orbit package.

## Statement integrity (adaptation of the memo)

The memo (`research/wave4/DISC_G_kummer.md`, targets 3–4, filed there as
`Phase238OrbitOne`) states the identity with `orbitCount235` in both slots.
For the `a = 4` half the object actually used by the Phase 237 orbit
decomposition over `μ_ℓ` is `orbitCountFour237`; the two counts agree at
`d = 1` (`orbitCount235_four_one_eq_orbitCountFour237`: both are the class
count of `1`), so the memo's statement is proved verbatim
(`signedDev_eq_orbitDev_one237`) and a second form with `orbitCountFour237`
is provided (`signedDev_eq_orbitFourDev_one237`).  There is no mathematical
correction; only the `237` naming (this file is Phase 237, not 238) and the
`μ_ℓ`/`μ_{2ℓ}` distinction are adapted.

## Honesty notes

`OrbitKLogFive237`, `OrbitFourLogFive237`, `OrbitOnePairLogFive237` are
**open, named** hypotheses and `KummerSignedRemainder220` is itself an open
named remainder.  Only implications between them are proved here.  Erdős 479
remains **OPEN**: no infinitude of any `A(k)` is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The `d = 1` orbit count and the signed deviation -/

/-- At `d = 1` the `μ_{2ℓ}` orbit count of the `a = 4` family is the `μ_ℓ`
orbit count `orbitCountFour237`: both are the class count of the root `1`
(`orbitCount235_one237`, `orbitCountFour_one237`). -/
theorem orbitCount235_four_one_eq_orbitCountFour237 {ℓ : ℕ} (hℓ : 0 < ℓ)
    (X : ℕ) (k : ℤ) :
    orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 =
      orbitCountFour237 X ℓ k 1 := by
  rw [orbitCount235_one237 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) hℓ,
    orbitCountFour_one237 hℓ.ne' X k]

/-- The `a = 4` `d = 1` deviation is the collapsed `a = 4` piece:
`|O₁^{a=4} − N/ℓ| = fourSignedPiece221SC`. -/
theorem abs_orbitCount235_four_one_sub237 {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    |orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| =
      fourSignedPiece221SC X ℓ k := by
  rw [orbitCount235_one237 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) hℓp.pos,
    residueCount221_powResidueVal169_one_four237 hℓp hk X,
    ← fourSignedPiece221SC_eq_abs hℓp h3 hk X]

/-- The `a = k` `d = 1` deviation is the collapsed `a = k` piece:
`|O₁^{a=k} − N/(2ℓ)| = kSignedPiece221SC`. -/
theorem abs_orbitCount235_k_one_sub237 {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    |orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| =
      kSignedPiece221SC X ℓ k := by
  rw [orbitCount235_one237 powResidueVal169 X ℓ k (Ek' ℓ k) hℓp.pos,
    residueCount221_powResidueVal169_one_k237 hℓp hk X,
    ← kSignedPiece221SC_eq_abs hℓp h3 hk X]

/-- **The signed deviation is the `d = 1` orbit deviation:** the canonical
`kummerSignedDev220` is the sum of the two `d = 1` orbit deviations. -/
theorem signedDev_eq_orbitDev_one237 {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDev220 X ℓ k =
      |orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)|
      + |orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| := by
  rw [abs_orbitCount235_four_one_sub237 hℓp h3 hk X,
    abs_orbitCount235_k_one_sub237 hℓp h3 hk X,
    ← signedDev221SC_eq_kummerSignedDev220 hℓp h3 hk X]
  rfl

/-- The same identity with the `μ_ℓ` orbit count `orbitCountFour237` in the
`a = 4` slot (it equals `orbitCount235 … 1` at `d = 1`). -/
theorem signedDev_eq_orbitFourDev_one237 {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDev220 X ℓ k =
      |orbitCountFour237 X ℓ k 1 -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)|
      + |orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| := by
  rw [signedDev_eq_orbitDev_one237 hℓp h3 hk X,
    orbitCount235_four_one_eq_orbitCountFour237 hℓp.pos X k]

/-! ## 2. The `d = 1` orbit pair: the weakest consumed orbit input -/

/-- The `d = 1` orbit pair at level `ℓ`: the sum of the two squared `d = 1`
orbit deviations (Kummer halves `a = 4` and `a = k`). -/
noncomputable def orbitOnePair237 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2 +
    (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2

/-- The `d = 1` pair is nonnegative. -/
theorem orbitOnePair237_nonneg (X ℓ : ℕ) (k : ℤ) : 0 ≤ orbitOnePair237 X ℓ k := by
  unfold orbitOnePair237
  positivity

/-- **The `d = 1` orbit pair at the `(log X)^5` scale (Phase 237; open, named):**
the summed `d = 1` pairs over the level range are `O(X√X/(log X)^5)`. -/
def OrbitOnePairLogFive237 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, orbitOnePair237 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **RMS–AM inequality for two reals:** `|a| + |b| ≤ √2·√(a² + b²)`, from
`(|a|+|b|)² = a² + b² + 2|a||b| ≤ 2(a² + b²)`. -/
theorem abs_add_abs_le_sqrt_two_mul_sqrt_sq_add_sq (a b : ℝ) :
    |a| + |b| ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
  have h0 : 0 ≤ |a| + |b| := by positivity
  have hsq : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have ham : 2 * |a| * |b| ≤ |a| ^ 2 + |b| ^ 2 := two_mul_le_add_sq |a| |b|
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  calc |a| + |b| = Real.sqrt ((|a| + |b|) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (2 * (a ^ 2 + b ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_mul (by norm_num) _

/-- **The `d = 1` pair bound implies the canonical signed remainder** (memo
target 4): `OrbitOnePairLogFive237 k → KummerSignedRemainder220 k` for
`k ≠ 0`.  Per level the signed deviation is `|d₁| + |d_k| ≤ √2·√(d₁² + d_k²)`;
Cauchy–Schwarz in the level index (`sum_sqrt_le_sqrt_card_mul221`) and
`orbit_arith237` give the `X/(log X)²` scale. -/
theorem kummerSignedRemainder220_of_orbitPair_d1_237 {k : ℤ} (hk : k ≠ 0)
    (h : OrbitOnePairLogFive237 k) : KummerSignedRemainder220 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  have hC0 : (0 : ℝ) ≤ C := hC.le
  have h2C : (0 : ℝ) < 2 * C := by linarith
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2C : (0 : ℝ) < Real.sqrt (2 * C) := Real.sqrt_pos.mpr h2C
  refine ⟨Real.sqrt 2 * Real.sqrt (2 * C), mul_pos hsqrt2 hsqrt2C, max X₀ 16,
    fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := card_levelRange169_le X hX16
  have hsumO : (∑ ℓ ∈ levelRange169 X, orbitOnePair237 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := hb X hX₀
  have hperlevel : ∀ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k ≤
      Real.sqrt 2 * Real.sqrt (orbitOnePair237 X ℓ k) := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    rw [signedDev_eq_orbitDev_one237 hℓp h3 hk X]
    exact abs_add_abs_le_sqrt_two_mul_sqrt_sq_add_sq _ _
  have harith := orbit_arith237 (X := (X : ℝ)) (C := C)
    (cardR := ((levelRange169 X).card : ℝ))
    (sumO := ∑ ℓ ∈ levelRange169 X, orbitOnePair237 X ℓ k)
    (Nat.cast_nonneg X) hC0 hlog1 hcard
    (Finset.sum_nonneg fun ℓ _ => orbitOnePair237_nonneg X ℓ k) hsumO
  calc (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X, Real.sqrt 2 * Real.sqrt (orbitOnePair237 X ℓ k) :=
        Finset.sum_le_sum hperlevel
    _ = Real.sqrt 2 * ∑ ℓ ∈ levelRange169 X, Real.sqrt (orbitOnePair237 X ℓ k) := by
        rw [Finset.mul_sum]
    _ ≤ Real.sqrt 2 * Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X, orbitOnePair237 X ℓ k) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
        exact sum_sqrt_le_sqrt_card_mul221
          (fun ℓ _ => orbitOnePair237_nonneg X ℓ k)
    _ ≤ Real.sqrt 2 * (Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left harith (Real.sqrt_nonneg 2)
    _ = (Real.sqrt 2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        ring

/-- **The full orbit pair implies the `d = 1` pair:** the `d = 1` summand of
each orbit aggregate is `(N − N/m)²` (`sq_sub_mean_le_orbitWeighted237`,
`sq_sub_mean_le_orbitWeightedFour237`), so
`OrbitKLogFive237 k ∧ OrbitFourLogFive237 k → OrbitOnePairLogFive237 k`.
Together with `kummerSignedRemainder220_of_orbitPair_d1_237` this shows the
`d = 1` pair is the weakest consumed form of the orbit package. -/
theorem orbitOnePairLogFive237_of_orbit237 {k : ℤ}
    (h : OrbitKLogFive237 k ∧ OrbitFourLogFive237 k) : OrbitOnePairLogFive237 k := by
  obtain ⟨CK, hCK, XK, hbK⟩ := h.1
  obtain ⟨C4, hC4, X4, hb4⟩ := h.2
  refine ⟨C4 + CK, by linarith, max XK X4, fun X hX => ?_⟩
  have hXK : XK ≤ X := (le_max_left _ _).trans hX
  have hX4 : X4 ≤ X := (le_max_right _ _).trans hX
  have hfour : ∀ ℓ ∈ levelRange169 X,
      (orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2 ≤
        orbitWeightedFour237 X ℓ k := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    rw [orbitCount235_one237 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) hℓp.pos]
    exact sq_sub_mean_le_orbitWeightedFour237 hℓp.pos X k
  have hK : ∀ ℓ ∈ levelRange169 X,
      (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 ≤
        orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    rw [orbitCount235_one237 powResidueVal169 X ℓ k (Ek' ℓ k) hℓp.pos]
    exact sq_sub_mean_le_orbitWeighted237 hℓp.pos
  have hsum_pair : (∑ ℓ ∈ levelRange169 X, orbitOnePair237 X ℓ k) =
      (∑ ℓ ∈ levelRange169 X,
          (orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
            ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2) +
        ∑ ℓ ∈ levelRange169 X,
          (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => by simp only [orbitOnePair237]
  rw [hsum_pair]
  calc (∑ ℓ ∈ levelRange169 X,
          (orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
            ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2) +
        ∑ ℓ ∈ levelRange169 X,
          (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2
      ≤ (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) +
          ∑ ℓ ∈ levelRange169 X,
            orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
        add_le_add (Finset.sum_le_sum hfour) (Finset.sum_le_sum hK)
    _ ≤ C4 * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 +
          CK * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
        add_le_add (hb4 X hX4) (hbK X hXK)
    _ = (C4 + CK) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
        ring

end ProofGen.Erdos479
