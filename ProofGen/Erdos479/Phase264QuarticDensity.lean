module

public import ProofGen.Erdos479.Phase262QuarticOne

/-!
# Erdős Problem 479: Phase 264 — what `QuarticAPAt 1` does (and does not) give

`QuarticAPAt 1` is proved (`quarticAPAt_one262`, Phase 262) and `QuarticAPAt M` is
**antitone** in `M` (`quarticAPAt_of_dvd`: `M' ∣ M → QuarticAPAt M → QuarticAPAt M'`).
This file records the exact consequences, and the exact residual, for the named input
`QuarticNonResidueTwoAPDiverges := ∀ M, Odd M → QuarticAPAt M`
(`Phase259MainDivergesFourQuartic.lean`).

## 1. What is proved here

* `quarticAPAt_one_of_quarticNonResidueTwoAPDiverges264`: the only implication that
  runs from the full family to the `M = 1` instance,
  `QuarticNonResidueTwoAPDiverges → QuarticAPAt 1`.
* `oddPartN_two_mul_odd264`, `oddPartN_eq_div_two_of_mod_four_two264` and
  `quarticNonResidueTwoAPDiverges_iff_forall_oddPartN264`: the family actually needed
  by the application is **exactly** `QuarticAPAt (oddPartN i)` over `i ≡ 2 (mod 4)`
  (`oddPartN i = i / 2` there, and every odd number occurs as `oddPartN (2 * M)`):
  `QuarticNonResidueTwoAPDiverges ↔ ∀ i, i % 4 = 2 → QuarticAPAt (oddPartN i)`.
* `admRecipDivergesFour_neg_two_pow_of_two_mod_four_of_quarticAPAt264` and
  `mainDivergesFour_neg_two_pow_of_two_mod_four_of_quarticAPAt264`: the Phase 259
  consumer with its hypothesis weakened from the full family to the single modulus
  `oddPartN i`: `QuarticAPAt (oddPartN i) → MainDivergesFour (-2^i)` for
  `i ≡ 2 (mod 4)`.
* `mainDivergesFour_neg_four264 : MainDivergesFour (-4)` (and the admissible-set
  form `admRecipDivergesFour_neg_four264`): the one unconditional instance, `i = 2`,
  where `oddPartN 2 = 1` and `QuarticAPAt 1` is Phase 262.  This is `k = -4`, the first
  member of the `i ≡ 2 (mod 4)` family.
* §4: the `a = -1` alternative family `QuarticAPAtNegOne264` (residue `-1` instead of
  `2`), which is the strategic reduction of `research/wave18/RES_QUARTIC.md` §4: the
  admissibility kill only needs `p ≢ 1 (mod ℓ)` for `ℓ ∣ oddPartN i`, and `-1` has
  order `2` in `(ℤ/M)ˣ`, so the corresponding density is the one the tree's PIT
  assets can prove.  Its `M = 1` instance is `quarticAPAtNegOne_one264` (again
  Phase 262), and at `M = 3` the two families coincide
  (`quarticAPAtNegOne_three_iff264`, since `2 ≡ -1 (mod 3)`).

## 2. The exact remaining gap (why `M = 1` does not suffice)

`QuarticAPAt M` is monotone *decreasing* in `M`: the filter at `M` (which contains
`p % M = 2 % M`) is a sub-finset of the filter at any divisor of `M`, so divergence
at a **larger** modulus transfers to the divisor, never the other way.  `M = 1` is
therefore the weakest instance, and the application needs every odd modulus
(`oddPartN i` runs over all odd numbers).  Concretely, the residual is

  `∀ M : ℕ, Odd M → QuarticAPAt M`  (equivalently `∀ i, i % 4 = 2 → QuarticAPAt (oddPartN i)`),

and only `M = 1` is currently discharged.  For odd `M > 1` the condition
`p ≡ 2 (mod M)` is a nontrivial ray-class condition in `ℚ(ζ_M)` whose Frobenius
element `2` has large order, so it is not a splitting condition and the tree's
`PrimeIdealTheoremHyp` assets (split-prime densities) do not apply; this is the
Hecke-nonvanishing wall of `RES_QUARTIC.md` §4.  The `a = -1` reformulation of §4
is the documented route around it (its density is not proved here either, beyond
`M = 1`).

Erdős 479 remains **OPEN**: no infinitude of `A k` is claimed, and
`QuarticNonResidueTwoAPDiverges` is *not* proved.
-/

@[expose] public section

open Filter
open Classical
open scoped Topology

namespace ProofGen.Erdos479

/-! ## 1. The exact family: `M = 1` is one instance, not the whole input -/

/-- The only implication from the full named input to the `M = 1` instance (the
family is antitone, so `M = 1` is the weakest member). -/
theorem quarticAPAt_one_of_quarticNonResidueTwoAPDiverges264
    (h : QuarticNonResidueTwoAPDiverges) : QuarticAPAt 1 :=
  h 1 ⟨0, by norm_num⟩

/-- `oddPartN 2 = 1`. -/
theorem oddPartN_two264 : oddPartN 2 = 1 := by
  rw [oddPartN, Nat.Prime.factorization_self Nat.prime_two]
  norm_num

/-- For odd `m`, `oddPartN (2 * m) = m` (the 2-adic valuation of `2 * m` is `1`). -/
theorem oddPartN_two_mul_odd264 {m : ℕ} (hm : Odd m) : oddPartN (2 * m) = m := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have h2m : ¬ 2 ∣ m := by
    intro h
    obtain ⟨c, hc⟩ := h
    obtain ⟨j, hj⟩ := hm
    omega
  have hfac : (2 * m).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd h2m]
  rw [oddPartN, hfac, pow_one]
  omega

/-- For `i ≡ 2 (mod 4)` the 2-adic valuation of `i` is exactly one, so
`oddPartN i = i / 2`. -/
theorem oddPartN_eq_div_two_of_mod_four_two264 {i : ℕ} (hi : i % 4 = 2) :
    oddPartN i = i / 2 := by
  have h2dvd : 2 ∣ i := by omega
  have hodd : Odd (i / 2) := by
    rw [Nat.odd_iff]
    omega
  conv_lhs => rw [← Nat.mul_div_cancel' h2dvd]
  exact oddPartN_two_mul_odd264 hodd

/-- **The exact family.**  The named input is equivalent to its restriction to the
moduli `oddPartN i` (`i ≡ 2 (mod 4)`) that the application actually uses; `M = 1`
corresponds to the single index `i = 2`. -/
theorem quarticNonResidueTwoAPDiverges_iff_forall_oddPartN264 :
    QuarticNonResidueTwoAPDiverges ↔ ∀ i : ℕ, i % 4 = 2 → QuarticAPAt (oddPartN i) := by
  constructor
  · intro h i _
    exact h (oddPartN i) (odd_oddPartN (by omega))
  · intro h M hM
    have hi : (2 * M) % 4 = 2 := by
      obtain ⟨j, hj⟩ := hM
      omega
    have hM' : oddPartN (2 * M) = M := oddPartN_two_mul_odd264 hM
    have := h (2 * M) hi
    rwa [hM'] at this

/-! ## 2. The conditional at `k = -2 ^ i`, `i ≡ 2 (mod 4)`, from the single
modulus `oddPartN i` -/

/-- **Admissible-set reciprocal divergence at `k = -2^i`, `i ≡ 2 (mod 4)`**, from the
quartic density at the *single* modulus `M = oddPartN i` (Phase 259's proof, with the
hypothesis `QuarticNonResidueTwoAPDiverges` weakened to its `M = oddPartN i`
instance). -/
theorem admRecipDivergesFour_neg_two_pow_of_two_mod_four_of_quarticAPAt264 {i : ℕ}
    (hi : i % 4 = 2) (hQ : QuarticAPAt (oddPartN i)) :
    AdmRecipDivergesFour (-((2 : ℤ) ^ i)) := by
  have hi0 : i ≠ 0 := by omega
  unfold AdmRecipDivergesFour
  refine tendsto_sum_filter_of_subset
    (T := {p : ℕ | p.Prime ∧ p % 16 = 1 ∧ p % oddPartN i = 2 % oddPartN i ∧
      (2 : ZMod p) ^ (p / 4) ≠ 1}) ?_ ?_
  · simpa [QuarticAPAt] using hQ
  · intro p hp
    exact admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_modEq hi
      hp.1 hp.2.1 hp.2.2.2 hp.2.2.1

/-- **Main-term divergence at `k = -2^i`, `i ≡ 2 (mod 4)`**, from the quartic density
at `M = oddPartN i` (Phase 257 consumer + the unconditional supply
`PPowHyp219_neg_two_pow`). -/
theorem mainDivergesFour_neg_two_pow_of_two_mod_four_of_quarticAPAt264 {i : ℕ}
    (hi : i % 4 = 2) (hQ : QuarticAPAt (oddPartN i)) :
    MainDivergesFour (-((2 : ℤ) ^ i)) :=
  mainDivergesFour_of_ppowHyp_admRecip257 (PPowHyp219_neg_two_pow (i := i))
    (admRecipDivergesFour_neg_two_pow_of_two_mod_four_of_quarticAPAt264 hi hQ)

/-! ## 3. Unconditional instances: `i = 2` (`k = -4`) -/

/-- The admissible set at `k = -4` has divergent reciprocal sum (unconditional: the
required modulus is `oddPartN 2 = 1`, Phase 262). -/
theorem admRecipDivergesFour_neg_four264 : AdmRecipDivergesFour (-4) := by
  have h := admRecipDivergesFour_neg_two_pow_of_two_mod_four_of_quarticAPAt264
    (i := 2) (by norm_num) (by rw [oddPartN_two264]; exact quarticAPAt_one262)
  have h4 : -((2 : ℤ) ^ 2) = -4 := by norm_num
  rwa [h4] at h

/-- **`MainDivergesFour (-4)`**, unconditional: the first member `i = 2` of the
`i ≡ 2 (mod 4)` family, where the density modulus is `oddPartN 2 = 1`. -/
theorem mainDivergesFour_neg_four264 : MainDivergesFour (-4) := by
  have h := mainDivergesFour_neg_two_pow_of_two_mod_four_of_quarticAPAt264
    (i := 2) (by norm_num) (by rw [oddPartN_two264]; exact quarticAPAt_one262)
  have h4 : -((2 : ℤ) ^ 2) = -4 := by norm_num
  rwa [h4] at h

/-! ## 4. The `a = -1` alternative family (`RES_QUARTIC.md` §4)

The admissibility kill only needs `p ≢ 1 (mod ℓ)` for the odd primes `ℓ ∣ oddPartN i`
(`not_dvd_sub_one_of_modEq_neg_one262`), and `-1` has order two in `(ℤ/M)ˣ`: the
`a = -1` density is the one expressible through split-prime sets of
`ℚ(ζ_{16M})`-type fields.  The family is a *named input* (`Prop`, not an axiom), and
its density is not proved here beyond `M = 1`. -/

/-- Quartic density at one odd modulus `M`, residue `a = -1`: among primes
`p ≡ 1 (mod 16)` at which `2` is not a fourth power and `p ≡ -1 (mod M)`, the
reciprocal sum `∑ 1/p` diverges. -/
def QuarticAPAtNegOne264 (M : ℕ) : Prop :=
  Filter.Tendsto (fun X : ℕ => ∑ p ∈ (Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ p % 16 = 1 ∧ p % M = (M - 1) % M ∧
        (2 : ZMod p) ^ (p / 4) ≠ 1), (1 : ℝ) / p) Filter.atTop Filter.atTop

/-- The `a = -1` family over all odd moduli (named input, not proved). -/
def QuarticNegOneAPDiverges264 : Prop := ∀ M : ℕ, Odd M → QuarticAPAtNegOne264 M

/-- The `M = 1` instance of the `a = -1` family is again Phase 262's
`QuarticAPAt 1` (`p % 1 = (1 - 1) % 1` is `0 = 0`). -/
theorem quarticAPAtNegOne_one264 : QuarticAPAtNegOne264 1 := by
  simpa [QuarticAPAtNegOne264, QuarticAPAt, Nat.mod_one] using quarticAPAt_one262

/-- At `M = 3` the `a = 2` and `a = -1` families coincide (`2 ≡ -1 (mod 3)`). -/
theorem quarticAPAtNegOne_three_iff264 : QuarticAPAtNegOne264 3 ↔ QuarticAPAt 3 := by
  unfold QuarticAPAtNegOne264 QuarticAPAt
  simp only [show (3 - 1) % 3 = 2 % 3 by norm_num]

/-- **Admissible-set reciprocal divergence at `k = -2^i`, `i ≡ 2 (mod 4)`**, from the
`a = -1` density at `M = oddPartN i` (Phase 262's `a = -1` admissibility). -/
theorem admRecipDivergesFour_neg_two_pow_of_two_mod_four_of_negOne264 {i : ℕ}
    (hi : i % 4 = 2) (hQ : QuarticAPAtNegOne264 (oddPartN i)) :
    AdmRecipDivergesFour (-((2 : ℤ) ^ i)) := by
  have hi0 : i ≠ 0 := by omega
  unfold AdmRecipDivergesFour
  refine tendsto_sum_filter_of_subset
    (T := {p : ℕ | p.Prime ∧ p % 16 = 1 ∧
      p % oddPartN i = (oddPartN i - 1) % oddPartN i ∧
      (2 : ZMod p) ^ (p / 4) ≠ 1}) ?_ ?_
  · simpa [QuarticAPAtNegOne264] using hQ
  · intro p hp
    exact admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_modEq_negOne262 hi
      hp.1 hp.2.1 hp.2.2.2 hp.2.2.1

/-- **Main-term divergence at `k = -2^i`, `i ≡ 2 (mod 4)`**, from the `a = -1`
density family. -/
theorem mainDivergesFour_neg_two_pow_of_two_mod_four_of_negOneFamily264
    (h : QuarticNegOneAPDiverges264) {i : ℕ} (hi : i % 4 = 2) :
    MainDivergesFour (-((2 : ℤ) ^ i)) :=
  mainDivergesFour_of_ppowHyp_admRecip257 (PPowHyp219_neg_two_pow (i := i))
    (admRecipDivergesFour_neg_two_pow_of_two_mod_four_of_negOne264 hi
      (h (oddPartN i) (odd_oddPartN (by omega))))

/-! ## 5. `[K2MN 4 48 1 : ℚ] = 32`

Needed for the `M = 3` density of §6 (the split set of `K2MN 4 48 1` is the
`ℚ(ζ₄₈)`-part of the quartic filter).  This is the Phase 263 argument (`n = 16`)
at `n = 48`: `[ℚ(ζ₄₈) : ℚ] = 16`, `√2 ∈ ℚ(ζ₄₈)`, `2^{1/4} ∉ ℚ(ζ₄₈)`
(Phase 72 obstruction at `N = 48`), hence `[K2MN 4 48 1 : ℚ(ζ₄₈)] = 2`. -/

noncomputable section

open Polynomial
open scoped NumberField

theorem lcm_four_fortyEight264 : Nat.lcm 4 48 = 48 := by decide

theorem totient_fortyEight264 : Nat.totient 48 = 16 := by decide

/-- `[Fcyc2 4 48 1 : ℚ] = φ(48) = 16`. -/
theorem finrank_fcyc2_four_fortyEight264 : Module.finrank ℚ (Fcyc2 4 48 1) = 16 := by
  rw [finrank_fcyc2_239 (by norm_num) (by norm_num) 1, lcm_four_fortyEight264,
    totient_fortyEight264]

theorem kC_fortyEight_one264 : kC 48 1 = 1 := by
  unfold kC
  simp

theorem kK_four_fortyEight_one264 : kK 4 48 1 = 1 := by
  apply Subtype.ext
  exact kC_fortyEight_one264

/-- `Fα₂ = Fcyc2⟮2^{1/4}⟯` is the whole of `K2MN 4 48 1`. -/
theorem Falpha2_four_fortyEight_eq_top264 : Falpha2 4 48 1 = ⊤ := by
  have htop : IntermediateField.adjoin (Fcyc2 4 48 1)
      ({twoK 4 48 1, kK 4 48 1} : Set (K2MN 4 48 1)) = ⊤ :=
    adjoin_fcyc2_twoK_kK_eq_top (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  have hle : IntermediateField.adjoin (Fcyc2 4 48 1)
      ({twoK 4 48 1, kK 4 48 1} : Set (K2MN 4 48 1)) ≤ Falpha2 4 48 1 := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    · rw [kK_four_fortyEight_one264]
      exact one_mem _
  rw [htop] at hle
  exact top_le_iff.mp hle

/-- `√2` inside `Fcyc2 4 48 1`, realised as `ζ₄₈⁶ + ζ₄₈⁻⁶` (`ζ₄₈⁶` is a primitive 8th
root of unity, so its square plus inverse square is `-0`). -/
noncomputable def sqTwoF48 : Fcyc2 4 48 1 :=
  ⟨zeta2K 4 48 1 ^ 6 + (zeta2K 4 48 1 ^ 6)⁻¹,
    add_mem (pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 48 1} :
      Set (K2MN 4 48 1)) (Set.mem_singleton _)) 6)
      (inv_mem (pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 48 1} :
        Set (K2MN 4 48 1)) (Set.mem_singleton _)) 6))⟩

theorem zeta2K_four_fortyEight_ne_zero264 : zeta2K 4 48 1 ≠ 0 :=
  (zeta2K_prim (by norm_num) (by norm_num) 1).ne_zero (by norm_num)

/-- `ζ₄₈²⁴ = -1`. -/
theorem zeta2K_four_fortyEight_pow_twentyfour264 : zeta2K 4 48 1 ^ 24 = -1 := by
  have hζ := zeta2K_prim (m := 4) (n := 48) (by norm_num) (by norm_num) (1 : ℤ)
  have hsq : (zeta2K 4 48 1 ^ 24) ^ 2 = 1 := by
    rw [← pow_mul, show 24 * 2 = 48 by norm_num]
    exact hζ.pow_eq_one
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  · exact h

/-- `ζ₄₈¹² + ζ₄₈⁻¹² = 0`. -/
theorem zeta2K_four_fortyEight_pow_twelve_add_inv264 :
    zeta2K 4 48 1 ^ 12 + (zeta2K 4 48 1 ^ 12)⁻¹ = 0 := by
  have h12ne : zeta2K 4 48 1 ^ 12 ≠ 0 := pow_ne_zero 12 zeta2K_four_fortyEight_ne_zero264
  have hmul : (zeta2K 4 48 1 ^ 12 + (zeta2K 4 48 1 ^ 12)⁻¹) * zeta2K 4 48 1 ^ 12 = 0 := by
    calc (zeta2K 4 48 1 ^ 12 + (zeta2K 4 48 1 ^ 12)⁻¹) * zeta2K 4 48 1 ^ 12
        = zeta2K 4 48 1 ^ 12 * zeta2K 4 48 1 ^ 12 +
            (zeta2K 4 48 1 ^ 12)⁻¹ * zeta2K 4 48 1 ^ 12 := by ring
      _ = zeta2K 4 48 1 ^ 24 + 1 := by
            rw [show zeta2K 4 48 1 ^ 12 * zeta2K 4 48 1 ^ 12 =
              zeta2K 4 48 1 ^ 24 by ring, inv_mul_cancel₀ h12ne]
      _ = 0 := by rw [zeta2K_four_fortyEight_pow_twentyfour264]; ring
  exact (mul_eq_zero.mp hmul).resolve_right h12ne

theorem sqTwoF48_sq264 : sqTwoF48 ^ 2 = 2 := by
  apply Subtype.ext
  show (zeta2K 4 48 1 ^ 6 + (zeta2K 4 48 1 ^ 6)⁻¹) ^ 2 =
    ((2 : Fcyc2 4 48 1) : K2MN 4 48 1)
  have h2 : ((2 : Fcyc2 4 48 1) : K2MN 4 48 1) = 2 := rfl
  rw [h2]
  have hmain : (zeta2K 4 48 1 ^ 6 + (zeta2K 4 48 1 ^ 6)⁻¹) ^ 2 =
      zeta2K 4 48 1 ^ 12 + (zeta2K 4 48 1 ^ 12)⁻¹ + 2 := by
    have hζ0 : zeta2K 4 48 1 ≠ 0 := zeta2K_four_fortyEight_ne_zero264
    field_simp
    ring
  rw [hmain, zeta2K_four_fortyEight_pow_twelve_add_inv264]
  norm_num

theorem sqTwoF48_pow_four264 : sqTwoF48 ^ 4 = (2 : Fcyc2 4 48 1) ^ 2 := by
  rw [show sqTwoF48 ^ 4 = (sqTwoF48 ^ 2) ^ 2 by ring, sqTwoF48_sq264]

/-- Upper bound on `[Fα₂ : Fcyc2]` at `n = 48` via Lemma D1: `(√2)^4 = 2^2`. -/
theorem finrank_falpha2_four_fortyEight_le_two264 :
    Module.finrank (Fcyc2 4 48 1) (Falpha2 4 48 1) ≤ 2 := by
  have hζ48 : IsPrimitiveRoot (zeta2K 4 48 1) 48 :=
    zeta2K_prim (by norm_num) (by norm_num) 1
  have hmem12 : zeta2K 4 48 1 ^ 12 ∈ Fcyc2 4 48 1 :=
    pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 48 1} : Set (K2MN 4 48 1))
      (Set.mem_singleton _)) 12
  have hη : IsPrimitiveRoot (⟨zeta2K 4 48 1 ^ 12, hmem12⟩ : Fcyc2 4 48 1) 4 := by
    have h4 : IsPrimitiveRoot (zeta2K 4 48 1 ^ 12) 4 :=
      hζ48.pow (by norm_num : 0 < 48) (by norm_num : 48 = 4 * 12)
    refine ⟨?_, ?_⟩
    · apply Subtype.ext
      simpa using h4.pow_eq_one
    · intro j hj
      apply h4.dvd_of_pow_eq_one
      have h := congrArg Subtype.val hj
      simpa using h
  have hαint : IsIntegral (Fcyc2 4 48 1) (twoK 4 48 1) :=
    (isIntegral_twoK_int (m := 4) (n := 48) (by norm_num) 1).tower_top
  have hαN : (twoK 4 48 1) ^ 4 =
      algebraMap (Fcyc2 4 48 1) (K2MN 4 48 1) (2 : Fcyc2 4 48 1) := by
    rw [twoK_pow (m := 4) (by norm_num)]
    exact (map_ofNat (algebraMap (Fcyc2 4 48 1) (K2MN 4 48 1)) 2).symm
  have hdeg := finrank_adjoin_radical (F := Fcyc2 4 48 1) (E := K2MN 4 48 1)
    hαint hαN (by norm_num) (by norm_num : (2 : Fcyc2 4 48 1) ≠ 0)
    ⟨zeta2K 4 48 1 ^ 12, hmem12⟩ hη
  show Module.finrank (Fcyc2 4 48 1) (Falpha2 4 48 1) ≤ 2
  rw [show Falpha2 4 48 1 =
      IntermediateField.adjoin (Fcyc2 4 48 1) {twoK 4 48 1} from rfl, hdeg]
  exact Nat.sInf_le ⟨by norm_num, sqTwoF48, sqTwoF48_pow_four264⟩

/-- `2` is not a fourth power in `Fcyc2 4 48 1 = ℚ(ζ₄₈)` (Phase 72 obstruction at
`N = 48`). -/
theorem not_exists_pow_four_two_fcyc2_fortyEight264 :
    ¬ ∃ x : Fcyc2 4 48 1, x ^ 4 = algebraMap ℚ (Fcyc2 4 48 1) (2 : ℚ) := by
  rintro ⟨x, hx⟩
  have hxC : ((x : K2MN 4 48 1) : ℂ) ∈ cycloAdj (zeta2C 48) := by
    have h := coe_mem_cycloAdj_zeta2C_of_mem_fcyc2 x.2
    rwa [lcm_four_fortyEight264] at h
  have hx4 : (((x : K2MN 4 48 1) : ℂ)) ^ 4 = (2 : ℂ) := by
    have h := congrArg (fun w : Fcyc2 4 48 1 => (((w : K2MN 4 48 1) : ℂ))) hx
    rw [map_ofNat (algebraMap ℚ (Fcyc2 4 48 1))] at h
    rw [IntermediateField.coe_pow, IntermediateField.coe_pow] at h
    refine h.trans ?_
    exact map_ofNat ((algebraMap (K2MN 4 48 1) ℂ).comp
      (algebraMap (Fcyc2 4 48 1) (K2MN 4 48 1))) 2
  exact false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one (N := 48) (by norm_num)
    (zeta2C_prim (by norm_num)) (k := 2) (by norm_num) hxC hx4
    (by rw [sqfInt_two]; norm_num) (by rw [sqfInt_two]; norm_num)

/-- Lower bound: `[Fα₂ : Fcyc2] ≠ 1` at `n = 48`. -/
theorem finrank_falpha2_four_fortyEight_ne_one264 :
    Module.finrank (Fcyc2 4 48 1) (Falpha2 4 48 1) ≠ 1 := by
  intro h1
  have hbot : Falpha2 4 48 1 = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
  have hmem : (twoFa 4 48 1 : K2MN 4 48 1) ∈
      (⊥ : IntermediateField (Fcyc2 4 48 1) (K2MN 4 48 1)) := by
    rw [← hbot]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  refine not_exists_pow_four_two_fcyc2_fortyEight264 ⟨c, ?_⟩
  have hcval : ((c : K2MN 4 48 1)) = twoK 4 48 1 := by
    simpa [twoFa] using hc
  apply Subtype.ext
  show (c : K2MN 4 48 1) ^ 4 = ((2 : K2MN 4 48 1))
  rw [hcval, twoK_pow (m := 4) (by norm_num)]

/-- `[Fα₂ : Fcyc2] = 2` at `n = 48`. -/
theorem finrank_falpha2_four_fortyEight264 :
    Module.finrank (Fcyc2 4 48 1) (Falpha2 4 48 1) = 2 := by
  have hle := finrank_falpha2_four_fortyEight_le_two264
  have hne := finrank_falpha2_four_fortyEight_ne_one264
  haveI : FiniteDimensional (Fcyc2 4 48 1) (Falpha2 4 48 1) :=
    IntermediateField.adjoin.finiteDimensional (K := Fcyc2 4 48 1) (L := K2MN 4 48 1)
      (x := twoK 4 48 1) ((isIntegral_twoK_int (m := 4) (n := 48) (by norm_num) 1).tower_top)
  have hpos : 0 < Module.finrank (Fcyc2 4 48 1) (Falpha2 4 48 1) := by
    have h1 : Module.finrank (Fcyc2 4 48 1)
        (⊥ : IntermediateField (Fcyc2 4 48 1) (K2MN 4 48 1)) ≤
        Module.finrank (Fcyc2 4 48 1) (Falpha2 4 48 1) :=
      IntermediateField.finrank_le_of_le_right (E := Falpha2 4 48 1) (F := ⊥) bot_le
    rwa [IntermediateField.finrank_bot] at h1
  omega

/-- **`[K2MN 4 48 1 : ℚ] = [ℚ(ζ₄₈) : ℚ] · [K2MN : ℚ(ζ₄₈)] = 16 · 2 = 32`.** -/
theorem finrank_K2MN_four_fortyEight264 : Module.finrank ℚ (K2MN 4 48 1) = 32 := by
  haveI : IsScalarTower ℚ (Fcyc2 4 48 1) (K2MN 4 48 1) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hmul : Module.finrank ℚ (Fcyc2 4 48 1) *
      Module.finrank (Fcyc2 4 48 1) (K2MN 4 48 1) =
      Module.finrank ℚ (K2MN 4 48 1) :=
    Module.finrank_mul_finrank ℚ (Fcyc2 4 48 1) (K2MN 4 48 1)
  have hstep : Module.finrank (Fcyc2 4 48 1) (K2MN 4 48 1) = 2 := by
    rw [← IntermediateField.finrank_top', ← Falpha2_four_fortyEight_eq_top264]
    exact finrank_falpha2_four_fortyEight264
  rw [finrank_fcyc2_four_fortyEight264, hstep] at hmul
  norm_num at hmul
  exact hmul.symm

end

/-! ## 6. The `M = 3` instance: `QuarticAPAt 3`

At `M = 3` the residue `2` is `-1`, so `QuarticAPAt 3` is the `a = -1` instance and
its prime set can be written through split sets only:
`{p : p ≡ 1 (16), p ≡ 2 (3), 2^{p/4} ≠ 1} = {p ≡ 1 (16)} ∖ ({p ≡ 1 (48)} ∪ {p ≡ 1 (16), 2^{p/4} = 1})`,
and `{p ≡ 1 (48)} ∩ {p ≡ 1 (16), 2^{p/4} = 1} = {p ≡ 1 (48), 2^{p/4} = 1}`, i.e. the split sets of
`ℚ(ζ₁₆)`, `ℚ(ζ₄₈)`, `K2MN 4 16 1` and `K2MN 4 48 1`, of degrees `8, 16, 16, 32`.  The θ-density is
`1/8 - 1/16 - 1/16 + 1/32 = 1/32`, which matches the exact Chebotarev density
`1/(2φ(48))` of the named set. -/

/-! ### 6.1 Split characterizations at `ℚ(ζ₄₈)` and `K2MN 4 48 1` -/

/-- `[Fcyc2 1 48 1 : ℚ] = φ(48) = 16`. -/
theorem finrank_fcyc2_one_fortyEight264 : Module.finrank ℚ (Fcyc2 1 48 1) = 16 := by
  rw [finrank_fcyc2_239 (by norm_num) (by norm_num) 1, Nat.lcm_one_left, totient_fortyEight264]

/-- From `p % m = 1` (and `p > 0`, `m > 0`) deduce `m ∣ p - 1`. -/
theorem dvd_sub_one_of_mod_eq264 {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (h : p % m = 1) :
    m ∣ p - 1 := by
  have hdecomp : p = m * (p / m) + 1 := by
    rw [← h]
    exact (Nat.div_add_mod p m).symm
  exact ⟨p / m, by omega⟩

/-- From `48 ∣ p - 1` deduce `p % 48 = 1`. -/
theorem mod_fortyEight_eq_one_of_dvd264 {p : ℕ} (hp : p.Prime) (h : 48 ∣ p - 1) :
    p % 48 = 1 := by
  obtain ⟨q, hq⟩ := h
  have hp1 : 1 ≤ p := hp.one_le
  have hpeq : p = 48 * q + 1 := by omega
  rw [hpeq, Nat.mul_add_mod]

/-- **Cyclotomic split characterisation at `ℚ(ζ₄₈)`:** for a prime `p ∤ 48`,
`p` splits completely in `Fcyc2 1 48 1 = ℚ(ζ₄₈)` iff `p ≡ 1 (mod 48)`. -/
theorem splitCompletely_fcyc_one_fortyEight264 {p : ℕ} (hp : p.Prime) (hpl : ¬ p ∣ 48) :
    splitCompletely (Fcyc2 1 48 1) p ↔ 48 ∣ p - 1 := by
  haveI : NumberField (Fcyc2 1 48 1) := numberField_fcyc2 (by norm_num) (by norm_num) 1
  have hpl' : ¬ p ∣ Nat.lcm 1 48 := by rwa [Nat.lcm_one_left]
  have key := forall_ramificationInertia_fcyc2_iff (m := 1) (n := 48) (k := 1)
    (by norm_num) (by norm_num) hp hpl'
  constructor
  · rintro ⟨-, hall⟩
    exact key.mp fun 𝔓 h𝔓 hlie =>
      hall 𝔓 h𝔓 ((mem_liesOver_span_iff (Fcyc2 1 48 1) hp h𝔓).mp hlie)
  · intro h
    exact ⟨hp, fun 𝔓 h𝔓 hmem =>
      key.mpr h 𝔓 h𝔓 ((mem_liesOver_span_iff (Fcyc2 1 48 1) hp h𝔓).mpr hmem)⟩

/-- Membership in the split set of `ℚ(ζ₄₈)`, arithmetically. -/
theorem mem_splitPrimesLe_fcyc_one_fortyEight264 {p X : ℕ} (hp : p.Prime) (hpl : ¬ p ∣ 48) :
    p ∈ splitPrimesLe (Fcyc2 1 48 1) X ↔ p ≤ X ∧ 48 ∣ p - 1 := by
  rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨-, hX⟩, -, hs⟩
    exact ⟨hX, (splitCompletely_fcyc_one_fortyEight264 hp hpl).mp hs⟩
  · rintro ⟨hX, h48⟩
    exact ⟨⟨hp.pos, hX⟩, hp, (splitCompletely_fcyc_one_fortyEight264 hp hpl).mpr h48⟩

/-- **Finite exception set for `K2MN 4 48 1`:** for every prime `p` outside `E`
(and `2 ∈ E`), `p` splits completely in `ℚ(ζ₄₈, 2^{1/4})` iff `p ≡ 1 (mod 48)`
and `2` is a fourth power mod `p`. -/
theorem exists_exception_set_K2MN_four_fortyEight264 :
    ∃ E : Finset ℕ, 2 ∈ E ∧ ∀ {p : ℕ}, p.Prime → p ∉ E →
      (splitCompletely (K2MN 4 48 1) p ↔ p % 48 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1) := by
  haveI : NumberField (K2MN 4 48 1) :=
    numberField_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  haveI : NumberField (Fcyc2 4 48 1) := numberField_fcyc2 (by norm_num) (by norm_num) 1
  haveI : NumberField (Falpha2 4 48 1) :=
    numberField_falpha2 (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  obtain ⟨dα, dβ, hdα0, hdβ0, hiff⟩ :=
    splitCompletely_K2MN_iff_level240 (m := 4) (n := 48) (k := 1)
      (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  refine ⟨(2 * Nat.lcm 4 48).primeFactors ∪ (1 : ℤ).natAbs.primeFactors ∪
    (Algebra.norm ℤ dα).natAbs.primeFactors ∪ (Algebra.norm ℤ dβ).natAbs.primeFactors ∪
    (NumberField.discr (K2MN 4 48 1)).natAbs.primeFactors, ?_, ?_⟩
  · simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 _, by norm_num⟩))))
  · intro p hp hpE
    simp only [Finset.mem_union, not_or] at hpE
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hpE
    have hlcm : (2 * Nat.lcm 4 48) ≠ 0 := by norm_num
    have hkabs : (1 : ℤ).natAbs ≠ 0 := by norm_num
    have hα0 : (Algebra.norm ℤ dα).natAbs ≠ 0 := fun h =>
      algebraNorm_ringOfIntegers_ne_zero_240 hdα0 (Int.natAbs_eq_zero.mp h)
    have hβ0 : (Algebra.norm ℤ dβ).natAbs ≠ 0 := fun h =>
      algebraNorm_ringOfIntegers_ne_zero_240 hdβ0 (Int.natAbs_eq_zero.mp h)
    have hdisc0 : (NumberField.discr (K2MN 4 48 1)).natAbs ≠ 0 := fun h =>
      NumberField.discr_ne_zero (K2MN 4 48 1) (Int.natAbs_eq_zero.mp h)
    have hsp := hiff hp
      (fun hd => h1 (Nat.mem_primeFactors.mpr ⟨hp, hd, hlcm⟩))
      (fun hd => h2 (Nat.mem_primeFactors.mpr ⟨hp, hd, hkabs⟩))
      (fun hd => h3 (Nat.mem_primeFactors.mpr ⟨hp, hd, hα0⟩))
      (fun hd => h4 (Nat.mem_primeFactors.mpr ⟨hp, hd, hβ0⟩))
      (fun hd => h5 (Nat.mem_primeFactors.mpr
        ⟨hp, by simpa using Int.natAbs_dvd_natAbs.mpr hd, hdisc0⟩))
    rw [hsp]
    unfold levelPred2
    constructor
    · rintro ⟨-, -, h48, h2, -⟩
      refine ⟨mod_fortyEight_eq_one_of_dvd264 hp h48, ?_⟩
      rw [div_four_eq_of_mod_sixteen (mod_sixteen_eq_one_of_dvd hp
        (dvd_trans (by norm_num : 16 ∣ 48) h48))]
      exact h2
    · rintro ⟨h48mod, h2⟩
      have hdvd : 48 ∣ p - 1 := dvd_sub_one_of_mod_eq264 (by norm_num) hp.pos h48mod
      refine ⟨hp, dvd_trans (by norm_num : 4 ∣ 48) hdvd, hdvd, ?_, by simp⟩
      rw [div_four_eq_of_mod_sixteen (mod_sixteen_eq_one_of_dvd hp
        (dvd_trans (by norm_num : 16 ∣ 48) hdvd))] at h2
      exact h2

/-! ### 6.2 θ-density limits of the four split sets -/

theorem theta_fcyc_one_sixteen264 :
    Tendsto (fun X : ℕ => thetaSplitK (Fcyc2 1 16 1) X / (X : ℝ)) atTop (𝓝 (1 / 8)) := by
  haveI : NumberField (Fcyc2 1 16 1) := numberField_fcyc2 (by norm_num) (by norm_num) 1
  haveI : IsCyclotomicExtension {16} ℚ (Fcyc2 1 16 1) :=
    isCyclotomicExtension_fcyc2 (m := 1) (n := 16) (by norm_num) (by norm_num) 1
  haveI : IsGalois ℚ (Fcyc2 1 16 1) :=
    IsCyclotomicExtension.isGalois {16} ℚ (Fcyc2 1 16 1)
  have h := thetaSplit_div_tendsto_of_PIT (Fcyc2 1 16 1)
    (primeIdealTheoremHyp_all220 (Fcyc2 1 16 1))
  rwa [finrank_fcyc2_one_sixteen] at h

theorem theta_fcyc_one_fortyEight264 :
    Tendsto (fun X : ℕ => thetaSplitK (Fcyc2 1 48 1) X / (X : ℝ)) atTop (𝓝 (1 / 16)) := by
  haveI : NumberField (Fcyc2 1 48 1) := numberField_fcyc2 (by norm_num) (by norm_num) 1
  haveI : IsCyclotomicExtension {48} ℚ (Fcyc2 1 48 1) :=
    isCyclotomicExtension_fcyc2 (m := 1) (n := 48) (by norm_num) (by norm_num) 1
  haveI : IsGalois ℚ (Fcyc2 1 48 1) :=
    IsCyclotomicExtension.isGalois {48} ℚ (Fcyc2 1 48 1)
  have h := thetaSplit_div_tendsto_of_PIT (Fcyc2 1 48 1)
    (primeIdealTheoremHyp_all220 (Fcyc2 1 48 1))
  rwa [finrank_fcyc2_one_fortyEight264] at h

theorem theta_K2MN_four_sixteen264 :
    Tendsto (fun X : ℕ => thetaSplitK (K2MN 4 16 1) X / (X : ℝ)) atTop (𝓝 (1 / 16)) := by
  haveI : NumberField (K2MN 4 16 1) :=
    numberField_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  haveI : IsGalois ℚ (K2MN 4 16 1) :=
    isGalois_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  have h := thetaSplit_div_tendsto_of_PIT (K2MN 4 16 1)
    (primeIdealTheoremHyp_K2MN_of_idealCounting (by norm_num) (by norm_num)
      (by norm_num : (1 : ℤ) ≠ 0))
  rwa [finrank_K2MN_four_sixteen] at h

theorem theta_K2MN_four_fortyEight264 :
    Tendsto (fun X : ℕ => thetaSplitK (K2MN 4 48 1) X / (X : ℝ)) atTop (𝓝 (1 / 32)) := by
  haveI : NumberField (K2MN 4 48 1) :=
    numberField_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  haveI : IsGalois ℚ (K2MN 4 48 1) :=
    isGalois_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  have h := thetaSplit_div_tendsto_of_PIT (K2MN 4 48 1)
    (primeIdealTheoremHyp_K2MN_of_idealCounting (by norm_num) (by norm_num)
      (by norm_num : (1 : ℤ) ≠ 0))
  rwa [finrank_K2MN_four_fortyEight264] at h

/-! ### 6.3 The prime set, and θ-bookkeeping against the four split counts -/

/-- The prime set of `QuarticAPAt 3`. -/
noncomputable def quarticSetThree264 (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ p % 16 = 1 ∧ p % 3 = 2 % 3 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1)

theorem mem_quarticSetThree264 {p X : ℕ} :
    p ∈ quarticSetThree264 X ↔
      p ≤ X ∧ p.Prime ∧ p % 16 = 1 ∧ p % 3 = 2 % 3 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1 := by
  rw [quarticSetThree264, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem quarticSetThree264_mono {X Y : ℕ} (hXY : X ≤ Y) :
    quarticSetThree264 X ⊆ quarticSetThree264 Y := by
  intro p hp
  rw [mem_quarticSetThree264] at hp ⊢
  exact ⟨le_trans hp.1 hXY, hp.2⟩

/-- Primes `p ≤ X` with `p ≡ 1 (mod 16)`. -/
noncomputable def a1Set264 (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % 16 = 1)

/-- Primes `p ≤ X` with `p ≡ 1 (mod 48)`. -/
noncomputable def a48Set264 (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % 48 = 1)

/-- Primes `p ≤ X` with `p ≡ 1 (mod 16)` and `2` a fourth power mod `p`. -/
noncomputable def b16Set264 (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ p % 16 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1)

/-- Primes `p ≤ X` with `p ≡ 1 (mod 48)` and `2` a fourth power mod `p`. -/
noncomputable def b48Set264 (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ p % 48 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1)

theorem mem_a1Set264 {p X : ℕ} :
    p ∈ a1Set264 X ↔ p ≤ X ∧ p.Prime ∧ p % 16 = 1 := by
  rw [a1Set264, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem mem_a48Set264 {p X : ℕ} :
    p ∈ a48Set264 X ↔ p ≤ X ∧ p.Prime ∧ p % 48 = 1 := by
  rw [a48Set264, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem mem_b16Set264 {p X : ℕ} :
    p ∈ b16Set264 X ↔ p ≤ X ∧ p.Prime ∧ p % 16 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1 := by
  rw [b16Set264, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem mem_b48Set264 {p X : ℕ} :
    p ∈ b48Set264 X ↔ p ≤ X ∧ p.Prime ∧ p % 48 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1 := by
  rw [b48Set264, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem mod_sixteen_of_mod_fortyEight264 {p : ℕ} (h : p % 48 = 1) : p % 16 = 1 := by
  rw [← Nat.mod_mod_of_dvd p (by norm_num : 16 ∣ 48), h]

/-- Membership in the split set of `K2MN 4 48 1`, arithmetically, outside `E`. -/
theorem mem_splitPrimesLe_K2MN_four_fortyEight264 {E : Finset ℕ}
    (hE : ∀ {p : ℕ}, p.Prime → p ∉ E →
      (splitCompletely (K2MN 4 48 1) p ↔ p % 48 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1))
    {p X : ℕ} (hp : p.Prime) (hpE : p ∉ E) :
    p ∈ splitPrimesLe (K2MN 4 48 1) X ↔
      p ≤ X ∧ p % 48 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1 := by
  rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨-, hX⟩, -, hs⟩
    exact ⟨hX, (hE hp hpE).mp hs⟩
  · rintro ⟨hX, h48, h2⟩
    exact ⟨⟨hp.pos, hX⟩, hp, (hE hp hpE).mpr ⟨h48, h2⟩⟩

/-- **Exact arithmetic identity:** the quartic set at `M = 3` is
`{p ≡ 1 (16)}` minus `{p ≡ 1 (48)}` and `{p ≡ 1 (16), 2^{p/4} = 1}`. -/
theorem quarticSetThree264_eq264 (X : ℕ) :
    quarticSetThree264 X = a1Set264 X \ (a48Set264 X ∪ b16Set264 X) := by
  ext p
  rw [mem_quarticSetThree264, Finset.mem_sdiff, Finset.mem_union, mem_a1Set264,
    mem_a48Set264, mem_b16Set264, not_or]
  constructor
  · rintro ⟨hX, hp, h16, h3, hq⟩
    refine ⟨⟨hX, hp, h16⟩, ?_, ?_⟩
    · rintro ⟨-, -, h48⟩
      have h31 : p % 3 = 1 := by
        rw [← Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 48), h48]
      omega
    · exact fun hc => hq hc.2.2.2
  · rintro ⟨⟨hX, hp, h16⟩, hna, hnb⟩
    refine ⟨hX, hp, h16, ?_, ?_⟩
    · -- `p % 3 = 2`: exclude `0` (then `p = 3`) and `1` (then `p ≡ 1 (mod 48)`)
      have h3lt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hnot0 : p % 3 ≠ 0 := by
        intro h0
        have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have hp3 : p = 3 := (hp.dvd_iff_eq (by norm_num : (3 : ℕ) ≠ 1)).mp h3dvd
        omega
      have hnot1 : p % 3 ≠ 1 := by
        intro h1
        apply hna
        refine ⟨hX, hp, ?_⟩
        have hm3 : p ≡ 1 [MOD 3] := by
          show p % 3 = 1 % 3
          rw [h1]
        have hm16 : p ≡ 1 [MOD 16] := by
          show p % 16 = 1 % 16
          rw [h16]
        have hm48 : p ≡ 1 [MOD 48] :=
          (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 3 16)).mp
            ⟨hm3, hm16⟩
        have hdvd : 48 ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).mp hm48.symm
        exact mod_fortyEight_eq_one_of_dvd264 hp hdvd
      omega
    · exact fun hb => hnb ⟨hX, hp, h16, hb⟩

/-- **Exact arithmetic identity:** `{p ≡ 1 (48)} ∩ {p ≡ 1 (16), 2^{p/4} = 1}
= {p ≡ 1 (48), 2^{p/4} = 1}`. -/
theorem a48Set264_inter_b16Set264 (X : ℕ) :
    a48Set264 X ∩ b16Set264 X = b48Set264 X := by
  ext p
  rw [Finset.mem_inter, mem_a48Set264, mem_b16Set264, mem_b48Set264]
  constructor
  · rintro ⟨⟨hX, hp, h48⟩, -, -, -, hb⟩
    exact ⟨hX, hp, h48, hb⟩
  · rintro ⟨hX, hp, h48, hb⟩
    exact ⟨⟨hX, hp, h48⟩, hX, hp, mod_sixteen_of_mod_fortyEight264 h48, hb⟩

/-- The exact sum identity for the `M = 3` quartic set. -/
theorem sum_quarticSetThree264 (X : ℕ) :
    ∑ p ∈ quarticSetThree264 X, Real.log p =
      ∑ p ∈ a1Set264 X, Real.log p - ∑ p ∈ a48Set264 X, Real.log p
        - ∑ p ∈ b16Set264 X, Real.log p + ∑ p ∈ b48Set264 X, Real.log p := by
  rw [quarticSetThree264_eq264]
  have hsub : a48Set264 X ∪ b16Set264 X ⊆ a1Set264 X := by
    intro p hp
    rw [Finset.mem_union] at hp
    rw [mem_a1Set264]
    rcases hp with hp | hp
    · rw [mem_a48Set264] at hp
      exact ⟨hp.1, hp.2.1, mod_sixteen_of_mod_fortyEight264 hp.2.2⟩
    · rw [mem_b16Set264] at hp
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hunion : ∑ p ∈ a48Set264 X ∪ b16Set264 X, Real.log p =
      ∑ p ∈ a48Set264 X, Real.log p + ∑ p ∈ b16Set264 X, Real.log p
        - ∑ p ∈ b48Set264 X, Real.log p := by
    have hdisj : Disjoint (b16Set264 X) (a48Set264 X \ b16Set264 X) := Finset.disjoint_sdiff
    have h1 := Finset.sum_union (f := fun p : ℕ => Real.log p) hdisj
    have hun : b16Set264 X ∪ (a48Set264 X \ b16Set264 X) = a48Set264 X ∪ b16Set264 X := by
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [hun] at h1
    have h2 := Finset.sum_inter_add_sum_sdiff (a48Set264 X) (b16Set264 X)
      (fun p : ℕ => Real.log p)
    rw [a48Set264_inter_b16Set264] at h2
    linarith
  have hsdiff := Finset.sum_sdiff (f := fun p : ℕ => Real.log p) hsub
  linarith

/-- The four-sum absolute-value triangle bound. -/
theorem abs_four_sub_four_le264 {x1 x2 x3 x4 y1 y2 y3 y4 C : ℝ}
    (h1 : |x1 - y1| ≤ C) (h2 : |x2 - y2| ≤ C) (h3 : |x3 - y3| ≤ C)
    (h4 : |x4 - y4| ≤ C) :
    |x1 - x2 - x3 + x4 - (y1 - y2 - y3 + y4)| ≤ 4 * C := by
  have hdecomp : x1 - x2 - x3 + x4 - (y1 - y2 - y3 + y4)
      = ((x1 - y1) - (x2 - y2)) - ((x3 - y3) - (x4 - y4)) := by ring
  rw [hdecomp]
  calc |((x1 - y1) - (x2 - y2)) - ((x3 - y3) - (x4 - y4))|
      ≤ |(x1 - y1) - (x2 - y2)| + |(x3 - y3) - (x4 - y4)| := abs_sub _ _
    _ ≤ (|x1 - y1| + |x2 - y2|) + (|x3 - y3| + |x4 - y4|) :=
        add_le_add (abs_sub _ _) (abs_sub _ _)
    _ ≤ (C + C) + (C + C) := by gcongr
    _ = 4 * C := by ring

/-- Sums over two finsets that agree outside `E` differ by at most the `E`-sum. -/
theorem abs_sum_sub_le_of_eq_sdiff264 {s t E : Finset ℕ} (h : s \ E = t \ E) :
    |∑ p ∈ s, Real.log p - ∑ p ∈ t, Real.log p| ≤ ∑ p ∈ E, Real.log p := by
  have hsplit : ∀ {Y : Finset ℕ}, ∑ p ∈ Y, Real.log p =
      ∑ p ∈ Y \ E, Real.log p + ∑ p ∈ Y ∩ E, Real.log p := by
    intro Y
    have h' := Finset.sum_sdiff (f := fun p : ℕ => Real.log p) (s₁ := Y ∩ E) (s₂ := Y)
      Finset.inter_subset_left
    rw [Finset.sdiff_inter_self_left] at h'
    linarith
  have hcap : ∀ {Y : Finset ℕ}, ∑ p ∈ Y ∩ E, Real.log p ≤ ∑ p ∈ E, Real.log p :=
    fun {Y} => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun p _ _ => Real.log_natCast_nonneg p
  have hcap0 : ∀ {Y : Finset ℕ}, 0 ≤ ∑ p ∈ Y ∩ E, Real.log p :=
    fun {Y} => Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hE0 : 0 ≤ ∑ p ∈ E, Real.log p :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hs := hsplit (Y := s)
  have ht := hsplit (Y := t)
  rw [h] at hs
  rw [abs_le]
  constructor <;>
    linarith [hs, ht, hcap (Y := s), hcap (Y := t), hcap0 (Y := s), hcap0 (Y := t)]

/-- **θ-bookkeeping at `M = 3`.** The log-weighted count of `quarticSetThree264`
differs from `θ_{ℚ(ζ₁₆)} − θ_{ℚ(ζ₄₈)} − θ_{K2MN 4 16 1} + θ_{K2MN 4 48 1}` by a
constant. -/
theorem theta_bookkeeping264 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      |(∑ p ∈ quarticSetThree264 X, Real.log p) -
        (thetaSplitK (Fcyc2 1 16 1) X - thetaSplitK (Fcyc2 1 48 1) X -
          thetaSplitK (K2MN 4 16 1) X + thetaSplitK (K2MN 4 48 1) X)| ≤ C := by
  obtain ⟨E16, h2E16, hE16⟩ := exists_exception_set_K2MN_four_sixteen
  obtain ⟨E48, h2E48, hE48⟩ := exists_exception_set_K2MN_four_fortyEight264
  refine ⟨4 * ∑ p ∈ E16 ∪ E48 ∪ {2, 3}, Real.log p, ?_, ?_⟩
  · have h := Finset.sum_nonneg (s := E16 ∪ E48 ∪ {2, 3})
      (f := fun p : ℕ => Real.log p) fun p _ => Real.log_natCast_nonneg p
    linarith
  · intro X
    set E : Finset ℕ := E16 ∪ E48 ∪ {2, 3} with hE
    have hsub16 : E16 ⊆ E := by
      rw [hE]
      exact Finset.subset_union_left.trans Finset.subset_union_left
    have hsub48 : E48 ⊆ E := by
      rw [hE]
      exact Finset.subset_union_right.trans Finset.subset_union_left
    have h2E : 2 ∈ E := by rw [hE]; simp
    have h3E : 3 ∈ E := by rw [hE]; simp
    -- Auxiliary arithmetic sets agree with the split sets outside `E`.
    have hA1 : a1Set264 X \ E = splitPrimesLe (Fcyc2 1 16 1) X \ E := by
      ext p
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hp, hpE⟩
        rw [mem_a1Set264] at hp
        obtain ⟨hX, hpp, h16⟩ := hp
        have hp2 : p ≠ 2 := by rintro rfl; exact hpE h2E
        exact ⟨(mem_splitPrimesLe_fcyc_one_sixteen hpp hp2).mpr
          ⟨hX, dvd_sub_one_of_mod_sixteen hpp.pos h16⟩, hpE⟩
      · rintro ⟨hp, hpE⟩
        rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
        obtain ⟨⟨-, hX⟩, hpp, hs⟩ := hp
        have hp2 : p ≠ 2 := by rintro rfl; exact hpE h2E
        have h16 : 16 ∣ p - 1 := (splitCompletely_fcyc_one_sixteen_iff hpp hp2).mp hs
        exact ⟨mem_a1Set264.mpr ⟨hX, hpp, mod_sixteen_eq_one_of_dvd hpp h16⟩, hpE⟩
    have hA48 : a48Set264 X \ E = splitPrimesLe (Fcyc2 1 48 1) X \ E := by
      ext p
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hp, hpE⟩
        rw [mem_a48Set264] at hp
        obtain ⟨hX, hpp, h48⟩ := hp
        have hpl : ¬ p ∣ 48 := by
          intro hd
          rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num] at hd
          rcases hpp.dvd_mul.mp hd with h | h
          · have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow h
            have hle := Nat.le_of_dvd (by norm_num) h2
            have := hpp.two_le
            have hp2 : p ≠ 2 := by rintro rfl; exact hpE h2E
            omega
          · have hle := Nat.le_of_dvd (by norm_num) h
            have := hpp.two_le
            have hp2 : p ≠ 2 := by rintro rfl; exact hpE h2E
            have hp3 : p ≠ 3 := by rintro rfl; exact hpE h3E
            omega
        exact ⟨(mem_splitPrimesLe_fcyc_one_fortyEight264 hpp hpl).mpr
          ⟨hX, dvd_sub_one_of_mod_eq264 (by norm_num) hpp.pos h48⟩, hpE⟩
      · rintro ⟨hp, hpE⟩
        rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
        obtain ⟨⟨-, hX⟩, hpp, hs⟩ := hp
        have hpl : ¬ p ∣ 48 := by
          intro hd
          rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num] at hd
          rcases hpp.dvd_mul.mp hd with h | h
          · have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow h
            have hle := Nat.le_of_dvd (by norm_num) h2
            have := hpp.two_le
            have hp2 : p ≠ 2 := by rintro rfl; exact hpE h2E
            omega
          · have hle := Nat.le_of_dvd (by norm_num) h
            have := hpp.two_le
            have hp2 : p ≠ 2 := by rintro rfl; exact hpE h2E
            have hp3 : p ≠ 3 := by rintro rfl; exact hpE h3E
            omega
        have h48 : 48 ∣ p - 1 := (splitCompletely_fcyc_one_fortyEight264 hpp hpl).mp hs
        exact ⟨mem_a48Set264.mpr ⟨hX, hpp, mod_fortyEight_eq_one_of_dvd264 hpp h48⟩, hpE⟩
    have hB16 : b16Set264 X \ E = splitPrimesLe (K2MN 4 16 1) X \ E := by
      ext p
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hp, hpE⟩
        rw [mem_b16Set264] at hp
        obtain ⟨hX, hpp, h16, h2⟩ := hp
        exact ⟨(mem_splitPrimesLe_K2MN_four_sixteen (E := E16) hE16 hpp
          (fun h => hpE (hsub16 h))).mpr ⟨hX, h16, h2⟩, hpE⟩
      · rintro ⟨hp, hpE⟩
        rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
        obtain ⟨⟨-, hX⟩, hpp, hs⟩ := hp
        obtain ⟨h16, h2⟩ := (hE16 hpp (fun h => hpE (hsub16 h))).mp hs
        exact ⟨mem_b16Set264.mpr ⟨hX, hpp, h16, h2⟩, hpE⟩
    have hB48 : b48Set264 X \ E = splitPrimesLe (K2MN 4 48 1) X \ E := by
      ext p
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hp, hpE⟩
        rw [mem_b48Set264] at hp
        obtain ⟨hX, hpp, h48, h2⟩ := hp
        exact ⟨(mem_splitPrimesLe_K2MN_four_fortyEight264 (E := E48) hE48 hpp
          (fun h => hpE (hsub48 h))).mpr ⟨hX, h48, h2⟩, hpE⟩
      · rintro ⟨hp, hpE⟩
        rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
        obtain ⟨⟨-, hX⟩, hpp, hs⟩ := hp
        obtain ⟨h48, h2⟩ := (hE48 hpp (fun h => hpE (hsub48 h))).mp hs
        exact ⟨mem_b48Set264.mpr ⟨hX, hpp, h48, h2⟩, hpE⟩
    have h1 := abs_sum_sub_le_of_eq_sdiff264 (s := a1Set264 X)
      (t := splitPrimesLe (Fcyc2 1 16 1) X) (E := E) hA1
    have h2 := abs_sum_sub_le_of_eq_sdiff264 (s := a48Set264 X)
      (t := splitPrimesLe (Fcyc2 1 48 1) X) (E := E) hA48
    have h3 := abs_sum_sub_le_of_eq_sdiff264 (s := b16Set264 X)
      (t := splitPrimesLe (K2MN 4 16 1) X) (E := E) hB16
    have h4 := abs_sum_sub_le_of_eq_sdiff264 (s := b48Set264 X)
      (t := splitPrimesLe (K2MN 4 48 1) X) (E := E) hB48
    rw [sum_quarticSetThree264]
    unfold thetaSplitK
    refine le_trans (abs_four_sub_four_le264
      (C := ∑ p ∈ E, Real.log p) ?_ ?_ ?_ ?_) (le_of_eq (by ring))
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-! ### 6.4 θ-density and reciprocal divergence at `M = 3` -/

/-- `θ`-density of the `M = 3` quartic set: `θ_T(x)/x → 1/32`. -/
theorem theta_quarticThree264_div_tendsto :
    Tendsto (fun X : ℕ => (∑ p ∈ quarticSetThree264 X, Real.log p) / (X : ℝ))
      atTop (𝓝 (1 / 32)) := by
  obtain ⟨C, hC, hbook⟩ := theta_bookkeeping264
  have h1 := theta_fcyc_one_sixteen264
  have h2 := theta_fcyc_one_fortyEight264
  have h3 := theta_K2MN_four_sixteen264
  have h4 := theta_K2MN_four_fortyEight264
  have hdiff : Tendsto (fun X : ℕ =>
      (thetaSplitK (Fcyc2 1 16 1) X - thetaSplitK (Fcyc2 1 48 1) X -
        thetaSplitK (K2MN 4 16 1) X + thetaSplitK (K2MN 4 48 1) X) / (X : ℝ))
      atTop (𝓝 (1 / 32)) := by
    have h := ((h1.sub h2).sub h3).add h4
    have hval : (1 : ℝ) / 8 - 1 / 16 - 1 / 16 + 1 / 32 = 1 / 32 := by norm_num
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards with X
    rw [add_div, sub_div, sub_div]
  have herr : Tendsto (fun X : ℕ => ((∑ p ∈ quarticSetThree264 X, Real.log p) -
      (thetaSplitK (Fcyc2 1 16 1) X - thetaSplitK (Fcyc2 1 48 1) X -
        thetaSplitK (K2MN 4 16 1) X + thetaSplitK (K2MN 4 48 1) X)) / (X : ℝ))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun X : ℕ => C / (X : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    refine squeeze_zero_norm (a := fun X : ℕ => C / (X : ℝ)) ?_ hlim
    intro X
    rcases Nat.eq_zero_or_pos X with hX | hX
    · subst hX
      simp
    · have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hX0]
      exact div_le_div_of_nonneg_right (abs_le.mpr (abs_le.mp (hbook X))) hX0.le
  have hsum := hdiff.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hX0 : (X : ℝ) ≠ 0 := by
    have : X ≠ 0 := by omega
    exact_mod_cast this
  rw [← add_div]
  congr 1
  ring

/-- **Eventual linear bounds** for the `M = 3` log-weighted quartic count. -/
theorem theta_bounds264 {c C : ℝ} (hc : c < 1 / 32) (hC : 1 / 32 < C) :
    ∀ᶠ X : ℕ in atTop,
      c * X ≤ ∑ p ∈ quarticSetThree264 X, Real.log p ∧
      ∑ p ∈ quarticSetThree264 X, Real.log p ≤ C * X := by
  have hmem : ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ quarticSetThree264 X, Real.log p) / (X : ℝ) ∈ Set.Ioo c C :=
    theta_quarticThree264_div_tendsto.eventually (isOpen_Ioo.mem_nhds ⟨hc, hC⟩)
  filter_upwards [hmem, eventually_ge_atTop 1] with X hX hX1
  rw [Set.mem_Ioo] at hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  exact ⟨le_of_lt ((lt_div_iff₀ hX0).mp hX.1), le_of_lt ((div_lt_iff₀ hX0).mp hX.2)⟩

/-- **Geometric-block divergence for `quarticSetThree264`** (same proof as
`tendsto_quarticRecip262_atTop`, with the `1/16`-density replaced by the
`1/32`-density; the parameters `c, C` are free). -/
theorem tendsto_quarticRecip264_atTop {c C : ℝ} (hc : 0 < c) (hCc : C < 2 * c)
    (hbound : ∀ᶠ X : ℕ in atTop,
      c * X ≤ ∑ p ∈ quarticSetThree264 X, Real.log p ∧
      ∑ p ∈ quarticSetThree264 X, Real.log p ≤ C * X) :
    Tendsto (fun X : ℕ => ∑ p ∈ quarticSetThree264 X, (1 : ℝ) / p) atTop atTop := by
  have hδ : 0 < 2 * c - C := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hbound
  obtain ⟨N0, hN0⟩ : ∃ N0, X0 ≤ 2 ^ N0 := ⟨X0, le_of_lt X0.lt_two_pow_self⟩
  set H : ℝ := ∑ j ∈ Finset.range N0, 1 / ((j : ℝ) + 1) with hH
  have hmono : Monotone fun X : ℕ => ∑ p ∈ quarticSetThree264 X, (1 : ℝ) / p := by
    intro X Y hXY
    exact Finset.sum_le_sum_of_subset_of_nonneg (quarticSetThree264_mono hXY)
      (fun p _ _ => by positivity)
  refine tendsto_atTop_atTop_of_monotone hmono (fun b => ?_)
  have hlogN : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨N, hbN, hNN0⟩ := ((hlogN.eventually (eventually_ge_atTop
    (b * (2 * Real.log 2) / (2 * c - C) + H + 1))).and
      (eventually_ge_atTop N0)).exists
  refine ⟨2 ^ N, ?_⟩
  -- (i) dyadic blocks telescope to the partial sum
  have hstep : ∀ j : ℕ,
      (∑ p ∈ quarticSetThree264 (2 ^ (j + 1)) \ quarticSetThree264 (2 ^ j), (1 : ℝ) / p) =
      (∑ p ∈ quarticSetThree264 (2 ^ (j + 1)), (1 : ℝ) / p) -
      (∑ p ∈ quarticSetThree264 (2 ^ j), (1 : ℝ) / p) := by
    intro j
    have hsub : quarticSetThree264 (2 ^ j) ⊆ quarticSetThree264 (2 ^ (j + 1)) :=
      quarticSetThree264_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have h := Finset.sum_sdiff (f := fun p : ℕ => (1 : ℝ) / p) hsub
    linarith
  have htel : ∑ j ∈ Finset.Ico N0 N,
      (∑ p ∈ quarticSetThree264 (2 ^ (j + 1)) \ quarticSetThree264 (2 ^ j), (1 : ℝ) / p) =
      ∑ p ∈ quarticSetThree264 (2 ^ N), (1 : ℝ) / p -
        ∑ p ∈ quarticSetThree264 (2 ^ N0), (1 : ℝ) / p := by
    rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_Ico_eq_sub _ hNN0]
    have h1 : ∑ k ∈ Finset.range N,
        ((∑ p ∈ quarticSetThree264 (2 ^ (k + 1)), (1 : ℝ) / p) -
        (∑ p ∈ quarticSetThree264 (2 ^ k), (1 : ℝ) / p)) =
        ∑ p ∈ quarticSetThree264 (2 ^ N), (1 : ℝ) / p -
          ∑ p ∈ quarticSetThree264 (2 ^ 0), (1 : ℝ) / p :=
      Finset.sum_range_sub (fun k : ℕ => ∑ p ∈ quarticSetThree264 (2 ^ k), (1 : ℝ) / p) N
    have h0 : ∑ k ∈ Finset.range N0,
        ((∑ p ∈ quarticSetThree264 (2 ^ (k + 1)), (1 : ℝ) / p) -
        (∑ p ∈ quarticSetThree264 (2 ^ k), (1 : ℝ) / p)) =
        ∑ p ∈ quarticSetThree264 (2 ^ N0), (1 : ℝ) / p -
          ∑ p ∈ quarticSetThree264 (2 ^ 0), (1 : ℝ) / p :=
      Finset.sum_range_sub (fun k : ℕ => ∑ p ∈ quarticSetThree264 (2 ^ k), (1 : ℝ) / p) N0
    linarith [h1, h0]
  -- (ii) per-block lower bound
  have hper : ∀ j ∈ Finset.Ico N0 N,
      (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
        ∑ p ∈ quarticSetThree264 (2 ^ (j + 1)) \ quarticSetThree264 (2 ^ j), (1 : ℝ) / p := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨hjN0, -⟩ := hj
    have hj0 : X0 ≤ 2 ^ j := le_trans hN0 (Nat.pow_le_pow_right (by norm_num) hjN0)
    have hsub : quarticSetThree264 (2 ^ j) ⊆ quarticSetThree264 (2 ^ (j + 1)) :=
      quarticSetThree264_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    -- log-weight of the block
    have hθ : (2 * c - C) * (2 : ℝ) ^ j ≤
        ∑ p ∈ quarticSetThree264 (2 ^ (j + 1)) \ quarticSetThree264 (2 ^ j), Real.log p := by
      have h1 : c * ((2 ^ (j + 1) : ℕ) : ℝ) ≤
          ∑ p ∈ quarticSetThree264 (2 ^ (j + 1)), Real.log p :=
        (hX0 _ (le_trans hj0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))).1
      have h2 : ∑ p ∈ quarticSetThree264 (2 ^ j), Real.log p ≤ C * ((2 ^ j : ℕ) : ℝ) :=
        (hX0 _ hj0).2
      have hcast1 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by
        rw [pow_succ]
        push_cast
        ring
      have hcast2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by
        push_cast
        ring
      rw [hcast1] at h1
      rw [hcast2] at h2
      have hsum := Finset.sum_sdiff (f := fun p : ℕ => Real.log p) hsub
      linarith
    -- termwise comparison with `1/p`
    have hK : (0 : ℝ) < ((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1) := by positivity
    have hterm : ∀ p ∈ quarticSetThree264 (2 ^ (j + 1)) \ quarticSetThree264 (2 ^ j),
        Real.log p / (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) ≤ (1 : ℝ) / p := by
      intro p hp
      obtain ⟨hp1, -⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpX, hpp, -, -, -⟩ := mem_quarticSetThree264.mp hp1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hcast : ((2 : ℕ) ^ (j + 1) : ℝ) = (2 : ℝ) ^ (j + 1) := by
        push_cast
        ring
      have hpX' : (p : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        rw [← hcast]
        exact_mod_cast hpX
      have hlogp : Real.log p ≤ ((j : ℝ) + 1) * Real.log 2 := by
        have h := Real.log_le_log hp0 hpX'
        rw [Real.log_pow] at h
        push_cast at h
        exact h
      have hinv : (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 / p := by
        rw [one_div, one_div]
        exact inv_anti₀ hp0 hpX'
      have hAB : ((j : ℝ) + 1) * Real.log 2 ≠ 0 := by positivity
      have hC2 : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      calc Real.log p / (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1))
          = Real.log p / (((j : ℝ) + 1) * Real.log 2) * (1 / (2 : ℝ) ^ (j + 1)) := by
            field_simp
        _ ≤ 1 * (1 / (2 : ℝ) ^ (j + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]
            exact hlogp
        _ ≤ 1 / p := by simpa using hinv
    have hsum : (∑ p ∈ quarticSetThree264 (2 ^ (j + 1)) \ quarticSetThree264 (2 ^ j),
          Real.log p) /
          (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) ≤
        ∑ p ∈ quarticSetThree264 (2 ^ (j + 1)) \ quarticSetThree264 (2 ^ j), (1 : ℝ) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hterm
    have hkey : (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) =
        (2 * c - C) * (2 : ℝ) ^ j /
          (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) := by
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hl2 : Real.log 2 ≠ 0 := hlog2.ne'
      rw [pow_succ]
      field_simp
    rw [hkey]
    exact le_trans (div_le_div_of_nonneg_right hθ hK.le) hsum
  -- (iii) harmonic lower bound on the block index range
  have hharm : Real.log ((N : ℝ) + 1) - H ≤
      ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) :=
      log_succ_le_sum_range_inv262 N
    have h2 : ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) =
        ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) - H := by
      rw [hH]
      exact Finset.sum_Ico_eq_sub _ hNN0
    linarith
  -- (iv) assemble the block sum
  have hblock : ∑ j ∈ Finset.Ico N0 N,
      (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
      ∑ p ∈ quarticSetThree264 (2 ^ N), (1 : ℝ) / p := by
    have hnonneg : (0 : ℝ) ≤ ∑ p ∈ quarticSetThree264 (2 ^ N0), (1 : ℝ) / p :=
      Finset.sum_nonneg fun p _ => by positivity
    have h1 : ∑ j ∈ Finset.Ico N0 N,
        (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
        ∑ j ∈ Finset.Ico N0 N,
          (∑ p ∈ quarticSetThree264 (2 ^ (j + 1)) \ quarticSetThree264 (2 ^ j), (1 : ℝ) / p) :=
      Finset.sum_le_sum hper
    rw [htel] at h1
    linarith
  have hcomb : (2 * c - C) / (2 * Real.log 2) * (Real.log ((N : ℝ) + 1) - H) ≤
      ∑ j ∈ Finset.Ico N0 N, (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) := by
    have hcoef : (0 : ℝ) ≤ (2 * c - C) / (2 * Real.log 2) :=
      div_nonneg hδ.le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hharm hcoef
    have hsum : (2 * c - C) / (2 * Real.log 2) *
        ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) =
        ∑ j ∈ Finset.Ico N0 N, (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hl2 : Real.log 2 ≠ 0 := hlog2.ne'
      field_simp
    linarith [hmul, hsum]
  have hfinal : b ≤ (2 * c - C) / (2 * Real.log 2) * (Real.log ((N : ℝ) + 1) - H) := by
    have hcoef : (0 : ℝ) ≤ (2 * c - C) / (2 * Real.log 2) :=
      div_nonneg hδ.le (by linarith)
    have hmul : (2 * c - C) / (2 * Real.log 2) *
        (b * (2 * Real.log 2) / (2 * c - C) + 1) ≤
        (2 * c - C) / (2 * Real.log 2) * (Real.log ((N : ℝ) + 1) - H) := by
      refine mul_le_mul_of_nonneg_left ?_ hcoef
      linarith
    have heq : (2 * c - C) / (2 * Real.log 2) *
        (b * (2 * Real.log 2) / (2 * c - C) + 1) =
        b + (2 * c - C) / (2 * Real.log 2) := by
      have hδne : 2 * c - C ≠ 0 := hδ.ne'
      have hl2 : 2 * Real.log 2 ≠ 0 := by positivity
      field_simp
    linarith [hmul, heq, hcoef]
  linarith [hfinal, hcomb, hblock]

/-- **`QuarticAPAt 3`**: the modulus-`3` quartic filter (`p ≡ 1 (mod 16)`,
`p ≡ 2 (mod 3)`, `2` not a fourth power mod `p`) has divergent reciprocal sum,
from the θ-density `1/32`. -/
theorem quarticAPAt_three264 : QuarticAPAt 3 := by
  have h := tendsto_quarticRecip264_atTop (c := 3 / 128) (C := 5 / 128)
    (by norm_num) (by norm_num) (theta_bounds264 (by norm_num) (by norm_num))
  simpa [QuarticAPAt, quarticSetThree264] using h

/-- `MainDivergesFour (-64)`: the `i = 6` member of the `i ≡ 2 (mod 4)` family
(`oddPartN 6 = 3`, `QuarticAPAt 3`). -/
theorem mainDivergesFour_neg_sixtyFour264 : MainDivergesFour (-64) := by
  have h6 : oddPartN 6 = 3 := by
    have := oddPartN_two_mul_odd264 (m := 3) ⟨1, by norm_num⟩
    simpa using this
  have h := mainDivergesFour_neg_two_pow_of_two_mod_four_of_quarticAPAt264 (i := 6)
    (by norm_num) (by rw [h6]; exact quarticAPAt_three264)
  have h64 : -((2 : ℤ) ^ 6) = -64 := by norm_num
  rwa [h64] at h

end ProofGen.Erdos479
