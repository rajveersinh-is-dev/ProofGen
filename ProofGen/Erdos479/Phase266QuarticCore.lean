module

public import ProofGen.Erdos479.Phase265QuarticFive

/-!
# Erdős Problem 479: Phase 266 — the general admissible core at `k = -2^i`

This file is the general-`M` step of the quartic-modulus development
(`Phase264QuarticDensity.lean` is the `M = 1` / `M = 3` template,
`Phase265QuarticFive.lean` the `M = 5` case).  For odd `M` the relevant fields are

`ℚ(ζ_{16M}) = Fcyc2 1 (16M) 1`, `K2MN 4 (16M) 1 = ℚ(ζ_{16M}, 2^{1/4})`,

and the exact Chebotarev density of the quartic filter
`{p : p ≡ 1 (16), p ≡ 2 (M), 2^{p/4} ≠ 1}` is `1/(2φ(16M))`.

## 1. The admissible core

The application (`admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_modEq`,
`Phase259`) never needs the fixed residue `2 (mod M)`: it needs
`p ≢ 1 (mod ℓ)` for every prime `ℓ ∣ oddPartN i`.  The core

`core266 M X = {p ≤ X : p prime, p ≡ 1 (16), p ≢ 1 (ℓ) ∀ ℓ ∣ M, 2^{p/4} ≠ 1}`

is a signed difference of split sets of the `K2MN 4 (16d) 1` family
(`d | M.radical`), hence has θ-density
`(1/16) · ∏_{ℓ ∣ M} (1 - 1/(ℓ - 1)) > 0` for every odd `M`
(`theta_core266_div_tendsto`, `theta_core266_pos`).  Its reciprocal sum diverges
(`tendsto_coreRecip266_atTop`).

## 2. Consequences

* `admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_forall_mod_ne_one266`:
  the `∀ℓ` admissibility criterion at `k = -2^i`, `i ≡ 2 (mod 4)`.
* `admRecipDivergesFour_neg_two_pow_of_two_mod_four266 :
  AdmRecipDivergesFour (-2^i)` for `i ≡ 2 (mod 4)` (the only missing case:
  `i` odd and `4 ∣ i` are Phase 258).
* `mainDivergesFour_neg_two_pow_all266 : MainDivergesFour (-2^i)` for **every**
  `i ≥ 1` (assembly of the three cases).

No named quartic input remains in the base-4 main-divergence chain.

No infinitude claim is made: Erdős 479 is **OPEN**.
-/

@[expose] public section

open Filter
open Classical
open scoped Topology

namespace ProofGen.Erdos479

-- The `K2MN`/`Fcyc2` instance chains are expensive to synthesize at a *symbolic*
-- modulus `16 * d` (at concrete numerals they reduce).  This is a budget setting
-- only; no proof is bypassed.
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

noncomputable section

open Polynomial
open scoped NumberField

/-- `d ≠ 0` for odd `d`. -/
theorem ne_zero_of_odd266 {d : ℕ} (hd : Odd d) : d ≠ 0 := hd.pos.ne'

/-- `16 * d ≠ 0` for odd `d`. -/
theorem sixteen_mul_ne_zero266 {d : ℕ} (hd : Odd d) : 16 * d ≠ 0 :=
  Nat.mul_ne_zero (by norm_num) (ne_zero_of_odd266 hd)

/-- `lcm 4 (16 d) = 16 d`. -/
theorem lcm_four_sixteen_mul266 (d : ℕ) : Nat.lcm 4 (16 * d) = 16 * d :=
  Nat.dvd_antisymm (Nat.lcm_dvd (by omega) dvd_rfl) (Nat.dvd_lcm_right 4 (16 * d))

/-- `φ(16) = 8`. -/
theorem totient_sixteen266 : Nat.totient 16 = 8 := by decide

/-- `φ(16 d) = 8 φ(d)` for odd `d`. -/
theorem totient_sixteen_mul266 {d : ℕ} (hd : Odd d) :
    Nat.totient (16 * d) = 8 * Nat.totient d := by
  have hcop : Nat.Coprime 16 d := by
    rw [show 16 = 2 ^ 4 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact hd.coprime_two_left
  rw [Nat.totient_mul hcop, totient_sixteen266]

/-- `[Fcyc2 4 (16 d) 1 : ℚ] = φ(16 d)`. -/
theorem finrank_fcyc2_four_sixteen_mul266 {d : ℕ} (hd : Odd d) :
    Module.finrank ℚ (Fcyc2 4 (16 * d) 1) = Nat.totient (16 * d) := by
  rw [finrank_fcyc2_239 (by norm_num) (sixteen_mul_ne_zero266 hd) 1,
    lcm_four_sixteen_mul266]

/-- `k^{1/(16 d)} = 1` at `k = 1`. -/
theorem kC_sixteen_mul_one266 (d : ℕ) : kC (16 * d) 1 = 1 := by
  unfold kC
  simp

/-- `kK 4 (16 d) 1 = 1`. -/
theorem kK_four_sixteen_mul_one266 {d : ℕ} (hd : Odd d) : kK 4 (16 * d) 1 = 1 := by
  apply Subtype.ext
  exact kC_sixteen_mul_one266 d

/-- `Fα₂ = Fcyc2⟮2^{1/4}⟯` is the whole of `K2MN 4 (16 d) 1`. -/
theorem Falpha2_four_sixteen_mul_eq_top266 {d : ℕ} (hd : Odd d) :
    Falpha2 4 (16 * d) 1 = ⊤ := by
  have htop : IntermediateField.adjoin (Fcyc2 4 (16 * d) 1)
      ({twoK 4 (16 * d) 1, kK 4 (16 * d) 1} : Set (K2MN 4 (16 * d) 1)) = ⊤ :=
    adjoin_fcyc2_twoK_kK_eq_top (by norm_num) (sixteen_mul_ne_zero266 hd)
      (by norm_num : (1 : ℤ) ≠ 0)
  have hle : IntermediateField.adjoin (Fcyc2 4 (16 * d) 1)
      ({twoK 4 (16 * d) 1, kK 4 (16 * d) 1} : Set (K2MN 4 (16 * d) 1)) ≤
      Falpha2 4 (16 * d) 1 := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    · rw [kK_four_sixteen_mul_one266 hd]
      exact one_mem _
  rw [htop] at hle
  exact top_le_iff.mp hle

/-- `√2` inside `Fcyc2 4 (16 d) 1`, realised as `ζ^{2d} + ζ^{-2d}`
(`ζ^{2d}` is a primitive 8th root of unity). -/
noncomputable def sqTwoF266 (d : ℕ) : Fcyc2 4 (16 * d) 1 :=
  ⟨zeta2K 4 (16 * d) 1 ^ (2 * d) + (zeta2K 4 (16 * d) 1 ^ (2 * d))⁻¹,
    add_mem (pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 (16 * d) 1} :
      Set (K2MN 4 (16 * d) 1)) (Set.mem_singleton _)) (2 * d))
      (inv_mem (pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 (16 * d) 1} :
        Set (K2MN 4 (16 * d) 1)) (Set.mem_singleton _)) (2 * d)))⟩

theorem zeta2K_four_sixteen_mul_ne_zero266 {d : ℕ} (hd : Odd d) :
    zeta2K 4 (16 * d) 1 ≠ 0 :=
  (zeta2K_prim (by norm_num) (sixteen_mul_ne_zero266 hd) 1).ne_zero
    (by rw [lcm_four_sixteen_mul266]; exact sixteen_mul_ne_zero266 hd)

/-- `ζ^{8d} = -1` (`ζ` a primitive `16 d`-th root). -/
theorem zeta2K_four_sixteen_mul_pow_eight_mul266 {d : ℕ} (hd : Odd d) :
    zeta2K 4 (16 * d) 1 ^ (8 * d) = -1 := by
  have hdpos : 0 < d := hd.pos
  have hζ := zeta2K_prim (m := 4) (n := 16 * d) (by norm_num)
    (sixteen_mul_ne_zero266 hd) (1 : ℤ)
  rw [lcm_four_sixteen_mul266] at hζ
  have hsq : (zeta2K 4 (16 * d) 1 ^ (8 * d)) ^ 2 = 1 := by
    rw [← pow_mul, show 8 * d * 2 = 16 * d by ring]
    exact hζ.pow_eq_one
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  · exact h

/-- `ζ^{4d} + ζ^{-4d} = 0` (`ζ^{4d}` is a primitive 4th root). -/
theorem zeta2K_four_sixteen_mul_pow_four_mul_add_inv266 {d : ℕ} (hd : Odd d) :
    zeta2K 4 (16 * d) 1 ^ (4 * d) + (zeta2K 4 (16 * d) 1 ^ (4 * d))⁻¹ = 0 := by
  have h8 := zeta2K_four_sixteen_mul_pow_eight_mul266 hd
  have hne : zeta2K 4 (16 * d) 1 ^ (4 * d) ≠ 0 :=
    pow_ne_zero _ (zeta2K_four_sixteen_mul_ne_zero266 hd)
  have hsq : (zeta2K 4 (16 * d) 1 ^ (4 * d)) ^ 2 = -1 := by
    rw [← pow_mul, show 4 * d * 2 = 8 * d by ring, h8]
  have hmul : (zeta2K 4 (16 * d) 1 ^ (4 * d) +
      (zeta2K 4 (16 * d) 1 ^ (4 * d))⁻¹) * zeta2K 4 (16 * d) 1 ^ (4 * d) = 0 := by
    rw [add_mul, inv_mul_cancel₀ hne]
    have hxx : zeta2K 4 (16 * d) 1 ^ (4 * d) * zeta2K 4 (16 * d) 1 ^ (4 * d) = -1 := by
      rw [← pow_two]
      exact hsq
    rw [hxx]
    ring
  exact (mul_eq_zero.mp hmul).resolve_right hne

theorem sqTwoF266_sq266 {d : ℕ} (hd : Odd d) : sqTwoF266 d ^ 2 = 2 := by
  apply Subtype.ext
  show (zeta2K 4 (16 * d) 1 ^ (2 * d) + (zeta2K 4 (16 * d) 1 ^ (2 * d))⁻¹) ^ 2 =
    ((2 : Fcyc2 4 (16 * d) 1) : K2MN 4 (16 * d) 1)
  have h2 : ((2 : Fcyc2 4 (16 * d) 1) : K2MN 4 (16 * d) 1) = 2 := rfl
  rw [h2]
  have hx0 : zeta2K 4 (16 * d) 1 ^ (2 * d) ≠ 0 :=
    pow_ne_zero _ (zeta2K_four_sixteen_mul_ne_zero266 hd)
  have hx2 : (zeta2K 4 (16 * d) 1 ^ (2 * d)) ^ 2 = zeta2K 4 (16 * d) 1 ^ (4 * d) := by
    rw [← pow_mul, show 2 * d * 2 = 4 * d by ring]
  have hmain : ∀ x : K2MN 4 (16 * d) 1, x ≠ 0 →
      (x + x⁻¹) ^ 2 = x ^ 2 + (x ^ 2)⁻¹ + 2 := by
    intro x hx
    field_simp
    ring
  calc (zeta2K 4 (16 * d) 1 ^ (2 * d) + (zeta2K 4 (16 * d) 1 ^ (2 * d))⁻¹) ^ 2
      = (zeta2K 4 (16 * d) 1 ^ (2 * d)) ^ 2 +
        ((zeta2K 4 (16 * d) 1 ^ (2 * d)) ^ 2)⁻¹ + 2 := hmain _ hx0
    _ = zeta2K 4 (16 * d) 1 ^ (4 * d) + (zeta2K 4 (16 * d) 1 ^ (4 * d))⁻¹ + 2 := by
        rw [hx2]
    _ = 2 := by
        rw [zeta2K_four_sixteen_mul_pow_four_mul_add_inv266 hd]
        norm_num

theorem sqTwoF266_pow_four266 {d : ℕ} (hd : Odd d) :
    sqTwoF266 d ^ 4 = (2 : Fcyc2 4 (16 * d) 1) ^ 2 := by
  rw [show sqTwoF266 d ^ 4 = (sqTwoF266 d ^ 2) ^ 2 by ring, sqTwoF266_sq266 hd]

/-- Upper bound on `[Fα₂ : Fcyc2]` via Lemma D1: `(√2)^4 = 2^2`. -/
theorem finrank_falpha2_four_sixteen_mul_le_two266 {d : ℕ} (hd : Odd d) :
    Module.finrank (Fcyc2 4 (16 * d) 1) (Falpha2 4 (16 * d) 1) ≤ 2 := by
  have hdpos : 0 < d := hd.pos
  have hζ := zeta2K_prim (m := 4) (n := 16 * d) (by norm_num)
    (sixteen_mul_ne_zero266 hd) (1 : ℤ)
  rw [lcm_four_sixteen_mul266] at hζ
  have hmem4d : zeta2K 4 (16 * d) 1 ^ (4 * d) ∈ Fcyc2 4 (16 * d) 1 :=
    pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 (16 * d) 1} :
      Set (K2MN 4 (16 * d) 1)) (Set.mem_singleton _)) (4 * d)
  have hη : IsPrimitiveRoot (⟨zeta2K 4 (16 * d) 1 ^ (4 * d), hmem4d⟩ :
      Fcyc2 4 (16 * d) 1) 4 := by
    have h4 : IsPrimitiveRoot (zeta2K 4 (16 * d) 1 ^ (4 * d)) 4 :=
      hζ.pow (by omega : 0 < 16 * d) (by ring : 16 * d = 4 * d * 4)
    refine ⟨?_, ?_⟩
    · apply Subtype.ext
      simpa using h4.pow_eq_one
    · intro j hj
      apply h4.dvd_of_pow_eq_one
      have h := congrArg Subtype.val hj
      simpa using h
  have hαint : IsIntegral (Fcyc2 4 (16 * d) 1) (twoK 4 (16 * d) 1) :=
    (isIntegral_twoK_int (m := 4) (n := 16 * d) (by norm_num) 1).tower_top
  have hαN : (twoK 4 (16 * d) 1) ^ 4 =
      algebraMap (Fcyc2 4 (16 * d) 1) (K2MN 4 (16 * d) 1) (2 : Fcyc2 4 (16 * d) 1) := by
    rw [twoK_pow (m := 4) (by norm_num)]
    exact (map_ofNat (algebraMap (Fcyc2 4 (16 * d) 1) (K2MN 4 (16 * d) 1)) 2).symm
  have hdeg := finrank_adjoin_radical (F := Fcyc2 4 (16 * d) 1) (E := K2MN 4 (16 * d) 1)
    hαint hαN (by norm_num) (by norm_num : (2 : Fcyc2 4 (16 * d) 1) ≠ 0)
    ⟨zeta2K 4 (16 * d) 1 ^ (4 * d), hmem4d⟩ hη
  show Module.finrank (Fcyc2 4 (16 * d) 1) (Falpha2 4 (16 * d) 1) ≤ 2
  rw [show Falpha2 4 (16 * d) 1 =
      IntermediateField.adjoin (Fcyc2 4 (16 * d) 1) {twoK 4 (16 * d) 1} from rfl, hdeg]
  exact Nat.sInf_le ⟨by norm_num, sqTwoF266 d, sqTwoF266_pow_four266 hd⟩

/-- `2` is not a fourth power in `Fcyc2 4 (16 d) 1 = ℚ(ζ_{16 d})` (Phase 72
obstruction at `N = 16 d`). -/
theorem not_exists_pow_four_two_fcyc2_sixteen_mul266 {d : ℕ} (hd : Odd d) :
    ¬ ∃ x : Fcyc2 4 (16 * d) 1, x ^ 4 = algebraMap ℚ (Fcyc2 4 (16 * d) 1) (2 : ℚ) := by
  rintro ⟨x, hx⟩
  have hxC : ((x : K2MN 4 (16 * d) 1) : ℂ) ∈ cycloAdj (zeta2C (16 * d)) := by
    have h := coe_mem_cycloAdj_zeta2C_of_mem_fcyc2 x.2
    rwa [lcm_four_sixteen_mul266] at h
  have hx4 : (((x : K2MN 4 (16 * d) 1) : ℂ)) ^ 4 = (2 : ℂ) := by
    have h := congrArg (fun w : Fcyc2 4 (16 * d) 1 => (((w : K2MN 4 (16 * d) 1) : ℂ))) hx
    rw [map_ofNat (algebraMap ℚ (Fcyc2 4 (16 * d) 1))] at h
    rw [IntermediateField.coe_pow, IntermediateField.coe_pow] at h
    refine h.trans ?_
    exact map_ofNat ((algebraMap (K2MN 4 (16 * d) 1) ℂ).comp
      (algebraMap (Fcyc2 4 (16 * d) 1) (K2MN 4 (16 * d) 1))) 2
  exact false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one (N := 16 * d)
    (sixteen_mul_ne_zero266 hd) (zeta2C_prim (sixteen_mul_ne_zero266 hd)) (k := 2)
    (by norm_num) hxC hx4 (by rw [sqfInt_two]; norm_num) (by rw [sqfInt_two]; norm_num)

/-- Lower bound: `[Fα₂ : Fcyc2] ≠ 1`. -/
theorem finrank_falpha2_four_sixteen_mul_ne_one266 {d : ℕ} (hd : Odd d) :
    Module.finrank (Fcyc2 4 (16 * d) 1) (Falpha2 4 (16 * d) 1) ≠ 1 := by
  intro h1
  have hbot : Falpha2 4 (16 * d) 1 = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
  have hmem : (twoFa 4 (16 * d) 1 : K2MN 4 (16 * d) 1) ∈
      (⊥ : IntermediateField (Fcyc2 4 (16 * d) 1) (K2MN 4 (16 * d) 1)) := by
    rw [← hbot]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  refine not_exists_pow_four_two_fcyc2_sixteen_mul266 hd ⟨c, ?_⟩
  have hcval : ((c : K2MN 4 (16 * d) 1)) = twoK 4 (16 * d) 1 := by
    simpa [twoFa] using hc
  apply Subtype.ext
  show (c : K2MN 4 (16 * d) 1) ^ 4 = ((2 : K2MN 4 (16 * d) 1))
  rw [hcval, twoK_pow (m := 4) (by norm_num)]

/-- `[Fα₂ : Fcyc2] = 2`. -/
theorem finrank_falpha2_four_sixteen_mul266 {d : ℕ} (hd : Odd d) :
    Module.finrank (Fcyc2 4 (16 * d) 1) (Falpha2 4 (16 * d) 1) = 2 := by
  have hle := finrank_falpha2_four_sixteen_mul_le_two266 hd
  have hne := finrank_falpha2_four_sixteen_mul_ne_one266 hd
  -- Positivity via Lemma D1 (`finrank = sInf {t > 0 : ∃ x, x^4 = 2^t}`) instead of
  -- `Module.finrank_pos`: the `FiniteDimensional` instance is not synthesizable at the
  -- symbolic modulus `16 * d` under `maxSynthPendingDepth = 3` (diamond-unification loop).
  have hpos : 0 < Module.finrank (Fcyc2 4 (16 * d) 1) (Falpha2 4 (16 * d) 1) := by
    have hdpos : 0 < d := hd.pos
    have hζ := zeta2K_prim (m := 4) (n := 16 * d) (by norm_num)
      (sixteen_mul_ne_zero266 hd) (1 : ℤ)
    rw [lcm_four_sixteen_mul266] at hζ
    have hmem4d : zeta2K 4 (16 * d) 1 ^ (4 * d) ∈ Fcyc2 4 (16 * d) 1 :=
      pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 (16 * d) 1} :
        Set (K2MN 4 (16 * d) 1)) (Set.mem_singleton _)) (4 * d)
    have hη : IsPrimitiveRoot (⟨zeta2K 4 (16 * d) 1 ^ (4 * d), hmem4d⟩ :
        Fcyc2 4 (16 * d) 1) 4 := by
      have h4 : IsPrimitiveRoot (zeta2K 4 (16 * d) 1 ^ (4 * d)) 4 :=
        hζ.pow (by omega : 0 < 16 * d) (by ring : 16 * d = 4 * d * 4)
      refine ⟨?_, ?_⟩
      · apply Subtype.ext
        simpa using h4.pow_eq_one
      · intro j hj
        apply h4.dvd_of_pow_eq_one
        have h := congrArg Subtype.val hj
        simpa using h
    have hαint : IsIntegral (Fcyc2 4 (16 * d) 1) (twoK 4 (16 * d) 1) :=
      (isIntegral_twoK_int (m := 4) (n := 16 * d) (by norm_num) 1).tower_top
    have hαN : (twoK 4 (16 * d) 1) ^ 4 =
        algebraMap (Fcyc2 4 (16 * d) 1) (K2MN 4 (16 * d) 1) (2 : Fcyc2 4 (16 * d) 1) := by
      rw [twoK_pow (m := 4) (by norm_num)]
      exact (map_ofNat (algebraMap (Fcyc2 4 (16 * d) 1) (K2MN 4 (16 * d) 1)) 2).symm
    have hdeg := finrank_adjoin_radical (F := Fcyc2 4 (16 * d) 1)
      (E := K2MN 4 (16 * d) 1)
      hαint hαN (by norm_num) (by norm_num : (2 : Fcyc2 4 (16 * d) 1) ≠ 0)
      ⟨zeta2K 4 (16 * d) 1 ^ (4 * d), hmem4d⟩ hη
    show 0 < Module.finrank (Fcyc2 4 (16 * d) 1) (Falpha2 4 (16 * d) 1)
    rw [show Falpha2 4 (16 * d) 1 =
        IntermediateField.adjoin (Fcyc2 4 (16 * d) 1) {twoK 4 (16 * d) 1} from rfl, hdeg]
    have hne : ({t : ℕ | 0 < t ∧ ∃ x : Fcyc2 4 (16 * d) 1,
        x ^ 4 = (2 : Fcyc2 4 (16 * d) 1) ^ t} : Set ℕ).Nonempty :=
      ⟨2, by norm_num, sqTwoF266 d, sqTwoF266_pow_four266 hd⟩
    exact (Nat.sInf_mem hne).1
  omega

/-- **`[K2MN 4 (16 d) 1 : ℚ] = 2 φ(16 d)`** for odd `d`:
`[ℚ(ζ_{16 d}) : ℚ] · [K2MN : ℚ(ζ_{16 d})] = φ(16 d) · 2`. -/
theorem finrank_K2MN_four_sixteen_mul266 {d : ℕ} (hd : Odd d) :
    Module.finrank ℚ (K2MN 4 (16 * d) 1) = 2 * Nat.totient (16 * d) := by
  haveI : IsScalarTower ℚ (Fcyc2 4 (16 * d) 1) (K2MN 4 (16 * d) 1) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hmul : Module.finrank ℚ (Fcyc2 4 (16 * d) 1) *
      Module.finrank (Fcyc2 4 (16 * d) 1) (K2MN 4 (16 * d) 1) =
      Module.finrank ℚ (K2MN 4 (16 * d) 1) :=
    Module.finrank_mul_finrank ℚ (Fcyc2 4 (16 * d) 1) (K2MN 4 (16 * d) 1)
  have hstep : Module.finrank (Fcyc2 4 (16 * d) 1) (K2MN 4 (16 * d) 1) = 2 := by
    rw [← IntermediateField.finrank_top', ← Falpha2_four_sixteen_mul_eq_top266 hd]
    exact finrank_falpha2_four_sixteen_mul266 hd
  rw [finrank_fcyc2_four_sixteen_mul266 hd, hstep] at hmul
  rw [mul_comm] at hmul
  exact hmul.symm

/-! ## 2. Split characterizations at `ℚ(ζ_{16 d})` and `K2MN 4 (16 d) 1`

The Phase 264/265 templates (`n = 48`, `n = 80`) with `n = 16 d`, `d` odd. -/

/-- `[Fcyc2 1 (16 d) 1 : ℚ] = φ(16 d)`. -/
theorem finrank_fcyc2_one_sixteen_mul266 {d : ℕ} (hd : Odd d) :
    Module.finrank ℚ (Fcyc2 1 (16 * d) 1) = Nat.totient (16 * d) := by
  rw [finrank_fcyc2_239 (by norm_num) (sixteen_mul_ne_zero266 hd) 1, Nat.lcm_one_left]

/-- **Cyclotomic split characterisation at `ℚ(ζ_{16 d})`:** for a prime `p ∤ 16 d`,
`p` splits completely in `Fcyc2 1 (16 d) 1 = ℚ(ζ_{16 d})` iff `p ≡ 1 (mod 16 d)`. -/
theorem splitCompletely_fcyc_one_sixteen_mul266 {d p : ℕ} (hd : Odd d) (hp : p.Prime)
    (hpl : ¬ p ∣ 16 * d) :
    splitCompletely (Fcyc2 1 (16 * d) 1) p ↔ 16 * d ∣ p - 1 := by
  haveI : NumberField (Fcyc2 1 (16 * d) 1) :=
    numberField_fcyc2 (by norm_num) (sixteen_mul_ne_zero266 hd) 1
  have hpl' : ¬ p ∣ Nat.lcm 1 (16 * d) := by rwa [Nat.lcm_one_left]
  have key := forall_ramificationInertia_fcyc2_iff (m := 1) (n := 16 * d) (k := 1)
    (by norm_num) (sixteen_mul_ne_zero266 hd) hp hpl'
  rw [Nat.lcm_one_left] at key
  constructor
  · rintro ⟨-, hall⟩
    exact key.mp fun 𝔓 h𝔓 hlie =>
      hall 𝔓 h𝔓 ((mem_liesOver_span_iff (Fcyc2 1 (16 * d) 1) hp h𝔓).mp hlie)
  · intro h
    exact ⟨hp, fun 𝔓 h𝔓 hmem =>
      key.mpr h 𝔓 h𝔓 ((mem_liesOver_span_iff (Fcyc2 1 (16 * d) 1) hp h𝔓).mpr hmem)⟩

/-- Membership in the split set of `ℚ(ζ_{16 d})`, arithmetically. -/
theorem mem_splitPrimesLe_fcyc_one_sixteen_mul266 {d p X : ℕ} (hd : Odd d) (hp : p.Prime)
    (hpl : ¬ p ∣ 16 * d) :
    p ∈ splitPrimesLe (Fcyc2 1 (16 * d) 1) X ↔ p ≤ X ∧ 16 * d ∣ p - 1 := by
  rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨-, hX⟩, -, hs⟩
    exact ⟨hX, (splitCompletely_fcyc_one_sixteen_mul266 hd hp hpl).mp hs⟩
  · rintro ⟨hX, h16⟩
    exact ⟨⟨hp.pos, hX⟩, hp, (splitCompletely_fcyc_one_sixteen_mul266 hd hp hpl).mpr h16⟩

/-- From `16 d ∣ p - 1` deduce `p % (16 d) = 1`. -/
theorem mod_sixteen_mul_eq_one_of_dvd266 {d p : ℕ} (hd : Odd d) (hp : p.Prime)
    (h : 16 * d ∣ p - 1) : p % (16 * d) = 1 := by
  have hdpos : 0 < d := hd.pos
  obtain ⟨q, hq⟩ := h
  have hp1 : 1 ≤ p := hp.one_le
  have hpeq : p = 16 * d * q + 1 := by omega
  rw [hpeq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 16 * d)]

/-- `p % (16 d) = 1` implies `p % 16 = 1`. -/
theorem mod_sixteen_of_mod_sixteen_mul266 {d p : ℕ} (h : p % (16 * d) = 1) : p % 16 = 1 := by
  rw [← Nat.mod_mod_of_dvd p (⟨d, by ring⟩ : 16 ∣ 16 * d), h]

/-- **Finite exception set for `K2MN 4 (16 d) 1`:** for every prime `p` outside `E`
(and `2 ∈ E`), `p` splits completely in `ℚ(ζ_{16 d}, 2^{1/4})` iff `p ≡ 1 (mod 16 d)`
and `2` is a fourth power mod `p`. -/
theorem exists_exception_set_K2MN_four_sixteen_mul266 {d : ℕ} (hd : Odd d) :
    ∃ E : Finset ℕ, 2 ∈ E ∧ ∀ {p : ℕ}, p.Prime → p ∉ E →
      (splitCompletely (K2MN 4 (16 * d) 1) p ↔
        p % (16 * d) = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1) := by
  have h16d : 16 * d ≠ 0 := sixteen_mul_ne_zero266 hd
  haveI : NumberField (K2MN 4 (16 * d) 1) :=
    numberField_K2MN (by norm_num) h16d (by norm_num : (1 : ℤ) ≠ 0)
  haveI : NumberField (Fcyc2 4 (16 * d) 1) := numberField_fcyc2 (by norm_num) h16d 1
  haveI : NumberField (Falpha2 4 (16 * d) 1) :=
    numberField_falpha2 (by norm_num) h16d (by norm_num : (1 : ℤ) ≠ 0)
  obtain ⟨dα, dβ, hdα0, hdβ0, hiff⟩ :=
    splitCompletely_K2MN_iff_level240 (m := 4) (n := 16 * d) (k := 1)
      (by norm_num) h16d (by norm_num : (1 : ℤ) ≠ 0)
  refine ⟨(2 * Nat.lcm 4 (16 * d)).primeFactors ∪ (1 : ℤ).natAbs.primeFactors ∪
    (Algebra.norm ℤ dα).natAbs.primeFactors ∪ (Algebra.norm ℤ dβ).natAbs.primeFactors ∪
    (NumberField.discr (K2MN 4 (16 * d) 1)).natAbs.primeFactors, ?_, ?_⟩
  · simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 _,
        by rw [lcm_four_sixteen_mul266]; exact Nat.mul_ne_zero (by norm_num) h16d⟩))))
  · intro p hp hpE
    simp only [Finset.mem_union, not_or] at hpE
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hpE
    have hlcm : (2 * Nat.lcm 4 (16 * d)) ≠ 0 := by
      rw [lcm_four_sixteen_mul266]
      exact Nat.mul_ne_zero (by norm_num) h16d
    have hkabs : (1 : ℤ).natAbs ≠ 0 := by norm_num
    have hα0 : (Algebra.norm ℤ dα).natAbs ≠ 0 := fun h =>
      algebraNorm_ringOfIntegers_ne_zero_240 hdα0 (Int.natAbs_eq_zero.mp h)
    have hβ0 : (Algebra.norm ℤ dβ).natAbs ≠ 0 := fun h =>
      algebraNorm_ringOfIntegers_ne_zero_240 hdβ0 (Int.natAbs_eq_zero.mp h)
    have hdisc0 : (NumberField.discr (K2MN 4 (16 * d) 1)).natAbs ≠ 0 := fun h =>
      NumberField.discr_ne_zero (K2MN 4 (16 * d) 1) (Int.natAbs_eq_zero.mp h)
    have hsp := hiff hp
      (fun hd' => h1 (Nat.mem_primeFactors.mpr ⟨hp, hd', hlcm⟩))
      (fun hd' => h2 (Nat.mem_primeFactors.mpr ⟨hp, hd', hkabs⟩))
      (fun hd' => h3 (Nat.mem_primeFactors.mpr ⟨hp, hd', hα0⟩))
      (fun hd' => h4 (Nat.mem_primeFactors.mpr ⟨hp, hd', hβ0⟩))
      (fun hd' => h5 (Nat.mem_primeFactors.mpr
        ⟨hp, by simpa using Int.natAbs_dvd_natAbs.mpr hd', hdisc0⟩))
    rw [hsp]
    unfold levelPred2
    constructor
    · rintro ⟨-, -, h16, h2, -⟩
      refine ⟨mod_sixteen_mul_eq_one_of_dvd266 hd hp h16, ?_⟩
      rw [div_four_eq_of_mod_sixteen (mod_sixteen_eq_one_of_dvd hp (dvd_trans ⟨d, by ring⟩ h16))]
      exact h2
    · rintro ⟨hmod, h2⟩
      have hdvd : 16 * d ∣ p - 1 :=
        dvd_sub_one_of_mod_eq264 (by have := hd.pos; omega) hp.pos hmod
      refine ⟨hp, dvd_trans (⟨4 * d, by ring⟩ : 4 ∣ 16 * d) hdvd, hdvd, ?_, by simp⟩
      rw [div_four_eq_of_mod_sixteen
        (mod_sixteen_eq_one_of_dvd hp (dvd_trans ⟨d, by ring⟩ hdvd))] at h2
      exact h2

/-- Membership in the split set of `K2MN 4 (16 d) 1`, arithmetically, outside `E`. -/
theorem mem_splitPrimesLe_K2MN_four_sixteen_mul266 {d : ℕ} (hd : Odd d) {E : Finset ℕ}
    (hE : ∀ {p : ℕ}, p.Prime → p ∉ E →
      (splitCompletely (K2MN 4 (16 * d) 1) p ↔
        p % (16 * d) = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1))
    {p X : ℕ} (hp : p.Prime) (hpE : p ∉ E) :
    p ∈ splitPrimesLe (K2MN 4 (16 * d) 1) X ↔
      p ≤ X ∧ p % (16 * d) = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1 := by
  rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨-, hX⟩, -, hs⟩
    exact ⟨hX, (hE hp hpE).mp hs⟩
  · rintro ⟨hX, h16, h2⟩
    exact ⟨⟨hp.pos, hX⟩, hp, (hE hp hpE).mpr ⟨h16, h2⟩⟩

/-! ## 3. θ-density limits of the split sets at `n = 16 d` -/

theorem theta_fcyc_one_sixteen_mul266 {d : ℕ} (hd : Odd d) :
    Tendsto (fun X : ℕ => thetaSplitK (Fcyc2 1 (16 * d) 1) X / (X : ℝ)) atTop
      (𝓝 (1 / Nat.totient (16 * d))) := by
  haveI : NumberField (Fcyc2 1 (16 * d) 1) :=
    numberField_fcyc2 (by norm_num) (sixteen_mul_ne_zero266 hd) 1
  have hcyc : IsCyclotomicExtension {16 * d} ℚ (Fcyc2 1 (16 * d) 1) := by
    have h := isCyclotomicExtension_fcyc2 (m := 1) (n := 16 * d) (by norm_num)
      (sixteen_mul_ne_zero266 hd) 1
    rwa [Nat.lcm_one_left] at h
  haveI := hcyc
  haveI : IsGalois ℚ (Fcyc2 1 (16 * d) 1) :=
    IsCyclotomicExtension.isGalois {16 * d} ℚ (Fcyc2 1 (16 * d) 1)
  have h := thetaSplit_div_tendsto_of_PIT (Fcyc2 1 (16 * d) 1)
    (primeIdealTheoremHyp_all220 (Fcyc2 1 (16 * d) 1))
  rwa [finrank_fcyc2_one_sixteen_mul266 hd] at h

theorem theta_K2MN_four_sixteen_mul266 {d : ℕ} (hd : Odd d) :
    Tendsto (fun X : ℕ => thetaSplitK (K2MN 4 (16 * d) 1) X / (X : ℝ)) atTop
      (𝓝 (1 / ((2 : ℝ) * Nat.totient (16 * d)))) := by
  have h16d : 16 * d ≠ 0 := sixteen_mul_ne_zero266 hd
  haveI : NumberField (K2MN 4 (16 * d) 1) :=
    numberField_K2MN (by norm_num) h16d (by norm_num : (1 : ℤ) ≠ 0)
  haveI : IsGalois ℚ (K2MN 4 (16 * d) 1) :=
    isGalois_K2MN (by norm_num) h16d (by norm_num : (1 : ℤ) ≠ 0)
  have h := thetaSplit_div_tendsto_of_PIT (K2MN 4 (16 * d) 1)
    (primeIdealTheoremHyp_K2MN_of_idealCounting (by norm_num) h16d
      (by norm_num : (1 : ℤ) ≠ 0))
  rw [finrank_K2MN_four_sixteen_mul266 hd] at h
  have hcast : ((2 * Nat.totient (16 * d) : ℕ) : ℝ) = (2 : ℝ) * Nat.totient (16 * d) := by
    push_cast
    ring
  rwa [hcast] at h

/-! ## 4. The general admissible core at odd `M`

`core266 M X = {p ≤ X : p prime, p ≡ 1 (16), p ≢ 1 (ℓ) ∀ ℓ ∣ M, 2^{p/4} ≠ 1}`.
The `∀ ℓ` condition is expanded by inclusion–exclusion over `M.primeFactors`
(§5), using the cyclotomic/`K2MN` split sets at `16 * ∏ t` (§2–3). -/

/-- The admissible core at modulus `M`. -/
noncomputable def core266 (M X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ p % 16 = 1 ∧ (∀ ℓ ∈ M.primeFactors, p % ℓ ≠ 1 % ℓ) ∧
      (2 : ZMod p) ^ (p / 4) ≠ 1)

theorem mem_core266 {M p X : ℕ} :
    p ∈ core266 M X ↔ p ≤ X ∧ p.Prime ∧ p % 16 = 1 ∧
      (∀ ℓ ∈ M.primeFactors, p % ℓ ≠ 1 % ℓ) ∧ (2 : ZMod p) ^ (p / 4) ≠ 1 := by
  rw [core266, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem core266_mono {M X Y : ℕ} (hXY : X ≤ Y) : core266 M X ⊆ core266 M Y := by
  intro p hp
  rw [mem_core266] at hp ⊢
  exact ⟨le_trans hp.1 hXY, hp.2⟩

/-- Primes `p ≤ X` with `p ≡ 1 (mod n)`. -/
noncomputable def aSet266 (n X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % n = 1)

/-- Primes `p ≤ X` with `p ≡ 1 (mod n)` and `2` a fourth power mod `p`. -/
noncomputable def bSet266 (n X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ p % n = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1)

theorem mem_aSet266 {n p X : ℕ} :
    p ∈ aSet266 n X ↔ p ≤ X ∧ p.Prime ∧ p % n = 1 := by
  rw [aSet266, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem mem_bSet266 {n p X : ℕ} :
    p ∈ bSet266 n X ↔ p ≤ X ∧ p.Prime ∧ p % n = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1 := by
  rw [bSet266, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- `p % n = 1` and `p ≡ 1 (mod n)` agree when `1 < n`. -/
theorem mod_eq_one_iff_modEq266 {n p : ℕ} (hn : 1 < n) : p % n = 1 ↔ p ≡ 1 [MOD n] := by
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt hn
  show p % n = 1 ↔ p % n = 1 % n
  rw [h1]

/-- A product of odd numbers is odd. -/
theorem odd_prod266 {t : Finset ℕ} (ht : ∀ ℓ ∈ t, Odd ℓ) : Odd (∏ ℓ ∈ t, ℓ) := by
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Odd.mul (ht a (Finset.mem_insert_self a s))
      (ih fun ℓ hℓ => ht ℓ (Finset.mem_insert_of_mem hℓ))

/-- Every prime factor of an odd number is odd. -/
theorem odd_of_mem_primeFactors266 {M ℓ : ℕ} (hM : Odd M) (hℓ : ℓ ∈ M.primeFactors) :
    Odd ℓ := by
  obtain ⟨hℓp, hℓdvd, -⟩ := Nat.mem_primeFactors.mp hℓ
  rcases hℓp.eq_two_or_odd with h2 | hodd
  · exact absurd (even_iff_two_dvd.mpr (h2 ▸ hℓdvd)) (Nat.not_even_iff_odd.2 hM)
  · exact Nat.odd_iff.mpr hodd

/-- `p ≡ 1 (mod ∏ t)` iff `p ≡ 1 (mod ℓ)` for every `ℓ ∈ t`, for `t` a finset of primes. -/
theorem modEq_one_prod_iff266 {t : Finset ℕ} (ht : ∀ ℓ ∈ t, ℓ.Prime) {p : ℕ} :
    p ≡ 1 [MOD ∏ ℓ ∈ t, ℓ] ↔ ∀ ℓ ∈ t, p ≡ 1 [MOD ℓ] := by
  induction t using Finset.induction with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' : a.Prime := ht a (Finset.mem_insert_self a s)
    have hs' : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => ht ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime a (∏ ℓ ∈ s, ℓ) := by
      rw [Nat.coprime_prod_right_iff]
      intro ℓ hℓ
      exact (Nat.coprime_primes ha' (hs' ℓ hℓ)).mpr (by rintro rfl; exact ha hℓ)
    rw [Finset.forall_mem_insert, ← ih hs']
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).symm

/-- For `t` a finset of odd primes: `p ≡ 1 (mod 16 ∏ t)` iff `p ≡ 1 (mod 16)` and
`p ≡ 1 (mod ℓ)` for every `ℓ ∈ t`. -/
theorem modEq_sixteen_mul_prod_iff266 {t : Finset ℕ} (ht : ∀ ℓ ∈ t, ℓ.Prime)
    (htodd : Odd (∏ ℓ ∈ t, ℓ)) {p : ℕ} :
    p ≡ 1 [MOD 16 * ∏ ℓ ∈ t, ℓ] ↔ p ≡ 1 [MOD 16] ∧ ∀ ℓ ∈ t, p ≡ 1 [MOD ℓ] := by
  have hcop : Nat.Coprime 16 (∏ ℓ ∈ t, ℓ) := by
    rw [show 16 = 2 ^ 4 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact htodd.coprime_two_left
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, modEq_one_prod_iff266 ht]

/-- Pointwise inclusion–exclusion: the indicator of `∀ ℓ ∈ S, p % ℓ ≠ 1 % ℓ` is the
alternating sum of the indicators of `∀ ℓ ∈ t, p % ℓ = 1 % ℓ` over `t ⊆ S`. -/
theorem indicator_forall_ne266 (S : Finset ℕ) (p : ℕ) :
    (if ∀ ℓ ∈ S, p % ℓ ≠ 1 % ℓ then (1 : ℝ) else 0) =
      ∑ t ∈ S.powerset, (-1 : ℝ) ^ t.card *
        (if ∀ ℓ ∈ t, p % ℓ = 1 % ℓ then (1 : ℝ) else 0) := by
  have hL : (if ∀ ℓ ∈ S, p % ℓ ≠ 1 % ℓ then (1 : ℝ) else 0) =
      ∏ ℓ ∈ S, (if p % ℓ ≠ 1 % ℓ then (1 : ℝ) else 0) := by
    rw [Finset.prod_boole]
  have h := Finset.prod_one_add (s := S)
    (f := fun ℓ : ℕ => -(if p % ℓ = 1 % ℓ then (1 : ℝ) else 0))
  have hP : ∏ ℓ ∈ S, (1 + -(if p % ℓ = 1 % ℓ then (1 : ℝ) else 0)) =
      ∏ ℓ ∈ S, (if p % ℓ ≠ 1 % ℓ then (1 : ℝ) else 0) :=
    Finset.prod_congr rfl fun ℓ _ => by by_cases hℓ : p % ℓ = 1 % ℓ <;> simp [hℓ]
  have hR : ∀ t ∈ S.powerset,
      ∏ ℓ ∈ t, -(if p % ℓ = 1 % ℓ then (1 : ℝ) else 0) =
      (-1 : ℝ) ^ t.card * (if ∀ ℓ ∈ t, p % ℓ = 1 % ℓ then (1 : ℝ) else 0) := by
    intro t _
    rw [Finset.prod_neg, Finset.prod_boole]
  rw [hL, ← hP, h]
  exact Finset.sum_congr rfl hR

/-- The signed indicator sum, multiplied by a weight: a corollary of
`indicator_forall_ne266`. -/
theorem sum_pow_indicator_mul266 (S : Finset ℕ) (p : ℕ) (w : ℝ) :
    ∑ t ∈ S.powerset, (-1 : ℝ) ^ t.card *
        (if ∀ ℓ ∈ t, p % ℓ = 1 % ℓ then w else 0) =
      if ∀ ℓ ∈ S, p % ℓ ≠ 1 % ℓ then w else 0 := by
  have h1 : ∀ t : Finset ℕ, (-1 : ℝ) ^ t.card * (if ∀ ℓ ∈ t, p % ℓ = 1 % ℓ then w else 0) =
      (-1 : ℝ) ^ t.card * (if ∀ ℓ ∈ t, p % ℓ = 1 % ℓ then (1 : ℝ) else 0) * w := by
    intro t
    by_cases h : ∀ ℓ ∈ t, p % ℓ = 1 % ℓ <;> simp [h]
  rw [Finset.sum_congr rfl fun t _ => h1 t, ← Finset.sum_mul, ← indicator_forall_ne266 S p]
  by_cases h : ∀ ℓ ∈ S, p % ℓ ≠ 1 % ℓ <;> simp [h]
/-- Primes `p ≤ X` with `p ≡ 1 (mod n)` and `2` not a fourth power mod `p`. -/
noncomputable def cSet266 (n X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ p % n = 1 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1)

theorem mem_cSet266 {n p X : ℕ} :
    p ∈ cSet266 n X ↔ p ≤ X ∧ p.Prime ∧ p % n = 1 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1 := by
  rw [cSet266, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- `cSet266 n X = aSet266 n X \ bSet266 n X`. -/
theorem cSet266_eq_sdiff266 (n X : ℕ) : cSet266 n X = aSet266 n X \ bSet266 n X := by
  ext p
  rw [mem_cSet266, Finset.mem_sdiff, mem_aSet266, mem_bSet266]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, h3⟩, fun hb => h4 hb.2.2.2⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, h3, fun hq => h4 ⟨h1, h2, h3, hq⟩⟩

/-- **Inclusion–exclusion for the admissible core.** The log-weighted count of
`core266 M X` is the alternating sum, over `t ⊆ M.primeFactors`, of the
log-weighted count of the `K2MN 4 (16 ∏ t) 1` filter `cSet266 (16 ∏ t) X`. -/
theorem sum_core266 {M X : ℕ} (hM : Odd M) :
    ∑ p ∈ core266 M X, Real.log p =
      ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
        ∑ p ∈ cSet266 (16 * ∏ ℓ ∈ t, ℓ) X, Real.log p := by
  have hS : ∀ ℓ ∈ M.primeFactors, ℓ.Prime := fun ℓ hℓ => (Nat.mem_primeFactors.mp hℓ).1
  have hSodd : ∀ ℓ ∈ M.primeFactors, Odd ℓ := fun ℓ hℓ => odd_of_mem_primeFactors266 hM hℓ
  rw [core266, Finset.sum_filter]
  have hinner : ∀ t ∈ M.primeFactors.powerset,
      ∑ p ∈ cSet266 (16 * ∏ ℓ ∈ t, ℓ) X, Real.log p =
      ∑ p ∈ Finset.range (X + 1),
        (if p.Prime ∧ p % (16 * ∏ ℓ ∈ t, ℓ) = 1 ∧ ¬ ((2 : ZMod p) ^ (p / 4) = 1)
          then Real.log p else 0) := by
    intro t _
    rw [cSet266, Finset.sum_filter]
  have hstep : ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
        ∑ p ∈ cSet266 (16 * ∏ ℓ ∈ t, ℓ) X, Real.log p =
      ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
        ∑ p ∈ Finset.range (X + 1),
          (if p.Prime ∧ p % (16 * ∏ ℓ ∈ t, ℓ) = 1 ∧ ¬ ((2 : ZMod p) ^ (p / 4) = 1)
            then Real.log p else 0) :=
    Finset.sum_congr rfl fun t ht => by rw [hinner t ht]
  rw [hstep]
  have hswap : ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
        ∑ p ∈ Finset.range (X + 1),
          (if p.Prime ∧ p % (16 * ∏ ℓ ∈ t, ℓ) = 1 ∧ ¬ ((2 : ZMod p) ^ (p / 4) = 1)
            then Real.log p else 0) =
      ∑ p ∈ Finset.range (X + 1), ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
        (if p.Prime ∧ p % (16 * ∏ ℓ ∈ t, ℓ) = 1 ∧ ¬ ((2 : ZMod p) ^ (p / 4) = 1)
          then Real.log p else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun p hpX => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hpX
  by_cases hP : p.Prime ∧ p % 16 = 1 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1
  · obtain ⟨hpp, h16, hq⟩ := hP
    have hL : (if p.Prime ∧ p % 16 = 1 ∧ (∀ ℓ ∈ M.primeFactors, p % ℓ ≠ 1 % ℓ) ∧
        (2 : ZMod p) ^ (p / 4) ≠ 1 then Real.log p else 0) =
        (if ∀ ℓ ∈ M.primeFactors, p % ℓ ≠ 1 % ℓ then Real.log p else 0) := by
      by_cases hc : ∀ ℓ ∈ M.primeFactors, p % ℓ ≠ 1 % ℓ <;> simp [hpp, h16, hq, hc]
    rw [hL]
    have hterm : ∀ t ∈ M.primeFactors.powerset,
        (-1 : ℝ) ^ t.card *
          (if p.Prime ∧ p % (16 * ∏ ℓ ∈ t, ℓ) = 1 ∧ ¬ ((2 : ZMod p) ^ (p / 4) = 1)
            then Real.log p else 0) =
        (-1 : ℝ) ^ t.card *
          (if ∀ ℓ ∈ t, p % ℓ = 1 % ℓ then Real.log p else 0) := by
      intro t ht
      have htS : t ⊆ M.primeFactors := Finset.mem_powerset.mp ht
      have htP : ∀ ℓ ∈ t, ℓ.Prime := fun ℓ hℓ => hS ℓ (htS hℓ)
      have htodd : Odd (∏ ℓ ∈ t, ℓ) := odd_prod266 fun ℓ hℓ => hSodd ℓ (htS hℓ)
      have hcrt : p % (16 * ∏ ℓ ∈ t, ℓ) = 1 ↔ ∀ ℓ ∈ t, p % ℓ = 1 % ℓ := by
        have hprod : 0 < ∏ ℓ ∈ t, ℓ := Finset.prod_pos fun ℓ hℓ => (htP ℓ hℓ).pos
        rw [mod_eq_one_iff_modEq266 (by omega : 1 < 16 * ∏ ℓ ∈ t, ℓ),
          modEq_sixteen_mul_prod_iff266 htP htodd]
        constructor
        · rintro ⟨-, hall⟩
          exact hall
        · intro hall
          exact ⟨(mod_eq_one_iff_modEq266 (by norm_num : 1 < 16)).mp h16, hall⟩
      congr 1
      by_cases hc : ∀ ℓ ∈ t, p % ℓ = 1 % ℓ
      · have hmod : p % (16 * ∏ ℓ ∈ t, ℓ) = 1 := hcrt.mpr hc
        rw [if_pos ⟨hpp, hmod, hq⟩, if_pos hc]
      · have hmod : p % (16 * ∏ ℓ ∈ t, ℓ) ≠ 1 := fun h => hc (hcrt.mp h)
        rw [if_neg fun h => hmod h.2.1, if_neg hc]
    rw [Finset.sum_congr rfl hterm]
    exact (sum_pow_indicator_mul266 M.primeFactors p (Real.log p)).symm
  · have hL : (if p.Prime ∧ p % 16 = 1 ∧ (∀ ℓ ∈ M.primeFactors, p % ℓ ≠ 1 % ℓ) ∧
        (2 : ZMod p) ^ (p / 4) ≠ 1 then Real.log p else 0) = 0 := by
      rw [if_neg]
      rintro ⟨h1, h2, -, h4⟩
      exact hP ⟨h1, h2, h4⟩
    rw [hL]
    refine (Finset.sum_eq_zero fun t ht => ?_).symm
    rw [if_neg, mul_zero]
    rintro ⟨hpp, hmod, hq⟩
    exact hP ⟨hpp, mod_sixteen_of_mod_sixteen_mul266 hmod, hq⟩

/-! ## 5. The density of the core: `(1/16) ∏_{ℓ ∣ M} (1 - 1/(ℓ-1))`

The alternating sum over `t ⊆ M.primeFactors` of the `cSet` densities
`1/(2 φ(16 ∏ t))` is the Euler-type product `(1/16) ∏ (1 - 1/(ℓ-1))`; every factor
is positive because the primes `ℓ ∣ M` are odd (`ℓ ≥ 3`, so `ℓ - 1 ≥ 2`). -/

/-- `φ(∏ t) = ∏ (ℓ - 1)` for `t` a finset of primes. -/
theorem totient_prod_primes266 {t : Finset ℕ} (ht : ∀ ℓ ∈ t, ℓ.Prime) :
    Nat.totient (∏ ℓ ∈ t, ℓ) = ∏ ℓ ∈ t, (ℓ - 1) := by
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha' : a.Prime := ht a (Finset.mem_insert_self a s)
    have hs' : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => ht ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime a (∏ ℓ ∈ s, ℓ) := by
      rw [Nat.coprime_prod_right_iff]
      intro ℓ hℓ
      exact (Nat.coprime_primes ha' (hs' ℓ hℓ)).mpr (by rintro rfl; exact ha hℓ)
    rw [Nat.totient_mul hcop, ih hs', Nat.totient_prime ha']

/-- `φ(16 ∏ t) = 8 ∏ (ℓ - 1)` for `t` a finset of odd primes. -/
theorem totient_sixteen_mul_prod266 {t : Finset ℕ} (ht : ∀ ℓ ∈ t, ℓ.Prime)
    (htodd : Odd (∏ ℓ ∈ t, ℓ)) :
    Nat.totient (16 * ∏ ℓ ∈ t, ℓ) = 8 * ∏ ℓ ∈ t, (ℓ - 1) := by
  have hcop : Nat.Coprime 16 (∏ ℓ ∈ t, ℓ) := by
    rw [show 16 = 2 ^ 4 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact htodd.coprime_two_left
  rw [Nat.totient_mul hcop, totient_sixteen266, totient_prod_primes266 ht]

/-- The alternating sum of the `cSet` densities `1/(2 φ(16 ∏ t))` over
`t ⊆ S` is the core density `(1/16) ∏_{ℓ ∈ S} (1 - 1/(ℓ - 1))`. -/
theorem sum_totient_inv266 {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (hSodd : ∀ ℓ ∈ S, Odd ℓ) :
    ∑ t ∈ S.powerset, (-1 : ℝ) ^ t.card * (1 / (2 * Nat.totient (16 * ∏ ℓ ∈ t, ℓ))) =
      (1 / 16) * ∏ ℓ ∈ S, (1 - 1 / ((ℓ : ℝ) - 1)) := by
  have hcast : ∀ t ∈ S.powerset, ((Nat.totient (16 * ∏ ℓ ∈ t, ℓ) : ℕ) : ℝ) =
      8 * ∏ ℓ ∈ t, ((ℓ : ℝ) - 1) := by
    intro t ht
    have htS : t ⊆ S := Finset.mem_powerset.mp ht
    have htP : ∀ ℓ ∈ t, ℓ.Prime := fun ℓ hℓ => hS ℓ (htS hℓ)
    have htod : Odd (∏ ℓ ∈ t, ℓ) := odd_prod266 fun ℓ hℓ => hSodd ℓ (htS hℓ)
    rw [totient_sixteen_mul_prod266 htP htod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod]
    congr 1
    exact Finset.prod_congr rfl fun ℓ hℓ => by
      rw [Nat.cast_sub (htP ℓ hℓ).one_le, Nat.cast_one]
  have hterm : ∀ t ∈ S.powerset,
      (-1 : ℝ) ^ t.card * (1 / (2 * Nat.totient (16 * ∏ ℓ ∈ t, ℓ))) =
      (1 / 16) * ((-1 : ℝ) ^ t.card * ∏ ℓ ∈ t, (1 / ((ℓ : ℝ) - 1))) := by
    intro t ht
    rw [hcast t ht]
    have hP : (∏ ℓ ∈ t, ((ℓ : ℝ) - 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun ℓ hℓ => ?_
      have h2 := (hS ℓ (Finset.mem_powerset.mp ht hℓ)).two_le
      have h2' : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h2
      linarith
    rw [Finset.prod_div_distrib, Finset.prod_const_one, one_div]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hneg : ∀ t : Finset ℕ,
      ∏ ℓ ∈ t, (-(1 / ((ℓ : ℝ) - 1))) =
        (-1 : ℝ) ^ t.card * ∏ ℓ ∈ t, (1 / ((ℓ : ℝ) - 1)) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha,
        pow_succ]
      ring
  have h := Finset.prod_one_add (s := S) (f := fun ℓ : ℕ => -(1 / ((ℓ : ℝ) - 1)))
  have htarget : ∏ ℓ ∈ S, (1 - 1 / ((ℓ : ℝ) - 1)) =
      ∑ t ∈ S.powerset, ∏ ℓ ∈ t, -(1 / ((ℓ : ℝ) - 1)) := by
    rw [← h]
    exact Finset.prod_congr rfl fun ℓ _ => by rw [sub_eq_add_neg]
  rw [htarget]
  exact Finset.sum_congr rfl fun t _ => (hneg t).symm

/-- **θ-bookkeeping at a single `d`:** the log-weighted count of `cSet266 (16 d)`
differs from `θ_{ℚ(ζ_{16 d})} - θ_{K2MN 4 (16 d) 1}` by a constant. -/
theorem theta_bookkeeping_c266 {d : ℕ} (hd : Odd d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      |(∑ p ∈ cSet266 (16 * d) X, Real.log p) -
        (thetaSplitK (Fcyc2 1 (16 * d) 1) X - thetaSplitK (K2MN 4 (16 * d) 1) X)| ≤ C := by
  obtain ⟨EK, h2EK, hK⟩ := exists_exception_set_K2MN_four_sixteen_mul266 hd
  have hE0 : 0 ≤ ∑ p ∈ EK ∪ d.primeFactors ∪ {2}, Real.log p :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  refine ⟨2 * ∑ p ∈ EK ∪ d.primeFactors ∪ {2}, Real.log p, by linarith, ?_⟩
  intro X
  set E : Finset ℕ := EK ∪ d.primeFactors ∪ {2} with hE
  have hEK : EK ⊆ E := by
    rw [hE]
    exact (Finset.subset_union_left (s₁ := EK) (s₂ := d.primeFactors)).trans
      (Finset.subset_union_left (s₁ := EK ∪ d.primeFactors) (s₂ := {2}))
  have hdF : d.primeFactors ⊆ E := by
    rw [hE]
    exact (Finset.subset_union_right (s₁ := EK) (s₂ := d.primeFactors)).trans
      (Finset.subset_union_left (s₁ := EK ∪ d.primeFactors) (s₂ := {2}))
  have h2 : 2 ∈ E := by rw [hE]; simp
  have hpl : ∀ {p : ℕ}, p.Prime → p ∉ E → ¬ p ∣ 16 * d := by
    intro p hpp hpE hpd
    have hpd' : p ∣ 2 ^ 4 * d := by rwa [show (16 : ℕ) = 2 ^ 4 by norm_num] at hpd
    rcases hpp.dvd_mul.mp hpd' with h | h
    · have h2d : p ∣ 2 := hpp.dvd_of_dvd_pow h
      have hle := Nat.le_of_dvd (by norm_num) h2d
      have hp2 : p = 2 := le_antisymm hle hpp.two_le
      exact hpE (hp2 ▸ h2)
    · exact hpE (hdF (Nat.mem_primeFactors.mpr ⟨hpp, h, ne_zero_of_odd266 hd⟩))
  have hA : aSet266 (16 * d) X \ E = splitPrimesLe (Fcyc2 1 (16 * d) 1) X \ E := by
    ext p
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, hpE⟩
      rw [mem_aSet266] at hp
      obtain ⟨hX, hpp, h16⟩ := hp
      exact ⟨(mem_splitPrimesLe_fcyc_one_sixteen_mul266 hd hpp (hpl hpp hpE)).mpr
        ⟨hX, dvd_sub_one_of_mod_eq264 (Nat.mul_pos (by norm_num) hd.pos) hpp.pos h16⟩, hpE⟩
    · rintro ⟨hp, hpE⟩
      rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
      obtain ⟨⟨-, hX⟩, hpp, hs⟩ := hp
      exact ⟨mem_aSet266.mpr ⟨hX, hpp, mod_sixteen_mul_eq_one_of_dvd266 hd hpp
        ((splitCompletely_fcyc_one_sixteen_mul266 hd hpp (hpl hpp hpE)).mp hs)⟩, hpE⟩
  have hB : bSet266 (16 * d) X \ E = splitPrimesLe (K2MN 4 (16 * d) 1) X \ E := by
    ext p
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, hpE⟩
      rw [mem_bSet266] at hp
      obtain ⟨hX, hpp, h16, h2q⟩ := hp
      exact ⟨(mem_splitPrimesLe_K2MN_four_sixteen_mul266 hd hK hpp
        (fun h => hpE (hEK h))).mpr ⟨hX, h16, h2q⟩, hpE⟩
    · rintro ⟨hp, hpE⟩
      rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
      obtain ⟨⟨-, hX⟩, hpp, hs⟩ := hp
      obtain ⟨h16, h2q⟩ := (hK hpp (fun h => hpE (hEK h))).mp hs
      exact ⟨mem_bSet266.mpr ⟨hX, hpp, h16, h2q⟩, hpE⟩
  have h1 := abs_sum_sub_le_of_eq_sdiff264 (s := aSet266 (16 * d) X)
    (t := splitPrimesLe (Fcyc2 1 (16 * d) 1) X) (E := E) hA
  have h2' := abs_sum_sub_le_of_eq_sdiff264 (s := bSet266 (16 * d) X)
    (t := splitPrimesLe (K2MN 4 (16 * d) 1) X) (E := E) hB
  have hc : ∑ p ∈ cSet266 (16 * d) X, Real.log p =
      ∑ p ∈ aSet266 (16 * d) X, Real.log p - ∑ p ∈ bSet266 (16 * d) X, Real.log p := by
    rw [cSet266_eq_sdiff266]
    have h := Finset.sum_sdiff (f := fun p : ℕ => Real.log p)
      (s₁ := bSet266 (16 * d) X) (s₂ := aSet266 (16 * d) X) (by
        intro p hp
        rw [mem_bSet266] at hp
        exact mem_aSet266.mpr ⟨hp.1, hp.2.1, hp.2.2.1⟩)
    linarith
  rw [hc]
  unfold thetaSplitK
  have hdecomp : (∑ p ∈ aSet266 (16 * d) X, Real.log p -
        ∑ p ∈ bSet266 (16 * d) X, Real.log p) -
      (∑ p ∈ splitPrimesLe (Fcyc2 1 (16 * d) 1) X, Real.log p -
        ∑ p ∈ splitPrimesLe (K2MN 4 (16 * d) 1) X, Real.log p) =
      ((∑ p ∈ aSet266 (16 * d) X, Real.log p) -
        ∑ p ∈ splitPrimesLe (Fcyc2 1 (16 * d) 1) X, Real.log p) -
      ((∑ p ∈ bSet266 (16 * d) X, Real.log p) -
        ∑ p ∈ splitPrimesLe (K2MN 4 (16 * d) 1) X, Real.log p) := by ring
  rw [hdecomp]
  calc |((∑ p ∈ aSet266 (16 * d) X, Real.log p) -
          ∑ p ∈ splitPrimesLe (Fcyc2 1 (16 * d) 1) X, Real.log p) -
        ((∑ p ∈ bSet266 (16 * d) X, Real.log p) -
          ∑ p ∈ splitPrimesLe (K2MN 4 (16 * d) 1) X, Real.log p)|
      ≤ |(∑ p ∈ aSet266 (16 * d) X, Real.log p) -
          ∑ p ∈ splitPrimesLe (Fcyc2 1 (16 * d) 1) X, Real.log p| +
        |(∑ p ∈ bSet266 (16 * d) X, Real.log p) -
          ∑ p ∈ splitPrimesLe (K2MN 4 (16 * d) 1) X, Real.log p| := abs_sub _ _
    _ ≤ ∑ p ∈ E, Real.log p + ∑ p ∈ E, Real.log p := add_le_add h1 h2'
    _ = 2 * ∑ p ∈ E, Real.log p := by ring

/-- **θ-bookkeeping for the general core.** The log-weighted count of
`core266 M X` differs from the alternating sum of the `cSet` θ-differences by a
constant (a finite sum of the per-`d` books over `t ⊆ M.primeFactors`). -/
theorem theta_bookkeeping266 {M : ℕ} (hM : Odd M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      |(∑ p ∈ core266 M X, Real.log p) -
        ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
          (thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
           thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X)| ≤ C := by
  have hsingle : ∀ t ∈ M.primeFactors.powerset, ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      |(∑ p ∈ cSet266 (16 * ∏ ℓ ∈ t, ℓ) X, Real.log p) -
        (thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
         thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X)| ≤ C := by
    intro t ht
    have htS : t ⊆ M.primeFactors := Finset.mem_powerset.mp ht
    have htod : Odd (∏ ℓ ∈ t, ℓ) :=
      odd_prod266 fun ℓ hℓ => odd_of_mem_primeFactors266 hM (htS hℓ)
    obtain ⟨C, hC, hb⟩ := theta_bookkeeping_c266 htod
    exact ⟨C, hC, hb⟩
  let C : Finset ℕ → ℝ := fun t =>
    if ht : t ⊆ M.primeFactors then Classical.choose (hsingle t (Finset.mem_powerset.mpr ht))
    else 0
  have hCeq : ∀ t (ht : t ⊆ M.primeFactors),
      C t = Classical.choose (hsingle t (Finset.mem_powerset.mpr ht)) := by
    intro t ht
    simp only [C]
    exact dif_pos ht
  refine ⟨∑ t ∈ M.primeFactors.powerset, C t, ?_, ?_⟩
  · refine Finset.sum_nonneg fun t ht => ?_
    rw [hCeq t (Finset.mem_powerset.mp ht)]
    exact (Classical.choose_spec (hsingle t (Finset.mem_powerset.mpr (Finset.mem_powerset.mp ht)))).1
  · intro X
    rw [sum_core266 hM]
    have hstep : ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
          (∑ p ∈ cSet266 (16 * ∏ ℓ ∈ t, ℓ) X, Real.log p) -
        ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
          (thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
           thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X) =
        ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
          ((∑ p ∈ cSet266 (16 * ∏ ℓ ∈ t, ℓ) X, Real.log p) -
           (thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
            thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hstep]
    calc |∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
          ((∑ p ∈ cSet266 (16 * ∏ ℓ ∈ t, ℓ) X, Real.log p) -
           (thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
            thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X))|
        ≤ ∑ t ∈ M.primeFactors.powerset, |(-1 : ℝ) ^ t.card *
          ((∑ p ∈ cSet266 (16 * ∏ ℓ ∈ t, ℓ) X, Real.log p) -
           (thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
            thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ M.primeFactors.powerset,
          |(∑ p ∈ cSet266 (16 * ∏ ℓ ∈ t, ℓ) X, Real.log p) -
           (thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
            thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X)| := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [abs_mul]
          simp
      _ ≤ ∑ t ∈ M.primeFactors.powerset, C t := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [hCeq t (Finset.mem_powerset.mp ht)]
          exact (Classical.choose_spec
            (hsingle t (Finset.mem_powerset.mpr (Finset.mem_powerset.mp ht)))).2 X

/-- **θ-density of the general core:**
`θ_{core M}(x)/x → (1/16) ∏_{ℓ ∣ M} (1 - 1/(ℓ-1))`. -/
theorem theta_core266_div_tendsto {M : ℕ} (hM : Odd M) :
    Tendsto (fun X : ℕ => (∑ p ∈ core266 M X, Real.log p) / (X : ℝ)) atTop
      (𝓝 ((1 / 16) * ∏ ℓ ∈ M.primeFactors, (1 - 1 / ((ℓ : ℝ) - 1)))) := by
  obtain ⟨C, hC0, hbook⟩ := theta_bookkeeping266 hM
  have hS : ∀ ℓ ∈ M.primeFactors, ℓ.Prime := fun ℓ hℓ => (Nat.mem_primeFactors.mp hℓ).1
  have hSodd : ∀ ℓ ∈ M.primeFactors, Odd ℓ := fun ℓ hℓ => odd_of_mem_primeFactors266 hM hℓ
  have hsingle : ∀ t ∈ M.primeFactors.powerset,
      Tendsto (fun X : ℕ => (thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
        thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X) / (X : ℝ)) atTop
        (𝓝 (1 / (2 * Nat.totient (16 * ∏ ℓ ∈ t, ℓ)))) := by
    intro t ht
    have htS : t ⊆ M.primeFactors := Finset.mem_powerset.mp ht
    have htod : Odd (∏ ℓ ∈ t, ℓ) := odd_prod266 fun ℓ hℓ => hSodd ℓ (htS hℓ)
    have h1 := theta_fcyc_one_sixteen_mul266 htod
    have h2 := theta_K2MN_four_sixteen_mul266 htod
    have h := h1.sub h2
    have hlim : (1 : ℝ) / Nat.totient (16 * ∏ ℓ ∈ t, ℓ) -
        1 / ((2 : ℝ) * Nat.totient (16 * ∏ ℓ ∈ t, ℓ)) =
        1 / (2 * Nat.totient (16 * ∏ ℓ ∈ t, ℓ)) := by
      have hne : ((Nat.totient (16 * ∏ ℓ ∈ t, ℓ) : ℕ) : ℝ) ≠ 0 := by
        have hpos : 0 < Nat.totient (16 * ∏ ℓ ∈ t, ℓ) :=
          Nat.totient_pos.mpr (Nat.mul_pos (by norm_num)
            (Finset.prod_pos fun ℓ hℓ => (hS ℓ (htS hℓ)).pos))
        exact_mod_cast hpos.ne'
      field_simp
      ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards with X
    rw [sub_div]
  have hdens : Tendsto (fun X : ℕ =>
      (∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
        (thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
         thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X)) / (X : ℝ))
      atTop (𝓝 ((1 / 16) * ∏ ℓ ∈ M.primeFactors, (1 - 1 / ((ℓ : ℝ) - 1)))) := by
    have hcomb : Tendsto (fun X : ℕ =>
        ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
          ((thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
            thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X) / (X : ℝ)))
        atTop (𝓝 (∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
          (1 / (2 * Nat.totient (16 * ∏ ℓ ∈ t, ℓ))))) :=
      tendsto_finsetSum _ fun t ht => (hsingle t ht).const_mul _
    rw [sum_totient_inv266 hS hSodd] at hcomb
    refine hcomb.congr' ?_
    filter_upwards with X
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => (mul_div_assoc _ _ _).symm
  have herr : Tendsto (fun X : ℕ => ((∑ p ∈ core266 M X, Real.log p) -
      ∑ t ∈ M.primeFactors.powerset, (-1 : ℝ) ^ t.card *
        (thetaSplitK (Fcyc2 1 (16 * ∏ ℓ ∈ t, ℓ) 1) X -
         thetaSplitK (K2MN 4 (16 * ∏ ℓ ∈ t, ℓ) 1) X)) / (X : ℝ))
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
  have hsum := herr.add hdens
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX1
  have hX0 : (X : ℝ) ≠ 0 := by
    have : X ≠ 0 := by omega
    exact_mod_cast this
  rw [← add_div]
  congr 1
  ring

/-- Positivity of the core density at odd `M`: every `ℓ ∣ M` is an odd prime,
`ℓ ≥ 3`, so `1 - 1/(ℓ-1) ≥ 1/2 > 0`. -/
theorem theta_core266_pos {M : ℕ} (hM : Odd M) :
    0 < (1 / 16) * ∏ ℓ ∈ M.primeFactors, (1 - 1 / ((ℓ : ℝ) - 1)) := by
  have hfac : ∀ ℓ ∈ M.primeFactors, 0 < 1 - 1 / ((ℓ : ℝ) - 1) := by
    intro ℓ hℓ
    have hℓp : ℓ.Prime := (Nat.mem_primeFactors.mp hℓ).1
    have hℓodd : Odd ℓ := odd_of_mem_primeFactors266 hM hℓ
    have h3 : 3 ≤ ℓ := by
      have h2 := hℓp.two_le
      have hne : ℓ ≠ 2 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hℓodd
        omega
      omega
    have h3' : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
    have h2' : (2 : ℝ) ≤ (ℓ : ℝ) - 1 := by linarith
    have h1 : 1 / ((ℓ : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2'
    linarith
  have hprod : 0 < ∏ ℓ ∈ M.primeFactors, (1 - 1 / ((ℓ : ℝ) - 1)) :=
    Finset.prod_pos hfac
  linarith

/-- **Eventual linear bounds** for the general core, from the density limit: for
`c < (1/16) ∏ (1 - 1/(ℓ-1)) < C`, eventually `c·X ≤ θ X ≤ C·X`. -/
theorem theta_bounds266 {M : ℕ} (hM : Odd M) {c C : ℝ}
    (hc : c < (1 / 16) * ∏ ℓ ∈ M.primeFactors, (1 - 1 / ((ℓ : ℝ) - 1)))
    (hC : (1 / 16) * ∏ ℓ ∈ M.primeFactors, (1 - 1 / ((ℓ : ℝ) - 1)) < C) :
    ∀ᶠ X : ℕ in atTop,
      c * X ≤ ∑ p ∈ core266 M X, Real.log p ∧
      ∑ p ∈ core266 M X, Real.log p ≤ C * X := by
  have hmem : ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ core266 M X, Real.log p) / (X : ℝ) ∈ Set.Ioo c C :=
    (theta_core266_div_tendsto hM).eventually (isOpen_Ioo.mem_nhds ⟨hc, hC⟩)
  filter_upwards [hmem, eventually_ge_atTop 1] with X hX hX1
  rw [Set.mem_Ioo] at hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  exact ⟨le_of_lt ((lt_div_iff₀ hX0).mp hX.1), le_of_lt ((div_lt_iff₀ hX0).mp hX.2)⟩

/-- **Geometric-block divergence for the general core** (the Phase 262/264 block
lemma with the core set; parameters `c, C` free with `C < 2c`). -/
theorem tendsto_coreRecip266_atTop {M : ℕ} {c C : ℝ} (hc : 0 < c) (hCc : C < 2 * c)
    (hbound : ∀ᶠ X : ℕ in atTop,
      c * X ≤ ∑ p ∈ core266 M X, Real.log p ∧
      ∑ p ∈ core266 M X, Real.log p ≤ C * X) :
    Tendsto (fun X : ℕ => ∑ p ∈ core266 M X, (1 : ℝ) / p) atTop atTop := by
  have hδ : 0 < 2 * c - C := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hbound
  obtain ⟨N0, hN0⟩ : ∃ N0, X0 ≤ 2 ^ N0 := ⟨X0, le_of_lt X0.lt_two_pow_self⟩
  set H : ℝ := ∑ j ∈ Finset.range N0, 1 / ((j : ℝ) + 1) with hH
  have hmono : Monotone fun X : ℕ => ∑ p ∈ core266 M X, (1 : ℝ) / p := by
    intro X Y hXY
    exact Finset.sum_le_sum_of_subset_of_nonneg (core266_mono hXY)
      (fun p _ _ => by positivity)
  refine tendsto_atTop_atTop_of_monotone hmono (fun b => ?_)
  have hlogN : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨N, hbN, hNN0⟩ := ((hlogN.eventually (eventually_ge_atTop
    (b * (2 * Real.log 2) / (2 * c - C) + H + 1))).and
      (eventually_ge_atTop N0)).exists
  refine ⟨2 ^ N, ?_⟩
  have hstep : ∀ j : ℕ,
      (∑ p ∈ core266 M (2 ^ (j + 1)) \ core266 M (2 ^ j), (1 : ℝ) / p) =
      (∑ p ∈ core266 M (2 ^ (j + 1)), (1 : ℝ) / p) -
      (∑ p ∈ core266 M (2 ^ j), (1 : ℝ) / p) := by
    intro j
    have hsub : core266 M (2 ^ j) ⊆ core266 M (2 ^ (j + 1)) :=
      core266_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have h := Finset.sum_sdiff (f := fun p : ℕ => (1 : ℝ) / p) hsub
    linarith
  have htel : ∑ j ∈ Finset.Ico N0 N,
      (∑ p ∈ core266 M (2 ^ (j + 1)) \ core266 M (2 ^ j), (1 : ℝ) / p) =
      ∑ p ∈ core266 M (2 ^ N), (1 : ℝ) / p -
        ∑ p ∈ core266 M (2 ^ N0), (1 : ℝ) / p := by
    rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_Ico_eq_sub _ hNN0]
    have h1 : ∑ k ∈ Finset.range N,
        ((∑ p ∈ core266 M (2 ^ (k + 1)), (1 : ℝ) / p) -
        (∑ p ∈ core266 M (2 ^ k), (1 : ℝ) / p)) =
        ∑ p ∈ core266 M (2 ^ N), (1 : ℝ) / p -
          ∑ p ∈ core266 M (2 ^ 0), (1 : ℝ) / p :=
      Finset.sum_range_sub (fun k : ℕ => ∑ p ∈ core266 M (2 ^ k), (1 : ℝ) / p) N
    have h0 : ∑ k ∈ Finset.range N0,
        ((∑ p ∈ core266 M (2 ^ (k + 1)), (1 : ℝ) / p) -
        (∑ p ∈ core266 M (2 ^ k), (1 : ℝ) / p)) =
        ∑ p ∈ core266 M (2 ^ N0), (1 : ℝ) / p -
          ∑ p ∈ core266 M (2 ^ 0), (1 : ℝ) / p :=
      Finset.sum_range_sub (fun k : ℕ => ∑ p ∈ core266 M (2 ^ k), (1 : ℝ) / p) N0
    linarith [h1, h0]
  have hper : ∀ j ∈ Finset.Ico N0 N,
      (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
        ∑ p ∈ core266 M (2 ^ (j + 1)) \ core266 M (2 ^ j), (1 : ℝ) / p := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨hjN0, -⟩ := hj
    have hj0 : X0 ≤ 2 ^ j := le_trans hN0 (Nat.pow_le_pow_right (by norm_num) hjN0)
    have hsub : core266 M (2 ^ j) ⊆ core266 M (2 ^ (j + 1)) :=
      core266_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have hθ : (2 * c - C) * (2 : ℝ) ^ j ≤
        ∑ p ∈ core266 M (2 ^ (j + 1)) \ core266 M (2 ^ j), Real.log p := by
      have h1 : c * ((2 ^ (j + 1) : ℕ) : ℝ) ≤
          ∑ p ∈ core266 M (2 ^ (j + 1)), Real.log p :=
        (hX0 _ (le_trans hj0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))).1
      have h2 : ∑ p ∈ core266 M (2 ^ j), Real.log p ≤ C * ((2 ^ j : ℕ) : ℝ) :=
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
    have hK : (0 : ℝ) < ((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1) := by positivity
    have hterm : ∀ p ∈ core266 M (2 ^ (j + 1)) \ core266 M (2 ^ j),
        Real.log p / (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) ≤ (1 : ℝ) / p := by
      intro p hp
      obtain ⟨hp1, -⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpX, hpp, -⟩ := mem_core266.mp hp1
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
    have hsum : (∑ p ∈ core266 M (2 ^ (j + 1)) \ core266 M (2 ^ j),
          Real.log p) /
          (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) ≤
        ∑ p ∈ core266 M (2 ^ (j + 1)) \ core266 M (2 ^ j), (1 : ℝ) / p := by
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
  have hharm : Real.log ((N : ℝ) + 1) - H ≤
      ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) :=
      log_succ_le_sum_range_inv262 N
    have h2 : ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) =
        ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) - H := by
      rw [hH]
      exact Finset.sum_Ico_eq_sub _ hNN0
    linarith
  have hblock : ∑ j ∈ Finset.Ico N0 N,
      (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
      ∑ p ∈ core266 M (2 ^ N), (1 : ℝ) / p := by
    have hnonneg : (0 : ℝ) ≤ ∑ p ∈ core266 M (2 ^ N0), (1 : ℝ) / p :=
      Finset.sum_nonneg fun p _ => by positivity
    have h1 : ∑ j ∈ Finset.Ico N0 N,
        (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
        ∑ j ∈ Finset.Ico N0 N,
          (∑ p ∈ core266 M (2 ^ (j + 1)) \ core266 M (2 ^ j), (1 : ℝ) / p) :=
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

/-! ## 6. Admissibility at `k = -2^i` for `i ≡ 2 (mod 4)`, general `i`

The `∀ℓ` criterion of Phase 265 (`..._forall_mod_ne_one265`) is general in `i`;
the core `core266 (oddPartN i)` supplies exactly the hypotheses, and its θ-density
is positive for every odd `M`. -/

/-- **Admissibility at `k = -2^i`, `i ≡ 2 (mod 4)`, from `p ≢ 1 (mod ℓ)` for every
prime `ℓ ∣ oddPartN i`** (Phase 265's criterion, restated). -/
theorem admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_forall_mod_ne_one266 {i p : ℕ}
    (hi : i % 4 = 2) (hp : p.Prime) (h16 : p % 16 = 1)
    (h4 : (2 : ZMod p) ^ (p / 4) ≠ 1)
    (hpi : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ oddPartN i → p % ℓ ≠ 1 % ℓ) :
    p ∈ admissibleFourPrimes (-((2 : ℤ) ^ i)) :=
  admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_forall_mod_ne_one265 hi hp h16 h4 hpi

/-- **`AdmRecipDivergesFour (-2^i)` for `i ≡ 2 (mod 4)`**: the admissible-set
reciprocal sum diverges, from the positive θ-density of `core266 (oddPartN i)`. -/
theorem admRecipDivergesFour_neg_two_pow_of_two_mod_four266 {i : ℕ} (hi : i % 4 = 2) :
    AdmRecipDivergesFour (-((2 : ℤ) ^ i)) := by
  have hi0 : i ≠ 0 := by omega
  have hM : Odd (oddPartN i) := odd_oddPartN hi0
  have hM0 : oddPartN i ≠ 0 := hM.pos.ne'
  set D : ℝ := (1 / 16) * ∏ ℓ ∈ (oddPartN i).primeFactors, (1 - 1 / ((ℓ : ℝ) - 1))
    with hD
  have hDpos : 0 < D := theta_core266_pos hM
  have hbounds : ∀ᶠ X : ℕ in atTop,
      (3 / 4 * D) * X ≤ ∑ p ∈ core266 (oddPartN i) X, Real.log p ∧
      ∑ p ∈ core266 (oddPartN i) X, Real.log p ≤ (5 / 4 * D) * X :=
    theta_bounds266 hM (by rw [hD]; linarith) (by rw [hD]; linarith)
  have hdiv : Tendsto (fun X : ℕ => ∑ p ∈ core266 (oddPartN i) X, (1 : ℝ) / p)
      atTop atTop :=
    tendsto_coreRecip266_atTop (c := 3 / 4 * D) (C := 5 / 4 * D)
      (by linarith) (by linarith) hbounds
  refine tendsto_atTop_mono (fun X => ?_) hdiv
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
  intro p hp
  rw [Finset.mem_filter]
  rw [mem_core266] at hp
  exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp.1),
    admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_forall_mod_ne_one266 hi
      hp.2.1 hp.2.2.1 hp.2.2.2.2 fun ℓ hℓ hℓd =>
        hp.2.2.2.1 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓd, hM0⟩)⟩

/-- **`MainDivergesFour (-2^i)` for `i ≡ 2 (mod 4)`**: consumer of Phase 257
applied to the proved supply and the core density. -/
theorem mainDivergesFour_neg_two_pow_of_two_mod_four266 {i : ℕ} (hi : i % 4 = 2) :
    MainDivergesFour (-((2 : ℤ) ^ i)) :=
  mainDivergesFour_of_ppowHyp_admRecip257 (PPowHyp219_neg_two_pow (i := i))
    (admRecipDivergesFour_neg_two_pow_of_two_mod_four266 hi)

/-- **Capstone: `MainDivergesFour (-2^i)` for every `i ≥ 1`** (odd `i` and `4 ∣ i`
are Phase 258, `i ≡ 2 (mod 4)` is `mainDivergesFour_neg_two_pow_of_two_mod_four266`). -/
theorem mainDivergesFour_neg_two_pow_all266 {i : ℕ} (hi : 1 ≤ i) :
    MainDivergesFour (-((2 : ℤ) ^ i)) := by
  rcases Nat.even_or_odd i with he | ho
  · have h2 : i % 2 = 0 := Nat.even_iff.mp he
    by_cases h4 : i % 4 = 2
    · exact mainDivergesFour_neg_two_pow_of_two_mod_four266 h4
    · exact mainDivergesFour_neg_two_pow_of_four_dvd hi (by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega)
  · exact mainDivergesFour_neg_two_pow_of_odd ho

end

end ProofGen.Erdos479

