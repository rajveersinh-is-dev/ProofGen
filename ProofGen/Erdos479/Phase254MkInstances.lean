module

public import ProofGen.Erdos479.Phase253OrbitDensityZero
public import ProofGen.Erdos479.Phase95SubfieldBridge
public import ProofGen.Erdos479.Phase71SquareTests
public import ProofGen.Erdos479.Phase252OrbitSquareCube

/-!
# Erdős Problem 479: Phase 254 — the N1 converse and `[Mk 3 6] = [Mk 3 10] = 12`

Plan source: `research/wave13/WALL_KUMMER3.md` target W1.

## What is proved here

* `sqfInt_eq_one_or_neg_three_of_quadDisc_natAbs_dvd_six`: arithmetic
  reduction: if `|quadDisc d| ∣ 6` then `d ∈ {1, −3}`.
* `not_exists_sq_fcyc13_of_sqfInt237`: `k` is not a square in `Fcyc 1 3 k`
  unless `sqfInt k ∈ {1, −3}` (T-sq, Phase 71, at `(m,n) = (1,3)`).
* `finrank_adjoin_betaMk_sq237`: `[Fcyc⟮β²⟯ : Fcyc] = 3` for non-cube `k`
  (Lemma D1, Phase 65).
* `not_exists_sq_adjoin_betaMk_sq237`: the norm trick: `β²` is not a square
  in `Fcyc⟮β²⟯` (else `ŵ = β³` has norm `N` with `(N/k)² = k`, i.e. `k` is a
  square in `Fcyc`).
* `finrank_Mk_over_adjoin_betaMk_sq237`: `[Mk 3 k : Fcyc⟮β²⟯] = 2`.
* `finrank_Mk_three_eq_twelve_of237` and `finrank_Mk_three_eq_twelve_iff237`:
  the N1 converse and the full classification
  `[Mk 3 k : ℚ] = 12 ↔ sqfInt k ∉ {1, −3} ∧ ¬ IsCube k`.
* `finrank_Mk_three_six254`, `finrank_Mk_three_ten254`: the two instances
  `[Mk 3 6 : ℚ] = [Mk 3 10 : ℚ] = 12`.

Erdős 479 is **OPEN**: no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial

/-! ## 1. Arithmetic reduction: `|quadDisc d| ∣ 6` forces `d ∈ {1, −3}` -/

/-- `|quadDisc d| ∣ 6` forces `d ∈ {1, −3}` for `d ≠ 0`: either `d % 4 = 1` and
`|d| ∣ 6`, hence `|d| ≤ 6` and `d ≡ 1 mod 4` leaves only `1, −3`, or
`4·|d| ∣ 6`, impossible. -/
theorem sqfInt_eq_one_or_neg_three_of_quadDisc_natAbs_dvd_six {d : ℤ} (hd : d ≠ 0)
    (h : (quadDisc d).natAbs ∣ 6) : d = 1 ∨ d = -3 := by
  rw [quadDisc_natAbs] at h
  split_ifs at h with hmod
  · -- `d % 4 = 1` and `|d| ∣ 6`: `|d| ≤ 6`, then finite case check
    have hle : d.natAbs ≤ 6 := Nat.le_of_dvd (by norm_num) h
    have hb : -6 ≤ d ∧ d ≤ 6 := by
      have habs : |d| ≤ (6 : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hle
      simpa using abs_le.mp habs
    obtain ⟨hb1, hb2⟩ := hb
    interval_cases d <;> norm_num at hmod <;> norm_num at h <;> norm_num
  · -- `4·|d| ∣ 6`: impossible
    exfalso
    have h4 : (4 : ℕ) ∣ 6 := dvd_trans (dvd_mul_right 4 d.natAbs) h
    norm_num at h4

/-! ## 2. Integer casts through `Fcyc` -/

/-- `ℤ`-casts and `ℚ`-casts agree in `Fcyc`: `(n : Fcyc) = algebraMap ℚ Fcyc (n : ℚ)`. -/
theorem intCast_fcyc_eq_ratCast {ℓ : ℕ} {k : ℤ} (n : ℤ) :
    (n : Fcyc 1 ℓ k) = algebraMap ℚ (Fcyc 1 ℓ k) (n : ℚ) := by
  norm_num

/-! ## 3. No square in `Fcyc 1 3 k` unless `sqfInt k ∈ {1, −3}` -/

/-- **T-sq at `(1,3)`**: if `k` is a square in `Fcyc 1 3 k` then
`|quadDisc (sqfInt k)| ∣ 6`, hence `sqfInt k ∈ {1, −3}`. -/
theorem not_exists_sq_fcyc13_of_sqfInt237 {k : ℤ} (hk : k ≠ 0)
    (h1 : sqfInt k ≠ 1) (hm3 : sqfInt k ≠ -3) :
    ¬ ∃ x : Fcyc 1 3 k, x ^ 2 = algebraMap ℚ (Fcyc 1 3 k) (k : ℚ) := by
  rintro ⟨x, hx⟩
  have hdvd := (exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond
    (m := 1) (n := 3) (by norm_num) (by norm_num) (k := k) (a := k) hk).mp ⟨x, hx⟩
  rw [Nat.lcm_one_left, show 2 * 3 = 6 by norm_num] at hdvd
  rcases sqfInt_eq_one_or_neg_three_of_quadDisc_natAbs_dvd_six (sqfInt_ne_zero k) hdvd
    with h | h
  · exact h1 h
  · exact hm3 h

/-! ## 4. `[Fcyc⟮β²⟯ : Fcyc] = 3` for non-cube `k` -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **`[Fcyc⟮β²⟯ : Fcyc] = 3`** when `k` is not a cube in `ℚ`: Lemma D1 at
`q = 3` with `η = ζ₆²` a primitive cube root of unity in `Fcyc`. -/
theorem finrank_adjoin_betaMk_sq237 {k : ℤ} (hk : k ≠ 0)
    (hkpow : ∀ t : ℚ, t ^ 3 ≠ (k : ℚ)) :
    Module.finrank (Fcyc 1 3 k)
      (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}) = 3 := by
  set zF : Fcyc 1 3 k :=
    ⟨zetaK 1 3 k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ with hzF
  have hzprim : IsPrimitiveRoot zF (2 * Nat.lcm 1 3) :=
    isPrimitiveRoot_subtype (zetaK_prim one_ne_zero (by norm_num) k)
  have hη : IsPrimitiveRoot (zF ^ 2) 3 :=
    hzprim.pow (by rw [Nat.lcm_one_left]; omega) (by rw [Nat.lcm_one_left])
  have hy_pow : (betaMk 3 k ^ 2) ^ 3 =
      algebraMap (Fcyc 1 3 k) (Mk 3 k) (k : Fcyc 1 3 k) := by
    rw [← pow_mul, show 2 * 3 = 6 by norm_num]
    exact betaMk_pow_two_mul (ℓ := 3) (by norm_num) hk
  have hy_int : IsIntegral (Fcyc 1 3 k) (betaMk 3 k ^ 2) := by
    have h1 : IsIntegral ℤ (betaMk 3 k ^ 2) :=
      (isIntegral_betaMk (ℓ := 3) (by norm_num) hk).pow 2
    exact h1.tower_top
  have hnotpow : ¬ ∃ x : Fcyc 1 3 k, x ^ 3 = (k : Fcyc 1 3 k) := by
    rintro ⟨x, hx⟩
    exact not_exists_pow_k_fcyc (ℓ := 3) (by norm_num) (by norm_num) hk hkpow
      ⟨x, by rw [hx, intCast_fcyc_eq_ratCast]⟩
  rw [finrank_adjoin_prime_pow_order (q := 3) (by norm_num)
    (by exact_mod_cast hk : (k : Fcyc 1 3 k) ≠ 0) (zF ^ 2) hη hy_int hy_pow, ite_eq_right hnotpow]

/-! ## 5. The norm trick: `β²` is not a square in `Fcyc⟮β²⟯` -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Norm trick.** If `β²` were a square `z²` in `F' = Fcyc⟮β²⟯`, then
`z = ±β` in `Mk`, so `β ∈ F'`, `ŵ = β³ ∈ F'` satisfies `ŵ² = k`, and
`(N(ŵ)/k)² = k` in `Fcyc` (`N(ŵ)² = N(ŵ²) = k^[F':Fcyc] = k³`), i.e. `k` is a
square in `Fcyc` — contradicting T-sq when `sqfInt k ∉ {1, −3}`. -/
theorem not_exists_sq_adjoin_betaMk_sq237 {k : ℤ} (hk : k ≠ 0)
    (h1 : sqfInt k ≠ 1) (hm3 : sqfInt k ≠ -3)
    (hkpow : ∀ t : ℚ, t ^ 3 ≠ (k : ℚ)) :
    ¬ ∃ z : IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2},
        z ^ 2 = ⟨betaMk 3 k ^ 2,
          IntermediateField.subset_adjoin (Fcyc 1 3 k) _ (Set.mem_singleton _)⟩ := by
  rintro ⟨z, hzsq⟩
  have hFY : Module.finrank (Fcyc 1 3 k)
      (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}) = 3 :=
    finrank_adjoin_betaMk_sq237 hk hkpow
  have hz2 : (z : Mk 3 k) ^ 2 = (betaMk 3 k) ^ 2 := by
    have h := congrArg Subtype.val hzsq
    simpa using h
  have hz : (z : Mk 3 k) = betaMk 3 k ∨ (z : Mk 3 k) = -betaMk 3 k :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hz2
  have hβmem : (betaMk 3 k : Mk 3 k) ∈
      (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2} :
        IntermediateField (Fcyc 1 3 k) (Mk 3 k)) := by
    rcases hz with hz | hz
    · have h : (z : Mk 3 k) ∈ (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2} :
          IntermediateField (Fcyc 1 3 k) (Mk 3 k)) := z.2
      rwa [hz] at h
    · have h' : betaMk 3 k = -(z : Mk 3 k) := by rw [hz]; ring
      have h2 : -(z : Mk 3 k) ∈ (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2} :
          IntermediateField (Fcyc 1 3 k) (Mk 3 k)) := neg_mem z.2
      convert h2 using 1
  let ŵ : IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2} :=
    ⟨(betaMk 3 k) ^ 3, pow_mem hβmem 3⟩
  -- `ŵ² = k` in `F'`
  have hŵsq : ŵ ^ 2 = algebraMap (Fcyc 1 3 k)
      (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}) (k : Fcyc 1 3 k) := by
    apply Subtype.ext
    show ((betaMk 3 k) ^ 3) ^ 2 = algebraMap (Fcyc 1 3 k) (Mk 3 k) (k : Fcyc 1 3 k)
    rw [show ((betaMk 3 k) ^ 3) ^ 2 = (betaMk 3 k) ^ (2 * 3) by ring]
    exact betaMk_pow_two_mul (ℓ := 3) (by norm_num) hk
  -- the norm computation
  have hnorm : (Algebra.norm (Fcyc 1 3 k) ŵ) ^ 2 = (k : Fcyc 1 3 k) ^ 3 := by
    have h1' : (Algebra.norm (Fcyc 1 3 k) ŵ) ^ 2 =
        Algebra.norm (Fcyc 1 3 k) (ŵ ^ 2) := (map_pow _ _ 2).symm
    have hfree : Module.Free (Fcyc 1 3 k)
        (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}) :=
      Module.Free.of_divisionRing _ _
    rw [h1', hŵsq, Algebra.norm_algebraMap, hFY]
  have hkF : (k : Fcyc 1 3 k) ≠ 0 := by exact_mod_cast hk
  have hk2 : (k : Fcyc 1 3 k) ^ 2 ≠ 0 := pow_ne_zero 2 hkF
  have hx : (Algebra.norm (Fcyc 1 3 k) ŵ / (k : Fcyc 1 3 k)) ^ 2 = (k : Fcyc 1 3 k) := by
    rw [div_pow, hnorm, div_eq_iff hk2]
    ring
  exact not_exists_sq_fcyc13_of_sqfInt237 hk h1 hm3
    ⟨_, by rw [← intCast_fcyc_eq_ratCast]; exact hx⟩

/-! ## 6. `[Mk 3 k : Fcyc⟮β²⟯] = 2` -/

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **`[Mk 3 k : Fcyc⟮β²⟯] = 2`**: `β²` generates a degree-`3` subfield of `Mk`
and `[Mk : Fcyc] ≤ 6`, so the degree over `Fcyc⟮β²⟯` is at most `2`; it is not
`1` because `β ∉ Fcyc⟮β²⟯` by the norm trick (`β` would make `β²` a square). -/
theorem finrank_Mk_over_adjoin_betaMk_sq237 {k : ℤ} (hk : k ≠ 0)
    (h1 : sqfInt k ≠ 1) (hm3 : sqfInt k ≠ -3)
    (hkpow : ∀ t : ℚ, t ^ 3 ≠ (k : ℚ)) :
    Module.finrank (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}) (Mk 3 k) = 2 := by
  let F' : IntermediateField (Fcyc 1 3 k) (Mk 3 k) :=
    IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}
  let a : F' := ⟨betaMk 3 k ^ 2,
    IntermediateField.subset_adjoin (Fcyc 1 3 k) _ (Set.mem_singleton _)⟩
  have hne : ¬ ∃ x : F', x ^ 2 = a :=
    not_exists_sq_adjoin_betaMk_sq237 hk h1 hm3 hkpow
  have hmul : Module.finrank (Fcyc 1 3 k) F' * Module.finrank F' (Mk 3 k) =
      Module.finrank (Fcyc 1 3 k) (Mk 3 k) :=
    Module.finrank_mul_finrank (Fcyc 1 3 k) F' (Mk 3 k)
  have h3 : Module.finrank (Fcyc 1 3 k) F' = 3 := finrank_adjoin_betaMk_sq237 hk hkpow
  have hle6 : Module.finrank (Fcyc 1 3 k) (Mk 3 k) ≤ 6 := finrank_Mk_over_Fcyc_three_le237 hk
  have hle2 : Module.finrank F' (Mk 3 k) ≤ 2 := by
    have h := hmul
    rw [h3] at h
    rw [← h] at hle6
    exact Nat.le_of_mul_le_mul_left hle6 (by norm_num)
  have hne0 : Module.finrank F' (Mk 3 k) ≠ 0 := by
    intro h0
    have h := hmul
    rw [h3, h0, mul_zero] at h
    have hpos : 0 < Module.finrank (Fcyc 1 3 k) (Mk 3 k) := Module.finrank_pos
    omega
  have hne1 : Module.finrank F' (Mk 3 k) ≠ 1 := by
    intro hone
    have hgen : ∀ w : Mk 3 k, ∃ c : F', c • (1 : Mk 3 k) = w :=
      (finrank_eq_one_iff_of_ne_zero' (1 : Mk 3 k) one_ne_zero).mp hone
    obtain ⟨c, hc⟩ := hgen (betaMk 3 k)
    have hc' : (c : Mk 3 k) = betaMk 3 k := by
      rw [← hc]
      exact Algebra.algebraMap_eq_smul_one c
    have hca : c ^ 2 = a := by
      apply FaithfulSMul.algebraMap_injective F' (Mk 3 k)
      rw [map_pow]
      change (c : Mk 3 k) ^ 2 = betaMk 3 k ^ 2
      rw [hc']
    exact hne ⟨c, hca⟩
  change Module.finrank F' (Mk 3 k) = 2
  omega

/-! ## 7. Cubes in `ℚ` and the `2`-adic non-cube test -/

/-- `k : ℤ` is a cube in `ℚ`. -/
def IsCube (k : ℤ) : Prop := ∃ t : ℚ, t ^ 3 = (k : ℚ)

/-- `0` is a cube. -/
theorem isCube_zero : IsCube 0 := ⟨0, by norm_num⟩

/-- `padicValRat 2 6 = 1`. -/
theorem padicValRat_two_six254 : padicValRat 2 (6 : ℚ) = 1 := by
  have h6 : (6 : ℚ) = 2 * 3 := by norm_num
  rw [h6, padicValRat.mul (by norm_num) (by norm_num)]
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by norm_num : (1 : ℕ) < 2)
  have h3 : padicValRat 2 (3 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 2)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
  rw [h2, h3, add_zero]

/-- `padicValRat 2 10 = 1`. -/
theorem padicValRat_two_ten254 : padicValRat 2 (10 : ℚ) = 1 := by
  have h10 : (10 : ℚ) = 2 * 5 := by norm_num
  rw [h10, padicValRat.mul (by norm_num) (by norm_num)]
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by norm_num : (1 : ℕ) < 2)
  have h5 : padicValRat 2 (5 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 2)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
  rw [h2, h5, add_zero]

/-- **`2`-adic non-cube test:** if `k ≠ 0` and `3 ∤ v₂(k)` then `k` is not a
cube in `ℚ` (Phase 66 criterion `exists_pow_rat_iff_forall_dvd` at `q = 3`,
`r = 2`). -/
theorem not_isCube_of_padicValRat_two_not_dvd {k : ℤ} (hk : k ≠ 0)
    (h : ¬ (3 : ℤ) ∣ padicValRat 2 (k : ℚ)) : ¬ IsCube k := by
  rintro ⟨t, ht⟩
  exact h ((exists_pow_rat_iff_forall_dvd (q := 3) (by norm_num) (by norm_num)
    (by exact_mod_cast hk)).mp ⟨t, ht⟩ 2 (by norm_num))

/-- `6` is not a cube in `ℚ` (`v₂ 6 = 1`). -/
theorem not_isCube_six254 : ¬ IsCube (6 : ℤ) := by
  refine not_isCube_of_padicValRat_two_not_dvd (by norm_num) ?_
  have h : padicValRat 2 ((6 : ℤ) : ℚ) = 1 := by
    push_cast
    exact padicValRat_two_six254
  rw [h]
  norm_num

/-- `10` is not a cube in `ℚ` (`v₂ 10 = 1`). -/
theorem not_isCube_ten254 : ¬ IsCube (10 : ℤ) := by
  refine not_isCube_of_padicValRat_two_not_dvd (by norm_num) ?_
  have h : padicValRat 2 ((10 : ℤ) : ℚ) = 1 := by
    push_cast
    exact padicValRat_two_ten254
  rw [h]
  norm_num

/-! ## 8. The N1 converse: `[Mk 3 k : ℚ] = 12` and the classification -/

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **`[Mk 3 k : ℚ] = 12`** for `k ≠ 0`, `sqfInt k ∉ {1, −3}` and `k` not a
cube: the tower
`[Mk : ℚ] = [Fcyc : ℚ] · ([Mk : Fcyc⟮β²⟯] · [Fcyc⟮β²⟯ : Fcyc]) = 2 · (2 · 3)`. -/
theorem finrank_Mk_three_eq_twelve_of237 {k : ℤ} (hk : k ≠ 0)
    (h1 : sqfInt k ≠ 1) (hm3 : sqfInt k ≠ -3)
    (hkpow : ∀ t : ℚ, t ^ 3 ≠ (k : ℚ)) :
    Module.finrank ℚ (Mk 3 k) = 12 := by
  have hFY : Module.finrank (Fcyc 1 3 k)
      (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}) = 3 :=
    finrank_adjoin_betaMk_sq237 hk hkpow
  have hY : Module.finrank
      (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}) (Mk 3 k) = 2 :=
    finrank_Mk_over_adjoin_betaMk_sq237 hk h1 hm3 hkpow
  have hF : Module.finrank (Fcyc 1 3 k) (Mk 3 k) = 6 := by
    have : Module.Free (Fcyc 1 3 k)
        (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}) :=
      Module.Free.of_divisionRing _ _
    have : Module.Free
        (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}) (Mk 3 k) :=
      Module.Free.of_divisionRing _ _
    have h := Module.finrank_mul_finrank (Fcyc 1 3 k)
      (IntermediateField.adjoin (Fcyc 1 3 k) {betaMk 3 k ^ 2}) (Mk 3 k)
    rw [hFY, hY] at h
    calc Module.finrank (Fcyc 1 3 k) (Mk 3 k) = 3 * 2 := h.symm
      _ = 6 := by norm_num
  have hfcyc : Module.finrank ℚ (Fcyc 1 3 k) = 2 := by
    rw [finrank_fcyc one_ne_zero (by norm_num) k, Nat.lcm_one_left]
    decide
  have : Module.Free ℚ (Fcyc 1 3 k) := Module.Free.of_divisionRing _ _
  have : Module.Free (Fcyc 1 3 k) (Mk 3 k) := Module.Free.of_divisionRing _ _
  rw [← Module.finrank_mul_finrank ℚ (Fcyc 1 3 k) (Mk 3 k), hfcyc, hF]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Full classification** `[Mk 3 k : ℚ] = 12 ↔ sqfInt k ∉ {1, −3} ∧ ¬ IsCube k`.
The forward direction is Phase 253
(`finrank_Mk_three_lt_twelve_of_sqfInt_or_rat_cube237`), the converse is §8; at
`k = 0` both sides are false (`[Mk 3 0 : ℚ] = 2`). -/
theorem finrank_Mk_three_eq_twelve_iff237 (k : ℤ) :
    Module.finrank ℚ (Mk 3 k) = 12 ↔
      sqfInt k ≠ 1 ∧ sqfInt k ≠ -3 ∧ ¬ IsCube k := by
  by_cases hk : k = 0
  · subst hk
    have hβ0 : betaK 1 3 0 = 1 := by
      apply Subtype.ext
      show betaC 3 0 = (1 : ℂ)
      simp [betaC]
    have h1 : Module.finrank (Fcyc 1 3 0) (Mk 3 0) = 1 := by
      show Module.finrank (Fcyc 1 3 0)
        (IntermediateField.adjoin (Fcyc 1 3 0) {betaK 1 3 0}) = 1
      rw [IntermediateField.finrank_adjoin_simple_eq_one_iff, hβ0]
      exact one_mem _
    have hfr0 : Module.finrank ℚ (Mk 3 0) = 2 := by
      rw [← Module.finrank_mul_finrank ℚ (Fcyc 1 3 0) (Mk 3 0), h1, mul_one]
      rw [finrank_fcyc one_ne_zero (by norm_num) 0, Nat.lcm_one_left]
      decide
    constructor
    · intro h12
      rw [hfr0] at h12
      exact absurd h12 (by norm_num)
    · rintro ⟨-, -, hnc⟩
      exact absurd isCube_zero hnc
  · constructor
    · intro h12
      refine ⟨?_, ?_, ?_⟩
      · intro h
        exact absurd h12
          (finrank_Mk_three_lt_twelve_of_sqfInt_or_rat_cube237 hk (Or.inl h)).ne
      · intro h
        exact absurd h12
          (finrank_Mk_three_lt_twelve_of_sqfInt_or_rat_cube237 hk (Or.inr (Or.inl h))).ne
      · rintro ⟨t, ht⟩
        exact absurd h12 (finrank_Mk_three_lt_twelve_of_rat_cube237 hk ht).ne
    · rintro ⟨h1, hm3, hnc⟩
      exact finrank_Mk_three_eq_twelve_of237 hk h1 hm3 (fun t ht => hnc ⟨t, ht⟩)

/-! ## 9. The two instances `[Mk 3 6 : ℚ] = [Mk 3 10 : ℚ] = 12` -/

/-- **`[Mk 3 6 : ℚ] = 12`** (`sqfInt 6 = 6`, `6` not a cube). -/
theorem finrank_Mk_three_six254 : Module.finrank ℚ (Mk 3 (6 : ℤ)) = 12 := by
  have hsq : Squarefree (6 : ℕ) := by
    have h : Squarefree ((2 : ℕ) * 3) := by
      rw [Nat.squarefree_mul (by norm_num)]
      exact ⟨(by norm_num : Nat.Prime 2).squarefree,
        (by norm_num : Nat.Prime 3).squarefree⟩
    simpa using h
  have h6 : sqfInt (6 : ℤ) = 6 :=
    sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using hsq)
  refine finrank_Mk_three_eq_twelve_of237 (by norm_num) ?_ ?_ ?_
  · rw [h6]
    norm_num
  · rw [h6]
    norm_num
  · intro t ht
    exact not_isCube_six254 ⟨t, ht⟩

/-- **`[Mk 3 10 : ℚ] = 12`** (`sqfInt 10 = 10`, `10` not a cube). -/
theorem finrank_Mk_three_ten254 : Module.finrank ℚ (Mk 3 (10 : ℤ)) = 12 := by
  have hsq : Squarefree (10 : ℕ) := by
    have h : Squarefree ((2 : ℕ) * 5) := by
      rw [Nat.squarefree_mul (by norm_num)]
      exact ⟨(by norm_num : Nat.Prime 2).squarefree,
        (by norm_num : Nat.Prime 5).squarefree⟩
    simpa using h
  have h10 : sqfInt (10 : ℤ) = 10 :=
    sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using hsq)
  refine finrank_Mk_three_eq_twelve_of237 (by norm_num) ?_ ?_ ?_
  · rw [h10]
    norm_num
  · rw [h10]
    norm_num
  · intro t ht
    exact not_isCube_ten254 ⟨t, ht⟩

end ProofGen.Erdos479
