module

public import ProofGen.Erdos479.Phase251WithinMin
public import ProofGen.Erdos479.Phase252OrbitSquareCube

/-!
# Erdős Problem 479: Phase 253 — the ℓ = 3 degree bound `≤ 12`, the `−3s²`
refutation, and the exact `ℓ = 3` within excess

Plan source: `research/wave12/WALL_ORBIT2.md` targets N1 (part), N3, N4.

## What is proved here

* `finrank_Mk_three_le237`: `[Mk 3 k : ℚ] ≤ 12` for `k ≠ 0` (N1, upper half):
  `β ^ 6 = k`, so `β` is a root of `X ^ 6 − k` over `Fcyc 1 3 k`, whose degree
  over `ℚ` is `2`; the tower gives `[Mk : ℚ] ≤ 2 · 6`.
* `finrank_Mk_three_le_six_of_sqfInt237` and
  `finrank_Mk_three_lt_twelve_of_sqfInt237` (N1, `sqfInt` clauses): if
  `sqfInt k ∈ {1, −3}` then `k = t²` resp. `k = −3t²` (`exists_sq_mul_sqfInt`),
  so `[Mk 3 k] ≤ 6 < 12` (Phase 252 square bound / the `−3s²` bound below).
* `finrank_Mk_three_le_eight_of_rat_cube237` and
  `finrank_Mk_three_lt_twelve_of_rat_cube237` (N1, cube clause): if `t³ = k`
  in `ℚ`, then `β` is a root of `X ^ 6 − t³ = (X² − t)(X⁴ + tX² + t²)` over
  `Fcyc`, so `[Mk : Fcyc] ≤ 4` and `[Mk : ℚ] ≤ 8 < 12`.
* `finrank_Mk_three_lt_twelve_of_sqfInt_or_rat_cube237`: the combined forward
  direction of the N1 criterion.
* `finrank_Mk_three_neg_three_sq_le237` and
  `not_orbitKLogFive237_neg_three_sq237` (N3): at `k = −3s²` (`s ≠ 0`),
  `(β³)² = β⁶ = −3s² = (s(2ζ₆−1))²` since `(2ζ₆−1)² = −3` in `Fcyc`; hence
  `β³ = ±s(2ζ₆−1)` and `[Mk : ℚ] ≤ 6 < 12`, so the principal-class margin is
  positive and `OrbitKLogFive237 (−3s²)` is false.
* `withinRemainderFour_three237`, `withinExcessFour251_three237`,
  `withinExcessFour251_three_bounds237` and `cubeDiff_sq_le_of_withinExcess251`
  (N4): the exact `ℓ = 3` expansion.  `withinRemainderFour237 X 3 k` is the
  parity defect `(O₃ % 2)(2 − O₃ % 2)/2 ∈ {0, 1/2}` of the `d = 3` class, and
  the excess `withinExcessFour251 X 3 k = withinOrbitFour237 X 3 k −
  withinRemainder` is exactly `D²/2 − ε` with `D = cubeDiff225 X k` and
  `ε ∈ {0, 1/2}`.  Consequently `WithinExcessLogFive251 k` forces the
  quantitative bound `D² = O(X√X/(log X)^5 + 1)` (necessary only).

## What remains (documented, not proved)

The exact classification of N1,
`[Mk 3 k : ℚ] = 12 ↔ sqfInt k ∉ {1, −3} ∧ ¬ IsCube k`, needs the converse
direction `[Mk 3 k] < 12 → sqfInt k ∈ {1, −3} ∨ IsCube k`, i.e. the
irreducibility analysis of `X ^ 6 − k` over `ℚ(ζ₆)` (field-membership
reductions `k ∈ Fcyc³ ⇒ k ∈ ℚ³` and `k ∈ Fcyc² ⇒ sqfInt k ∈ {1, −3}`); only
the upper bound and the forward direction are proved here.  The general-`ℓ`
principal core of N2 is not attempted.  Erdős 479 is **OPEN**: no infinitude
is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial Filter
open scoped Topology

/-! ## 1. The `ℓ = 3` degree upper bound `[Mk 3 k : ℚ] ≤ 12` -/

/-- In `KMN 1 3 k`, `β ^ 6 = k` (`betaK_pow` at `n = 3`). -/
theorem betaK_three_pow_six237 {k : ℤ} (hk : k ≠ 0) :
    (betaK 1 3 k) ^ 6 = (k : KMN 1 3 k) := by
  have h := betaK_pow (m := 1) (n := 3) (by norm_num : 3 ≠ 0) hk
  rwa [show 2 * 3 = 6 by norm_num] at h

/-- `(minpoly (Fcyc 1 3 k) β).natDegree ≤ 6`: `β` is a root of `X ^ 6 − C k`
over `Fcyc`. -/
theorem natDegree_minpoly_betaK_three_Fcyc_le237 {k : ℤ} (hk : k ≠ 0) :
    (minpoly (Fcyc 1 3 k) (betaK 1 3 k)).natDegree ≤ 6 := by
  have hint : IsIntegral (Fcyc 1 3 k) (betaK 1 3 k) :=
    (isIntegral_betaK_int (by norm_num) hk).tower_top
  have hmonic := minpoly.monic hint
  have hroot : aeval (betaK 1 3 k)
      ((X : (Fcyc 1 3 k)[X]) ^ 6 - C (k : Fcyc 1 3 k)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [betaK_three_pow_six237 hk, intCast_fcyc_eq237, sub_self]
  have hdvd := minpoly.dvd (A := Fcyc 1 3 k) (x := betaK 1 3 k) hroot
  have hq : ((X : (Fcyc 1 3 k)[X]) ^ 6 - C (k : Fcyc 1 3 k)) ≠ 0 :=
    (monic_X_pow_sub_C (k : Fcyc 1 3 k) (by norm_num : (6 : ℕ) ≠ 0)).ne_zero
  have hle := hmonic.natDegree_le_of_dvd hq hdvd
  simpa only [natDegree_X_pow_sub_C] using hle

/-- `[Mk 3 k : Fcyc] ≤ 6` (`Mk = Fcyc⟮β⟯`, `adjoin.finrank` + the minpoly
bound). -/
theorem finrank_Mk_over_Fcyc_three_le237 {k : ℤ} (hk : k ≠ 0) :
    Module.finrank (Fcyc 1 3 k) (Mk 3 k) ≤ 6 := by
  have hint : IsIntegral (Fcyc 1 3 k) (betaK 1 3 k) :=
    (isIntegral_betaK_int (by norm_num) hk).tower_top
  have h := IntermediateField.adjoin.finrank hint
  rw [h]
  exact natDegree_minpoly_betaK_three_Fcyc_le237 hk

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Degree upper bound `[Mk 3 k : ℚ] ≤ 12`** for `k ≠ 0`, by the tower over
`Fcyc` (`[Fcyc : ℚ] = 2`, `[Mk : Fcyc] ≤ 6`). -/
theorem finrank_Mk_three_le237 {k : ℤ} (hk : k ≠ 0) :
    Module.finrank ℚ (Mk 3 k) ≤ 12 := by
  have htower : Module.finrank ℚ (Mk 3 k) =
      Module.finrank ℚ (Fcyc 1 3 k) *
        Module.finrank (Fcyc 1 3 k) (Mk 3 k) :=
    (Module.finrank_mul_finrank ℚ (Fcyc 1 3 k) (Mk 3 k)).symm
  rw [htower]
  have hfcyc : Module.finrank ℚ (Fcyc 1 3 k) = 2 := by
    rw [finrank_fcyc one_ne_zero (by norm_num) k, Nat.lcm_one_left]
    decide
  rw [hfcyc]
  calc 2 * Module.finrank (Fcyc 1 3 k) (Mk 3 k)
      ≤ 2 * 6 := Nat.mul_le_mul_left _ (finrank_Mk_over_Fcyc_three_le237 hk)
    _ = 12 := by norm_num

/-! ## 2. The missing quadratic case: `k = −3s²` (N3)

The `ℓ = 3` case `sqfInt k = −3` of the N1 classification.  In `Fcyc` the
primitive sixth root `z` satisfies `z² − z + 1 = 0`, so `(2z − 1)² = −3`; in
`KMN 1 3 (−3s²)`, `β⁶ = −3s² = (s(2z−1))²`, hence `β³ = ±s(2z−1)` and `β` has
degree `≤ 3` over `Fcyc`, i.e. `[Mk 3 (−3s²) : ℚ] ≤ 6`.  The principal-class
margin at `ℓ = 3` is then `≥ 1/6 − 1/12 = 1/12 > 0`, refuting
`OrbitKLogFive237 (−3s²)`. -/

/-- A primitive sixth root `z` in a field satisfies `z² − z + 1 = 0`. -/
theorem sq_sub_self_add_one_of_isPrimitiveRoot_six {F : Type*} [Field F] {z : F}
    (hz : IsPrimitiveRoot z 6) : z ^ 2 - z + 1 = 0 := by
  have hz6 : z ^ 6 = 1 := hz.pow_eq_one
  have hz3ne : z ^ 3 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hz3sq : (z ^ 3) ^ 2 = 1 := by rw [← pow_mul, show 3 * 2 = 6 by norm_num, hz6]
  have hz3 : z ^ 3 = -1 := by
    have h : (z ^ 3 - 1) * (z ^ 3 + 1) = 0 := by
      have he : (z ^ 3 - 1) * (z ^ 3 + 1) = (z ^ 3) ^ 2 - 1 := by ring
      rw [he, hz3sq]
      ring
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hz3ne
    · linear_combination h1
  have hfac : (z + 1) * (z ^ 2 - z + 1) = 0 := by
    have he : (z + 1) * (z ^ 2 - z + 1) = z ^ 3 + 1 := by ring
    rw [he, hz3]
    ring
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have hzneg : z = -1 := by linear_combination h
    have h2 : z ^ 2 = 1 := by rw [hzneg]; norm_num
    exact hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h2
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd h hz1
  · exact h

/-- A primitive sixth root `z` in a field satisfies `(2z − 1)² = −3`
(from `z² − z + 1 = 0`). -/
theorem sq_two_mul_sub_one_of_isPrimitiveRoot_six {F : Type*} [Field F] {z : F}
    (hz : IsPrimitiveRoot z 6) : (2 * z - 1) ^ 2 = -3 := by
  have hquad := sq_sub_self_add_one_of_isPrimitiveRoot_six hz
  linear_combination 4 * hquad

/-- In `Fcyc 1 3 k`, `(2ζ₆ − 1)² = −3`. -/
theorem sq_two_mul_zetaK_sub_one237 (k : ℤ) :
    (2 * (⟨zetaK 1 3 k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ :
        Fcyc 1 3 k) - 1) ^ 2 = -3 := by
  let z : Fcyc 1 3 k :=
    ⟨zetaK 1 3 k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hzprim : IsPrimitiveRoot z 6 := by
    have h : IsPrimitiveRoot z (2 * Nat.lcm 1 3) :=
      isPrimitiveRoot_subtype (x := z) (zetaK_prim one_ne_zero (by norm_num : 3 ≠ 0) k)
    simpa using h
  exact sq_two_mul_sub_one_of_isPrimitiveRoot_six hzprim

/-- `(minpoly (Fcyc 1 3 (−3s²)) β).natDegree ≤ 3`: `β³ = ± s(2ζ₆ − 1)`, so `β`
is a root of `X³ ∓ C (s(2ζ₆ − 1))` over `Fcyc`. -/
theorem natDegree_minpoly_betaK_neg_three_sq_Fcyc_le237 {s : ℤ} (hs : s ≠ 0) :
    (minpoly (Fcyc 1 3 (-3 * s ^ 2)) (betaK 1 3 (-3 * s ^ 2))).natDegree ≤ 3 := by
  have hk : (-3 * s ^ 2 : ℤ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
  have hint : IsIntegral (Fcyc 1 3 (-3 * s ^ 2)) (betaK 1 3 (-3 * s ^ 2)) :=
    (isIntegral_betaK_int (by norm_num) hk).tower_top
  have hmonic := minpoly.monic hint
  have hzsq : (2 * (⟨zetaK 1 3 (-3 * s ^ 2), IntermediateField.subset_adjoin ℚ _
      (Set.mem_singleton _)⟩ : Fcyc 1 3 (-3 * s ^ 2)) - 1) ^ 2 = -3 :=
    sq_two_mul_zetaK_sub_one237 (-3 * s ^ 2)
  set z : Fcyc 1 3 (-3 * s ^ 2) :=
    ⟨zetaK 1 3 (-3 * s ^ 2), IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    with hzdef
  set W : KMN 1 3 (-3 * s ^ 2) :=
    algebraMap (Fcyc 1 3 (-3 * s ^ 2)) (KMN 1 3 (-3 * s ^ 2)) (2 * z - 1) with hWdef
  have hW2 : W ^ 2 = (-3 : KMN 1 3 (-3 * s ^ 2)) := by
    have h1 : W ^ 2 = algebraMap (Fcyc 1 3 (-3 * s ^ 2)) (KMN 1 3 (-3 * s ^ 2))
        ((2 * z - 1) ^ 2) := by rw [hWdef, map_pow]
    rw [h1, hzsq]
    have h2 := intCast_fcyc_eq237 (ℓ := 3) (k := -3 * s ^ 2) (-3)
    simpa using h2
  have hSW : ((s : KMN 1 3 (-3 * s ^ 2)) * W) ^ 2 =
      -3 * (s : KMN 1 3 (-3 * s ^ 2)) ^ 2 := by
    rw [mul_pow, hW2]
    ring
  have hbeta6' : (betaK 1 3 (-3 * s ^ 2)) ^ 6 =
      -3 * (s : KMN 1 3 (-3 * s ^ 2)) ^ 2 := by
    rw [betaK_three_pow_six237 hk]
    push_cast
    ring
  have hfac : ((betaK 1 3 (-3 * s ^ 2)) ^ 3 - (s : KMN 1 3 (-3 * s ^ 2)) * W) *
      ((betaK 1 3 (-3 * s ^ 2)) ^ 3 + (s : KMN 1 3 (-3 * s ^ 2)) * W) = 0 := by
    have he : ((betaK 1 3 (-3 * s ^ 2)) ^ 3 - (s : KMN 1 3 (-3 * s ^ 2)) * W) *
        ((betaK 1 3 (-3 * s ^ 2)) ^ 3 + (s : KMN 1 3 (-3 * s ^ 2)) * W) =
        ((betaK 1 3 (-3 * s ^ 2)) ^ 3) ^ 2 - ((s : KMN 1 3 (-3 * s ^ 2)) * W) ^ 2 := by
      ring
    rw [he, show ((betaK 1 3 (-3 * s ^ 2)) ^ 3) ^ 2 =
        (betaK 1 3 (-3 * s ^ 2)) ^ 6 by ring, hbeta6', hSW, sub_self]
  have hmap_s : algebraMap (Fcyc 1 3 (-3 * s ^ 2)) (KMN 1 3 (-3 * s ^ 2))
      (s : Fcyc 1 3 (-3 * s ^ 2)) = (s : KMN 1 3 (-3 * s ^ 2)) :=
    intCast_fcyc_eq237 s
  rcases mul_eq_zero.mp hfac with hcase | hcase
  · -- `β³ = s·W`: `β` is a root of `X³ − C (s(2ζ₆ − 1))`.
    have hb3 : (betaK 1 3 (-3 * s ^ 2)) ^ 3 =
        (s : KMN 1 3 (-3 * s ^ 2)) * W := sub_eq_zero.mp hcase
    have hroot : aeval (betaK 1 3 (-3 * s ^ 2))
        ((X : (Fcyc 1 3 (-3 * s ^ 2))[X]) ^ 3 - C (s * (2 * z - 1))) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      rw [hb3, map_mul, ← hWdef, hmap_s, sub_self]
    have hdvd := minpoly.dvd (A := Fcyc 1 3 (-3 * s ^ 2))
      (x := betaK 1 3 (-3 * s ^ 2)) hroot
    have hq : ((X : (Fcyc 1 3 (-3 * s ^ 2))[X]) ^ 3 - C (s * (2 * z - 1))) ≠ 0 :=
      (monic_X_pow_sub_C _ (by norm_num : (3 : ℕ) ≠ 0)).ne_zero
    have hle := hmonic.natDegree_le_of_dvd hq hdvd
    simpa only [natDegree_X_pow_sub_C] using hle
  · -- `β³ = −s·W`: `β` is a root of `X³ + C (s(2ζ₆ − 1))`.
    have hb3 : (betaK 1 3 (-3 * s ^ 2)) ^ 3 =
        -((s : KMN 1 3 (-3 * s ^ 2)) * W) := by
      linear_combination hcase
    have hroot : aeval (betaK 1 3 (-3 * s ^ 2))
        ((X : (Fcyc 1 3 (-3 * s ^ 2))[X]) ^ 3 + C (s * (2 * z - 1))) = 0 := by
      simp only [map_add, map_pow, aeval_X, aeval_C]
      rw [hb3, map_mul, ← hWdef, hmap_s]
      ring
    have hdvd := minpoly.dvd (A := Fcyc 1 3 (-3 * s ^ 2))
      (x := betaK 1 3 (-3 * s ^ 2)) hroot
    have hq : ((X : (Fcyc 1 3 (-3 * s ^ 2))[X]) ^ 3 + C (s * (2 * z - 1))) ≠ 0 :=
      (monic_X_pow_add_C _ (by norm_num : (3 : ℕ) ≠ 0)).ne_zero
    have hle := hmonic.natDegree_le_of_dvd hq hdvd
    simpa only [natDegree_X_pow_add_C] using hle

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **`[Mk 3 (−3s²) : ℚ] ≤ 6`** for `s ≠ 0`: the tower over `Fcyc` with the
degree-`3` minpoly bound above. -/
theorem finrank_Mk_three_neg_three_sq_le237 {s : ℤ} (hs : s ≠ 0) :
    Module.finrank ℚ (Mk 3 (-3 * s ^ 2)) ≤ 6 := by
  have hk : (-3 * s ^ 2 : ℤ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
  have htower : Module.finrank ℚ (Mk 3 (-3 * s ^ 2)) =
      Module.finrank ℚ (Fcyc 1 3 (-3 * s ^ 2)) *
        Module.finrank (Fcyc 1 3 (-3 * s ^ 2)) (Mk 3 (-3 * s ^ 2)) :=
    (Module.finrank_mul_finrank ℚ (Fcyc 1 3 (-3 * s ^ 2)) (Mk 3 (-3 * s ^ 2))).symm
  rw [htower]
  have hfcyc : Module.finrank ℚ (Fcyc 1 3 (-3 * s ^ 2)) = 2 := by
    rw [finrank_fcyc one_ne_zero (by norm_num) (-3 * s ^ 2), Nat.lcm_one_left]
    decide
  rw [hfcyc]
  have hover : Module.finrank (Fcyc 1 3 (-3 * s ^ 2)) (Mk 3 (-3 * s ^ 2)) ≤ 3 := by
    have hint : IsIntegral (Fcyc 1 3 (-3 * s ^ 2)) (betaK 1 3 (-3 * s ^ 2)) :=
      (isIntegral_betaK_int (by norm_num) hk).tower_top
    have h := IntermediateField.adjoin.finrank hint
    rw [h]
    exact natDegree_minpoly_betaK_neg_three_sq_Fcyc_le237 hs
  calc 2 * Module.finrank (Fcyc 1 3 (-3 * s ^ 2)) (Mk 3 (-3 * s ^ 2))
      ≤ 2 * 3 := Nat.mul_le_mul_left _ hover
    _ = 6 := by norm_num

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
/-- **`OrbitKLogFive237 (−3s²)` is false** for `s ≠ 0`: `[Mk 3 (−3s²) : ℚ] ≤ 6`
gives split density `≥ 1/6 > 1/12`, so the principal class is `Ω(X²/log²X)`
(`not_orbitKLogFive237_of_three_density237` with `δ = 1/12`). -/
theorem not_orbitKLogFive237_neg_three_sq237 {s : ℤ} (hs : s ≠ 0) :
    ¬ OrbitKLogFive237 (-3 * s ^ 2) := by
  have hk : (-3 * s ^ 2 : ℤ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
  refine not_orbitKLogFive237_of_three_density237 hk (δ := 1 / 12) (by norm_num) ?_
  have hd6 : Module.finrank ℚ (Mk 3 (-3 * s ^ 2)) ≤ 6 :=
    finrank_Mk_three_neg_three_sq_le237 hs
  have hdpos : (0 : ℝ) < (Module.finrank ℚ (Mk 3 (-3 * s ^ 2)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hle : (1 / 6 : ℝ) ≤ 1 / (Module.finrank ℚ (Mk 3 (-3 * s ^ 2)) : ℝ) :=
    one_div_le_one_div_of_le hdpos (by exact_mod_cast hd6)
  linarith

/-! ## 3. The exact `ℓ = 3` within excess (N4)

`withinOrbitFour237 X 3 k = D²/2` with `D = cubeDiff225 X k`
(`withinOrbitFour_three237`), and the integer remainder at `ℓ = 3` is the
parity defect of the `d = 3` class: `(O₃ % 2)(2 − O₃ % 2)/2 ∈ {0, 1/2}`.
Hence `withinExcessFour251 X 3 k = D²/2 − ε` with `ε ∈ {0, 1/2}`, and
`WithinExcessLogFive251 k` forces the quantitative bound
`D² = O(X√X/(log X)^5 + 1)` (necessary only: every summand is nonnegative). -/

/-- **The `ℓ = 3` integer remainder is a parity bit:**
`withinRemainderFour237 X 3 k = 1/2` iff the `d = 3` orbit count `O₃` is odd.
The `d = 1` term vanishes (`O % 1 = 0`), the `d = 3` term is
`(O₃ % 2)(2 − O₃ % 2)/2`. -/
theorem withinRemainderFour_three237 (X : ℕ) (k : ℤ) :
    withinRemainderFour237 X 3 k =
      if Odd (orbitCountNatFour237 X 3 k 3) then (1 / 2 : ℝ) else 0 := by
  have hterm1 : ((((orbitCountNatFour237 X 3 k 1) % Nat.totient 1) *
      (Nat.totient 1 - orbitCountNatFour237 X 3 k 1 % Nat.totient 1) : ℕ) : ℝ) /
      (Nat.totient 1 : ℝ) = 0 := by
    rw [Nat.totient_one, Nat.mod_one, Nat.sub_zero, Nat.zero_mul, Nat.cast_zero, zero_div]
  rw [withinRemainderFour237, divisors_three237,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3),
    Nat.totient_prime (by norm_num : Nat.Prime 3), hterm1, zero_add]
  by_cases hodd : Odd (orbitCountNatFour237 X 3 k 3)
  · rw [ite_eq_left hodd]
    have hmod : orbitCountNatFour237 X 3 k 3 % 2 = 1 := Nat.odd_iff.mp hodd
    rw [hmod]
    norm_num
  · rw [ite_eq_right hodd]
    have heven : Even (orbitCountNatFour237 X 3 k 3) := Nat.not_odd_iff_even.mp hodd
    have hmod : orbitCountNatFour237 X 3 k 3 % 2 = 0 := Nat.even_iff.mp heven
    rw [hmod]
    norm_num

/-- **Exact `ℓ = 3` excess:** `withinExcessFour251 X 3 k = D²/2 − ε` with
`ε = withinRemainderFour237 X 3 k ∈ {0, 1/2}` the parity defect. -/
theorem withinExcessFour251_three237 (X : ℕ) (k : ℤ) :
    withinExcessFour251 X 3 k = (1 / 2) * (cubeDiff225 X k) ^ 2 -
      (if Odd (orbitCountNatFour237 X 3 k 3) then (1 / 2 : ℝ) else 0) := by
  rw [withinExcessFour251, withinOrbitFour_three237, withinRemainderFour_three237]

/-- **Two-sided `ℓ = 3` excess bounds:** `D²/2 − 1/2 ≤ withinExcessFour251 X 3 k
≤ D²/2`. -/
theorem withinExcessFour251_three_bounds237 (X : ℕ) (k : ℤ) :
    (1 / 2) * (cubeDiff225 X k) ^ 2 - 1 / 2 ≤ withinExcessFour251 X 3 k ∧
      withinExcessFour251 X 3 k ≤ (1 / 2) * (cubeDiff225 X k) ^ 2 := by
  rw [withinExcessFour251_three237]
  constructor <;> split_ifs <;> norm_num

/-- **`WithinExcessLogFive251` forces quantitative `D`-equidistribution:**
`D² ≤ C·X√X/(log X)^5 + 1` eventually.  This is *necessary only* (the excess
has nonnegative summands, so the `ℓ = 3` summand is bounded by the sum), and it
strengthens the qualitative `D·logX/X → 0` of `CubeFibreDensityHyp229`. -/
theorem cubeDiff_sq_le_of_withinExcess251 {k : ℤ} (h : WithinExcessLogFive251 k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (cubeDiff225 X k) ^ 2 ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 + 1 := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨2 * C, by linarith, max X₀ 36, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX36 : 36 ≤ X := (le_max_right _ _).trans hX
  have hsum := hb X hX₀
  have hsingle : withinExcessFour251 X 3 k ≤
      ∑ ℓ ∈ levelRange169 X, withinExcessFour251 X ℓ k :=
    Finset.single_le_sum (f := fun ℓ => withinExcessFour251 X ℓ k)
      (fun ℓ _ => withinExcessFour251_nonneg X ℓ k) (three_mem_levelRange237B hX36)
  have hlow := (withinExcessFour251_three_bounds237 X k).1
  have hmain : (1 / 2) * (cubeDiff225 X k) ^ 2 - 1 / 2 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
    le_trans hlow (le_trans hsingle hsum)
  have h2 : (2 * C) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 =
      2 * (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) := by ring
  rw [h2]
  linarith

/-! ## 1b. The N1 classification: the `sqfInt ∈ {1, −3}` direction

The criterion `[Mk 3 k] = 12 ↔ sqfInt k ∉ {1, −3} ∧ ¬ IsCube k` is only
half-provable here: this section proves that `sqfInt k ∈ {1, −3}` forces
`[Mk 3 k] ≤ 6 < 12` (via `exists_sq_mul_sqfInt`, the square bound of Phase 252
and the `−3s²` bound of §2).  The converse direction (degree `< 12` forces
`sqfInt ∈ {1, −3}` or a cube) needs the irreducibility of `X ^ 6 − k` over
`ℚ(ζ₆)` and is documented as open in the file header. -/

/-- **`sqfInt k = 1` or `−3` gives `[Mk 3 k] ≤ 6`:** `k = t²` resp. `k = −3t²`
by `exists_sq_mul_sqfInt`, then the Phase 252 square bound resp. the `−3s²`
bound. -/
theorem finrank_Mk_three_le_six_of_sqfInt237 {k : ℤ} (hk : k ≠ 0)
    (h : sqfInt k = 1 ∨ sqfInt k = -3) :
    Module.finrank ℚ (Mk 3 k) ≤ 6 := by
  obtain ⟨t, ht⟩ := exists_sq_mul_sqfInt hk
  rcases h with h | h
  · have hk' : k = t ^ 2 := ht.trans (by rw [h, one_mul])
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [pow_two, mul_zero] at hk'
      exact hk hk'
    rw [hk']
    simpa using finrank_Mk_sq_le237 (ℓ := 3) (by norm_num) (by norm_num) ht0
  · have hk' : k = -3 * t ^ 2 := ht.trans (by rw [h])
    have ht0 : t ≠ 0 := by
      rintro rfl
      norm_num at hk'
      exact hk hk'
    rw [hk']
    exact finrank_Mk_three_neg_three_sq_le237 ht0

/-- **The N1 criterion's `sqfInt` clauses, forward direction:**
`sqfInt k ∈ {1, −3}` implies `[Mk 3 k] < 12` (indeed `≤ 6`). -/
theorem finrank_Mk_three_lt_twelve_of_sqfInt237 {k : ℤ} (hk : k ≠ 0)
    (h : sqfInt k = 1 ∨ sqfInt k = -3) :
    Module.finrank ℚ (Mk 3 k) < 12 :=
  lt_of_le_of_lt (finrank_Mk_three_le_six_of_sqfInt237 hk h) (by norm_num)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **A cube in `ℚ` gives `[Mk 3 k] ≤ 8`:** `β` is a root of
`X ^ 6 − C (t ^ 3) = (X ^ 2 − t)(X ^ 4 + tX ^ 2 + t ^ 2)` over `Fcyc`, so its
minimal polynomial has degree `≤ 4`; the tower gives `[Mk : ℚ] ≤ 2·4`. -/
theorem finrank_Mk_three_le_eight_of_rat_cube237 {k : ℤ} (hk : k ≠ 0) {t : ℚ}
    (ht : t ^ 3 = (k : ℚ)) :
    Module.finrank ℚ (Mk 3 k) ≤ 8 := by
  have hint : IsIntegral (Fcyc 1 3 k) (betaK 1 3 k) :=
    (isIntegral_betaK_int (by norm_num) hk).tower_top
  have hmonic := minpoly.monic hint
  have htK : ((t : Fcyc 1 3 k)) ^ 3 = (k : Fcyc 1 3 k) := by
    have h : ((t ^ 3 : ℚ) : Fcyc 1 3 k) = (k : Fcyc 1 3 k) := by
      rw [ht]
      norm_num
    simpa using h
  have hbeta6 : (betaK 1 3 k) ^ 6 = (k : KMN 1 3 k) := betaK_three_pow_six237 hk
  have hfac : ((betaK 1 3 k) ^ 2 - algebraMap (Fcyc 1 3 k) (KMN 1 3 k) (t : Fcyc 1 3 k)) *
      ((betaK 1 3 k) ^ 4 + algebraMap (Fcyc 1 3 k) (KMN 1 3 k) (t : Fcyc 1 3 k) *
        (betaK 1 3 k) ^ 2 +
        (algebraMap (Fcyc 1 3 k) (KMN 1 3 k) (t : Fcyc 1 3 k)) ^ 2) = 0 := by
    have he : ((betaK 1 3 k) ^ 2 - algebraMap (Fcyc 1 3 k) (KMN 1 3 k) (t : Fcyc 1 3 k)) *
        ((betaK 1 3 k) ^ 4 + algebraMap (Fcyc 1 3 k) (KMN 1 3 k) (t : Fcyc 1 3 k) *
          (betaK 1 3 k) ^ 2 +
          (algebraMap (Fcyc 1 3 k) (KMN 1 3 k) (t : Fcyc 1 3 k)) ^ 2) =
        (betaK 1 3 k) ^ 6 -
          (algebraMap (Fcyc 1 3 k) (KMN 1 3 k) (t : Fcyc 1 3 k)) ^ 3 := by ring
    rw [he, hbeta6, ← map_pow, htK, intCast_fcyc_eq237, sub_self]
  have hdeg : (minpoly (Fcyc 1 3 k) (betaK 1 3 k)).natDegree ≤ 4 := by
    rcases mul_eq_zero.mp hfac with h1 | h1
    · have hb2 : (betaK 1 3 k) ^ 2 =
          algebraMap (Fcyc 1 3 k) (KMN 1 3 k) (t : Fcyc 1 3 k) := sub_eq_zero.mp h1
      have hroot : aeval (betaK 1 3 k) ((X : (Fcyc 1 3 k)[X]) ^ 2 - C (t : Fcyc 1 3 k)) = 0 := by
        simp only [map_sub, map_pow, aeval_X, aeval_C]
        rw [hb2, sub_self]
      have hdvd := minpoly.dvd (A := Fcyc 1 3 k) (x := betaK 1 3 k) hroot
      have hq : ((X : (Fcyc 1 3 k)[X]) ^ 2 - C (t : Fcyc 1 3 k)) ≠ 0 :=
        (monic_X_pow_sub_C _ (by norm_num : (2 : ℕ) ≠ 0)).ne_zero
      have hle := hmonic.natDegree_le_of_dvd hq hdvd
      have h2 : (minpoly (Fcyc 1 3 k) (betaK 1 3 k)).natDegree ≤ 2 := by
        simpa only [natDegree_X_pow_sub_C] using hle
      omega
    · have hquartic : (betaK 1 3 k) ^ 4 +
          algebraMap (Fcyc 1 3 k) (KMN 1 3 k) (t : Fcyc 1 3 k) * (betaK 1 3 k) ^ 2 +
          (algebraMap (Fcyc 1 3 k) (KMN 1 3 k) (t : Fcyc 1 3 k)) ^ 2 = 0 := h1
      have hroot : aeval (betaK 1 3 k)
          ((X : (Fcyc 1 3 k)[X]) ^ 4 + C (t : Fcyc 1 3 k) * X ^ 2 +
            C ((t : Fcyc 1 3 k) ^ 2)) = 0 := by
        simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
        exact hquartic
      have hdvd := minpoly.dvd (A := Fcyc 1 3 k) (x := betaK 1 3 k) hroot
      have hq : ((X : (Fcyc 1 3 k)[X]) ^ 4 + C (t : Fcyc 1 3 k) * X ^ 2 +
          C ((t : Fcyc 1 3 k) ^ 2)) ≠ 0 := by
        intro h0
        have h4 : ((X : (Fcyc 1 3 k)[X]) ^ 4 + C (t : Fcyc 1 3 k) * X ^ 2 +
            C ((t : Fcyc 1 3 k) ^ 2)).coeff 4 = 1 := by
          rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow, coeff_C]
          norm_num
        rw [h0] at h4
        simp at h4
      have hqdeg : ((X : (Fcyc 1 3 k)[X]) ^ 4 + C (t : Fcyc 1 3 k) * X ^ 2 +
          C ((t : Fcyc 1 3 k) ^ 2)).natDegree ≤ 4 := by
        have h1' : ((X : (Fcyc 1 3 k)[X]) ^ 4).natDegree = 4 := natDegree_X_pow 4
        have h2' : (C (t : Fcyc 1 3 k) * X ^ 2).natDegree ≤ 2 := by
          calc (C (t : Fcyc 1 3 k) * X ^ 2).natDegree
              ≤ (C (t : Fcyc 1 3 k)).natDegree +
                  (X ^ 2 : (Fcyc 1 3 k)[X]).natDegree := natDegree_mul_le
            _ = 0 + 2 := by rw [natDegree_C, natDegree_X_pow]
            _ = 2 := by norm_num
        have h3' : (C ((t : Fcyc 1 3 k) ^ 2)).natDegree = 0 := natDegree_C _
        have h4' : (((X : (Fcyc 1 3 k)[X]) ^ 4 +
            C (t : Fcyc 1 3 k) * X ^ 2)).natDegree ≤ 4 := by
          calc _ ≤ max ((X : (Fcyc 1 3 k)[X]) ^ 4).natDegree
                (C (t : Fcyc 1 3 k) * X ^ 2).natDegree := natDegree_add_le _ _
            _ ≤ max 4 2 := max_le_max h1'.le h2'
            _ = 4 := by norm_num
        calc _ ≤ max (((X : (Fcyc 1 3 k)[X]) ^ 4 +
              C (t : Fcyc 1 3 k) * X ^ 2)).natDegree
              (C ((t : Fcyc 1 3 k) ^ 2)).natDegree := natDegree_add_le _ _
          _ ≤ max 4 0 := max_le_max h4' h3'.le
          _ = 4 := by norm_num
      exact le_trans (hmonic.natDegree_le_of_dvd hq hdvd) hqdeg
  have hover : Module.finrank (Fcyc 1 3 k) (Mk 3 k) ≤ 4 := by
    have h := IntermediateField.adjoin.finrank hint
    rw [h]
    exact hdeg
  have htower : Module.finrank ℚ (Mk 3 k) =
      Module.finrank ℚ (Fcyc 1 3 k) *
        Module.finrank (Fcyc 1 3 k) (Mk 3 k) :=
    (Module.finrank_mul_finrank ℚ (Fcyc 1 3 k) (Mk 3 k)).symm
  rw [htower]
  have hfcyc : Module.finrank ℚ (Fcyc 1 3 k) = 2 := by
    rw [finrank_fcyc one_ne_zero (by norm_num) k, Nat.lcm_one_left]
    decide
  rw [hfcyc]
  calc 2 * Module.finrank (Fcyc 1 3 k) (Mk 3 k)
      ≤ 2 * 4 := Nat.mul_le_mul_left _ hover
    _ = 8 := by norm_num

/-- **The N1 cube clause, forward direction:** a rational cube `k` has
`[Mk 3 k] < 12` (indeed `≤ 8`). -/
theorem finrank_Mk_three_lt_twelve_of_rat_cube237 {k : ℤ} (hk : k ≠ 0) {t : ℚ}
    (ht : t ^ 3 = (k : ℚ)) : Module.finrank ℚ (Mk 3 k) < 12 :=
  lt_of_le_of_lt (finrank_Mk_three_le_eight_of_rat_cube237 hk ht) (by norm_num)

/-- **One direction of the N1 criterion:** if `sqfInt k ∈ {1, −3}` or `k` is a
cube in `ℚ`, then `[Mk 3 k] < 12`.  The converse (degree `< 12` implies one of
these) remains open (see the file header). -/
theorem finrank_Mk_three_lt_twelve_of_sqfInt_or_rat_cube237 {k : ℤ} (hk : k ≠ 0)
    (h : sqfInt k = 1 ∨ sqfInt k = -3 ∨ ∃ t : ℚ, t ^ 3 = (k : ℚ)) :
    Module.finrank ℚ (Mk 3 k) < 12 := by
  rcases h with h | h | ⟨t, ht⟩
  · exact finrank_Mk_three_lt_twelve_of_sqfInt237 hk (Or.inl h)
  · exact finrank_Mk_three_lt_twelve_of_sqfInt237 hk (Or.inr h)
  · exact finrank_Mk_three_lt_twelve_of_rat_cube237 hk ht

end ProofGen.Erdos479
