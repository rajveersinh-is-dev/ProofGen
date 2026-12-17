module

public import ProofGen.Erdos479.Phase237RefuteFourB
public import ProofGen.Erdos479.Phase237RefuteFourPow
public import ProofGen.Erdos479.Phase249OrbitCheap

/-!
# Erdős Problem 479: Phase 252 — the principal class refutes `OrbitKLogFive237`
at every square and every cube

## Result

`research/wave10/NEXT_KUMMER.md` §2 K1: the `d = 1` class of the `μ_{2ℓ}` orbit
aggregate needs no square clause.  At `ℓ = 3` the `d = 1` class count is the
nonexceptional split count of `Mk 3 k`, which has density `1/[Mk 3 k : ℚ]`,
while the aggregate's centre is `N/6` with `N = #(apFinset169 X 3 (Ek' 3 k))`
of density `1/2·X/logX`.  Whenever `[Mk 3 k : ℚ] < 12` the split density
`1/[Mk : ℚ]` exceeds the centre density `1/12`, so the `d = 1` summand
`(O₁ − N/6)²` is `Ω(X²/log²X)`, which dominates the master scale
`X√X/(logX)^5`.  Hence `OrbitKLogFive237 k` is false.

Degrees at `ℓ = 3`:

* `k = s²`: `[Mk 3 (s²) : ℚ] ≤ 6` (`finrank_Mk_sq_le237` at `ℓ = 3`),
* `k = r³`: `[Mk 3 (r³) : ℚ] ≤ 8` (`finrank_Mk_three_cube_le237`).

So `¬ OrbitKLogFive237 (s²)` and `¬ OrbitKLogFive237 (r³)` for all nonzero
`s`, `r` (`not_orbitKLogFive237_sq`, `not_orbitKLogFive237_cube`), subsuming
`k = 4` (`s = 2`) and every sixth power (`s = t³`).  No square clause is used.

## What is proved here

* `finrank_Mk_sq_le237`: `[Mk ℓ (s²) : ℚ] ≤ ℓ(ℓ−1)` for prime `ℓ ≥ 3` and
  `s ≠ 0` (port of `finrank_Mk_four_le237` with `2 ↦ s`, `4 ↦ s²`:
  `β^ℓ = ± s` since `(β^ℓ)² = β^{2ℓ} = s²`).
* `finrank_Mk_three_cube_le237`: `[Mk 3 (r³) : ℚ] ≤ 8` for `r ≠ 0`: with
  `u = β²`, `u³ = r³`, so `(u − r)(u² + ru + r²) = 0`; either `β² = r`
  (degree `≤ 2`) or `β` is a root of `X⁴ + rX² + r²` (degree `≤ 4`), hence
  `[Mk : Fcyc] ≤ 4` and `[Mk : ℚ] ≤ 2·4`.
* `not_orbitKLogFive237_of_three_density237`: the principal-class core once
  `1/12 + δ ≤ 1/[Mk 3 k : ℚ]` for some `δ > 0`.
* `not_orbitKLogFive237_sq`, `not_orbitKLogFive237_cube`.

## What remains

The refutations here kill a sufficient hypothesis, never the conjecture.
`OrbitFourLogFive237`, `WithinFourLogFive237` and `KummerSignedRemainder220`
are untouched (the implication from them to `OrbitKLogFive237` points the
wrong way).  The surviving values of `OrbitKLogFive237 k` are those with
`[Mk 3 k : ℚ] ≥ 12`, expected exactly at `k = 6, 10` (`[Mk 3 k] = 12`), where
the principal-class margin is zero.  Erdős 479 is **OPEN**: no infinitude is
claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial Filter
open scoped Topology

/-! ## 1. The square degree bound `[Mk ℓ (s²) : ℚ] ≤ ℓ(ℓ−1)` -/

/-- In `KMN 1 ℓ (s²)`, `β ^ ℓ = ± s`: since `(β^ℓ)^2 = β^(2ℓ) = s²` and a
field has no zero divisors. -/
theorem betaK_pow_ell_eq_pm_sq237 {ℓ : ℕ} (hℓ : ℓ ≠ 0) {s : ℤ} (hs : s ≠ 0) :
    (betaK 1 ℓ (s ^ 2)) ^ ℓ = (s : KMN 1 ℓ (s ^ 2)) ∨
      (betaK 1 ℓ (s ^ 2)) ^ ℓ = -(s : KMN 1 ℓ (s ^ 2)) := by
  have hk : (s ^ 2 : ℤ) ≠ 0 := pow_ne_zero 2 hs
  have hbeta := betaK_pow (m := 1) (n := ℓ) hℓ hk
  have hsq : ((betaK 1 ℓ (s ^ 2)) ^ ℓ) ^ 2 = (s : KMN 1 ℓ (s ^ 2)) ^ 2 := by
    rw [← pow_mul, mul_comm ℓ 2, hbeta]
    push_cast
    ring
  have hfac : ((betaK 1 ℓ (s ^ 2)) ^ ℓ - (s : KMN 1 ℓ (s ^ 2))) *
      ((betaK 1 ℓ (s ^ 2)) ^ ℓ + (s : KMN 1 ℓ (s ^ 2))) = 0 := by
    have h : ((betaK 1 ℓ (s ^ 2)) ^ ℓ - (s : KMN 1 ℓ (s ^ 2))) *
        ((betaK 1 ℓ (s ^ 2)) ^ ℓ + (s : KMN 1 ℓ (s ^ 2))) =
        ((betaK 1 ℓ (s ^ 2)) ^ ℓ) ^ 2 - (s : KMN 1 ℓ (s ^ 2)) ^ 2 := by ring
    rw [h, hsq]
    ring
  rcases mul_eq_zero.mp hfac with h | h
  · left
    exact sub_eq_zero.mp h
  · right
    linear_combination h

/-- Integer casts agree through `ℤ → Fcyc → KMN` and `ℤ → KMN`. -/
theorem intCast_fcyc_eq237 {ℓ : ℕ} {k : ℤ} (n : ℤ) :
    algebraMap (Fcyc 1 ℓ k) (KMN 1 ℓ k) (n : Fcyc 1 ℓ k) = (n : KMN 1 ℓ k) :=
  rfl

/-- `(minpoly (Fcyc 1 ℓ (s²)) β).natDegree ≤ ℓ`: `β` is a root of `X^ℓ ∓ s`
over `Fcyc`, of degree `ℓ`. -/
theorem natDegree_minpoly_betaK_sq_Fcyc_le237 {ℓ : ℕ} (hℓ : ℓ.Prime) {s : ℤ}
    (hs : s ≠ 0) :
    (minpoly (Fcyc 1 ℓ (s ^ 2)) (betaK 1 ℓ (s ^ 2))).natDegree ≤ ℓ := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have hk : (s ^ 2 : ℤ) ≠ 0 := pow_ne_zero 2 hs
  have hint : IsIntegral (Fcyc 1 ℓ (s ^ 2)) (betaK 1 ℓ (s ^ 2)) :=
    (isIntegral_betaK_int hℓ0 hk).tower_top
  have hmonic := minpoly.monic hint
  rcases betaK_pow_ell_eq_pm_sq237 hℓ0 hs with h | h
  · have hroot : aeval (betaK 1 ℓ (s ^ 2))
        ((X : (Fcyc 1 ℓ (s ^ 2))[X]) ^ ℓ - C (s : Fcyc 1 ℓ (s ^ 2))) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      rw [h, intCast_fcyc_eq237, sub_self]
    have hdvd := minpoly.dvd (A := Fcyc 1 ℓ (s ^ 2)) (x := betaK 1 ℓ (s ^ 2)) hroot
    have hq : ((X : (Fcyc 1 ℓ (s ^ 2))[X]) ^ ℓ - C (s : Fcyc 1 ℓ (s ^ 2))) ≠ 0 :=
      (monic_X_pow_sub_C (s : Fcyc 1 ℓ (s ^ 2)) hℓ0).ne_zero
    have hle := hmonic.natDegree_le_of_dvd hq hdvd
    simpa only [natDegree_X_pow_sub_C] using hle
  · have hroot : aeval (betaK 1 ℓ (s ^ 2))
        ((X : (Fcyc 1 ℓ (s ^ 2))[X]) ^ ℓ + C (s : Fcyc 1 ℓ (s ^ 2))) = 0 := by
      simp only [map_add, map_pow, aeval_X, aeval_C]
      rw [h, intCast_fcyc_eq237]
      ring
    have hdvd := minpoly.dvd (A := Fcyc 1 ℓ (s ^ 2)) (x := betaK 1 ℓ (s ^ 2)) hroot
    have hq : ((X : (Fcyc 1 ℓ (s ^ 2))[X]) ^ ℓ + C (s : Fcyc 1 ℓ (s ^ 2))) ≠ 0 :=
      (monic_X_pow_add_C (a := (s : Fcyc 1 ℓ (s ^ 2))) hℓ0).ne_zero
    have hle := hmonic.natDegree_le_of_dvd hq hdvd
    simpa only [natDegree_X_pow_add_C] using hle

/-- `[Mk ℓ (s²) : Fcyc] ≤ ℓ`: `Mk = Fcyc⟮β⟯` and `β` has degree `≤ ℓ` over
`Fcyc` (`adjoin.finrank` + the minpoly bound). -/
theorem finrank_Mk_over_Fcyc_sq_le237 {ℓ : ℕ} (hℓ : ℓ.Prime) {s : ℤ} (hs : s ≠ 0) :
    Module.finrank (Fcyc 1 ℓ (s ^ 2)) (Mk ℓ (s ^ 2)) ≤ ℓ := by
  have hk : (s ^ 2 : ℤ) ≠ 0 := pow_ne_zero 2 hs
  have hint : IsIntegral (Fcyc 1 ℓ (s ^ 2)) (betaK 1 ℓ (s ^ 2)) :=
    (isIntegral_betaK_int hℓ.pos.ne' hk).tower_top
  have h := IntermediateField.adjoin.finrank hint
  rw [h]
  exact natDegree_minpoly_betaK_sq_Fcyc_le237 hℓ hs

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Square degree bound `[Mk ℓ (s²) : ℚ] ≤ ℓ(ℓ−1)`** for prime `ℓ ≥ 3` and
`s ≠ 0`, by the tower over `Fcyc`. -/
theorem finrank_Mk_sq_le237 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {s : ℤ}
    (hs : s ≠ 0) :
    Module.finrank ℚ (Mk ℓ (s ^ 2)) ≤ ℓ * (ℓ - 1) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have htower : Module.finrank ℚ (Mk ℓ (s ^ 2)) =
      Module.finrank ℚ (Fcyc 1 ℓ (s ^ 2)) *
        Module.finrank (Fcyc 1 ℓ (s ^ 2)) (Mk ℓ (s ^ 2)) :=
    (Module.finrank_mul_finrank ℚ (Fcyc 1 ℓ (s ^ 2)) (Mk ℓ (s ^ 2))).symm
  rw [htower]
  have hfcyc : Module.finrank ℚ (Fcyc 1 ℓ (s ^ 2)) = ℓ - 1 := by
    rw [finrank_fcyc one_ne_zero hℓ0 (s ^ 2), Nat.lcm_one_left]
    exact totient_two_mul_eq_sub_one hℓ h3
  rw [hfcyc]
  calc (ℓ - 1) * Module.finrank (Fcyc 1 ℓ (s ^ 2)) (Mk ℓ (s ^ 2))
      ≤ (ℓ - 1) * ℓ := Nat.mul_le_mul_left _ (finrank_Mk_over_Fcyc_sq_le237 hℓ hs)
    _ = ℓ * (ℓ - 1) := Nat.mul_comm _ _

/-! ## 2. The cube degree bound `[Mk 3 (r³) : ℚ] ≤ 8` -/

/-- In `KMN 1 3 (r³)`, `β ^ 6 = r ^ 3`. -/
theorem betaK_three_cube_pow_six237 {r : ℤ} (hr : r ≠ 0) :
    (betaK 1 3 (r ^ 3)) ^ 6 = (r : KMN 1 3 (r ^ 3)) ^ 3 := by
  have hk : (r ^ 3 : ℤ) ≠ 0 := pow_ne_zero 3 hr
  have hbeta := betaK_pow (m := 1) (n := 3) (by norm_num : 3 ≠ 0) hk
  rw [show 2 * 3 = 6 by norm_num] at hbeta
  rw [hbeta]
  push_cast
  ring

/-- `(minpoly (Fcyc 1 3 (r³)) β).natDegree ≤ 4`: `β² = u` satisfies
`u³ = r³`, so either `u = r` (then `β` is a root of `X² − r`) or
`u² + ru + r² = 0` (then `β` is a root of `X⁴ + rX² + r²`). -/
theorem natDegree_minpoly_betaK_cube_three_le237 {r : ℤ} (hr : r ≠ 0) :
    (minpoly (Fcyc 1 3 (r ^ 3)) (betaK 1 3 (r ^ 3))).natDegree ≤ 4 := by
  have hk : (r ^ 3 : ℤ) ≠ 0 := pow_ne_zero 3 hr
  have hint : IsIntegral (Fcyc 1 3 (r ^ 3)) (betaK 1 3 (r ^ 3)) :=
    (isIntegral_betaK_int (by norm_num) hk).tower_top
  have hmonic := minpoly.monic hint
  have hu3 : ((betaK 1 3 (r ^ 3)) ^ 2) ^ 3 = (r : KMN 1 3 (r ^ 3)) ^ 3 := by
    rw [← pow_mul]
    simpa using betaK_three_cube_pow_six237 hr
  have hfac : (((betaK 1 3 (r ^ 3)) ^ 2 - (r : KMN 1 3 (r ^ 3))) *
      (((betaK 1 3 (r ^ 3)) ^ 2) ^ 2 + (r : KMN 1 3 (r ^ 3)) * (betaK 1 3 (r ^ 3)) ^ 2 +
        (r : KMN 1 3 (r ^ 3)) ^ 2)) = 0 := by
    have h : (((betaK 1 3 (r ^ 3)) ^ 2 - (r : KMN 1 3 (r ^ 3))) *
        (((betaK 1 3 (r ^ 3)) ^ 2) ^ 2 + (r : KMN 1 3 (r ^ 3)) * (betaK 1 3 (r ^ 3)) ^ 2 +
          (r : KMN 1 3 (r ^ 3)) ^ 2)) =
        ((betaK 1 3 (r ^ 3)) ^ 2) ^ 3 - (r : KMN 1 3 (r ^ 3)) ^ 3 := by ring
    rw [h, hu3, sub_self]
  by_cases hu : (betaK 1 3 (r ^ 3)) ^ 2 = (r : KMN 1 3 (r ^ 3))
  · have hroot : aeval (betaK 1 3 (r ^ 3))
        ((X : (Fcyc 1 3 (r ^ 3))[X]) ^ 2 - C (r : Fcyc 1 3 (r ^ 3))) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      rw [hu, intCast_fcyc_eq237, sub_self]
    have hdvd := minpoly.dvd (A := Fcyc 1 3 (r ^ 3)) (x := betaK 1 3 (r ^ 3)) hroot
    have hq : ((X : (Fcyc 1 3 (r ^ 3))[X]) ^ 2 - C (r : Fcyc 1 3 (r ^ 3))) ≠ 0 :=
      (monic_X_pow_sub_C (r : Fcyc 1 3 (r ^ 3)) (by norm_num : (2 : ℕ) ≠ 0)).ne_zero
    have hle := hmonic.natDegree_le_of_dvd hq hdvd
    have h2le : (minpoly (Fcyc 1 3 (r ^ 3)) (betaK 1 3 (r ^ 3))).natDegree ≤ 2 := by
      simpa only [natDegree_X_pow_sub_C] using hle
    omega
  · have hquad : ((betaK 1 3 (r ^ 3)) ^ 2) ^ 2 + (r : KMN 1 3 (r ^ 3)) *
        (betaK 1 3 (r ^ 3)) ^ 2 + (r : KMN 1 3 (r ^ 3)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd (sub_eq_zero.mp h) hu
      · exact h
    have hroot : aeval (betaK 1 3 (r ^ 3))
        ((X : (Fcyc 1 3 (r ^ 3))[X]) ^ 4 + C (r : Fcyc 1 3 (r ^ 3)) * X ^ 2 +
          C ((r : Fcyc 1 3 (r ^ 3)) ^ 2)) = 0 := by
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
      rw [intCast_fcyc_eq237]
      have h4 : (betaK 1 3 (r ^ 3)) ^ 4 = ((betaK 1 3 (r ^ 3)) ^ 2) ^ 2 := by ring
      rw [h4]
      exact hquad
    have hdvd := minpoly.dvd (A := Fcyc 1 3 (r ^ 3)) (x := betaK 1 3 (r ^ 3)) hroot
    have hq : ((X : (Fcyc 1 3 (r ^ 3))[X]) ^ 4 + C (r : Fcyc 1 3 (r ^ 3)) * X ^ 2 +
        C ((r : Fcyc 1 3 (r ^ 3)) ^ 2)) ≠ 0 := by
      intro h0
      have h4 : ((X : (Fcyc 1 3 (r ^ 3))[X]) ^ 4 + C (r : Fcyc 1 3 (r ^ 3)) * X ^ 2 +
          C ((r : Fcyc 1 3 (r ^ 3)) ^ 2)).coeff 4 = 1 := by
        rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow, coeff_C]
        norm_num
      rw [h0] at h4
      simp at h4
    have hdeg : ((X : (Fcyc 1 3 (r ^ 3))[X]) ^ 4 + C (r : Fcyc 1 3 (r ^ 3)) * X ^ 2 +
        C ((r : Fcyc 1 3 (r ^ 3)) ^ 2)).natDegree ≤ 4 := by
      have h1 : ((X : (Fcyc 1 3 (r ^ 3))[X]) ^ 4).natDegree = 4 := natDegree_X_pow 4
      have h2 : (C (r : Fcyc 1 3 (r ^ 3)) * X ^ 2).natDegree ≤ 2 := by
        calc (C (r : Fcyc 1 3 (r ^ 3)) * X ^ 2).natDegree
            ≤ (C (r : Fcyc 1 3 (r ^ 3))).natDegree +
                (X ^ 2 : (Fcyc 1 3 (r ^ 3))[X]).natDegree := natDegree_mul_le
          _ = 0 + 2 := by rw [natDegree_C, natDegree_X_pow]
          _ = 2 := by norm_num
      have h3 : (C ((r : Fcyc 1 3 (r ^ 3)) ^ 2)).natDegree = 0 := natDegree_C _
      have h4 : (((X : (Fcyc 1 3 (r ^ 3))[X]) ^ 4 +
          C (r : Fcyc 1 3 (r ^ 3)) * X ^ 2)).natDegree ≤ 4 := by
        calc _ ≤ max ((X : (Fcyc 1 3 (r ^ 3))[X]) ^ 4).natDegree
              (C (r : Fcyc 1 3 (r ^ 3)) * X ^ 2).natDegree := natDegree_add_le _ _
          _ ≤ max 4 2 := max_le_max h1.le h2
          _ = 4 := by norm_num
      calc _ ≤ max (((X : (Fcyc 1 3 (r ^ 3))[X]) ^ 4 +
            C (r : Fcyc 1 3 (r ^ 3)) * X ^ 2)).natDegree
            (C ((r : Fcyc 1 3 (r ^ 3)) ^ 2)).natDegree := natDegree_add_le _ _
        _ ≤ max 4 0 := max_le_max h4 h3.le
        _ = 4 := by norm_num
    exact le_trans (hmonic.natDegree_le_of_dvd hq hdvd) hdeg

/-- `[Mk 3 (r³) : Fcyc] ≤ 4` (`adjoin.finrank` + the minpoly bound). -/
theorem finrank_Mk_over_Fcyc_cube_three_le237 {r : ℤ} (hr : r ≠ 0) :
    Module.finrank (Fcyc 1 3 (r ^ 3)) (Mk 3 (r ^ 3)) ≤ 4 := by
  have hk : (r ^ 3 : ℤ) ≠ 0 := pow_ne_zero 3 hr
  have hint : IsIntegral (Fcyc 1 3 (r ^ 3)) (betaK 1 3 (r ^ 3)) :=
    (isIntegral_betaK_int (by norm_num) hk).tower_top
  have h := IntermediateField.adjoin.finrank hint
  rw [h]
  exact natDegree_minpoly_betaK_cube_three_le237 hr

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Cube degree bound `[Mk 3 (r³) : ℚ] ≤ 8`** for `r ≠ 0`. -/
theorem finrank_Mk_three_cube_le237 {r : ℤ} (hr : r ≠ 0) :
    Module.finrank ℚ (Mk 3 (r ^ 3)) ≤ 8 := by
  have htower : Module.finrank ℚ (Mk 3 (r ^ 3)) =
      Module.finrank ℚ (Fcyc 1 3 (r ^ 3)) *
        Module.finrank (Fcyc 1 3 (r ^ 3)) (Mk 3 (r ^ 3)) :=
    (Module.finrank_mul_finrank ℚ (Fcyc 1 3 (r ^ 3)) (Mk 3 (r ^ 3))).symm
  rw [htower]
  have hfcyc : Module.finrank ℚ (Fcyc 1 3 (r ^ 3)) = 2 := by
    rw [finrank_fcyc one_ne_zero (by norm_num) (r ^ 3), Nat.lcm_one_left]
    decide
  rw [hfcyc]
  calc 2 * Module.finrank (Fcyc 1 3 (r ^ 3)) (Mk 3 (r ^ 3))
      ≤ 2 * 4 := Nat.mul_le_mul_left _ (finrank_Mk_over_Fcyc_cube_three_le237 hr)
    _ = 8 := by norm_num

/-! ## 3. The principal-class core at `ℓ = 3`

At `ℓ = 3` the `d = 1` orbit summand of `orbitWeighted237` is
`(O₁ − N/6)²` with `O₁` the nonexceptional split count of `Mk 3 k` and
`N = #(apFinset169 X 3 (Ek' 3 k))`.  If the split density `1/[Mk 3 k : ℚ]`
exceeds the centre density `1/12`, the summand is `Ω(X²/log²X)`. -/

/-- **`X / log X → ∞`**: for every `c > 0` eventually `c ≤ X / log X`
(`log X ≤ 2√X`, so `X/log X ≥ √X/2`). -/
theorem eventually_const_le_div_log237 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in Filter.atTop, c ≤ (X : ℝ) / Real.log (X : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 4 * c ^ 2 < (N : ℝ) := exists_nat_gt (4 * c ^ 2)
  filter_upwards [Filter.eventually_ge_atTop (max 2 N)] with X hX
  have hXN : N ≤ X := (le_max_right _ _).trans hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog_le : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    have h0 := Real.log_le_rpow_div (x := (X : ℝ)) (Nat.cast_nonneg X)
      (ε := (1 / 2 : ℝ)) (by norm_num)
    have h2 : (X : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      ring
    rwa [h2] at h0
  have hsqrt : 2 * c ≤ Real.sqrt (X : ℝ) := by
    have hc2 : (2 * c) ^ 2 ≤ (X : ℝ) := by
      have hN' : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXN
      linarith
    calc 2 * c = Real.sqrt ((2 * c) ^ 2) := (Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * c)).symm
      _ ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hc2
  have hlogc : Real.log (X : ℝ) ≤ (X : ℝ) / c := by
    rw [le_div_iff₀ hc]
    have hss : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    nlinarith [hlog_le, hsqrt, Real.sqrt_nonneg (X : ℝ)]
  have h : c * Real.log (X : ℝ) ≤ (X : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left hlogc hc.le
    have h3 : c * ((X : ℝ) / c) = (X : ℝ) := by field_simp
    linarith
  rwa [le_div_iff₀ hLpos]

/-- **Split density of `Mk 3 k` on the `logX/X` scale:**
`#split · logX/X → 1/[Mk 3 k : ℚ]` (`tendsto_splitPrimesLe_Mk_220'` times PNT). -/
theorem tendsto_splitPrimesLe_Mk_three237 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (Mk 3 k) X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / (Module.finrank ℚ (Mk 3 k) : ℝ))) := by
  have h1 : Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (Mk 3 k) X).card : ℝ) /
        (Nat.primeCounting X : ℝ)) Filter.atTop
      (𝓝 (1 / (Module.finrank ℚ (Mk 3 k) : ℝ))) :=
    tendsto_splitPrimesLe_Mk_220' (by norm_num) (by norm_num) hk
  have h2 := tendsto_primeCounting_mul_log_div_nat
  have hmul := h1.mul h2
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hπ : (Nat.primeCounting X : ℝ) ≠ 0 := by
    have h : Nat.primeCounting X ≠ 0 := by
      intro h0
      rw [Nat.primeCounting_eq_zero_iff] at h0
      omega
    exact_mod_cast h
  field_simp

/-- **Split count lower bound:** if `1/12 + δ ≤ 1/[Mk 3 k : ℚ]`, eventually
`#split ≥ (1/12 + δ/2)·X/logX`. -/
theorem eventually_splitPrimesLe_Mk_three_lower237 {k : ℤ} (hk : k ≠ 0) {δ : ℝ}
    (hδ : 0 < δ)
    (hd : (1 / 12 : ℝ) + δ ≤ 1 / (Module.finrank ℚ (Mk 3 k) : ℝ)) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 12 + δ / 2 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((splitPrimesLe (Mk 3 k) X).card : ℝ) := by
  have hlt : (1 / 12 + δ / 2 : ℝ) < 1 / (Module.finrank ℚ (Mk 3 k) : ℝ) := by linarith
  have hev := (tendsto_splitPrimesLe_Mk_three237 hk).eventually (Ioi_mem_nhds hlt)
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with X hX hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [lt_div_iff₀ hXpos] at hX
  rw [div_le_iff₀ hLpos]
  linarith

/-- **AP count upper bound:** eventually `N ≤ (1/2 + δ/4)·X/logX`
(`apFinset169 X 3 (Ek' 3 k) ⊆ apMod6Finset170 X`, Mathlib PNT in AP mod 6). -/
theorem eventually_apFinset169_three_Ek_upper237 {k : ℤ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) ≤
        (1 / 2 + δ / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
  have hsub : ∀ X, apFinset169 X 3 (Ek' 3 k) ⊆ apMod6Finset170 X := by
    intro X p hp
    obtain ⟨-, hpX, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
    refine mem_apMod6Finset170.mpr ⟨hpprime.pos, hpX, hpprime, ?_⟩
    obtain ⟨c, hc⟩ := hdvd
    have hp2 := hpprime.two_le
    have hp1 : p = 6 * c + 1 := by omega
    rw [Nat.ModEq, hp1, Nat.mul_add_mod]
  have hcard : ∀ X, ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) ≤
      ((apMod6Finset170 X).card : ℝ) := fun X => by
    exact_mod_cast Finset.card_le_card (hsub X)
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      ((apMod6Finset170 X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ) <
        (1 / 2 + δ / 4 : ℝ) :=
    tendsto_apMod6Finset170_mul_log_div.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with X hX hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [div_lt_iff₀ hXpos] at hX
  rw [le_div_iff₀ hLpos]
  have hc := hcard X
  have hmul : ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) * Real.log (X : ℝ) ≤
      ((apMod6Finset170 X).card : ℝ) * Real.log (X : ℝ) :=
    mul_le_mul_of_nonneg_right hc hLpos.le
  linarith

/-- **The `d = 1` class count lower bound:**
`O₁ ≥ (1/12 + δ/2)·X/logX − (2 + ω(k))`, where `O₁` is the count of Kummer
values equal to `1` (`= #(split \ Ek')` by
`residueCount221_powResidueVal169_one_k237`). -/
theorem eventually_residueCount221_one_lower237 {k : ℤ} (hk : k ≠ 0) {δ : ℝ}
    (hδ : 0 < δ)
    (hd : (1 / 12 : ℝ) + δ ≤ 1 / (Module.finrank ℚ (Mk 3 k) : ℝ)) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 12 + δ / 2 : ℝ) * (X : ℝ) / Real.log (X : ℝ) -
          (2 + ((k.natAbs.primeFactors.card : ℕ) : ℝ)) ≤
        residueCount221 powResidueVal169 X 3 k (Ek' 3 k) 1 := by
  have hevS := eventually_splitPrimesLe_Mk_three_lower237 hk hδ hd
  filter_upwards [hevS] with X hS
  rw [residueCount221_powResidueVal169_one_k237 (by norm_num : Nat.Prime 3) hk X]
  have hcard : ((splitPrimesLe (Mk 3 k) X).card : ℝ) - ((Ek' 3 k).card : ℝ) ≤
      ((splitPrimesLe (Mk 3 k) X \ Ek' 3 k).card : ℝ) := by
    have h := Finset.card_sdiff_add_card_inter (splitPrimesLe (Mk 3 k) X) (Ek' 3 k)
    have hcast : ((splitPrimesLe (Mk 3 k) X \ Ek' 3 k).card : ℝ) +
        ((splitPrimesLe (Mk 3 k) X ∩ Ek' 3 k).card : ℝ) =
        ((splitPrimesLe (Mk 3 k) X).card : ℝ) := by
      exact_mod_cast h
    have hinter : ((splitPrimesLe (Mk 3 k) X ∩ Ek' 3 k).card : ℝ) ≤
        ((Ek' 3 k).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    linarith
  have hEk : ((Ek' 3 k).card : ℝ) ≤ 2 + ((k.natAbs.primeFactors.card : ℕ) : ℝ) := by
    have h := card_Ek'_le (ℓ := 3) (by norm_num) hk
    exact_mod_cast h
  linarith

/-- **Principal-class floor:** if `1/12 + δ ≤ 1/[Mk 3 k : ℚ]` with `δ > 0`, the
`d = 1` summand of `orbitWeighted237` is eventually `≥ (121δ²/2304)·(X/logX)²`. -/
theorem eventually_orbitWeighted237_three_floor_of_density237 {k : ℤ} (hk : k ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : (1 / 12 : ℝ) + δ ≤ 1 / (Module.finrank ℚ (Mk 3 k) : ℝ)) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (121 * δ ^ 2 / 2304) * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
        orbitWeighted237 powResidueVal169 X 3 k (Ek' 3 k) := by
  have hKpos : (0 : ℝ) < 2 + ((k.natAbs.primeFactors.card : ℕ) : ℝ) := by positivity
  have hc48 : (0 : ℝ) < 48 * (2 + ((k.natAbs.primeFactors.card : ℕ) : ℝ)) / (11 * δ) := by
    apply div_pos
    · nlinarith
    · nlinarith
  have hM := eventually_const_le_div_log237 hc48
  filter_upwards [eventually_residueCount221_one_lower237 hk hδ hd,
    eventually_apFinset169_three_Ek_upper237 (k := k) hδ, hM,
    Filter.eventually_ge_atTop 2] with X hO1 hNup hMge hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hcenter : ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) / (2 * (3 : ℝ)) ≤
      (1 / 12 + δ / 24 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have h6 : ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) / (2 * (3 : ℝ)) =
        (1 / 6 : ℝ) * ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) := by ring
    rw [h6]
    have h := mul_le_mul_of_nonneg_left hNup (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have heq : (1 / 6 : ℝ) * ((1 / 2 + δ / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) =
        (1 / 12 + δ / 24 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    calc (1 / 6 : ℝ) * ((apFinset169 X 3 (Ek' 3 k)).card : ℝ)
        ≤ (1 / 6) * ((1 / 2 + δ / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) := h
      _ = (1 / 12 + δ / 24 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := heq
  have hKle : 2 + ((k.natAbs.primeFactors.card : ℕ) : ℝ) ≤
      (11 * δ / 48) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have h1 : (11 * δ / 48) *
        (48 * (2 + ((k.natAbs.primeFactors.card : ℕ) : ℝ)) / (11 * δ)) =
        2 + ((k.natAbs.primeFactors.card : ℕ) : ℝ) := by
      field_simp
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hMge (by positivity)
  have hdiff : (11 * δ / 48) * ((X : ℝ) / Real.log (X : ℝ)) ≤
      residueCount221 powResidueVal169 X 3 k (Ek' 3 k) 1 -
        ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) / (2 * (3 : ℝ)) := by
    linear_combination hO1 + hcenter + hKle
  have hsq := sq_sub_mean_le_orbitWeighted237 (z := powResidueVal169) (a := k)
    (E := Ek' 3 k) (X := X) (by norm_num : 0 < 3)
  have hbase : (0 : ℝ) ≤ (11 * δ / 48) * ((X : ℝ) / Real.log (X : ℝ)) := by positivity
  have hpow := pow_le_pow_left₀ hbase hdiff 2
  have heq : (121 * δ ^ 2 / 2304) * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 =
      ((11 * δ / 48) * ((X : ℝ) / Real.log (X : ℝ))) ^ 2 := by ring
  rw [heq]
  exact le_trans hpow hsq

/-! ## 4. The final contradiction and the two refutations -/

/-- **Core:** a floor `c₀·(X/logX)²` on the `ℓ = 3` orbit summand contradicts
`OrbitKLogFive237 k` (the master scale is `X√X/(logX)^5` and `√X·(logX)³ → ∞`). -/
theorem not_orbitKLogFive237_of_three_floor237 {k : ℤ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfloor : ∀ᶠ X : ℕ in Filter.atTop,
      c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
        orbitWeighted237 powResidueVal169 X 3 k (Ek' 3 k)) :
    ¬ OrbitKLogFive237 k := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hfloor
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / c₀) ^ 2)
  set X : ℕ := max (max (max X₁ X₀) 36) N with hXdef
  have hXa : X₁ ≤ X := by
    apply le_trans (le_max_left X₁ X₀)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hXX₀ : X₀ ≤ X := by
    apply le_trans (le_max_right X₁ X₀)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hX36 : 36 ≤ X := by
    apply le_trans (le_max_right (max X₁ X₀) 36)
    exact le_max_left _ _
  have hXN : N ≤ X := le_max_right _ _
  have hX16 : 16 ≤ X := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hSpos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXposR
  have hmem3 : 3 ∈ levelRange169 X := three_mem_levelRange237B hX36
  have hfl := hX₁ X hXa
  have hsumge : orbitWeighted237 powResidueVal169 X 3 k (Ek' 3 k) ≤
      ∑ ℓ ∈ levelRange169 X,
        orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    Finset.single_le_sum
      (f := fun ℓ => orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k))
      (fun ℓ _ => orbitWeighted237_nonneg _ _ _ _ _) hmem3
  have hbound := hb X hXX₀
  have hI : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
    le_trans hfl (le_trans hsumge hbound)
  have hI2 : c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hI (pow_nonneg hLpos.le 5)
    have e1 : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 5 =
        c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
      field_simp
    have e2 : (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) *
        (Real.log (X : ℝ)) ^ 5 = C * (X : ℝ) * Real.sqrt (X : ℝ) := by
      field_simp
    rwa [e1, e2] at hmul
  have hSX : c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ C := by
    have hSS : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt hXnn
    have h3 : (c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) *
          ((X : ℝ) * Real.sqrt (X : ℝ)) ≤
        C * ((X : ℝ) * Real.sqrt (X : ℝ)) := by
      calc (c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) *
              ((X : ℝ) * Real.sqrt (X : ℝ))
          = c₀ * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * (X : ℝ) *
              (Real.log (X : ℝ)) ^ 3 := by ring
        _ = c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by rw [hSS]; ring
        _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) := hI2
        _ = C * ((X : ℝ) * Real.sqrt (X : ℝ)) := by ring
    exact le_of_mul_le_mul_right h3 (mul_pos hXposR hSpos)
  have hNX : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXN
  have hSgt : C / c₀ < Real.sqrt (X : ℝ) := by
    rw [Real.lt_sqrt (div_nonneg hC.le hc₀.le)]
    linarith
  have hL3 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog1 3
    simpa using h
  have hgt : C < c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have h1 : C < c₀ * Real.sqrt (X : ℝ) := by
      have heq : c₀ * (C / c₀) = C := mul_div_cancel₀ C hc₀.ne'
      calc C = c₀ * (C / c₀) := heq.symm
        _ < c₀ * Real.sqrt (X : ℝ) := mul_lt_mul_of_pos_left hSgt hc₀
    have h2 : c₀ * Real.sqrt (X : ℝ) * 1 ≤
        c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hL3 (mul_nonneg hc₀.le (Real.sqrt_nonneg _))
    linarith [h1, h2]
  linarith [hSX, hgt]

/-- **Core, density form:** `1/12 + δ ≤ 1/[Mk 3 k : ℚ]` with `δ > 0` refutes
`OrbitKLogFive237 k`. -/
theorem not_orbitKLogFive237_of_three_density237 {k : ℤ} (hk : k ≠ 0) {δ : ℝ}
    (hδ : 0 < δ)
    (hd : (1 / 12 : ℝ) + δ ≤ 1 / (Module.finrank ℚ (Mk 3 k) : ℝ)) :
    ¬ OrbitKLogFive237 k :=
  not_orbitKLogFive237_of_three_floor237 (c₀ := 121 * δ ^ 2 / 2304) (by positivity)
    (eventually_orbitWeighted237_three_floor_of_density237 hk hδ hd)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
/-- **`OrbitKLogFive237` is false at every nonzero square `k = s²`**: at `ℓ = 3`
the degree is `≤ 6`, so the split density `1/[Mk : ℚ] ≥ 1/6` exceeds the centre
density `1/12` by `δ = 1/12`.  No square clause is used. -/
theorem not_orbitKLogFive237_sq {s : ℤ} (hs : s ≠ 0) :
    ¬ OrbitKLogFive237 (s ^ 2) := by
  have hk : (s ^ 2 : ℤ) ≠ 0 := pow_ne_zero 2 hs
  refine not_orbitKLogFive237_of_three_density237 hk (δ := 1 / 12) (by norm_num) ?_
  have hd6 : Module.finrank ℚ (Mk 3 (s ^ 2)) ≤ 6 := by
    have h := finrank_Mk_sq_le237 (ℓ := 3) (by norm_num) (by norm_num) hs
    simpa using h
  have hdpos : (0 : ℝ) < (Module.finrank ℚ (Mk 3 (s ^ 2)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hle : (1 / 6 : ℝ) ≤ 1 / (Module.finrank ℚ (Mk 3 (s ^ 2)) : ℝ) :=
    one_div_le_one_div_of_le hdpos (by exact_mod_cast hd6)
  linarith

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
/-- **`OrbitKLogFive237` is false at every nonzero cube `k = r³`**: at `ℓ = 3`
the degree is `≤ 8`, so the split density `1/[Mk : ℚ] ≥ 1/8` exceeds the centre
density `1/12` by `δ = 1/24`. -/
theorem not_orbitKLogFive237_cube {r : ℤ} (hr : r ≠ 0) :
    ¬ OrbitKLogFive237 (r ^ 3) := by
  have hk : (r ^ 3 : ℤ) ≠ 0 := pow_ne_zero 3 hr
  refine not_orbitKLogFive237_of_three_density237 hk (δ := 1 / 24) (by norm_num) ?_
  have hd8 : Module.finrank ℚ (Mk 3 (r ^ 3)) ≤ 8 := finrank_Mk_three_cube_le237 hr
  have hdpos : (0 : ℝ) < (Module.finrank ℚ (Mk 3 (r ^ 3)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hle : (1 / 8 : ℝ) ≤ 1 / (Module.finrank ℚ (Mk 3 (r ^ 3)) : ℝ) :=
    one_div_le_one_div_of_le hdpos (by exact_mod_cast hd8)
  linarith

end ProofGen.Erdos479
