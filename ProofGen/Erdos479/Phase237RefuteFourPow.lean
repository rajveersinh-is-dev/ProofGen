module

public import ProofGen.Erdos479.Phase237RefuteFourB
public import ProofGen.Erdos479.Phase95SubfieldBridge
public import ProofGen.Erdos479.Phase221SignedCollapse
public import ProofGen.Erdos479.Phase229OddK
public import ProofGen.Erdos479.Phase220SmallL
public import ProofGen.Erdos479.Phase237OrbitWithin

/-!
# Erdős Problem 479: generalizing the square case to `k = 4^a`

## Target

`research/wave5/DISC_H_path.md` ranked target 2 ("Generalize the square-`k`
refutation to `k = 4^a`"): the `k = 4` refutations of
`Phase237RefuteFourB` were the special case `a = 1` of the square family
`k = 4^a = 2^(2a)`.

## What is proved here

* `finrank_Mk_four_pow_le237`: `[Mk ℓ (4^a) : ℚ] ≤ ℓ(ℓ−1)` for every prime
  `ℓ` and every `a`.  Since `β^(2ℓ) = 4^a = 2^(2a)`, we have
  `β^ℓ = ± 2^a` (`betaK_pow_ell_eq_pm_two_pow237`), so `β` has degree `≤ ℓ`
  over `Fcyc`, and the tower gives `≤ (ℓ−1)·ℓ`.
* `finrank_Mk_four_pow237`: equality `[Mk ℓ (4^a) : ℚ] = ℓ(ℓ−1)` under the
  only needed hypothesis `¬ ℓ ∣ a` (`4^a = 2^(2a)` is an `ℓ`-th power in
  `ℚ` iff `ℓ ∣ 2a` iff `ℓ ∣ a` for odd `ℓ`), via `le_finrank_Mk`.
* `not_kummerSignedRemainder220_four_pow237`: `KummerSignedRemainder220`
  is **false** at every `k = 4^a`, `a ≥ 1`.  No case distinction on `3 ∣ a`
  is needed: the `ℓ = 3` `Mk`-piece of `kummerSignedDev220` is centred at
  `N/6` while the split density is `1/[Mk 3 (4^a) : ℚ] ≥ 1/6`, giving the
  same `X/(24 logX)` lower bound as in `Phase237RefuteFourB` at `a = 1`
  (indeed a `13/200 · X/logX` lower bound).

The `a = 1` instances are the theorems of `Phase237RefuteFourB`; nothing
here re-proves them.

Erdős 479 is **OPEN**: no infinitude is claimed; this file only refutes a
named sufficient hypothesis at a family of special `k`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial Filter
open scoped Topology

/-! ## 1. `(4 : ℚ)^a = 2^(2a)` and the non-power criterion -/

/-- `(4 : ℚ)^a = 2^(2a)`. -/
theorem four_pow_rat_eq_two_pow237 (a : ℕ) : ((4 : ℚ) ^ a) = (2 : ℚ) ^ (2 * a) := by
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, pow_mul]

/-- `4^a = 2^(2a)` for odd prime `ℓ` is not an `ℓ`-th power in `ℚ` when
`¬ ℓ ∣ a` (`v₂(4^a) = 2a` is not divisible by `ℓ`; `exists_pow_two_rat_iff229`). -/
theorem not_exists_pow_four_pow_rat237 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {a : ℕ}
    (ha : ¬ ℓ ∣ a) : ¬ ∃ t : ℚ, t ^ ℓ = ((4 : ℚ) ^ a) := by
  rintro ⟨t, ht⟩
  have h2 : ℓ ≠ 2 := by omega
  have hmem : ∃ x : ℚ, x ^ ℓ = (2 : ℚ) ^ (2 * a) :=
    ⟨t, by rw [ht, four_pow_rat_eq_two_pow237]⟩
  have hdvd : ℓ ∣ 2 * a := (exists_pow_two_rat_iff229 hℓ h2).mp hmem
  have hℓ2 : ¬ ℓ ∣ 2 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2'
    · exact hℓ.one_lt.ne' h1
    · exact h2 h2'
  rcases hℓ.dvd_mul.mp hdvd with h | h
  · exact hℓ2 h
  · exact ha h

/-! ## 2. The degree `[Mk ℓ (4^a) : ℚ]` -/

/-- In `KMN 1 ℓ (4^a)`, `β ^ ℓ = ± 2^a`: since `(β^ℓ)^2 = β^(2ℓ) = 4^a =
(2^a)^2` and a field has no zero divisors. -/
theorem betaK_pow_ell_eq_pm_two_pow237 {ℓ : ℕ} (hℓ : ℓ ≠ 0) (a : ℕ) :
    (betaK 1 ℓ ((4 : ℤ) ^ a)) ^ ℓ = (2 : KMN 1 ℓ ((4 : ℤ) ^ a)) ^ a ∨
      (betaK 1 ℓ ((4 : ℤ) ^ a)) ^ ℓ = -((2 : KMN 1 ℓ ((4 : ℤ) ^ a)) ^ a) := by
  have hk : ((4 : ℤ) ^ a) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hbeta := betaK_pow (m := 1) (n := ℓ) hℓ hk
  have hsq : ((betaK 1 ℓ ((4 : ℤ) ^ a)) ^ ℓ) ^ 2 =
      ((2 : KMN 1 ℓ ((4 : ℤ) ^ a)) ^ a) ^ 2 := by
    rw [← pow_mul, mul_comm ℓ 2, hbeta]
    push_cast
    have h4 : (4 : KMN 1 ℓ ((4 : ℤ) ^ a)) = (2 : KMN 1 ℓ ((4 : ℤ) ^ a)) ^ 2 := by
      norm_num
    rw [h4]
    conv_lhs => rw [← pow_mul]
    conv_rhs => rw [← pow_mul]
    rw [mul_comm]
  have hfac : ((betaK 1 ℓ ((4 : ℤ) ^ a)) ^ ℓ - (2 : KMN 1 ℓ ((4 : ℤ) ^ a)) ^ a) *
      ((betaK 1 ℓ ((4 : ℤ) ^ a)) ^ ℓ + (2 : KMN 1 ℓ ((4 : ℤ) ^ a)) ^ a) = 0 := by
    have h : ((betaK 1 ℓ ((4 : ℤ) ^ a)) ^ ℓ - (2 : KMN 1 ℓ ((4 : ℤ) ^ a)) ^ a) *
        ((betaK 1 ℓ ((4 : ℤ) ^ a)) ^ ℓ + (2 : KMN 1 ℓ ((4 : ℤ) ^ a)) ^ a) =
        ((betaK 1 ℓ ((4 : ℤ) ^ a)) ^ ℓ) ^ 2 -
          (((2 : KMN 1 ℓ ((4 : ℤ) ^ a)) ^ a)) ^ 2 := by ring
    rw [h, hsq]
    ring
  rcases mul_eq_zero.mp hfac with h | h
  · left
    exact sub_eq_zero.mp h
  · right
    linear_combination h

/-- `(minpoly (Fcyc 1 ℓ (4^a)) β).natDegree ≤ ℓ`: `β` is a root of
`X^ℓ ∓ (2^a)` over `Fcyc`, of degree `ℓ`. -/
theorem natDegree_minpoly_betaK_four_pow_Fcyc_le237 {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ) :
    (minpoly (Fcyc 1 ℓ ((4 : ℤ) ^ a)) (betaK 1 ℓ ((4 : ℤ) ^ a))).natDegree ≤ ℓ := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have hk : ((4 : ℤ) ^ a) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hint : IsIntegral (Fcyc 1 ℓ ((4 : ℤ) ^ a)) (betaK 1 ℓ ((4 : ℤ) ^ a)) :=
    (isIntegral_betaK_int hℓ0 hk).tower_top
  have hmonic := minpoly.monic hint
  rcases betaK_pow_ell_eq_pm_two_pow237 hℓ0 a with h | h
  · have hroot : aeval (betaK 1 ℓ ((4 : ℤ) ^ a))
        ((X : (Fcyc 1 ℓ ((4 : ℤ) ^ a))[X]) ^ ℓ -
          C ((2 : Fcyc 1 ℓ ((4 : ℤ) ^ a)) ^ a)) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      rw [h]
      simp only [map_ofNat]
      ring
    have hdvd := minpoly.dvd (A := Fcyc 1 ℓ ((4 : ℤ) ^ a))
      (x := betaK 1 ℓ ((4 : ℤ) ^ a)) hroot
    have hq : ((X : (Fcyc 1 ℓ ((4 : ℤ) ^ a))[X]) ^ ℓ -
        C ((2 : Fcyc 1 ℓ ((4 : ℤ) ^ a)) ^ a)) ≠ 0 :=
      (monic_X_pow_sub_C _ hℓ0).ne_zero
    have hle := hmonic.natDegree_le_of_dvd hq hdvd
    simpa only [natDegree_X_pow_sub_C] using hle
  · have hroot : aeval (betaK 1 ℓ ((4 : ℤ) ^ a))
        ((X : (Fcyc 1 ℓ ((4 : ℤ) ^ a))[X]) ^ ℓ +
          C ((2 : Fcyc 1 ℓ ((4 : ℤ) ^ a)) ^ a)) = 0 := by
      simp only [map_add, map_pow, aeval_X, aeval_C]
      rw [h]
      simp only [map_ofNat]
      ring
    have hdvd := minpoly.dvd (A := Fcyc 1 ℓ ((4 : ℤ) ^ a))
      (x := betaK 1 ℓ ((4 : ℤ) ^ a)) hroot
    have hq : ((X : (Fcyc 1 ℓ ((4 : ℤ) ^ a))[X]) ^ ℓ +
        C ((2 : Fcyc 1 ℓ ((4 : ℤ) ^ a)) ^ a)) ≠ 0 :=
      (monic_X_pow_add_C (a := ((2 : Fcyc 1 ℓ ((4 : ℤ) ^ a)) ^ a)) hℓ0).ne_zero
    have hle := hmonic.natDegree_le_of_dvd hq hdvd
    simpa only [natDegree_X_pow_add_C] using hle

/-- `[Mk ℓ (4^a) : Fcyc] ≤ ℓ`: `Mk = Fcyc⟮β⟯` and `β` has degree `≤ ℓ` over
`Fcyc` (`adjoin.finrank` + the minpoly bound). -/
theorem finrank_Mk_over_Fcyc_four_pow_le237 {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ) :
    Module.finrank (Fcyc 1 ℓ ((4 : ℤ) ^ a)) (Mk ℓ ((4 : ℤ) ^ a)) ≤ ℓ := by
  have hk : ((4 : ℤ) ^ a) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hint : IsIntegral (Fcyc 1 ℓ ((4 : ℤ) ^ a)) (betaK 1 ℓ ((4 : ℤ) ^ a)) :=
    (isIntegral_betaK_int hℓ.pos.ne' hk).tower_top
  have h := IntermediateField.adjoin.finrank hint
  rw [h]
  exact natDegree_minpoly_betaK_four_pow_Fcyc_le237 hℓ a

-- The tower `ℚ ⊆ Fcyc ⊆ Mk` is elaboration-heavy; same budget as
-- `Phase237RefuteFourB`.
set_option synthInstance.maxHeartbeats 200000 in -- elaboration-heavy tower ℚ ⊆ Fcyc ⊆ Mk
set_option maxHeartbeats 1600000 in
/-- `[Mk ℓ (4^a) : ℚ] ≤ ℓ(ℓ−1)` by the tower over `Fcyc`. -/
theorem finrank_Mk_four_pow_le237 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (a : ℕ) :
    Module.finrank ℚ (Mk ℓ ((4 : ℤ) ^ a)) ≤ ℓ * (ℓ - 1) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have htower : Module.finrank ℚ (Mk ℓ ((4 : ℤ) ^ a)) =
      Module.finrank ℚ (Fcyc 1 ℓ ((4 : ℤ) ^ a)) *
        Module.finrank (Fcyc 1 ℓ ((4 : ℤ) ^ a)) (Mk ℓ ((4 : ℤ) ^ a)) :=
    (Module.finrank_mul_finrank ℚ (Fcyc 1 ℓ ((4 : ℤ) ^ a))
      (Mk ℓ ((4 : ℤ) ^ a))).symm
  rw [htower]
  have hfcyc : Module.finrank ℚ (Fcyc 1 ℓ ((4 : ℤ) ^ a)) = ℓ - 1 := by
    rw [finrank_fcyc one_ne_zero hℓ0 ((4 : ℤ) ^ a), Nat.lcm_one_left]
    exact totient_two_mul_eq_sub_one hℓ h3
  rw [hfcyc]
  calc (ℓ - 1) * Module.finrank (Fcyc 1 ℓ ((4 : ℤ) ^ a)) (Mk ℓ ((4 : ℤ) ^ a))
      ≤ (ℓ - 1) * ℓ := Nat.mul_le_mul_left _ (finrank_Mk_over_Fcyc_four_pow_le237 hℓ a)
    _ = ℓ * (ℓ - 1) := Nat.mul_comm _ _

/-- **Exact degree `[Mk ℓ (4^a) : ℚ] = ℓ(ℓ−1)`** for prime `ℓ ≥ 3` when
`¬ ℓ ∣ a`: the upper bound above and `le_finrank_Mk` (`4^a` is not an
`ℓ`-th power in `ℚ`, `not_exists_pow_four_pow_rat237`). -/
theorem finrank_Mk_four_pow237 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {a : ℕ}
    (ha : ¬ ℓ ∣ a) : Module.finrank ℚ (Mk ℓ ((4 : ℤ) ^ a)) = ℓ * (ℓ - 1) := by
  apply le_antisymm (finrank_Mk_four_pow_le237 hℓ h3 a)
  refine le_finrank_Mk hℓ h3 (pow_ne_zero _ (by norm_num)) (fun t ht => ?_)
  exact not_exists_pow_four_pow_rat237 hℓ h3 ha ⟨t, by simpa using ht⟩

/-! ## 3. The split density of `Mk 3 (4^a)` without the non-power hypothesis -/

/-- **Split density for `Mk ℓ k`, non-power hypothesis dropped:** the proof
of `tendsto_splitPrimesLe_Mk_220` never uses `∀ t : ℚ, t ^ ℓ ≠ k`; only
`k ≠ 0`, Galois (`isGalois_Mk`) and PIT (`primeIdealTheoremHyp_Mk_220`). -/
theorem tendsto_splitPrimesLe_Mk_220' {ℓ : ℕ} (hℓ : ℓ.Prime) (_h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (Mk ℓ k) X).card : ℝ) /
        (Nat.primeCounting X : ℝ))
      Filter.atTop (𝓝 (1 / (Module.finrank ℚ (Mk ℓ k) : ℝ))) := by
  have : IsGalois ℚ (Mk ℓ k) := isGalois_Mk hℓ hk
  exact tendsto_split_density (Mk ℓ k) (primeIdealTheoremHyp_Mk_220 k)

/-- **Split density of `Mk 3 (4^a)` on the `logX/X` scale:** `#split·logX/X →
1/[Mk 3 (4^a) : ℚ]` (`tendsto_splitPrimesLe_Mk_220'` times PNT
`π(X)·logX/X → 1`). -/
theorem tendsto_splitPrimesLe_Mk_three_four_pow237 (a : ℕ) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) Filter.atTop
      (𝓝 (1 / (Module.finrank ℚ (Mk 3 ((4 : ℤ) ^ a)) : ℝ))) := by
  have h1 : Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X).card : ℝ) /
        (Nat.primeCounting X : ℝ)) Filter.atTop
      (𝓝 (1 / (Module.finrank ℚ (Mk 3 ((4 : ℤ) ^ a)) : ℝ))) :=
    tendsto_splitPrimesLe_Mk_220' (by norm_num) (by norm_num)
      (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0))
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

/-- Eventually the split count of `Mk 3 (4^a)` is `≥ (3/20)·X/logX`: the
split density `1/d` with `d = [Mk 3 (4^a) : ℚ] ≤ 6` is `≥ 1/6`. -/
theorem eventually_splitPrimesLe_Mk_three_four_pow237 (a : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (3 / 20 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X).card : ℝ) := by
  have hd6 : Module.finrank ℚ (Mk 3 ((4 : ℤ) ^ a)) ≤ 6 := by
    have h := finrank_Mk_four_pow_le237 (ℓ := 3) (by norm_num) (by norm_num) a
    simpa using h
  have hdpos : (0 : ℝ) < (Module.finrank ℚ (Mk 3 ((4 : ℤ) ^ a)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hle : (1 / 6 : ℝ) ≤ 1 / (Module.finrank ℚ (Mk 3 ((4 : ℤ) ^ a)) : ℝ) := by
    exact one_div_le_one_div_of_le hdpos (by exact_mod_cast hd6)
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      (3 / 20 : ℝ) < ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ) :=
    (tendsto_splitPrimesLe_Mk_three_four_pow237 a).eventually
      (Ioi_mem_nhds (lt_of_lt_of_le (by norm_num : (3 / 20 : ℝ) < 1 / 6) hle))
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with X hX hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [lt_div_iff₀ hXpos] at hX
  rw [div_le_iff₀ hLpos]
  linarith

/-! ## 4. The `ℓ = 3` AP input at `k = 4^a` -/

/-- `(4^a).primeFactors = {2}` for `a ≥ 1`. -/
theorem primeFactors_four_pow237 {a : ℕ} (ha : 1 ≤ a) :
    ((4 : ℕ) ^ a).primeFactors = {2} := by
  have h : (4 : ℕ) ^ a = 2 ^ (2 * a) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, pow_mul]
  rw [h]
  exact Nat.primeFactors_prime_pow (p := 2) (k := 2 * a) (by omega) Nat.prime_two

/-- `Ek' ℓ (4^a) ⊆ {2, ℓ}` for `a ≥ 1`: the only prime dividing `4^a` is `2`. -/
theorem Ek_four_pow_subset_pair237 {ℓ : ℕ} (hℓ : ℓ.Prime) {a : ℕ} (ha : 1 ≤ a) :
    Ek' ℓ ((4 : ℤ) ^ a) ⊆ {2, ℓ} := by
  intro p hp
  have hk : ((4 : ℤ) ^ a) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h := Ek'_subset hℓ hk hp
  have h4 : (((4 : ℤ) ^ a).natAbs) = (4 : ℕ) ^ a := by
    rw [Int.natAbs_pow]
    norm_num
  rw [h4, primeFactors_four_pow237 ha] at h
  simpa using h

/-- At `k = 4^a` and `ℓ = 3`, the `Ek'`- and `E4'`-AP finsets agree: both
exception sets lie in `{2, 3}`. -/
theorem apFinset169_three_Ek_four_pow_eq_E4'237 {a : ℕ} (ha : 1 ≤ a) (X : ℕ) :
    apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a)) =
      apFinset169 X 3 (E4' 3 ((4 : ℤ) ^ a)) := by
  rw [apFinset169_eq_of_subset_pair237 (by norm_num : Nat.Prime 3)
      (Ek_four_pow_subset_pair237 (by norm_num : Nat.Prime 3) ha),
    apFinset169_eq_of_subset_pair237 (by norm_num : Nat.Prime 3)
      (E4'_subset (by norm_num : Nat.Prime 3)
        (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0)))]

/-- AP density at `ℓ = 3` with exception set `Ek' 3 (4^a)`: `N·logX/X → 1/2`. -/
theorem tendsto_apFinset169_three_Ek_four_pow237 {a : ℕ} (ha : 1 ≤ a) :
    Filter.Tendsto
      (fun X : ℕ => ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) Filter.atTop (𝓝 (1 / 2)) := by
  have h := tendsto_apFinset169_three170 (k := ((4 : ℤ) ^ a))
    (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0))
  simpa only [apFinset169_three_Ek_four_pow_eq_E4'237 ha] using h

/-- The AP count at `ℓ = 3`, `k = 4^a`, is eventually `≥ (49/100)·X/logX`. -/
theorem apFinset169_three_Ek_four_pow_card_lower237 {a : ℕ} (ha : 1 ≤ a) :
    ∃ X₁ : ℕ, ∀ X ≥ X₁,
      (49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) := by
  obtain ⟨X₁, h⟩ := apFinset169_three_card_lower170 (k := ((4 : ℤ) ^ a))
    (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0))
  refine ⟨X₁, fun X hX => ?_⟩
  have h' := h X hX
  have heq : (1 / 2 - 1 / 100 : ℝ) = 49 / 100 := by norm_num
  rwa [heq, ← apFinset169_three_Ek_four_pow_eq_E4'237 ha] at h'

/-- Eventually `N ≤ (51/100)·X/logX` at `ℓ = 3`, `k = 4^a`. -/
theorem eventually_apFinset169_three_Ek_four_pow_card_upper237 {a : ℕ} (ha : 1 ≤ a) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ≤
        (51 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) * Real.log (X : ℝ) /
          (X : ℝ) < (51 / 100 : ℝ) :=
    (tendsto_apFinset169_three_Ek_four_pow237 ha).eventually
      (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 51 / 100))
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with X hX hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [div_lt_iff₀ hXpos] at hX
  rw [le_div_iff₀ hLpos]
  linarith

/-! ## 5. The `Mk`-piece lower bound and `¬ KummerSignedRemainder220 (4^a)` -/

/-- The nonexceptional split count of `Mk 3 (4^a)` loses at most `2` primes:
`Ek' 3 (4^a) ⊆ {2, 3}` has cardinality `≤ 2`. -/
theorem splitPrimesLe_Mk_sdiff_card_ge237 {a : ℕ} (ha : 1 ≤ a) (X : ℕ) :
    ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X).card : ℝ) - 2 ≤
      ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X \ Ek' 3 ((4 : ℤ) ^ a)).card : ℝ) := by
  have hcard : (Ek' 3 ((4 : ℤ) ^ a)).card ≤ 2 := by
    have h := Finset.card_le_card
      (Ek_four_pow_subset_pair237 (by norm_num : Nat.Prime 3) ha)
    simpa using h
  have h := Finset.card_sdiff_add_card_inter
    (splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X) (Ek' 3 ((4 : ℤ) ^ a))
  have hcast : ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X \ Ek' 3 ((4 : ℤ) ^ a)).card : ℝ) +
      ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X ∩ Ek' 3 ((4 : ℤ) ^ a)).card : ℝ) =
      ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X).card : ℝ) := by
    exact_mod_cast h
  have hinter : ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X ∩ Ek' 3 ((4 : ℤ) ^ a)).card : ℝ) ≤ 2 := by
    have h1 : ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X ∩ Ek' 3 ((4 : ℤ) ^ a)).card : ℝ) ≤
        ((Ek' 3 ((4 : ℤ) ^ a)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_right)
    have h2 : ((Ek' 3 ((4 : ℤ) ^ a)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    linarith
  linarith

/-- Eventually the `a = k` signed deviation at `ℓ = 3`, `k = 4^a`, is at
least `X/(24 log X)`: the `Mk` piece is `|#split − 2 − N/6| ≥ (13/200)·X/logX`. -/
theorem eventually_kummerSignedDev220_three_four_pow237 {a : ℕ} (ha : 1 ≤ a) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 24 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        kummerSignedDev220 X 3 ((4 : ℤ) ^ a) := by
  have hevS := eventually_splitPrimesLe_Mk_three_four_pow237 a
  have hevN := eventually_apFinset169_three_Ek_four_pow_card_upper237 ha
  have hevXL := eventually_two_hundred_le_div_log237B
  filter_upwards [hevS, hevN, hevXL, Filter.eventually_ge_atTop 2] with X hS hN hXL hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h2 : (2 : ℝ) ≤ (1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
    have heq : (1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
        (1 / 100) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    rw [heq]
    nlinarith
  have hsd := splitPrimesLe_Mk_sdiff_card_ge237 ha X
  have hmain : (1 / 24 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X \ Ek' 3 ((4 : ℤ) ^ a)).card : ℝ) -
        ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) / (2 * (3 : ℝ)) := by
    have hM : (0 : ℝ) < (X : ℝ) / Real.log (X : ℝ) := div_pos hXpos hLpos
    have e1 : (3 / 20 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
        (3 / 20) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    have e2 : (51 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
        (51 / 100) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    have e3 : (1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
        (1 / 100) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    have e4 : (1 / 24 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
        (1 / 24) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    rw [e4]
    have hS' : (3 / 20 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤
        ((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X).card : ℝ) := by
      rwa [e1] at hS
    have hN' : ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ≤
        (51 / 100) * ((X : ℝ) / Real.log (X : ℝ)) := by
      rwa [e2] at hN
    have h2' : (2 : ℝ) ≤ (1 / 100) * ((X : ℝ) / Real.log (X : ℝ)) := by
      rwa [e3] at h2
    have hN6 : ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) / 6 ≤
        (51 / 600 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hN' (by norm_num : (0 : ℝ) ≤ 1 / 6)
      calc ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) / 6
          = (1 / 6) * ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) := by ring
        _ ≤ (1 / 6) * ((51 / 100) * ((X : ℝ) / Real.log (X : ℝ))) := h
        _ = (51 / 600 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    have e : ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) / (2 * (3 : ℝ)) =
        ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) / 6 := by norm_num
    rw [e]
    linarith
  have habs : (1 / 24 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      |((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X \ Ek' 3 ((4 : ℤ) ^ a)).card : ℝ) -
        ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) / (2 * (3 : ℝ))| :=
    hmain.trans (le_abs_self _)
  have hdev : |((splitPrimesLe (Mk 3 ((4 : ℤ) ^ a)) X \ Ek' 3 ((4 : ℤ) ^ a)).card : ℝ) -
        ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) / (2 * (3 : ℝ))| ≤
      kummerSignedDev220 X 3 ((4 : ℤ) ^ a) := by
    unfold kummerSignedDev220
    exact le_add_of_nonneg_left (abs_nonneg _)
  exact habs.trans hdev

/-- **`KummerSignedRemainder220 (4^a)` is false for every `a ≥ 1`:** the
`ℓ = 3` summand of the canonical signed deviation is `≥ X/(24 logX)`, which
dominates `C·X/(logX)²` for `log X > 24C`. -/
theorem not_kummerSignedRemainder220_four_pow237 (a : ℕ) (ha : 1 ≤ a) :
    ¬ KummerSignedRemainder220 ((4 : ℤ) ^ a) := by
  rintro ⟨C, hC, X₀, hbound⟩
  have hevC : ∀ᶠ X : ℕ in Filter.atTop,
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 <
        (1 / 24 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
    have hlogN : ∀ᶠ X : ℕ in Filter.atTop, 24 * C < Real.log (X : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_gt_atTop (24 * C))
    filter_upwards [hlogN, Filter.eventually_ge_atTop 2] with X hX hX2
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hCL : C / Real.log (X : ℝ) < 1 / 24 := by
      rw [div_lt_iff₀ hLpos]
      linarith
    have hXLpos : (0 : ℝ) < (X : ℝ) / Real.log (X : ℝ) := div_pos hXpos hLpos
    have e1 : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        (C / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp
    have e2 : (1 / 24 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
        (1 / 24) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right hCL hXLpos
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 36).and ((Filter.eventually_ge_atTop X₀).and
      ((eventually_kummerSignedDev220_three_four_pow237 ha).and hevC)))
  obtain ⟨h36, hX₀, hdev, hlt⟩ := hX₁ X₁ le_rfl
  have hsum : (1 / 24 : ℝ) * (X₁ : ℝ) / Real.log (X₁ : ℝ) ≤
      ∑ ℓ ∈ levelRange169 X₁, kummerSignedDev220 X₁ ℓ ((4 : ℤ) ^ a) :=
    hdev.trans (Finset.single_le_sum
      (f := fun ℓ => kummerSignedDev220 X₁ ℓ ((4 : ℤ) ^ a))
      (fun ℓ _ => by unfold kummerSignedDev220; positivity)
      (three_mem_levelRange237B h36))
  have hb := hbound X₁ hX₀
  linarith

/-! ## 6. The orbit part at `k = 4^a`, conditional on the missing square clause

At `k = 4` the Phase 237B proof uses `powResidueVal169_spec` clause 3,
which is stated only for the argument `a = 4`: `4 = 2²` is a square, so
the discrete log of `4` is even and `(powResidueVal169 p 3 4) ^ 3 = 1`.
For `k = 4^a = (2^a)²` the same mathematical argument applies, but the
`powResidueVal169` construction in `Phase169AvgCheb` does not expose it
(and the chosen value is not pinned down by the exposed spec), so it is
recorded here as an explicit hypothesis `h3` instead of being re-proved.
The whole orbit floor and `¬ OrbitKLogFive237` then follow verbatim. -/

/-- Conditional form of `residueCount221_eq_zero_of_order237B` at `k = 4^a`:
if every Kummer value at `a = 4^a` is a cube root of `1`, then residues of
order `2` or `6` in `μ_6` are never Kummer values. -/
theorem residueCount221_eq_zero_of_order_four_pow237 {a : ℕ}
    (h3 : ∀ {X : ℕ} {p : ℕ}, p ∈ apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a)) →
      (powResidueVal169 p 3 ((4 : ℤ) ^ a)) ^ 3 = 1)
    {X : ℕ} {v : ℂ} (hord : orderOf v = 2 ∨ orderOf v = 6) :
    residueCount221 powResidueVal169 X 3 ((4 : ℤ) ^ a)
      (Ek' 3 ((4 : ℤ) ^ a)) v = 0 := by
  unfold residueCount221
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hEq
  have h3p := h3 hp
  rw [hEq] at h3p
  have hdvd := orderOf_dvd_of_pow_eq_one h3p
  rcases hord with h | h <;> rw [h] at hdvd <;> norm_num at hdvd

/-- **The `ℓ = 3` orbit floor at `k = 4^a`**, conditional on the square
clause `h3`: the order-`2` and order-`6` classes of `μ_6` are empty, so
their two summands of the orbit aggregate total `N²/12`. -/
theorem sq_div_twelve_le_orbitWeighted_four_pow237 {a : ℕ}
    (h3 : ∀ {X : ℕ} {p : ℕ}, p ∈ apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a)) →
      (powResidueVal169 p 3 ((4 : ℤ) ^ a)) ^ 3 = 1)
    (X : ℕ) :
    ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 / 12 ≤
      orbitWeighted237 powResidueVal169 X 3 ((4 : ℤ) ^ a)
        (Ek' 3 ((4 : ℤ) ^ a)) := by
  have hO2 : orbitCount235 powResidueVal169 X 3 ((4 : ℤ) ^ a)
      (Ek' 3 ((4 : ℤ) ^ a)) 2 = 0 := by
    unfold orbitCount235
    refine Finset.sum_eq_zero (fun v hv => ?_)
    exact residueCount221_eq_zero_of_order_four_pow237 h3
      (Or.inl (Finset.mem_filter.mp hv).2)
  have hO6 : orbitCount235 powResidueVal169 X 3 ((4 : ℤ) ^ a)
      (Ek' 3 ((4 : ℤ) ^ a)) 6 = 0 := by
    unfold orbitCount235
    refine Finset.sum_eq_zero (fun v hv => ?_)
    exact residueCount221_eq_zero_of_order_four_pow237 h3
      (Or.inr (Finset.mem_filter.mp hv).2)
  have hsub : ({2, 6} : Finset ℕ) ⊆ (2 * 3).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨by norm_num, by norm_num⟩
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg
    (s := ({2, 6} : Finset ℕ)) (t := (2 * 3).divisors)
    (f := fun d => (1 / (Nat.totient d : ℝ)) *
        (orbitCount235 powResidueVal169 X 3 ((4 : ℤ) ^ a)
            (Ek' 3 ((4 : ℤ) ^ a)) d -
          (Nat.totient d : ℝ) *
            ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) /
            (2 * (3 : ℝ))) ^ 2)
    hsub (fun d _ _ => mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
  have hpair : (∑ d ∈ ({2, 6} : Finset ℕ),
      (1 / (Nat.totient d : ℝ)) *
        (orbitCount235 powResidueVal169 X 3 ((4 : ℤ) ^ a)
            (Ek' 3 ((4 : ℤ) ^ a)) d -
          (Nat.totient d : ℝ) *
            ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) /
            (2 * (3 : ℝ))) ^ 2) =
      ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 / 12 := by
    rw [Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 6), hO2, hO6]
    have h2 : Nat.totient 2 = 1 := by decide
    have h6 : Nat.totient 6 = 2 := by decide
    rw [h2, h6]
    ring_nf
  change ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 / 12 ≤
    ∑ d ∈ (2 * 3).divisors,
      (1 / (Nat.totient d : ℝ)) *
        (orbitCount235 powResidueVal169 X 3 ((4 : ℤ) ^ a)
            (Ek' 3 ((4 : ℤ) ^ a)) d -
          (Nat.totient d : ℝ) *
            ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) /
            (2 * (3 : ℝ))) ^ 2
  rw [← hpair]
  exact hmono

/-- **`OrbitKLogFive237 (4^a)` is false**, conditional on the square clause
`h3`: at `ℓ = 3` the orbit aggregate is `≥ N²/12 ≥ ((49/100)²/12)·X²/(logX)²`,
which dominates `C·X√X/(logX)^5` since `√X·(logX)^3 → ∞`. -/
theorem not_orbitKLogFive237_four_pow237_of_pow_three {a : ℕ} (ha : 1 ≤ a)
    (h3 : ∀ {X : ℕ} {p : ℕ}, p ∈ apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a)) →
      (powResidueVal169 p 3 ((4 : ℤ) ^ a)) ^ 3 = 1) :
    ¬ OrbitKLogFive237 ((4 : ℤ) ^ a) := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨Xa, hA⟩ := apFinset169_three_Ek_four_pow_card_lower237 ha
  set c₀ : ℝ := (49 / 100) ^ 2 / 12 with hc₀def
  have hc₀pos : (0 : ℝ) < c₀ := by rw [hc₀def]; norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / c₀) ^ 2)
  set X : ℕ := max (max (max Xa X₀) 36) N with hXdef
  have hXa : Xa ≤ X := by
    apply le_trans (le_max_left Xa X₀)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hXX₀ : X₀ ≤ X := by
    apply le_trans (le_max_right Xa X₀)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hX36 : 36 ≤ X := by
    apply le_trans (le_max_right (max Xa X₀) 36)
    exact le_max_left _ _
  have hXN : N ≤ X := le_max_right _ _
  have hX16 : 16 ≤ X := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hSpos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXposR
  have hmem3 : 3 ∈ levelRange169 X := three_mem_levelRange237B hX36
  have hN3 : (49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) := hA X hXa
  have hfloor3 : ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 / 12 ≤
      orbitWeighted237 powResidueVal169 X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) :=
    sq_div_twelve_le_orbitWeighted_four_pow237 h3 X
  have hsumge : orbitWeighted237 powResidueVal169 X 3 ((4 : ℤ) ^ a)
        (Ek' 3 ((4 : ℤ) ^ a)) ≤
      ∑ ℓ ∈ levelRange169 X,
        orbitWeighted237 powResidueVal169 X ℓ ((4 : ℤ) ^ a) (Ek' ℓ ((4 : ℤ) ^ a)) :=
    Finset.single_le_sum
      (f := fun ℓ => orbitWeighted237 powResidueVal169 X ℓ ((4 : ℤ) ^ a)
        (Ek' ℓ ((4 : ℤ) ^ a)))
      (fun ℓ _ => orbitWeighted237_nonneg _ _ _ _ _) hmem3
  have hsq : ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) hXnn) hLpos.le) hN3 2
  have hbound := hb X hXX₀
  have hI : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    have h1 : ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 / 12 ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
      linarith [hsq, hfloor3, hsumge, hbound]
    have heq : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 =
        ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 / 12 := by
      rw [hc₀def]
      field_simp
    rwa [heq]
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
    rw [Real.lt_sqrt (div_nonneg hC.le hc₀pos.le)]
    linarith [hN, hNX]
  have hL3 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog1 3
    simpa using h
  have hgt : C < c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have h1 : C < c₀ * Real.sqrt (X : ℝ) := by
      have heq : c₀ * (C / c₀) = C := mul_div_cancel₀ C hc₀pos.ne'
      calc C = c₀ * (C / c₀) := heq.symm
        _ < c₀ * Real.sqrt (X : ℝ) := mul_lt_mul_of_pos_left hSgt hc₀pos
    have h2 : c₀ * Real.sqrt (X : ℝ) * 1 ≤
        c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hL3 (mul_nonneg hc₀pos.le (Real.sqrt_nonneg _))
    linarith [h1, h2]
  linarith [hSX, hgt]

end ProofGen.Erdos479
