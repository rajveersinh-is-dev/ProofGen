module

public import ProofGen.Erdos479.Phase237OrbitWithin
public import ProofGen.Erdos479.Phase95SubfieldBridge
public import ProofGen.Erdos479.Phase221SignedCollapse
public import ProofGen.Erdos479.Phase237RefuteFour
public import ProofGen.Erdos479.Phase229OddK
public import ProofGen.Erdos479.Phase220SmallL

/-!
# Erdős Problem 479: Phase 237B — refuting the signed remainder at `k = 4`

## Targets

`research/wave4/DISC_G_kummer.md` §2.4 and ranked targets 1–2 claim
`[would be proved]`:

1. `¬ KummerSignedRemainder220 4`: at the square `k = 4` the `k`-piece
   centre `N/(2ℓ)` is half the true main term, because
   `[Mk ℓ 4 : ℚ] = ℓ(ℓ−1)` (not `2ℓ(ℓ−1)`).
2. `¬ OrbitKLogFive237 4`: the `μ_{2ℓ}` orbit aggregate at `a = 4`
   carries the principal floor, which is `≍ X²/log²X` at `ℓ = 3`
   against the `X√X/(logX)^5` scale.

## What is proved here

* `finrank_Mk_four237`: the exact degree `[Mk ℓ 4 : ℚ] = ℓ(ℓ−1)`
  for prime `ℓ ≥ 3`.  The lower bound is `le_finrank_Mk`
  (`Phase95SubfieldBridge`); the upper bound is new: `β^ℓ = ±2`
  because `β^{2ℓ} = 4`, so the `Fcyc`-degree of `Mk = Fcyc⟮β⟯` is
  `≤ ℓ`, and the tower gives `≤ ℓ(ℓ−1)`.

* `not_kummerSignedRemainder220_four`: `KummerSignedRemainder220 4` is
  **false**.  At `ℓ = 3` the AP count is `≍ X/logX`
  (`tendsto_apFinset169_three170`) while `Mk 3 4` has split density
  `1/6` (`tendsto_splitPrimesLe_Mk_220`, `finrank_Mk_three_four237`);
  the `Mk` piece of `kummerSignedDev220 X 3 4` is therefore
  `≥ X/(24 logX)` eventually (`eventually_kummerSignedDev220_three_four237B`),
  which dominates `C·X/(logX)²` once `log X > 24C`.

* `not_orbitKLogFive237_four`: `OrbitKLogFive237 4` is **false**.
  Since `4 = 2²` is a square, every value `powResidueVal169 p 3 4` is a
  cube root of `1` (`powResidueVal169_spec` clause 3), so the order-`2`
  and order-`6` classes of `μ_6` are empty; the corresponding two
  summands of `orbitWeighted237` total
  `N²/12 ≥ ((49/100)²/12)·X²/(logX)²` (`sq_div_twelve_le_orbitWeighted237`),
  which dominates `X√X/(logX)⁵` since `√X·(logX)³ → ∞`.

## Record correction

`research/wave3/DISC_F_shortest_path.md:396` said "`C231 4` is not
refuted"; this file refutes `KummerSignedRemainder220 4`, hence
`C231 4` and `220SM 4` by the canonical chain
(`KummerSignedRemainderC231_iff_220`, Phase231).

Erdős 479 is **OPEN**: no infinitude is claimed; this file only
refutes named sufficient hypotheses at one special `k`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial Filter
open scoped Topology

/-! ## 1. The degree `[Mk ℓ 4 : ℚ] = ℓ(ℓ−1)` -/

/-- `4` is not an `ℓ`-th power in `ℚ` for an odd prime `ℓ ≥ 3`
(`v₂(4) = 2` is not divisible by `ℓ`; `exists_pow_two_rat_iff229`). -/
theorem not_exists_pow_four_rat237 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    ¬ ∃ t : ℚ, t ^ ℓ = (4 : ℚ) := by
  rintro ⟨t, ht⟩
  have h2 : ℓ ≠ 2 := by omega
  have hmem : ∃ x : ℚ, x ^ ℓ = (2 : ℚ) ^ 2 := ⟨t, by rw [ht]; norm_num⟩
  have hdvd : ℓ ∣ 2 := (exists_pow_two_rat_iff229 hℓ h2).mp hmem
  have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- In `KMN 1 ℓ 4`, `β ^ ℓ = ± 2`: since `(β^ℓ)^2 = β^(2ℓ) = 4` and a
field has no zero divisors. -/
theorem betaK_pow_ell_eq_pm_two237 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (betaK 1 ℓ (4 : ℤ)) ^ ℓ = 2 ∨ (betaK 1 ℓ (4 : ℤ)) ^ ℓ = -2 := by
  have hk : (4 : ℤ) ≠ 0 := by norm_num
  have hbeta := betaK_pow (m := 1) (n := ℓ) hℓ hk
  have hsq : ((betaK 1 ℓ (4 : ℤ)) ^ ℓ) ^ 2 = (4 : KMN 1 ℓ (4 : ℤ)) := by
    rw [← pow_mul, mul_comm ℓ 2, hbeta]
    norm_num
  have hfac : ((betaK 1 ℓ (4 : ℤ)) ^ ℓ - 2) *
      ((betaK 1 ℓ (4 : ℤ)) ^ ℓ + 2) = 0 := by
    have h : ((betaK 1 ℓ (4 : ℤ)) ^ ℓ - 2) *
        ((betaK 1 ℓ (4 : ℤ)) ^ ℓ + 2) =
        ((betaK 1 ℓ (4 : ℤ)) ^ ℓ) ^ 2 - 4 := by ring
    rw [h, hsq]
    ring
  rcases mul_eq_zero.mp hfac with h | h
  · left
    exact sub_eq_zero.mp h
  · right
    linear_combination h

/-- `(minpoly (Fcyc 1 ℓ 4) β).natDegree ≤ ℓ`: `β` is a root of
`X^ℓ ∓ 2` over `Fcyc`, of degree `ℓ`. -/
theorem natDegree_minpoly_betaK_four_Fcyc_le237 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (minpoly (Fcyc 1 ℓ (4 : ℤ)) (betaK 1 ℓ (4 : ℤ))).natDegree ≤ ℓ := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have hk : (4 : ℤ) ≠ 0 := by norm_num
  have hint : IsIntegral (Fcyc 1 ℓ (4 : ℤ)) (betaK 1 ℓ (4 : ℤ)) :=
    (isIntegral_betaK_int hℓ0 hk).tower_top
  have hmonic := minpoly.monic hint
  rcases betaK_pow_ell_eq_pm_two237 hℓ0 with h | h
  · have hroot : aeval (betaK 1 ℓ (4 : ℤ))
        ((X : (Fcyc 1 ℓ (4 : ℤ))[X]) ^ ℓ - C 2) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      rw [h]
      simp only [map_ofNat]
      norm_num
    have hdvd := minpoly.dvd (A := Fcyc 1 ℓ (4 : ℤ)) (x := betaK 1 ℓ (4 : ℤ)) hroot
    have hq : ((X : (Fcyc 1 ℓ (4 : ℤ))[X]) ^ ℓ - C 2) ≠ 0 :=
      (monic_X_pow_sub_C (2 : Fcyc 1 ℓ (4 : ℤ)) hℓ0).ne_zero
    have hle := hmonic.natDegree_le_of_dvd hq hdvd
    simpa using hle
  · have hroot : aeval (betaK 1 ℓ (4 : ℤ))
        ((X : (Fcyc 1 ℓ (4 : ℤ))[X]) ^ ℓ + C 2) = 0 := by
      simp only [map_add, map_pow, aeval_X, aeval_C]
      rw [h]
      simp only [map_ofNat]
      ring
    have hdvd := minpoly.dvd (A := Fcyc 1 ℓ (4 : ℤ)) (x := betaK 1 ℓ (4 : ℤ)) hroot
    have hq : ((X : (Fcyc 1 ℓ (4 : ℤ))[X]) ^ ℓ + C 2) ≠ 0 :=
      (monic_X_pow_add_C (a := (2 : Fcyc 1 ℓ (4 : ℤ))) hℓ0).ne_zero
    have hle := hmonic.natDegree_le_of_dvd hq hdvd
    simpa using hle

/-- `[Mk ℓ 4 : Fcyc] ≤ ℓ`: `Mk = Fcyc⟮β⟯` and `β` has degree `≤ ℓ` over
`Fcyc` (`adjoin.finrank` + the minpoly bound). -/
theorem finrank_Mk_over_Fcyc_le237 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Module.finrank (Fcyc 1 ℓ (4 : ℤ)) (Mk ℓ (4 : ℤ)) ≤ ℓ := by
  have hk : (4 : ℤ) ≠ 0 := by norm_num
  have hint : IsIntegral (Fcyc 1 ℓ (4 : ℤ)) (betaK 1 ℓ (4 : ℤ)) :=
    (isIntegral_betaK_int hℓ.pos.ne' hk).tower_top
  have h := IntermediateField.adjoin.finrank hint
  rw [h]
  exact natDegree_minpoly_betaK_four_Fcyc_le237 hℓ

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- `[Mk ℓ 4 : ℚ] ≤ ℓ(ℓ−1)` by the tower over `Fcyc`. -/
theorem finrank_Mk_four_le237 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    Module.finrank ℚ (Mk ℓ (4 : ℤ)) ≤ ℓ * (ℓ - 1) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have htower : Module.finrank ℚ (Mk ℓ (4 : ℤ)) =
      Module.finrank ℚ (Fcyc 1 ℓ (4 : ℤ)) *
        Module.finrank (Fcyc 1 ℓ (4 : ℤ)) (Mk ℓ (4 : ℤ)) :=
    (Module.finrank_mul_finrank ℚ (Fcyc 1 ℓ (4 : ℤ)) (Mk ℓ (4 : ℤ))).symm
  rw [htower]
  have hfcyc : Module.finrank ℚ (Fcyc 1 ℓ (4 : ℤ)) = ℓ - 1 := by
    rw [finrank_fcyc one_ne_zero hℓ0 (4 : ℤ), Nat.lcm_one_left]
    exact totient_two_mul_eq_sub_one hℓ h3
  rw [hfcyc]
  calc (ℓ - 1) * Module.finrank (Fcyc 1 ℓ (4 : ℤ)) (Mk ℓ (4 : ℤ))
      ≤ (ℓ - 1) * ℓ := Nat.mul_le_mul_left _ (finrank_Mk_over_Fcyc_le237 hℓ)
    _ = ℓ * (ℓ - 1) := Nat.mul_comm _ _

/-- **Exact degree `[Mk ℓ 4 : ℚ] = ℓ(ℓ−1)`** for prime `ℓ ≥ 3`: the upper
bound above and `le_finrank_Mk` (`4` is not an `ℓ`-th power in `ℚ`,
`not_exists_pow_four_rat237`). -/
theorem finrank_Mk_four237 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    Module.finrank ℚ (Mk ℓ (4 : ℤ)) = ℓ * (ℓ - 1) := by
  apply le_antisymm (finrank_Mk_four_le237 hℓ h3)
  exact le_finrank_Mk hℓ h3 (by norm_num)
    (fun t ht => not_exists_pow_four_rat237 hℓ h3 ⟨t, by simpa using ht⟩)

/-- The `ℓ = 3` case: `[Mk 3 4 : ℚ] = 6`. -/
theorem finrank_Mk_three_four237 : Module.finrank ℚ (Mk 3 (4 : ℤ)) = 6 := by
  have h := finrank_Mk_four237 (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)
  simpa using h

/-! ## 2. The `ℓ = 3` AP input at `k = 4` -/

/-- `3 ∈ levelRange169 X` for `X ≥ 36` (`√X ≥ 6`, `log X ≥ 1`). -/
theorem three_mem_levelRange237B {X : ℕ} (hX : 36 ≤ X) : 3 ∈ levelRange169 X :=
  mem_levelRange169.mpr
    ⟨by norm_num, by omega, by norm_num, three_le_sqrt_mul_log225 hX⟩

/-- At `k = 4` and `ℓ = 3`, the `Ek'`- and `E4'`-AP finsets agree: both
exception sets lie in `{2, 3}`, and no prime counted by the AP finset is
`2` or `3`. -/
theorem apFinset169_three_Ek_four_eq_E4'237B (X : ℕ) :
    apFinset169 X 3 (Ek' 3 (4 : ℤ)) = apFinset169 X 3 (E4' 3 (4 : ℤ)) := by
  rw [apFinset169_eq_of_subset_pair237 (by norm_num : Nat.Prime 3)
      (Ek_four_subset_pair237 (by norm_num : Nat.Prime 3)),
    apFinset169_eq_of_subset_pair237 (by norm_num : Nat.Prime 3)
      (E4'_subset (by norm_num : Nat.Prime 3) (by norm_num : (4 : ℤ) ≠ 0))]

/-- AP density at `ℓ = 3` with exception set `Ek' 3 4`: `N·logX/X → 1/2`. -/
theorem tendsto_apFinset169_three_Ek_four237B :
    Filter.Tendsto
      (fun X : ℕ => ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) Filter.atTop (𝓝 (1 / 2)) := by
  have h := tendsto_apFinset169_three170 (k := (4 : ℤ)) (by norm_num)
  simpa only [apFinset169_three_Ek_four_eq_E4'237B] using h

/-- The AP count at `ℓ = 3`, `k = 4`, is eventually `≥ (49/100)·X/logX`. -/
theorem apFinset169_three_Ek_four_card_lower237B :
    ∃ X₁ : ℕ, ∀ X ≥ X₁,
      (49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) := by
  obtain ⟨X₁, h⟩ := apFinset169_three_card_lower170 (k := (4 : ℤ)) (by norm_num)
  refine ⟨X₁, fun X hX => ?_⟩
  have h' := h X hX
  have heq : (1 / 2 - 1 / 100 : ℝ) = 49 / 100 := by norm_num
  rwa [heq, ← apFinset169_three_Ek_four_eq_E4'237B] at h'

/-! ## 3. The split density of `Mk 3 4` -/

/-- **Split density of `Mk 3 4` on the `logX/X` scale:** `#split·logX/X → 1/6`.
Chebotarev density `1/[Mk 3 4 : ℚ] = 1/6` (`tendsto_splitPrimesLe_Mk_220`,
`finrank_Mk_three_four237`) times PNT `π(X)·logX/X → 1`
(`tendsto_primeCounting_mul_log_div_nat`). -/
theorem tendsto_splitPrimesLe_Mk_three_four237B :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (Mk 3 (4 : ℤ)) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) Filter.atTop (𝓝 (1 / 6)) := by
  have h1 : Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (Mk 3 (4 : ℤ)) X).card : ℝ) /
        (Nat.primeCounting X : ℝ)) Filter.atTop (𝓝 (1 / 6)) := by
    have h := tendsto_splitPrimesLe_Mk_220 (ℓ := 3) (k := (4 : ℤ))
      (by norm_num) (by norm_num) (by norm_num)
      (fun t ht => not_exists_pow_four_rat237 (by norm_num) (by norm_num) ⟨t, ht⟩)
    simpa only [finrank_Mk_three_four237, Nat.cast_ofNat, one_div] using h
  have h2 := tendsto_primeCounting_mul_log_div_nat
  have hmul := h1.mul h2
  rw [show (1 / 6 : ℝ) * 1 = 1 / 6 by norm_num] at hmul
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

/-- Eventually the split count of `Mk 3 4` is `≥ (3/20)·X/logX`. -/
theorem eventually_splitPrimesLe_Mk_three_four237B :
    ∀ᶠ X : ℕ in Filter.atTop,
      (3 / 20 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((splitPrimesLe (Mk 3 (4 : ℤ)) X).card : ℝ) := by
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      (3 / 20 : ℝ) < ((splitPrimesLe (Mk 3 (4 : ℤ)) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ) :=
    tendsto_splitPrimesLe_Mk_three_four237B.eventually
      (Ioi_mem_nhds (by norm_num : (3 / 20 : ℝ) < 1 / 6))
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with X hX hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [lt_div_iff₀ hXpos] at hX
  rw [div_le_iff₀ hLpos]
  linarith

/-- The nonexceptional split count `Mk 3 4` loses at most `2` primes:
`Ek' 3 4 ⊆ {2, 3}` has cardinality `≤ 2`. -/
theorem splitPrimesLe_Mk_sdiff_card_ge237B (X : ℕ) :
    ((splitPrimesLe (Mk 3 (4 : ℤ)) X).card : ℝ) - 2 ≤
      ((splitPrimesLe (Mk 3 (4 : ℤ)) X \ Ek' 3 (4 : ℤ)).card : ℝ) := by
  have hcard : (Ek' 3 (4 : ℤ)).card ≤ 2 := by
    have h := Finset.card_le_card (Ek_four_subset_pair237 (by norm_num : Nat.Prime 3))
    simpa using h
  have h := Finset.card_sdiff_add_card_inter
    (splitPrimesLe (Mk 3 (4 : ℤ)) X) (Ek' 3 (4 : ℤ))
  have hcast : ((splitPrimesLe (Mk 3 (4 : ℤ)) X \ Ek' 3 (4 : ℤ)).card : ℝ) +
      ((splitPrimesLe (Mk 3 (4 : ℤ)) X ∩ Ek' 3 (4 : ℤ)).card : ℝ) =
      ((splitPrimesLe (Mk 3 (4 : ℤ)) X).card : ℝ) := by
    exact_mod_cast h
  have hinter : ((splitPrimesLe (Mk 3 (4 : ℤ)) X ∩ Ek' 3 (4 : ℤ)).card : ℝ) ≤ 2 := by
    have h1 : ((splitPrimesLe (Mk 3 (4 : ℤ)) X ∩ Ek' 3 (4 : ℤ)).card : ℝ) ≤
        ((Ek' 3 (4 : ℤ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_right)
    have h2 : ((Ek' 3 (4 : ℤ)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    linarith
  linarith

/-- Eventually `N ≤ (51/100)·X/logX` at `ℓ = 3`, `k = 4`. -/
theorem eventually_apFinset169_three_Ek_four_card_upper237B :
    ∀ᶠ X : ℕ in Filter.atTop,
      ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) ≤
        (51 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) * Real.log (X : ℝ) / (X : ℝ) <
        (51 / 100 : ℝ) :=
    tendsto_apFinset169_three_Ek_four237B.eventually
      (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 51 / 100))
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with X hX hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [div_lt_iff₀ hXpos] at hX
  rw [le_div_iff₀ hLpos]
  linarith

/-- Eventually `X/logX ≥ 200` (in fact for `X ≥ 160000`, from
`log X ≤ 2√X`). -/
theorem eventually_two_hundred_le_div_log237B :
    ∀ᶠ X : ℕ in Filter.atTop, (200 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 160000] with X hX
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
  have hsqrt400 : (400 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h : Real.sqrt (160000 : ℝ) ≤ Real.sqrt (X : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hX)
    have h2 : Real.sqrt (160000 : ℝ) = 400 := by
      rw [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h2] at h
  have hXs : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hlog200 : Real.log (X : ℝ) ≤ (X : ℝ) / 200 := by
    have hsnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg (X : ℝ)
    have h2 : 2 * Real.sqrt (X : ℝ) ≤ (X : ℝ) / 200 := by
      have h400 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) / 200 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 200)]
        linarith
      calc 2 * Real.sqrt (X : ℝ) = Real.sqrt (X : ℝ) * 2 := by ring
        _ ≤ Real.sqrt (X : ℝ) * (Real.sqrt (X : ℝ) / 200) :=
            mul_le_mul_of_nonneg_left h400 hsnn
        _ = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) / 200 := by ring
        _ = (X : ℝ) / 200 := by rw [hXs]
    linarith
  rw [le_div_iff₀ hLpos]
  linarith

/-- Eventually the `a = k` signed deviation at `ℓ = 3`, `k = 4`, is at
least `X/(24 log X)`: `|N₄ − N/3|` is irrelevant, and the `Mk` piece is
`|#split − 2 − N/6| ≥ (11/200)·X/logX`. -/
theorem eventually_kummerSignedDev220_three_four237B :
    ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 24 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ kummerSignedDev220 X 3 (4 : ℤ) := by
  have hevS := eventually_splitPrimesLe_Mk_three_four237B
  have hevN := eventually_apFinset169_three_Ek_four_card_upper237B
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
  have hsd := splitPrimesLe_Mk_sdiff_card_ge237B X
  have hmain : (1 / 24 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((splitPrimesLe (Mk 3 (4 : ℤ)) X \ Ek' 3 (4 : ℤ)).card : ℝ) -
        ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) / (2 * (3 : ℝ)) := by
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
        ((splitPrimesLe (Mk 3 (4 : ℤ)) X).card : ℝ) := by
      rwa [e1] at hS
    have hN' : ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) ≤
        (51 / 100) * ((X : ℝ) / Real.log (X : ℝ)) := by
      rwa [e2] at hN
    have h2' : (2 : ℝ) ≤ (1 / 100) * ((X : ℝ) / Real.log (X : ℝ)) := by
      rwa [e3] at h2
    have hN6 : ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) / 6 ≤
        (51 / 600 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hN' (by norm_num : (0 : ℝ) ≤ 1 / 6)
      calc ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) / 6
          = (1 / 6) * ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) := by ring
        _ ≤ (1 / 6) * ((51 / 100) * ((X : ℝ) / Real.log (X : ℝ))) := h
        _ = (51 / 600 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    have e : ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) / (2 * (3 : ℝ)) =
        ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) / 6 := by norm_num
    rw [e]
    linarith
  have habs : (1 / 24 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      |((splitPrimesLe (Mk 3 (4 : ℤ)) X \ Ek' 3 (4 : ℤ)).card : ℝ) -
        ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) / (2 * (3 : ℝ))| :=
    hmain.trans (le_abs_self _)
  have hdev : |((splitPrimesLe (Mk 3 (4 : ℤ)) X \ Ek' 3 (4 : ℤ)).card : ℝ) -
        ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) / (2 * (3 : ℝ))| ≤
      kummerSignedDev220 X 3 (4 : ℤ) := by
    unfold kummerSignedDev220
    exact le_add_of_nonneg_left (abs_nonneg _)
  exact habs.trans hdev

/-- **`KummerSignedRemainder220 4` is false:** the `ℓ = 3` summand of the
canonical signed deviation is `≥ X/(24 logX)`, which dominates
`C·X/(logX)²` for `log X > 24C`. -/
theorem not_kummerSignedRemainder220_four : ¬ KummerSignedRemainder220 (4 : ℤ) := by
  rintro ⟨C, hC, X₀, hbound⟩
  have hevC : ∀ᶠ X : ℕ in Filter.atTop,
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 < (1 / 24 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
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
      (eventually_kummerSignedDev220_three_four237B.and hevC)))
  obtain ⟨h36, hX₀, hdev, hlt⟩ := hX₁ X₁ le_rfl
  have hsum : (1 / 24 : ℝ) * (X₁ : ℝ) / Real.log (X₁ : ℝ) ≤
      ∑ ℓ ∈ levelRange169 X₁, kummerSignedDev220 X₁ ℓ (4 : ℤ) :=
    hdev.trans (Finset.single_le_sum
      (f := fun ℓ => kummerSignedDev220 X₁ ℓ (4 : ℤ))
      (fun ℓ _ => by unfold kummerSignedDev220; positivity)
      (three_mem_levelRange237B h36))
  have hb := hbound X₁ hX₀
  linarith

/-! ## 4. The orbit floor at `ℓ = 3`, `a = 4`, and `¬ OrbitKLogFive237 4` -/

/-- Every Kummer value `powResidueVal169 p 3 4` is a cube root of `1`:
`4 = 2²` is a square, so `(powResidueVal169 p 3 4) ^ 3 = 1`
(`powResidueVal169_spec` clause 3, `a = 4`). -/
theorem pow_three_eq_one_of_mem_ap237B {X : ℕ} {p : ℕ}
    (hp : p ∈ apFinset169 X 3 (Ek' 3 (4 : ℤ))) :
    (powResidueVal169 p 3 (4 : ℤ)) ^ 3 = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha : (((4 : ℤ)) : ZMod p) ≠ 0 :=
    k_intCast_ne_zero_of_not_mem_Ek' (by norm_num) (by norm_num) hpprime hpE
  exact (powResidueVal169_spec p 3 (4 : ℤ) (by norm_num) hpprime hdvd ha).2.2 rfl

/-- A residue of order `2` or `6` in `μ_6` is never a Kummer value at
`a = 4`: `v ^ 3 = 1` would force `orderOf v ∣ 3`, contradicting
`orderOf v = 2` or `6`. -/
theorem residueCount221_eq_zero_of_order237B {X : ℕ} {v : ℂ}
    (hord : orderOf v = 2 ∨ orderOf v = 6) :
    residueCount221 powResidueVal169 X 3 (4 : ℤ) (Ek' 3 (4 : ℤ)) v = 0 := by
  unfold residueCount221
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hEq
  have h3 := pow_three_eq_one_of_mem_ap237B hp
  rw [hEq] at h3
  have hdvd := orderOf_dvd_of_pow_eq_one h3
  rcases hord with h | h <;> rw [h] at hdvd <;> norm_num at hdvd

/-- **The `ℓ = 3` orbit floor at `a = 4`:** the order-`2` and order-`6`
classes of `μ_6` are empty, so their two summands of the orbit aggregate
are exactly `N²/36` and `N²/18`, totalling `N²/12`. -/
theorem sq_div_twelve_le_orbitWeighted237 (X : ℕ) :
    ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) ^ 2 / 12 ≤
      orbitWeighted237 powResidueVal169 X 3 (4 : ℤ) (Ek' 3 (4 : ℤ)) := by
  have hO2 : orbitCount235 powResidueVal169 X 3 (4 : ℤ) (Ek' 3 (4 : ℤ)) 2 = 0 := by
    unfold orbitCount235
    refine Finset.sum_eq_zero (fun v hv => ?_)
    exact residueCount221_eq_zero_of_order237B
      (Or.inl (Finset.mem_filter.mp hv).2)
  have hO6 : orbitCount235 powResidueVal169 X 3 (4 : ℤ) (Ek' 3 (4 : ℤ)) 6 = 0 := by
    unfold orbitCount235
    refine Finset.sum_eq_zero (fun v hv => ?_)
    exact residueCount221_eq_zero_of_order237B
      (Or.inr (Finset.mem_filter.mp hv).2)
  have hsub : ({2, 6} : Finset ℕ) ⊆ (2 * 3).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨by norm_num, by norm_num⟩
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg
    (s := ({2, 6} : Finset ℕ)) (t := (2 * 3).divisors)
    (f := fun d => (1 / (Nat.totient d : ℝ)) *
        (orbitCount235 powResidueVal169 X 3 (4 : ℤ) (Ek' 3 (4 : ℤ)) d -
          (Nat.totient d : ℝ) * ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) /
            (2 * (3 : ℝ))) ^ 2)
    hsub (fun d _ _ => mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
  have hpair : (∑ d ∈ ({2, 6} : Finset ℕ),
      (1 / (Nat.totient d : ℝ)) *
        (orbitCount235 powResidueVal169 X 3 (4 : ℤ) (Ek' 3 (4 : ℤ)) d -
          (Nat.totient d : ℝ) * ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) /
            (2 * (3 : ℝ))) ^ 2) =
      ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) ^ 2 / 12 := by
    rw [Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 6), hO2, hO6]
    have h2 : Nat.totient 2 = 1 := by decide
    have h6 : Nat.totient 6 = 2 := by decide
    rw [h2, h6]
    ring_nf
  change ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) ^ 2 / 12 ≤
    ∑ d ∈ (2 * 3).divisors,
      (1 / (Nat.totient d : ℝ)) *
        (orbitCount235 powResidueVal169 X 3 (4 : ℤ) (Ek' 3 (4 : ℤ)) d -
          (Nat.totient d : ℝ) * ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) /
            (2 * (3 : ℝ))) ^ 2
  rw [← hpair]
  exact hmono

/-- **`OrbitKLogFive237 4` is false:** at `ℓ = 3` the orbit aggregate is
`≥ N²/12 ≥ ((49/100)²/12)·X²/(logX)²`, which dominates
`C·X√X/(logX)^5` since `√X·(logX)^3 → ∞`. -/
theorem not_orbitKLogFive237_four : ¬ OrbitKLogFive237 (4 : ℤ) := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨Xa, hA⟩ := apFinset169_three_Ek_four_card_lower237B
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
      ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) := hA X hXa
  have hfloor3 : ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) ^ 2 / 12 ≤
      orbitWeighted237 powResidueVal169 X 3 (4 : ℤ) (Ek' 3 (4 : ℤ)) :=
    sq_div_twelve_le_orbitWeighted237 X
  have hsumge : orbitWeighted237 powResidueVal169 X 3 (4 : ℤ) (Ek' 3 (4 : ℤ)) ≤
      ∑ ℓ ∈ levelRange169 X,
        orbitWeighted237 powResidueVal169 X ℓ (4 : ℤ) (Ek' ℓ (4 : ℤ)) :=
    Finset.single_le_sum
      (f := fun ℓ => orbitWeighted237 powResidueVal169 X ℓ (4 : ℤ) (Ek' ℓ (4 : ℤ)))
      (fun ℓ _ => orbitWeighted237_nonneg _ _ _ _ _) hmem3
  have hsq : ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      ((apFinset169 X 3 (Ek' 3 (4 : ℤ))).card : ℝ) ^ 2 :=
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
