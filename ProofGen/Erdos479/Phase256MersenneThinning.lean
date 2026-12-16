module

public import ProofGen.Erdos479.Phase254MainDivergesNeg
public import ProofGen.Erdos479.Phase143GeneralBang
public import ProofGen.Erdos479.Phase144Base2Bang

/-!
# Erdős Problem 479: Phase 256 — Mersenne mod-8 thinning, its sharpness,
# the residual-failure cyclotomic shape, and the QR-only NO-GO

Implements the structural Mersenne items U3 and U4 of
`research/wave14/WALL_PPOW5.md` / `WALL_PPOW5_ROUND2.md`:

* **U3 (mod-8 thinning).**  If `MersenneResidual m` holds, i.e. `m` is even,
  `q = m + 1` is prime, and `2` is a primitive root mod `q`
  (`orderOf (2 : ZMod q) = m`), then `q` is `3` or `5` mod `8`
  (`mersenneResidual_prime_mod_eight`); equivalently `m ≡ 2` or `4` mod `8`
  (`mersenneResidual_mod_eight`), and the excluded classes `m ≡ 0, 6` mod `8`
  are refuted directly (`not_mersenneResidual_of_mod_eight`).

* **Sharpness and the NO-GO for QR-only thinning.**
  All four classes of `m` mod `16` compatible with `m ≡ 2, 4 mod 8` are
  realized by the explicit residuals `2, 10, 4, 12`
  (`mersenneResidual_witness_mod_sixteen`), and all eight classes mod `32`
  are realized by `2, 10, 18, 58, 4, 12, 52, 28`
  (`mersenneResidual_witness_mod_thirtytwo`).
  Equivalently, every prime residue class `q ≡ 3, 5 (mod 8)` mod `16`
  (namely `3, 5, 11, 13`) and mod `32` (namely `3, 5, 11, 13, 19, 21, 27, 29`)
  is occupied, so no further congruence thinning is available from this
  mechanism:
  - `no_QR_only_thinning_mod_sixteen`
  - `no_QR_only_thinning_mod_thirtytwo`
  are exact refutations of any such thinning statement.  (Note: the allowed
  classes mod `16` for `q = m + 1` are `3, 5, 11, 13`, i.e. `q ≡ 3, 5 (mod 8)`;
  classes `7, 15 (mod 16)` are already excluded by the mod-8 theorem, and
  this file records the corrected allowed set.)

* **U4 (residual-failure cyclotomic shape).**  At a residual `m`:
  - `q = m + 1` divides `Φ_m(2)` (`dvd_cycloBNatAbs_two_of_mersenneResidual`);
  - under barrier failure `P(2 ^ m - 1) ≤ m + i` with `i < m` (so
    `P(2 ^ m - 1) < 2m + 1`), every prime divisor `r` of `Φ_m(2)` is either
    `q = m + 1` or divides `m` (`prime_dvd_cyclo_two_of_residual_failure`);
  - the `q`-adic exponent in `Φ_m(2)` equals that in `2 ^ m - 1`
    (`factorization_cyclo_two_eq_two_pow_sub_one_of_residual`);
  - the residual factorisation shape
    `Φ_m(2) = q ^ a * U` with `a = v_q(2 ^ m - 1)` and `U ∣ m`
    (`residual_failure_cyclo_shape`).

Erdős 479 remains **OPEN**: `MersenneMaxPrimeFacHyp` is not proved here and
nothing here claims infinitude of any solution set.  No new axioms are used.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Mod-8 thinning of `MersenneResidual` -/

/-- **Mod-8 thinning (U3).**  A residual `m` has `q = m + 1 ≡ 3` or `5`
(mod 8): if `q ≡ 1` or `7` (mod 8), then `2` is a square mod `q`, so
`orderOf (2 : ZMod q) ∣ q / 2 = m / 2 < m`, contradicting primitivity. -/
theorem mersenneResidual_prime_mod_eight {m : ℕ} (h : MersenneResidual m) :
    (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 := by
  obtain ⟨hEven, hq, hord⟩ := h
  have : Fact (m + 1).Prime := ⟨hq⟩
  have hq2 : m + 1 ≠ 2 := by
    intro hq2
    obtain ⟨k, hk⟩ := hEven
    omega
  have hoddq : Odd (m + 1) := hq.odd_of_ne_two hq2
  -- The residue `(m + 1) % 8` is odd and `< 8`.
  have hodd8 : ((m + 1) % 8) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]
    exact Nat.odd_iff.mp hoddq
  have hlt8 : (m + 1) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  -- Rule out the square classes `1` and `7`.
  have hsq_excl : (m + 1) % 8 = 1 ∨ (m + 1) % 8 = 7 → False := by
    intro hc
    have hsq : IsSquare (2 : ZMod (m + 1)) :=
      (ZMod.exists_sq_eq_two_iff hq2).mpr hc
    have hdvd : orderOf (2 : ZMod (m + 1)) ∣ (m + 1) / 2 :=
      orderOf_two_dvd_half_of_isSquare hq hq2 hsq
    have hhalf : (m + 1) / 2 = m / 2 := by omega
    rw [hhalf] at hdvd
    have hmpos : 0 < m := by
      have := hq.two_le
      omega
    have hhalfpos : 0 < m / 2 := by omega
    have hle : orderOf (2 : ZMod (m + 1)) ≤ m / 2 := Nat.le_of_dvd hhalfpos hdvd
    rw [hord] at hle
    obtain ⟨k, hk⟩ := hEven
    omega
  rcases (by omega : (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 5 ∨
      (m + 1) % 8 = 1 ∨ (m + 1) % 8 = 7) with h3 | h5 | h1 | h7
  · exact Or.inl h3
  · exact Or.inr h5
  · exact absurd (Or.inl h1) hsq_excl
  · exact absurd (Or.inr h7) hsq_excl

/-- Direct refutation of the excluded classes (wave-13 T5, now from U3):
`m % 8 = 0 ∨ m % 8 = 6` is incompatible with `MersenneResidual m`. -/
theorem not_mersenneResidual_of_mod_eight {m : ℕ} (h : m % 8 = 0 ∨ m % 8 = 6) :
    ¬ MersenneResidual m := by
  intro hres
  have := mersenneResidual_prime_mod_eight hres
  rcases h with h0 | h6
  · omega
  · omega

/-- **Residual `m` lies in `{2, 4} (mod 8)`**: equivalent form of U3. -/
theorem mersenneResidual_mod_eight {m : ℕ} (h : MersenneResidual m) :
    m % 8 = 2 ∨ m % 8 = 4 := by
  have hp := mersenneResidual_prime_mod_eight h
  obtain ⟨hEven, -, -⟩ := h
  rcases hp with h3 | h5
  · left
    omega
  · right
    omega

/-! ## 2. Sharpness: all mod-16 and mod-32 classes are realized -/

/-- `10 ∈ R`: `11` is prime and `2` has order `10` mod `11`. -/
theorem mersenneResidual_ten : MersenneResidual 10 := by
  refine ⟨by decide, by norm_num, ?_⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 10)]
  refine ⟨by decide, fun d hd hd0 => ?_⟩
  interval_cases d <;> decide

/-- `12 ∈ R`: `13` is prime and `2` has order `12` mod `13`. -/
theorem mersenneResidual_twelve : MersenneResidual 12 := by
  refine ⟨by decide, by norm_num, ?_⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 12)]
  refine ⟨by decide, fun d hd hd0 => ?_⟩
  interval_cases d <;> decide

/-- `18 ∈ R`: `19` is prime and `2` has order `18` mod `19`. -/
theorem mersenneResidual_eighteen : MersenneResidual 18 := by
  refine ⟨by decide, by norm_num, ?_⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  refine ⟨by decide, fun d hd hd0 => ?_⟩
  interval_cases d <;> decide

/-- `28 ∈ R`: `29` is prime and `2` has order `28` mod `29`. -/
theorem mersenneResidual_twentyeight : MersenneResidual 28 := by
  refine ⟨by decide, by norm_num, ?_⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 28)]
  refine ⟨by decide, fun d hd hd0 => ?_⟩
  interval_cases d <;> decide

/-- `52 ∈ R`: `53` is prime and `2` has order `52` mod `53`. -/
theorem mersenneResidual_fiftytwo : MersenneResidual 52 := by
  refine ⟨by decide, by norm_num, ?_⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 52)]
  refine ⟨by decide, fun d hd hd0 => ?_⟩
  interval_cases d <;> decide

/-- `58 ∈ R`: `59` is prime and `2` has order `58` mod `59`. -/
theorem mersenneResidual_fiftyeight : MersenneResidual 58 := by
  refine ⟨by decide, by norm_num, ?_⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 58)]
  refine ⟨by decide, fun d hd hd0 => ?_⟩
  interval_cases d <;> decide

/-- **All four classes mod 16** compatible with `m ≡ 2, 4 (mod 8)` occur:
`{2, 4, 10, 12}` are residuals. -/
theorem mersenneResidual_witness_mod_sixteen :
    (∃ m, MersenneResidual m ∧ m % 16 = 2) ∧
    (∃ m, MersenneResidual m ∧ m % 16 = 10) ∧
    (∃ m, MersenneResidual m ∧ m % 16 = 4) ∧
    (∃ m, MersenneResidual m ∧ m % 16 = 12) :=
  ⟨⟨2, mersenneResidual_two, by norm_num⟩,
   ⟨10, mersenneResidual_ten, by norm_num⟩,
   ⟨4, mersenneResidual_four, by norm_num⟩,
   ⟨12, mersenneResidual_twelve, by norm_num⟩⟩

/-- **All eight classes mod 32** compatible with `m ≡ 2, 4 (mod 8)` occur:
`{2, 10, 18, 58, 4, 12, 52, 28}` are residuals. -/
theorem mersenneResidual_witness_mod_thirtytwo :
    (∃ m, MersenneResidual m ∧ m % 32 = 2) ∧
    (∃ m, MersenneResidual m ∧ m % 32 = 10) ∧
    (∃ m, MersenneResidual m ∧ m % 32 = 18) ∧
    (∃ m, MersenneResidual m ∧ m % 32 = 26) ∧
    (∃ m, MersenneResidual m ∧ m % 32 = 4) ∧
    (∃ m, MersenneResidual m ∧ m % 32 = 12) ∧
    (∃ m, MersenneResidual m ∧ m % 32 = 20) ∧
    (∃ m, MersenneResidual m ∧ m % 32 = 28) :=
  ⟨⟨2, mersenneResidual_two, by norm_num⟩,
   ⟨10, mersenneResidual_ten, by norm_num⟩,
   ⟨18, mersenneResidual_eighteen, by norm_num⟩,
   ⟨58, mersenneResidual_fiftyeight, by norm_num⟩,
   ⟨4, mersenneResidual_four, by norm_num⟩,
   ⟨12, mersenneResidual_twelve, by norm_num⟩,
   ⟨52, mersenneResidual_fiftytwo, by norm_num⟩,
   ⟨28, mersenneResidual_twentyeight, by norm_num⟩⟩

/-- **Exact NO-GO for QR-only thinning modulo 16.**  There is no residue
class `c ≡ 3, 5 (mod 8)` modulo `16` that `MersenneResidual m` excludes for
`q = m + 1`.  (The allowed classes are exactly `3, 5, 11, 13`; each is
realized by a residual witness.) -/
theorem no_QR_only_thinning_mod_sixteen :
    ¬ ∃ c : ℕ, c < 16 ∧ (c % 8 = 3 ∨ c % 8 = 5) ∧
      ∀ m, MersenneResidual m → (m + 1) % 16 ≠ c := by
  rintro ⟨c, hc, hmod, hno⟩
  have hc_cases : c = 3 ∨ c = 5 ∨ c = 11 ∨ c = 13 := by omega
  rcases hc_cases with rfl | rfl | rfl | rfl
  · exact hno 2 mersenneResidual_two (by norm_num)
  · exact hno 4 mersenneResidual_four (by norm_num)
  · exact hno 10 mersenneResidual_ten (by norm_num)
  · exact hno 12 mersenneResidual_twelve (by norm_num)

/-- **Exact NO-GO for QR-only thinning modulo 32.**  There is no residue
class `c ≡ 3, 5 (mod 8)` modulo `32` that `MersenneResidual m` excludes for
`q = m + 1`.  (The allowed classes are `3, 5, 11, 13, 19, 21, 27, 29`; each
is realized.) -/
theorem no_QR_only_thinning_mod_thirtytwo :
    ¬ ∃ c : ℕ, c < 32 ∧ (c % 8 = 3 ∨ c % 8 = 5) ∧
      ∀ m, MersenneResidual m → (m + 1) % 32 ≠ c := by
  rintro ⟨c, hc, hmod, hno⟩
  have hc_cases : c = 3 ∨ c = 5 ∨ c = 11 ∨ c = 13 ∨
      c = 19 ∨ c = 21 ∨ c = 27 ∨ c = 29 := by omega
  rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hno 2 mersenneResidual_two (by norm_num)
  · exact hno 4 mersenneResidual_four (by norm_num)
  · exact hno 10 mersenneResidual_ten (by norm_num)
  · exact hno 12 mersenneResidual_twelve (by norm_num)
  · exact hno 18 mersenneResidual_eighteen (by norm_num)
  · exact hno 52 mersenneResidual_fiftytwo (by norm_num)
  · exact hno 58 mersenneResidual_fiftyeight (by norm_num)
  · exact hno 28 mersenneResidual_twentyeight (by norm_num)

/-! ## 3. The residual-failure cyclotomic shape (U4) -/

/-- **The tight Bang prime divides `Φ_m(2)`.**  At a residual `m`, `q = m + 1`
has order `m = q - 1` mod `q`; since `q ∤ d` for every divisor `d < m`,
cyclotomic classification forces `q ∣ Φ_d(2) ⟹ d = m`. -/
theorem dvd_cycloBNatAbs_two_of_mersenneResidual {m : ℕ} (h : MersenneResidual m) :
    (m + 1) ∣ cycloBNatAbs 2 m := by
  obtain ⟨hEven, hq, hord⟩ := h
  have hm0 : m ≠ 0 := by
    have := hq.two_le
    omega
  have : Fact (m + 1).Prime := ⟨hq⟩
  have hq2 : m + 1 ≠ 2 := by
    intro hq2
    obtain ⟨k, hk⟩ := hEven
    omega
  -- `q ∣ 2 ^ m - 1` because `2 ^ m = 1` in `ZMod q`.
  have hpow1 : (2 : ZMod (m + 1)) ^ m = 1 := by
    have h := pow_orderOf_eq_one (2 : ZMod (m + 1))
    rwa [hord] at h
  have hq_dvd_mersenne : (m + 1) ∣ 2 ^ m - 1 := by
    have hmodeq : 2 ^ m ≡ 1 [MOD (m + 1)] := by
      have hcast : ((2 ^ m : ℕ) : ZMod (m + 1)) = ((1 : ℕ) : ZMod (m + 1)) := by
        push_cast
        exact hpow1
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow m 2 (by norm_num))).mp hmodeq.symm
  -- Product formula: `q` divides some `Φ_d(2)` with `d ∣ m`.
  have hprod := prod_cycloBNatAbs_eq (b := 2) (N := m) (by norm_num) (by omega)
  have hq_prod : (m + 1) ∣ ∏ d ∈ m.divisors, cycloBNatAbs 2 d := by
    rw [hprod]
    exact hq_dvd_mersenne
  obtain ⟨d, hdmem, hqdvd⟩ :=
    (Nat.prime_iff.mp hq).exists_mem_finset_dvd (f := fun d => cycloBNatAbs 2 d) hq_prod
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hdmem
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hdmem
  have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdm
  have hqnd : ¬ (m + 1) ∣ d := by
    intro hdvd
    have hle := Nat.le_of_dvd hdpos hdvd
    omega
  have hordd : orderOf (2 : ZMod (m + 1)) = d :=
    orderOf_b_eq_of_prime_dvd_of_not_dvd hdpos hq hqdvd hqnd
  rw [hord] at hordd
  have hdm_eq : d = m := hordd.symm
  rw [hdm_eq] at hqdvd
  exact hqdvd

/-- **Residual-failure shape theorem (U4).**  At residual `m ≥ 3`, if the
barrier fails with `P(2 ^ m - 1) ≤ m + i` and `i < m` (so every prime factor
of `2 ^ m - 1` is `< 2m + 1`), then every prime `r` dividing `Φ_m(2)` is
either the tight Bang prime `q = m + 1` or divides `m`. -/
theorem prime_dvd_cyclo_two_of_residual_failure {m i r : ℕ}
    (hm3 : 3 ≤ m) (hres : MersenneResidual m)
    (hfail : Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i) (him : i < m)
    (hr : r.Prime) (hrdvd : r ∣ cycloBNatAbs 2 m) :
    r = m + 1 ∨ r ∣ m := by
  obtain ⟨hEven, hq, hord⟩ := hres
  have hm0 : m ≠ 0 := by omega
  -- `r ∣ 2 ^ m - 1`, hence `r ≤ P(2 ^ m - 1) < 2m + 1`.
  have hrdvd_m : r ∣ 2 ^ m - 1 := by
    have hprod := prod_cycloBNatAbs_eq (b := 2) (N := m) (by norm_num) (by omega)
    rw [← hprod]
    exact dvd_trans hrdvd (Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self m hm0))
  have hr_le : r ≤ Nat.maxPrimeFac (2 ^ m - 1) :=
    Nat.le_maxPrimeFac (mersenne_two_pow_sub_one_ne_zero (by omega)) hr hrdvd_m
  have hr_lt : r < 2 * m + 1 := by omega
  -- `r` is odd (it divides the odd number `2 ^ m - 1`).
  have hr2 : r ≠ 2 := by
    intro h2
    subst h2
    have hodd : Odd (2 ^ m - 1) := by
      refine ⟨2 ^ (m - 1) - 1, ?_⟩
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hrdvd_m)
  by_cases hrm : r ∣ m
  · exact Or.inr hrm
  · -- Show `r = m + 1`.
    left
    have hord_rm : orderOf (2 : ZMod r) = m :=
      orderOf_b_eq_of_prime_dvd_of_not_dvd (by omega) hr hrdvd hrm
    -- `m ∣ r - 1`, so `m + 1 ≤ r < 2m + 1`; the only multiple is `m`.
    have hmdvd : m ∣ r - 1 :=
      dvd_sub_one_of_orderOf_eq (b := 2) hr (by omega) hord_rm
    have hle : m + 1 ≤ r := by
      have := Nat.le_of_dvd (by have := hr.two_le; omega) hmdvd
      omega
    have hr1eq : r - 1 = m := by
      by_contra hne
      obtain ⟨t, ht⟩ := hmdvd
      have htpos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h0 | hp
        · subst h0
          omega
        · exact hp
      have htne1 : t ≠ 1 := by
        intro h1
        subst h1
        omega
      have ht2 : 2 ≤ t := by omega
      have hmul : 2 * m ≤ m * t := by
        have := Nat.mul_le_mul_left m ht2
        rwa [mul_comm m 2] at this
      omega
    omega

/-- **Valuation transfer at residual `m`.**  The exponent of `q = m + 1` in
`Φ_m(2)` equals its exponent in `2 ^ m - 1`: for every proper divisor `d ∣ m`,
`q ∤ Φ_d(2)` because `orderOf (2 : ZMod q) = m ∤ d`. -/
theorem factorization_cyclo_two_eq_two_pow_sub_one_of_residual {m : ℕ}
    (h : MersenneResidual m) :
    (cycloBNatAbs 2 m).factorization (m + 1) = (2 ^ m - 1).factorization (m + 1) := by
  obtain ⟨hEven, hq, hord⟩ := h
  have hm0 : m ≠ 0 := by
    have := hq.two_le
    omega
  have : Fact (m + 1).Prime := ⟨hq⟩
  have hq2 : m + 1 ≠ 2 := by
    intro hq2
    obtain ⟨k, hk⟩ := hEven
    omega
  have hzero : ∀ d ∈ m.divisors, d ≠ m →
      (cycloBNatAbs 2 d).factorization (m + 1) = 0 := by
    intro d hdmem hdm
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hdmem
    have hdm' : d ∣ m := Nat.dvd_of_mem_divisors hdmem
    have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdm'
    have hlt : d < m := by omega
    rw [Nat.factorization_eq_zero_of_not_dvd]
    intro hqdvd
    have hqnd : ¬ (m + 1) ∣ d := by
      intro hle
      have := Nat.le_of_dvd hdpos hle
      omega
    have hordd : orderOf (2 : ZMod (m + 1)) = d :=
      orderOf_b_eq_of_prime_dvd_of_not_dvd hdpos hq hqdvd hqnd
    rw [hord] at hordd
    omega
  have hsum : (∑ d ∈ m.divisors, (cycloBNatAbs 2 d).factorization (m + 1)) =
      (cycloBNatAbs 2 m).factorization (m + 1) := by
    refine Finset.sum_eq_single m hzero ?_
    intro hmnot
    exact absurd (Nat.mem_divisors_self m hm0) hmnot
  have hfac := factorization_pow_sub_one_eq_sum (b := 2) (N := m) (q := m + 1)
    (by norm_num) (by omega)
  exact hsum.symm.trans hfac.symm

/-- **Residual-failure cyclotomic shape (U4).**  Under barrier failure at
residual `m ≥ 3`, with `a = v_{m+1}(Φ_m(2)) = v_{m+1}(2 ^ m - 1)`, there is
`U ∣ m` with `Φ_m(2) = (m + 1) ^ a * U`.  Every prime factor of `U` divides
`m`; hence the residual part of `Φ_m(2)` after removing the tight Bang prime
power is a divisor of `m`. -/
theorem residual_failure_cyclo_shape {m i : ℕ}
    (hm3 : 3 ≤ m) (hres : MersenneResidual m)
    (hfail : Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i) (him : i < m) :
    ∃ U : ℕ, U ∣ m ∧
      (m + 1) ^ (cycloBNatAbs 2 m).factorization (m + 1) * U = cycloBNatAbs 2 m := by
  have hres0 := hres
  obtain ⟨hEven, hq, hord⟩ := hres
  have hm0 : m ≠ 0 := by omega
  have hBpos : 0 < cycloBNatAbs 2 m :=
    cycloBNatAbs_pos (b := 2) (n := m) (by norm_num) (by omega)
  have hBne : cycloBNatAbs 2 m ≠ 0 := hBpos.ne'
  set a := (cycloBNatAbs 2 m).factorization (m + 1) with ha
  have hpowdvd : (m + 1) ^ a ∣ cycloBNatAbs 2 m :=
    (hq.pow_dvd_iff_le_factorization hBne).mpr le_rfl
  set U := cycloBNatAbs 2 m / (m + 1) ^ a with hU
  have hmul : (m + 1) ^ a * U = cycloBNatAbs 2 m := Nat.mul_div_cancel' hpowdvd
  have hUeq : U * (m + 1) ^ a = cycloBNatAbs 2 m := by rw [mul_comm]; exact hmul
  have hUne : U ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hBne hmul.symm
  refine ⟨U, ?_, hmul⟩
  rw [← Nat.factorization_le_iff_dvd hUne (by omega)]
  intro r
  -- Compare `r`-valuations of `U` and `m`.
  by_cases hrq : r = m + 1
  · subst hrq
    -- `U` is coprime to `q`: the full `q`-power has been removed.
    have hfact := congrArg (fun n => n.factorization (m + 1)) hmul
    rw [Nat.factorization_mul (pow_ne_zero a hq.ne_zero) hUne, Finsupp.add_apply,
      Nat.factorization_pow_self hq, ha] at hfact
    have hzero : U.factorization (m + 1) = 0 := by omega
    rw [hzero]
    exact Nat.zero_le _
  · -- `r ≠ q`: the `q`-power contributes nothing at `r`.
    have hqpow0 : ((m + 1) ^ a).factorization r = 0 := by
      by_cases hrp : r.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd]
        intro hdvd
        have hrq_dvd : r ∣ m + 1 := hrp.dvd_of_dvd_pow hdvd
        exact hrq ((Nat.prime_dvd_prime_iff_eq hrp hq).mp hrq_dvd)
      · exact Nat.factorization_eq_zero_of_not_prime ((m + 1) ^ a) hrp
    have hfact := congrArg (fun n => n.factorization r) hmul
    rw [Nat.factorization_mul (pow_ne_zero a hq.ne_zero) hUne, Finsupp.add_apply,
      hqpow0, zero_add] at hfact
    -- Now `hfact : U.factorization r = (cycloBNatAbs 2 m).factorization r`.
    rw [hfact]
    by_cases hrp : r.Prime
    · by_cases hrB : r ∣ cycloBNatAbs 2 m
      · rcases prime_dvd_cyclo_two_of_residual_failure hm3 hres0 hfail him hrp hrB with h | h
        · exact absurd h hrq
        · exact factorization_cycloBNatAbs_le (b := 2) (by norm_num) hm3 hrp h
      · rw [Nat.factorization_eq_zero_of_not_dvd hrB]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hrp]
      exact Nat.zero_le _

end ProofGen.Erdos479
