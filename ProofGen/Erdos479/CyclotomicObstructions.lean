module

public import ProofGen.Erdos479.ClosingReductions

/-!
# Erdős Problem 479: Phase 4 — Strengthened Cyclotomic & Algebraic Obstructions

This module formalizes the Phase 4 Priority 3, 4, and 5 obstruction theorems:

1. **Bounded-Index Outside-Support Finiteness (`finite_mem_A_of_bounded_index_outside_support`):**
   Generalizes `finite_mem_A_of_order_aligned_outside_support` (index `1`) to any
   bounded alignment index `orderOf (2 : ZMod p) / gcd (orderOf (2 : ZMod p)) (outsideOddCofactor S n - 1) ≤ C`
   for `k ∉ {0} ∪ {±2^i : i ≥ 0}`.
2. **Formalization of Repaired Phase 3 Informal Obstructions:**
   - `exponential_factor_small_remainder_obstruction`: for `k ∉ {±2^i : i ≥ 0}`,
     `ε ∈ {1, -1}`, and `k.natAbs + 1 < 2 ^ (u - 1)`, `(2^u - ε) ∤ (2^n - k)` for all `n`.
   - `mersenne_fermat_multiple_not_mem_A`: no multiple of `2^u ± 1` (`k.natAbs + 1 < 2^(u-1)`)
     lies in `A k`.
   - `finite_odd_of_bounded_fraction_order`: for `k ∉ {0} ∪ {±2^i : i ≥ 0}`, `1 ≤ m`, `a : ℤ`,
     only finitely many odd `M` satisfy `m ∣ orderOf (2 : ZMod M)` and
     `(2 : ZMod M) ^ (c * (orderOf (2 : ZMod M) / m) + a⁺) = k * 2 ^ a⁻`.
   - `orderOf_two_pow_sub_lower_bound`: tightened `Ω(n^2 / log |u|)` bound
     `1 ≤ q ∧ 2^(n - a - 1) < u.natAbs^(2*q + 1) ∧ q * (n - a) ≤ orderOf (2 : ZMod |(2^(n-a) - u)|)`.
3. **Strengthened Linear, Geometric & Monomial Order Bridges:**
   - `finite_mem_A_of_linear_order_dvd_iff`: exact sharp iff for `orderOf (2 : ZMod (oddPart n)) ∣ A * n + B`.
   - `finite_mem_A_of_linear_order_dvd_v2_gcd`: `(n.factorization 2, Nat.gcd n M)`-dependent linear bridge.
   - `finite_mem_A_of_geometric_progression`: impossibility of geometric progressions `M * b ^ t ∈ A k`.
   - `orderOf_two_dvd_oddPart_pow_imp_eq_one`: unconditional `orderOf (2 : ZMod (oddPart n)) ∣ (oddPart n)^d → oddPart n = 1`.
   - `oddPart_minFac_dvd_of_orderOf_two_dvd_mul_pow`: `1 < oddPart n → orderOf (2 : ZMod (oddPart n)) ∣ A * (oddPart n)^d → (oddPart n).minFac ∣ 2^A - 1`.
   - `finite_mem_A_of_orderOf_two_dvd_mul_oddPart`: `d = 1` finiteness (`orderOf (2 : ZMod (oddPart n)) ∣ A * n`) for `k ∉ {-1, 0, 1}`.
   - `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le`: general `d ≥ 1` finiteness under `omegaO n ≤ R`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Bounded-Index Outside-Support Finiteness -/

/-- For `k ∉ {0} ∪ {±2^i : i ≥ 0}`, any finite `S`, and any `C ≥ 1`, only finitely many
`n ∈ A k` satisfy `orderOf (2 : ZMod p) / gcd (orderOf (2 : ZMod p)) (outsideOddCofactor S n - 1) ≤ C`
for all `p ∈ n.primeFactors \ insert 2 S`. -/
theorem finite_mem_A_of_bounded_index_outside_support {k : ℤ}
    (hk0 : k ≠ 0) (hk_pos : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk_neg : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i))
    (S : Finset ℕ) {C : ℕ} (_hC : 1 ≤ C) :
    { n : ℕ | n ∈ A k ∧
      ∀ p ∈ n.primeFactors \ insert 2 S,
        orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) (outsideOddCofactor S n - 1) ≤ C }.Finite := by
  have hk1 : k ≠ 1 := by simpa using hk_pos 0
  have hkm1 : k ≠ -1 := by simpa using hk_neg 0
  obtain ⟨Mmax, _, hM_bound⟩ := insideCofactor_le_max hk0 hk1 hkm1 S
  let S' : Finset ℕ := insert 2 (S ∪ Finset.range (2 ^ (C * Mmax) + k.natAbs ^ C + 1))
  refine (finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 S').subset ?_
  intro n ⟨hn, hidx⟩
  refine ⟨hn, fun p hp_pf => ?_⟩
  by_cases hp_in : p ∈ insert 2 S
  · rcases Finset.mem_insert.mp hp_in with rfl | hpS
    · simp [S']
    · simp [S', hpS]
  · have hp_diff : p ∈ n.primeFactors \ insert 2 S := Finset.mem_sdiff.mpr ⟨hp_pf, hp_in⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp2 : p ≠ 2 := fun h => hp_in (by simp [h])
    have : Fact p.Prime := ⟨hp⟩
    let M := insideCofactor S n
    let Q := outsideOddCofactor S n
    let d := orderOf (2 : ZMod p)
    let g := Nat.gcd d (Q - 1)
    let c := d / g
    have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    have hd_pos : 0 < d :=
      Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one h2ne0) (Nat.sub_pos_of_lt hp.one_lt)
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (Q - 1)
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_d hd_pos
    have hc_pos : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
    have hc_le : c ≤ C := hidx p hp_diff
    have hcg : c * g = d := Nat.div_mul_cancel hg_dvd_d
    have hn_eq : M * Q = n := insideCofactor_mul_outsideOddCofactor hn.1.ne'
    have hQ_pos : 0 < Q := Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos _
    have hQ1 : Q = 1 + (Q - 1) := by omega
    have hdiff_exp : c * n - c * M = c * M * (Q - 1) := by
      calc c * n - c * M = c * (M * Q) - c * M := by rw [hn_eq]
        _ = c * (M * (1 + (Q - 1))) - c * M := by rw [← hQ1]
        _ = c * M * (1 + (Q - 1)) - c * M := by rw [mul_assoc]
        _ = c * M * (Q - 1) := by rw [mul_add, mul_one, add_tsub_cancel_left]
    have hd_dvd_exp : d ∣ c * n - c * M := by
      rw [hdiff_exp, ← hcg]
      have hg_dvd_Q1 : g ∣ Q - 1 := Nat.gcd_dvd_right d (Q - 1)
      obtain ⟨t, ht⟩ := hg_dvd_Q1
      refine ⟨M * t, ?_⟩
      rw [ht]; ring
    have hcM_le_cn : c * M ≤ c * n := by
      have hMn : M ≤ n := by rw [← hn_eq]; exact Nat.le_mul_of_pos_right M hQ_pos
      exact Nat.mul_le_mul_left c hMn
    have h2cn_eq : (2 : ZMod p) ^ (c * n) = (2 : ZMod p) ^ (c * M) := by
      have hsplit : c * n = c * M + (c * n - c * M) := (Nat.add_sub_cancel' hcM_le_cn).symm
      have h1 : (2 : ZMod p) ^ (c * n - c * M) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd_dvd_exp
      rw [hsplit, pow_add, h1, mul_one]
    have hp_dvd_n : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp_pf)).trans hn.2
    have h2n_k : (2 : ZMod p) ^ n = (k : ZMod p) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd_n
      push_cast at hz
      exact sub_eq_zero.mp hz
    have hp_dvd_diff : (p : ℤ) ∣ (2 : ℤ) ^ (c * M) - k ^ c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← h2cn_eq, pow_mul', h2n_k, sub_self]
    have hne0 : (2 : ℤ) ^ (c * M) - k ^ c ≠ 0 := by
      intro h0
      have heq : (2 : ℤ) ^ (c * M) = k ^ c := sub_eq_zero.mp h0
      have habs : 2 ^ (c * M) = k.natAbs ^ c := by
        have h := congrArg Int.natAbs heq
        rw [Int.natAbs_pow, Int.natAbs_pow] at h
        simpa using h
      have hdvd_pow : k.natAbs ∣ 2 ^ (c * M) :=
        (dvd_pow_self k.natAbs (Nat.ne_of_gt hc_pos)).trans ⟨1, by rw [habs, mul_one]⟩
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
      rcases Int.natAbs_eq k with hpos | hneg
      · exact hk_pos i (by rw [hpos, hi]; push_cast; rfl)
      · exact hk_neg i (by rw [hneg, hi]; push_cast; rfl)
    have hp_le : p ≤ ((2 : ℤ) ^ (c * M) - k ^ c).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0))
        (Int.natCast_dvd.mp (by simpa using hp_dvd_diff))
    have hp_bound : p ≤ 2 ^ (C * Mmax) + k.natAbs ^ C := by
      have htri : ((2 : ℤ) ^ (c * M) - k ^ c).natAbs ≤
          ((2 : ℤ) ^ (c * M)).natAbs + (k ^ c).natAbs := by
        simpa [sub_eq_add_neg, Int.natAbs_neg] using
          Int.natAbs_add_le ((2 : ℤ) ^ (c * M)) (-(k ^ c))
      have h2cM : ((2 : ℤ) ^ (c * M)).natAbs = 2 ^ (c * M) := by rw [Int.natAbs_pow]; simp
      have hkc : (k ^ c).natAbs = k.natAbs ^ c := Int.natAbs_pow k c
      have h2_le : 2 ^ (c * M) ≤ 2 ^ (C * Mmax) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hc_le (hM_bound n hn))
      have hk_pos_abs : 1 ≤ k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
      have hk_le : k.natAbs ^ c ≤ k.natAbs ^ C := Nat.pow_le_pow_right hk_pos_abs hc_le
      omega
    simp only [S', Finset.mem_insert, Finset.mem_union, Finset.mem_range]
    exact Or.inr (Or.inr (Nat.lt_succ_of_le hp_bound))

/-! ## 2. Repaired Phase 3 Informal Obstructions (Props 2.1, 3.1, 4.1) -/

/-- **Exponential-Factor Small-Remainder Obstruction (Repaired Prop 2.1):**
For `k ∉ {±2^i : i ≥ 0}`, `ε ∈ {1, -1}`, and `u ≥ 1` with `k.natAbs + 1 < 2 ^ (u - 1)`,
`(2^u - ε) ∤ (2^n - k)` for ALL `n : ℕ`. -/
theorem exponential_factor_small_remainder_obstruction {k ε : ℤ}
    (hk_pos : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk_neg : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i))
    (hε : ε = 1 ∨ ε = -1) {u : ℕ} (hu : 1 ≤ u) (hbound : k.natAbs + 1 < 2 ^ (u - 1))
    (n : ℕ) :
    ¬ (((2 : ℤ) ^ u - ε) ∣ (2 : ℤ) ^ n - k) := by
  intro hdvd
  let q := n / u
  let r := n % u
  have hr_lt : r < u := Nat.mod_lt n hu
  have hmod2 : (2 : ℤ) ^ u ≡ ε [ZMOD ((2 : ℤ) ^ u - ε)] :=
    (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩).symm
  have hmod_n : (2 : ℤ) ^ n ≡ ε ^ q * (2 : ℤ) ^ r [ZMOD ((2 : ℤ) ^ u - ε)] := by
    have hsplit : n = u * q + r := (Nat.div_add_mod n u).symm
    conv_lhs => rw [hsplit, pow_add, pow_mul]
    exact (hmod2.pow q).mul_right ((2 : ℤ) ^ r)
  have hdvd_rem : ((2 : ℤ) ^ u - ε) ∣ ε ^ q * (2 : ℤ) ^ r - k := by
    have h2nk : (2 : ℤ) ^ n ≡ k [ZMOD ((2 : ℤ) ^ u - ε)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd)
    exact (hmod_n.symm.trans h2nk).symm.dvd
  have hr_le : r ≤ u - 1 := by omega
  have h2r_le : 2 ^ r ≤ 2 ^ (u - 1) := Nat.pow_le_pow_right (by norm_num) hr_le
  have h2u_eq : 2 ^ u = 2 * 2 ^ (u - 1) := by
    conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
  have hε_abs : (ε ^ q).natAbs = 1 := by
    rcases hε with rfl | rfl <;> simp [Int.natAbs_pow]
  have hrem_abs : (ε ^ q * (2 : ℤ) ^ r - k).natAbs ≤ 2 ^ (u - 1) + k.natAbs := by
    have h1 : (ε ^ q * (2 : ℤ) ^ r - k).natAbs ≤
        (ε ^ q * (2 : ℤ) ^ r).natAbs + k.natAbs := by
      simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le (ε ^ q * (2 : ℤ) ^ r) (-k)
    have h2 : (ε ^ q * (2 : ℤ) ^ r).natAbs = 2 ^ r := by
      rw [Int.natAbs_mul, hε_abs, one_mul, Int.natAbs_pow]; norm_num
    omega
  have h2u_pos : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  have hdiv_abs : 2 ^ u - 1 ≤ ((2 : ℤ) ^ u - ε).natAbs := by
    have h2u_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ u := by exact_mod_cast h2u_pos
    rcases hε with rfl | rfl
    · have hnn : (0 : ℤ) ≤ (2 : ℤ) ^ u - 1 := by linarith
      have hna : (((2 : ℤ) ^ u - 1).natAbs : ℤ) = (2 : ℤ) ^ u - 1 := Int.natAbs_of_nonneg hnn
      have hna_le : ((2 ^ u - 1 : ℕ) : ℤ) ≤ (((2 : ℤ) ^ u - 1).natAbs : ℤ) := by
        rw [Nat.cast_sub h2u_pos, hna]; push_cast; linarith
      exact_mod_cast hna_le
    · have hnn : (0 : ℤ) ≤ (2 : ℤ) ^ u - (-1) := by linarith
      have hna : (((2 : ℤ) ^ u - (-1)).natAbs : ℤ) = (2 : ℤ) ^ u + 1 := by
        rw [Int.natAbs_of_nonneg hnn]; ring
      have hna_le : ((2 ^ u - 1 : ℕ) : ℤ) ≤ (((2 : ℤ) ^ u - (-1)).natAbs : ℤ) := by
        rw [Nat.cast_sub h2u_pos, hna]; push_cast; linarith
      exact_mod_cast hna_le
  have hlt_abs : (ε ^ q * (2 : ℤ) ^ r - k).natAbs < ((2 : ℤ) ^ u - ε).natAbs := by
    calc (ε ^ q * (2 : ℤ) ^ r - k).natAbs ≤ 2 ^ (u - 1) + k.natAbs := hrem_abs
      _ < 2 ^ (u - 1) + 2 ^ (u - 1) - 1 := by omega
      _ = 2 ^ u - 1 := by rw [h2u_eq]; omega
      _ ≤ ((2 : ℤ) ^ u - ε).natAbs := hdiv_abs
  have hzero : ε ^ q * (2 : ℤ) ^ r - k = 0 := by
    obtain ⟨t, ht⟩ := hdvd_rem
    by_contra hne
    have ht0 : t ≠ 0 := fun h => hne (by rw [ht, h, mul_zero])
    have ht1 : 1 ≤ t.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht0)
    have hmul : ((2 : ℤ) ^ u - ε).natAbs ≤ (ε ^ q * (2 : ℤ) ^ r - k).natAbs := by
      rw [ht, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ ht1
    omega
  have hkeq : k = ε ^ q * (2 : ℤ) ^ r := (sub_eq_zero.mp hzero).symm
  rcases Int.natAbs_eq (ε ^ q) with hpos | hneg
  · have h1 : ε ^ q = 1 := by rw [hpos, hε_abs]; norm_num
    rw [h1, one_mul] at hkeq
    exact hk_pos r hkeq
  · have hm1 : ε ^ q = -1 := by rw [hneg, hε_abs]; norm_num
    rw [hm1, neg_one_mul] at hkeq
    exact hk_neg r hkeq

/-- **Mersenne/Fermat-Multiple Exclusion:** No `n ∈ A k` (`k ∈ K_remaining`) is divisible by
`2^u ± 1` once `k.natAbs + 1 < 2 ^ (u - 1)`. -/
theorem mersenne_fermat_multiple_not_mem_A {k ε : ℤ}
    (hk_pos : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk_neg : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i))
    (hε : ε = 1 ∨ ε = -1) {u n : ℕ} (hu : 1 ≤ u) (hbound : k.natAbs + 1 < 2 ^ (u - 1))
    (hdvd_n : ((2 : ℤ) ^ u - ε) ∣ (n : ℤ)) :
    n ∉ A k := by
  intro hn
  exact exponential_factor_small_remainder_obstruction hk_pos hk_neg hε hu hbound n
    (hdvd_n.trans hn.2)

/-- **Bounded-Fraction Cyclotomic Obstruction (Repaired & Strengthened Prop 3.1 for odd `M`):**
For `k ∉ {0} ∪ {±2^i : i ≥ 0}`, `1 ≤ m`, and `a : ℤ`, only finitely many odd `M` satisfy
`m ∣ orderOf (2 : ZMod M)` and `∃ c : ℕ, (2 : ZMod M) ^ (c * (orderOf (2 : ZMod M) / m) + (a + a.natAbs).toNat) = (k : ZMod M) * (2 : ZMod M) ^ a.natAbs`. -/
theorem finite_odd_of_bounded_fraction_order {k : ℤ}
    (_hk0 : k ≠ 0) (hk_pos : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk_neg : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i))
    {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    { M : ℕ | Odd M ∧ m ∣ orderOf (2 : ZMod M) ∧
      ∃ c : ℕ, (2 : ZMod M) ^ (c * (orderOf (2 : ZMod M) / m) + (a + a.natAbs).toNat) =
        (k : ZMod M) * (2 : ZMod M) ^ a.natAbs }.Finite := by
  let aPlus := (a + a.natAbs).toNat
  let aMinus := a.natAbs
  let D : ℤ := (k * (2 : ℤ) ^ aMinus) ^ m - (2 : ℤ) ^ (aPlus * m)
  have hD_ne0 : D ≠ 0 := by
    intro h0
    have heq : (k * (2 : ℤ) ^ aMinus) ^ m = (2 : ℤ) ^ (aPlus * m) := sub_eq_zero.mp h0
    have habs : (k.natAbs * 2 ^ aMinus) ^ m = 2 ^ (aPlus * m) := by
      have h := congrArg Int.natAbs heq
      rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at h
      simpa using h
    have hdvd_pow : k.natAbs ∣ 2 ^ (aPlus * m) :=
      (dvd_mul_right k.natAbs _).trans ((dvd_pow_self _ (by omega : m ≠ 0)).trans ⟨1, by rw [habs, mul_one]⟩)
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk_pos i (by rw [hpos, hi]; push_cast; rfl)
    · exact hk_neg i (by rw [hneg, hi]; push_cast; rfl)
  refine (Set.finite_Iic D.natAbs).subset ?_
  intro M ⟨hModd, hm_dvd, c, hc_eq⟩
  change M ≤ D.natAbs
  have hM_pos : 0 < M := hModd.pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  let d := orderOf (2 : ZMod M)
  let u := d / m
  have hmu : m * u = d := Nat.mul_div_cancel' hm_dvd
  have hc_pow := congrArg (fun x : ZMod M => x ^ m) hc_eq
  rw [← pow_mul, add_mul, pow_add, mul_pow] at hc_pow
  have hcu_m : (2 : ZMod M) ^ (c * u * m) = 1 := by
    rw [show c * u * m = d * c by rw [mul_assoc, mul_comm u m, hmu, mul_comm], pow_mul,
      pow_orderOf_eq_one, one_pow]
  rw [hcu_m, one_mul, ← pow_mul] at hc_pow
  have hD_dvd : (M : ℤ) ∣ D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [D]
    rw [mul_pow, ← pow_mul, ← hc_pow, sub_self]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hD_ne0))
    (Int.natCast_dvd.mp (by simpa using hD_dvd))

/-- **Tightened `Ω(n^2 / log |u|)` Order Lower Bound (Repaired Prop 4.1):**
For `u : ℤ` with `3 ≤ u.natAbs` and `Odd u.natAbs`, and `a + 1 ≤ n` with `u.natAbs + 1 < 2 ^ (n - a - 1)`,
writing `M := ((2 : ℤ) ^ (n - a) - u).natAbs`, `d := orderOf (2 : ZMod M)`, and `q := d / (n - a)`:
`1 ≤ q ∧ 2 ^ (n - a - 1) < u.natAbs ^ (2 * q + 1) ∧ q * (n - a) ≤ d`. -/
theorem orderOf_two_pow_sub_lower_bound {a n : ℕ} {u : ℤ}
    (hu3 : 3 ≤ u.natAbs) (hu_odd : Odd u.natAbs)
    (hna : a + 1 ≤ n) (hbig : u.natAbs + 1 < 2 ^ (n - a - 1)) :
    let M := ((2 : ℤ) ^ (n - a) - u).natAbs
    let d := orderOf (2 : ZMod M)
    let q := d / (n - a)
    1 ≤ q ∧ 2 ^ (n - a - 1) < u.natAbs ^ (2 * q + 1) ∧ q * (n - a) ≤ d := by
  intro M d q
  have hna_pos : 0 < n - a := by omega
  have h2_split : 2 ^ (n - a) = 2 * 2 ^ (n - a - 1) := by
    conv_lhs => rw [show n - a = (n - a - 1) + 1 by omega, pow_succ']
  have hMz_pos : 0 < (2 : ℤ) ^ (n - a) - u := by
    have h1 : (u.natAbs : ℤ) < 2 ^ (n - a - 1) := by exact_mod_cast (by omega : u.natAbs < 2 ^ (n - a - 1))
    have h2 : ((2 ^ (n - a) : ℕ) : ℤ) = (2 : ℤ) ^ (n - a) := by push_cast; rfl
    have hle : u ≤ (u.natAbs : ℤ) := Int.le_natAbs
    have h2le : (2 : ℤ) ^ (n - a - 1) ≤ (2 : ℤ) ^ (n - a) := by exact_mod_cast (by omega : 2 ^ (n - a - 1) ≤ 2 ^ (n - a))
    omega
  have hM_eq_z : (M : ℤ) = (2 : ℤ) ^ (n - a) - u := Int.natAbs_of_nonneg hMz_pos.le
  have hM_gt : 2 ^ (n - a - 1) + 1 < M := by
    have : (M : ℤ) > (2 ^ (n - a - 1) : ℕ) + 1 := by
      rw [hM_eq_z]
      have h1 : (u.natAbs : ℤ) + 1 < (2 : ℤ) ^ (n - a - 1) := by exact_mod_cast hbig
      have hle : u ≤ (u.natAbs : ℤ) := Int.le_natAbs
      have h2pow : (2 : ℤ) ^ (n - a) = 2 * (2 : ℤ) ^ (n - a - 1) := by exact_mod_cast h2_split
      push_cast; linarith
    exact_mod_cast this
  have hM_odd : Odd M := by
    have h2even : (2 : ℤ) ∣ (2 : ℤ) ^ (n - a) := dvd_pow_self 2 hna_pos.ne'
    have hu_oddZ : u % 2 = 1 := by
      have := hu_odd
      obtain ⟨t, ht⟩ := this
      rcases Int.natAbs_eq u with h | h <;> omega
    have hMmod : (M : ℤ) % 2 = 1 := by rw [hM_eq_z]; omega
    exact Nat.odd_iff.mpr (by omega)
  have hM_gt1 : 1 < M := by
    have : 2 ≤ 2 ^ (n - a - 1) := by
      have : 4 < 2 ^ (n - a - 1) := by omega
      omega
    omega
  have : NeZero M := ⟨by omega⟩
  have hcop2M : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    obtain ⟨t, ht⟩ := hM_odd; omega)
  have hd_pos : 0 < d := by
    obtain ⟨w, hw⟩ := (ZMod.isUnit_iff_coprime 2 M).mpr hcop2M
    have h2u : (w : ZMod M) = (2 : ZMod M) := by simpa using hw
    dsimp [d]
    rw [← h2u, orderOf_units]
    exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite w)
  let r := d % (n - a)
  have hdr : d = q * (n - a) + r := by
    rw [mul_comm]; exact (Nat.div_add_mod d (n - a)).symm
  have hr_lt : r < n - a := Nat.mod_lt d hna_pos
  have hq_ge1 : 1 ≤ q := by
    by_contra hq0
    have hq_eq0 : q = 0 := Nat.eq_zero_of_not_pos hq0
    have hdr' : d = r := by rw [hq_eq0, zero_mul, zero_add] at hdr; exact hdr
    have hd_lt : d < n - a := by rw [hdr']; exact hr_lt
    have h2d_sub1_pos : 0 < 2 ^ d - 1 := by
      have : 2 ≤ 2 ^ d := Nat.le_self_pow hd_pos.ne' 2
      omega
    have h2d_lt : 2 ^ d - 1 < 2 ^ (n - a - 1) := by
      have hd_le : d ≤ n - a - 1 := by omega
      have hpow_le : 2 ^ d ≤ 2 ^ (n - a - 1) := Nat.pow_le_pow_right (by norm_num) hd_le
      omega
    have hM_dvd : M ∣ 2 ^ d - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      rw [pow_orderOf_eq_one, sub_self]
    have hM_le := Nat.le_of_dvd h2d_sub1_pos hM_dvd
    omega
  have h2na_u : (2 : ZMod M) ^ (n - a) = (u : ZMod M) := by
    have hz : (((2 : ℤ) ^ (n - a) - u : ℤ) : ZMod M) = 0 := by
      rw [← hM_eq_z]; simp
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hcong : ((M : ℤ)) ∣ u ^ q * (2 : ℤ) ^ r - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : (2 : ZMod M) ^ d = 1 := pow_orderOf_eq_one _
    rw [hdr, pow_add, mul_comm q (n - a), pow_mul, h2na_u] at h1
    rw [h1, sub_self]
  obtain ⟨t, ht⟩ := hcong
  have hM_z_gt : (2 ^ (n - a - 1) + 1 : ℤ) < (M : ℤ) := by exact_mod_cast hM_gt
  have hM_z_ge : (2 : ℤ) ^ (n - a) - u.natAbs ≤ (M : ℤ) := by
    rw [hM_eq_z]
    have hle : u ≤ (u.natAbs : ℤ) := Int.le_natAbs
    linarith
  have hq_pos : 0 < q := hq_ge1
  have huq_ge3 : 3 ≤ u.natAbs ^ q := by
    calc 3 ≤ u.natAbs := hu3
      _ = u.natAbs ^ 1 := (pow_one _).symm
      _ ≤ u.natAbs ^ q := Nat.pow_le_pow_right (by omega) hq_ge1
  have huqr_ge3 : 3 ≤ (u ^ q * (2 : ℤ) ^ r).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    have h2r1 : 1 ≤ (2 : ℤ).natAbs ^ r := Nat.one_le_pow _ _ (by decide)
    calc 3 ≤ u.natAbs ^ q := huq_ge3
      _ ≤ u.natAbs ^ q * (2 : ℤ).natAbs ^ r := Nat.le_mul_of_pos_right _ h2r1
  have ht_ne0 : t ≠ 0 := by
    intro ht0
    rw [ht0, mul_zero] at ht
    have h1 : u ^ q * (2 : ℤ) ^ r = 1 := sub_eq_zero.mp ht
    have h2 : (u ^ q * (2 : ℤ) ^ r).natAbs = 1 := by rw [h1]; rfl
    omega
  have ht_ge1 : 1 ≤ t.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht_ne0)
  have hr_le : r ≤ n - a - 1 := by omega
  have h2r_le : 2 ^ r ≤ 2 ^ (n - a - 1) := Nat.pow_le_pow_right (by norm_num) hr_le
  have htM_le : t.natAbs * M ≤ u.natAbs ^ q * 2 ^ (n - a - 1) + 1 := by
    have h1 : t.natAbs * M = (u ^ q * (2 : ℤ) ^ r - 1).natAbs := by
      rw [← Int.natAbs_natCast M, ← Int.natAbs_mul, mul_comm, ← ht]
    have h2 : (u ^ q * (2 : ℤ) ^ r - 1).natAbs ≤ (u ^ q * (2 : ℤ) ^ r).natAbs + 1 := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le (u ^ q * (2 : ℤ) ^ r) (-1)
    have h3 : (u ^ q * (2 : ℤ) ^ r).natAbs = u.natAbs ^ q * 2 ^ r := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]; simp
    have h4 : u.natAbs ^ q * 2 ^ r ≤ u.natAbs ^ q * 2 ^ (n - a - 1) :=
      Nat.mul_le_mul_left _ h2r_le
    omega
  have ht_lt : t.natAbs < u.natAbs ^ q := by
    by_contra hge
    have h1 : u.natAbs ^ q ≤ t.natAbs := by omega
    have h2 : u.natAbs ^ q * (2 ^ (n - a - 1) + 2) ≤ t.natAbs * M :=
      Nat.mul_le_mul h1 (by omega : 2 ^ (n - a - 1) + 2 ≤ M)
    have h3 : u.natAbs ^ q * 2 ^ (n - a - 1) + 2 * u.natAbs ^ q ≤ t.natAbs * M := by linarith
    omega
  have hid : t * (2 : ℤ) ^ (n - a) - u ^ q * (2 : ℤ) ^ r = t * u - 1 := by
    have ht' : u ^ q * (2 : ℤ) ^ r - 1 = t * ((2 : ℤ) ^ (n - a) - u) := by
      rw [← hM_eq_z, mul_comm t]; exact ht
    linarith
  have htu_ge3 : 3 ≤ (t * u).natAbs := by
    rw [Int.natAbs_mul]
    nlinarith
  have htu1_ne0 : t * u - 1 ≠ 0 := by
    intro h0
    have h1 : t * u = 1 := sub_eq_zero.mp h0
    have h2 : (t * u).natAbs = 1 := by rw [h1]; rfl
    omega
  have h2r_dvd : (2 : ℤ) ^ r ∣ t * u - 1 := by
    rw [← hid]
    have hdvd1 : (2 : ℤ) ^ r ∣ (2 : ℤ) ^ (n - a) := pow_dvd_pow 2 (by omega)
    exact dvd_sub (dvd_mul_of_dvd_right hdvd1 t) (dvd_mul_left _ _)
  have h2r_nat_dvd : 2 ^ r ∣ (t * u - 1).natAbs :=
    Int.natCast_dvd.mp (by simpa using h2r_dvd)
  have h2r_bound : 2 ^ r ≤ (t * u - 1).natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr htu1_ne0)) h2r_nat_dvd
  have htu1_abs : (t * u - 1).natAbs ≤ u.natAbs ^ (q + 1) - 2 := by
    have h1 : (t * u - 1).natAbs ≤ (t * u).natAbs + 1 := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le (t * u) (-1)
    have h2 : (t * u).natAbs = t.natAbs * u.natAbs := Int.natAbs_mul t u
    have h3 : t.natAbs ≤ u.natAbs ^ q - 1 := by omega
    have h4 : t.natAbs * u.natAbs ≤ (u.natAbs ^ q - 1) * u.natAbs :=
      Nat.mul_le_mul_right u.natAbs h3
    have h5 : (u.natAbs ^ q - 1) * u.natAbs = u.natAbs ^ (q + 1) - u.natAbs := by
      rw [Nat.sub_mul, one_mul, pow_succ]
    have h6 : u.natAbs ≤ u.natAbs ^ (q + 1) := Nat.le_self_pow (by omega) _
    omega
  have h2r_le_u : 2 ^ r ≤ u.natAbs ^ (q + 1) - 2 := h2r_bound.trans htu1_abs
  have ht2na_eq : t * (2 : ℤ) ^ (n - a) = u ^ q * (2 : ℤ) ^ r + (t * u - 1) := by linarith
  have ht2na_abs : t.natAbs * 2 ^ (n - a) ≤ (u.natAbs ^ q + 1) * (u.natAbs ^ (q + 1) - 2) := by
    have h1 : t.natAbs * 2 ^ (n - a) = (t * (2 : ℤ) ^ (n - a)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; simp
    have h2 : (u ^ q * (2 : ℤ) ^ r + (t * u - 1)).natAbs ≤
        (u ^ q * (2 : ℤ) ^ r).natAbs + (t * u - 1).natAbs := Int.natAbs_add_le _ _
    have h3 : (u ^ q * (2 : ℤ) ^ r).natAbs = u.natAbs ^ q * 2 ^ r := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]; simp
    rw [ht2na_eq] at h1
    have h4 : u.natAbs ^ q * 2 ^ r + (t * u - 1).natAbs ≤
        u.natAbs ^ q * (u.natAbs ^ (q + 1) - 2) + (u.natAbs ^ (q + 1) - 2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h2r_le_u) htu1_abs
    have h5 : u.natAbs ^ q * (u.natAbs ^ (q + 1) - 2) + (u.natAbs ^ (q + 1) - 2) =
        (u.natAbs ^ q + 1) * (u.natAbs ^ (q + 1) - 2) := by ring
    omega
  have hfinal_lt : (u.natAbs ^ q + 1) * (u.natAbs ^ (q + 1) - 2) < 2 * u.natAbs ^ (2 * q + 1) := by
    have huq1_ge9 : 9 ≤ u.natAbs ^ (q + 1) := by
      have : 3 ^ 2 ≤ u.natAbs ^ (q + 1) :=
        (Nat.pow_le_pow_left hu3 2).trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ q + 1))
      omega
    have hprod1 : (u.natAbs ^ q + 1) * (u.natAbs ^ (q + 1) - 2) ≤
        (u.natAbs ^ q + 1) * u.natAbs ^ (q + 1) - 2 := by
      rw [Nat.mul_sub_left_distrib, mul_two]
      omega
    have hprod2 : (u.natAbs ^ q + 1) * u.natAbs ^ (q + 1) =
        u.natAbs ^ (2 * q + 1) + u.natAbs ^ (q + 1) := by
      rw [add_mul, one_mul, ← pow_add, show q + (q + 1) = 2 * q + 1 by ring]
    have hle_pow : u.natAbs ^ (q + 1) ≤ u.natAbs ^ (2 * q + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2na_le : 2 * 2 ^ (n - a - 1) ≤ t.natAbs * 2 ^ (n - a) := by
    rw [← h2_split]
    exact Nat.le_mul_of_pos_left _ ht_ge1
  refine ⟨hq_ge1, ?_, ?_⟩
  · omega
  · omega

/-! ## 3. Strengthened Linear & Monomial Order Bridges -/

/-- Exact sharp iff for linear-order bridges across all `k ∉ {0, 1}` and `A_coeff ≠ 0`. -/
theorem finite_mem_A_of_linear_order_dvd_iff {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    {A_coeff : ℤ} (hA : A_coeff ≠ 0) (B : ℤ) :
    { n : ℕ | n ∈ A k ∧ (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣ A_coeff * n + B }.Finite ↔
      (∀ i : ℕ, k = (2 : ℤ) ^ i → A_coeff * i + B ≠ 0) ∧
      (∀ i : ℕ, k = -((2 : ℤ) ^ i) → 2 ∣ A_coeff → A_coeff * i + B ≠ 0) := by
  constructor
  · intro hfin
    refine ⟨?_, ?_⟩
    · rintro i rfl h0
      have hk2_inf : (solutionSet ((2 : ℤ) ^ i)).Infinite := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact absurd rfl hk1
        · exact erdos_479_two_pow hi
      rw [solutionSet_eq_A hk1] at hk2_inf
      refine hk2_inf (hfin.subset fun n hn => ⟨hn, ?_⟩)
      have h2n : (2 : ZMod (oddPart n)) ^ n = (2 : ZMod (oddPart n)) ^ i := by
        have ho_dvd : ((oddPart n : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - (2 : ℤ) ^ i :=
          (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))).trans hn.2
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n)).2 ho_dvd
        push_cast at hz
        exact sub_eq_zero.mp hz
      have ho_pos : 0 < oddPart n := oddPart_pos hn.1
      have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
      have h2unit : IsUnit (2 : ZMod (oddPart n)) := by
        have hcop : Nat.Coprime 2 (oddPart n) :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_oddPart hn.1.ne')
        exact ZMod.isUnit_iff_coprime 2 (oddPart n) |>.mpr hcop
      have h2i_unit : IsUnit ((2 : ZMod (oddPart n)) ^ i) := h2unit.pow i
      have hord_dvd_abs : orderOf (2 : ZMod (oddPart n)) ∣ Int.natAbs ((n : ℤ) - i) := by
        rcases le_or_gt i n with hin | hni
        · have hsplit : n = i + (n - i) := (Nat.add_sub_cancel' hin).symm
          have h2n' : (2 : ZMod (oddPart n)) ^ (i + (n - i)) = (2 : ZMod (oddPart n)) ^ i := by
            rw [← hsplit]; exact h2n
          rw [pow_add] at h2n'
          have h1 : (2 : ZMod (oddPart n)) ^ (n - i) = 1 :=
            h2i_unit.mul_left_cancel (by simpa [mul_one] using h2n')
          have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
          have hcast : Int.natAbs ((n : ℤ) - i) = n - i := by omega
          rwa [hcast]
        · have hsplit : i = n + (i - n) := (Nat.add_sub_cancel' hni.le).symm
          rw [hsplit, pow_add] at h2n
          have h1 : (2 : ZMod (oddPart n)) ^ (i - n) = 1 :=
            (h2unit.pow n).mul_left_cancel (by simpa [mul_one] using h2n.symm)
          have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
          have hcast : Int.natAbs ((n : ℤ) - i) = i - n := by omega
          rwa [hcast]
      have hdvdZ : (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣ (n : ℤ) - i := by
        have := Int.natCast_dvd_natCast.mpr hord_dvd_abs
        exact Int.dvd_natAbs.mp this
      have hlin : A_coeff * n + B = A_coeff * ((n : ℤ) - i) + (A_coeff * i + B) := by ring
      rw [hlin, h0, add_zero]
      exact dvd_mul_of_dvd_right hdvdZ A_coeff
    · rintro i rfl ⟨t, ht⟩ h0
      have hk2_inf : (solutionSet (-((2 : ℤ) ^ i))).Infinite := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simpa using erdos_479_neg_one
        · exact erdos_479_neg_two_pow hi
      rw [solutionSet_eq_A hk1] at hk2_inf
      refine hk2_inf (hfin.subset fun n hn => ⟨hn, ?_⟩)
      have ho_pos : 0 < oddPart n := oddPart_pos hn.1
      have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
      have h2unit : IsUnit (2 : ZMod (oddPart n)) :=
        ZMod.isUnit_iff_coprime 2 (oddPart n) |>.mpr
          (Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_oddPart hn.1.ne'))
      have h2n : (2 : ZMod (oddPart n)) ^ n = -((2 : ZMod (oddPart n)) ^ i) := by
        have ho_dvd : ((oddPart n : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - (-((2 : ℤ) ^ i)) :=
          (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))).trans hn.2
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n)).2 ho_dvd
        push_cast at hz
        exact sub_eq_zero.mp hz
      have hsq : ((2 : ZMod (oddPart n)) ^ n) ^ 2 = ((2 : ZMod (oddPart n)) ^ i) ^ 2 := by
        rw [h2n, neg_sq]
      rw [← pow_mul, ← pow_mul] at hsq
      have hord_dvd_abs : orderOf (2 : ZMod (oddPart n)) ∣ Int.natAbs (2 * ((n : ℤ) - i)) := by
        rcases le_or_gt i n with hin | hni
        · have hsplit : n * 2 = i * 2 + 2 * (n - i) := by omega
          rw [hsplit, pow_add] at hsq
          have h1 : (2 : ZMod (oddPart n)) ^ (2 * (n - i)) = 1 :=
            ((h2unit.pow (i * 2))).mul_left_cancel (by simpa [mul_one] using hsq)
          have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
          have hcast : Int.natAbs (2 * ((n : ℤ) - i)) = 2 * (n - i) := by omega
          rwa [hcast]
        · have hsplit : i * 2 = n * 2 + 2 * (i - n) := by omega
          rw [hsplit, pow_add] at hsq
          have h1 : (2 : ZMod (oddPart n)) ^ (2 * (i - n)) = 1 :=
            ((h2unit.pow (n * 2))).mul_left_cancel (by simpa [mul_one] using hsq.symm)
          have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
          have hcast : Int.natAbs (2 * ((n : ℤ) - i)) = 2 * (i - n) := by omega
          rwa [hcast]
      have hdvdZ : (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣ 2 * ((n : ℤ) - i) :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hord_dvd_abs)
      have hlin : A_coeff * n + B = t * (2 * ((n : ℤ) - i)) + (A_coeff * i + B) := by
        rw [ht]; ring
      rw [hlin, h0, add_zero]
      exact dvd_mul_of_dvd_right hdvdZ t
  · rintro ⟨hpos, hneg⟩
    have h_order_bound : ∀ {L : ℕ}, 1 ≤ L →
        { n : ℕ | n ∈ A k ∧ orderOf (2 : ZMod (oddPart n)) ∣ L }.Finite := by
      intro L hL
      refine (Set.finite_Iic (k.natAbs * (2 ^ L - 1))).subset ?_
      intro n ⟨hn, hord_L⟩
      change n ≤ k.natAbs * (2 ^ L - 1)
      have ho_pos : 0 < oddPart n := oddPart_pos hn.1
      have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
      have h2_dvd_k : ((2 ^ (n.factorization 2) : ℕ) : ℤ) ∣ k :=
        two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)
      have h2_le : 2 ^ (n.factorization 2) ≤ k.natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
          (Int.natCast_dvd.mp (by simpa using h2_dvd_k))
      have h2L : (2 : ZMod (oddPart n)) ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_L
      have h2L_dvd : oddPart n ∣ 2 ^ L - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        rw [h2L, sub_self]
      have h2L_pos : 0 < 2 ^ L - 1 := by
        have : 2 ≤ 2 ^ L := Nat.le_self_pow (by omega) 2
        omega
      have ho_le : oddPart n ≤ 2 ^ L - 1 := Nat.le_of_dvd h2L_pos h2L_dvd
      rw [← two_pow_mul_oddPart (n := n)]
      exact Nat.mul_le_mul h2_le ho_le
    by_cases hk2p : ∃ i : ℕ, k = (2 : ℤ) ^ i
    · obtain ⟨i, rfl⟩ := hk2p
      have hne0 : A_coeff * i + B ≠ 0 := hpos i rfl
      let L := (A_coeff * i + B).natAbs
      have hL : 1 ≤ L := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0)
      refine (h_order_bound hL).subset ?_
      intro n ⟨hn, hord⟩
      refine ⟨hn, ?_⟩
      have ho_pos : 0 < oddPart n := oddPart_pos hn.1
      have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
      have h2unit : IsUnit (2 : ZMod (oddPart n)) :=
        ZMod.isUnit_iff_coprime 2 (oddPart n) |>.mpr
          (Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_oddPart hn.1.ne'))
      have h2n : (2 : ZMod (oddPart n)) ^ n = (2 : ZMod (oddPart n)) ^ i := by
        have ho_dvd : ((oddPart n : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - (2 : ℤ) ^ i :=
          (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))).trans hn.2
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n)).2 ho_dvd
        push_cast at hz
        exact sub_eq_zero.mp hz
      have hord_dvd_abs : orderOf (2 : ZMod (oddPart n)) ∣ Int.natAbs ((n : ℤ) - i) := by
        rcases le_or_gt i n with hin | hni
        · have hsplit : n = i + (n - i) := (Nat.add_sub_cancel' hin).symm
          have h2n' : (2 : ZMod (oddPart n)) ^ (i + (n - i)) = (2 : ZMod (oddPart n)) ^ i := by
            rw [← hsplit]; exact h2n
          rw [pow_add] at h2n'
          have h1 : (2 : ZMod (oddPart n)) ^ (n - i) = 1 :=
            (h2unit.pow i).mul_left_cancel (by simpa [mul_one] using h2n')
          have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
          have hcast : Int.natAbs ((n : ℤ) - i) = n - i := by omega
          rwa [hcast]
        · have hsplit : i = n + (i - n) := (Nat.add_sub_cancel' hni.le).symm
          rw [hsplit, pow_add] at h2n
          have h1 : (2 : ZMod (oddPart n)) ^ (i - n) = 1 :=
            (h2unit.pow n).mul_left_cancel (by simpa [mul_one] using h2n.symm)
          have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
          have hcast : Int.natAbs ((n : ℤ) - i) = i - n := by omega
          rwa [hcast]
      have hdvdZ : (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣ (n : ℤ) - i :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hord_dvd_abs)
      have hlin : A_coeff * i + B = (A_coeff * n + B) - A_coeff * ((n : ℤ) - i) := by ring
      have hdvd_L : (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣ A_coeff * i + B := by
        rw [hlin]
        exact dvd_sub hord (dvd_mul_of_dvd_right hdvdZ A_coeff)
      exact Int.natCast_dvd.mp (by simpa [L] using hdvd_L)
    · by_cases hk2n : ∃ i : ℕ, k = -((2 : ℤ) ^ i)
      · obtain ⟨i, rfl⟩ := hk2n
        by_cases hne0 : A_coeff * i + B = 0
        · have hoddA : ¬ (2 : ℤ) ∣ A_coeff := fun h2A => absurd hne0 (hneg i rfl h2A)
          refine (Set.finite_Iic ((-((2 : ℤ) ^ i)).natAbs)).subset ?_
          intro n ⟨hn, hord⟩
          change n ≤ (-((2 : ℤ) ^ i)).natAbs
          have h2_dvd_k : ((2 ^ (n.factorization 2) : ℕ) : ℤ) ∣ -((2 : ℤ) ^ i) :=
            two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)
          have h2_le : 2 ^ (n.factorization 2) ≤ ((-((2 : ℤ) ^ i)).natAbs) :=
            Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
              (Int.natCast_dvd.mp (by simpa using h2_dvd_k))
          have ho_eq1 : oddPart n = 1 := by
            by_contra ho_ne1
            have ho_pos : 0 < oddPart n := oddPart_pos hn.1
            have ho_gt1 : 1 < oddPart n := by omega
            have ho_odd : Odd (oddPart n) := by
              have hndvd := not_two_dvd_oddPart hn.1.ne'
              exact Nat.odd_iff.mpr (by omega)
            have ho_ge3 : 3 ≤ oddPart n := by obtain ⟨t, ht⟩ := ho_odd; omega
            have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
            have h2unit : IsUnit (2 : ZMod (oddPart n)) :=
              ZMod.isUnit_iff_coprime 2 (oddPart n) |>.mpr
                (Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_oddPart hn.1.ne'))
            have h2n : (2 : ZMod (oddPart n)) ^ n = -((2 : ZMod (oddPart n)) ^ i) := by
              have ho_dvd : ((oddPart n : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - (-((2 : ℤ) ^ i)) :=
                (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))).trans hn.2
              have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n)).2 ho_dvd
              push_cast at hz
              exact sub_eq_zero.mp hz
            have hsq : ((2 : ZMod (oddPart n)) ^ n) ^ 2 = ((2 : ZMod (oddPart n)) ^ i) ^ 2 := by
              rw [h2n, neg_sq]
            rw [← pow_mul, ← pow_mul] at hsq
            have hord_dvd_2 : orderOf (2 : ZMod (oddPart n)) ∣ Int.natAbs (2 * ((n : ℤ) - i)) := by
              rcases le_or_gt i n with hin | hni
              · have hsplit : n * 2 = i * 2 + 2 * (n - i) := by omega
                have hsq' : (2 : ZMod (oddPart n)) ^ (i * 2 + 2 * (n - i)) =
                    (2 : ZMod (oddPart n)) ^ (i * 2) := by rw [← hsplit]; exact hsq
                rw [pow_add] at hsq'
                have h1 : (2 : ZMod (oddPart n)) ^ (2 * (n - i)) = 1 :=
                  (h2unit.pow (i * 2)).mul_left_cancel (by simpa [mul_one] using hsq')
                have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
                have hcast : Int.natAbs (2 * ((n : ℤ) - i)) = 2 * (n - i) := by omega
                rwa [hcast]
              · have hsplit : i * 2 = n * 2 + 2 * (i - n) := by omega
                rw [hsplit, pow_add] at hsq
                have h1 : (2 : ZMod (oddPart n)) ^ (2 * (i - n)) = 1 :=
                  (h2unit.pow (n * 2)).mul_left_cancel (by simpa [mul_one] using hsq.symm)
                have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
                have hcast : Int.natAbs (2 * ((n : ℤ) - i)) = 2 * (i - n) := by omega
                rwa [hcast]
            have hord_ndvd_1 : ¬ orderOf (2 : ZMod (oddPart n)) ∣ Int.natAbs ((n : ℤ) - i) := by
              intro hd1
              have h1 : (2 : ZMod (oddPart n)) ^ Int.natAbs ((n : ℤ) - i) = 1 :=
                orderOf_dvd_iff_pow_eq_one.mp hd1
              rcases le_or_gt i n with hin | hni
              · have hcast : Int.natAbs ((n : ℤ) - i) = n - i := by omega
                rw [hcast] at h1
                have hsplit : n = i + (n - i) := (Nat.add_sub_cancel' hin).symm
                have h2n' : (2 : ZMod (oddPart n)) ^ (i + (n - i)) =
                    -((2 : ZMod (oddPart n)) ^ i) := by rw [← hsplit]; exact h2n
                rw [pow_add, h1, mul_one] at h2n'
                have hneg1 : (-1 : ZMod (oddPart n)) = 1 :=
                  (h2unit.pow i).mul_left_cancel (by simpa [mul_neg, mul_one] using h2n'.symm)
                have h20 : (2 : ZMod (oddPart n)) = 0 := by linear_combination -hneg1
                have h2dvd : oddPart n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (oddPart n)).1 (by simpa using h20)
                have := Nat.le_of_dvd (by decide) h2dvd
                omega
              · have hcast : Int.natAbs ((n : ℤ) - i) = i - n := by omega
                rw [hcast] at h1
                have hsplit : i = n + (i - n) := (Nat.add_sub_cancel' hni.le).symm
                rw [hsplit, pow_add] at h2n
                have hneg1 : (-1 : ZMod (oddPart n)) = 1 := by
                  have hmul1 : (2 : ZMod (oddPart n)) ^ n = -((2 : ZMod (oddPart n)) ^ n * 1) := by
                    rw [← h1]; exact h2n
                  exact (h2unit.pow n).mul_left_cancel (by simpa using hmul1.symm)
                have h20 : (2 : ZMod (oddPart n)) = 0 := by linear_combination -hneg1
                have h2dvd : oddPart n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (oddPart n)).1 (by simpa using h20)
                have := Nat.le_of_dvd (by decide) h2dvd
                omega
            have hni_ne0 : Int.natAbs ((n : ℤ) - i) ≠ 0 := by
              intro h0
              rw [h0] at hord_ndvd_1
              exact hord_ndvd_1 (dvd_zero _)
            have hlin_zero : A_coeff * n + B = A_coeff * ((n : ℤ) - i) := by
              have : B = -(A_coeff * i) := by linarith
              rw [this]; ring
            rw [hlin_zero] at hord
            have hord_dvd_nat : orderOf (2 : ZMod (oddPart n)) ∣
                A_coeff.natAbs * Int.natAbs ((n : ℤ) - i) := by
              have h := Int.natAbs_dvd_natAbs.mpr hord
              simpa [Int.natAbs_mul] using h
            have hdvd2 : orderOf (2 : ZMod (oddPart n)) ∣ 2 * Int.natAbs ((n : ℤ) - i) := by
              simpa [Int.natAbs_mul] using hord_dvd_2
            have hd_pos : 0 < orderOf (2 : ZMod (oddPart n)) :=
              Nat.pos_of_dvd_of_pos hdvd2 (by omega)
            have hfac2 : (orderOf (2 : ZMod (oddPart n))).factorization 2 =
                (Int.natAbs ((n : ℤ) - i)).factorization 2 + 1 := by
              have hle_mul : (orderOf (2 : ZMod (oddPart n))).factorization 2 ≤
                  (2 * Int.natAbs ((n : ℤ) - i)).factorization 2 :=
                (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hdvd2 2
              have h2_fac : (2 * Int.natAbs ((n : ℤ) - i)).factorization 2 =
                  (Int.natAbs ((n : ℤ) - i)).factorization 2 + 1 := by
                rw [Nat.factorization_mul (by decide) hni_ne0, Finsupp.add_apply,
                  Nat.Prime.factorization_self Nat.prime_two]; ring
              rw [h2_fac] at hle_mul
              by_contra hne
              have hle_x : (orderOf (2 : ZMod (oddPart n))).factorization 2 ≤
                  (Int.natAbs ((n : ℤ) - i)).factorization 2 := by omega
              apply hord_ndvd_1
              refine (Nat.factorization_le_iff_dvd hd_pos.ne' hni_ne0).mp fun r => ?_
              by_cases hr2 : r = 2
              · subst hr2; exact hle_x
              · have hle_r := (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hdvd2 r
                rw [Nat.factorization_mul (by decide) hni_ne0, Finsupp.add_apply,
                  Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add] at hle_r
                exact hle_r
            have hA_odd_nat : ¬ 2 ∣ A_coeff.natAbs := fun h2 =>
              hoddA (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2))
            have hA_fac2 : A_coeff.natAbs.factorization 2 = 0 :=
              Nat.factorization_eq_zero_of_not_dvd hA_odd_nat
            have hle_A : (orderOf (2 : ZMod (oddPart n))).factorization 2 ≤
                (A_coeff.natAbs * Int.natAbs ((n : ℤ) - i)).factorization 2 :=
              (Nat.factorization_le_iff_dvd hd_pos.ne'
                (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hA) hni_ne0)).mpr hord_dvd_nat 2
            rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hA) hni_ne0, Finsupp.add_apply,
              hA_fac2, zero_add] at hle_A
            omega
          rw [← two_pow_mul_oddPart (n := n), ho_eq1, mul_one]
          exact h2_le
        · let L := (2 * (A_coeff * i + B)).natAbs
          have hL : 1 ≤ L := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (by omega))
          refine (h_order_bound hL).subset ?_
          intro n ⟨hn, hord⟩
          refine ⟨hn, ?_⟩
          have ho_pos : 0 < oddPart n := oddPart_pos hn.1
          have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
          have h2unit : IsUnit (2 : ZMod (oddPart n)) :=
            ZMod.isUnit_iff_coprime 2 (oddPart n) |>.mpr
              (Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_oddPart hn.1.ne'))
          have h2n : (2 : ZMod (oddPart n)) ^ n = -((2 : ZMod (oddPart n)) ^ i) := by
            have ho_dvd : ((oddPart n : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - (-((2 : ℤ) ^ i)) :=
              (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))).trans hn.2
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n)).2 ho_dvd
            push_cast at hz
            exact sub_eq_zero.mp hz
          have hsq : ((2 : ZMod (oddPart n)) ^ n) ^ 2 = ((2 : ZMod (oddPart n)) ^ i) ^ 2 := by
            rw [h2n, neg_sq]
          rw [← pow_mul, ← pow_mul] at hsq
          have hord_dvd_abs : orderOf (2 : ZMod (oddPart n)) ∣ Int.natAbs (2 * ((n : ℤ) - i)) := by
            rcases le_or_gt i n with hin | hni
            · have hsplit : n * 2 = i * 2 + 2 * (n - i) := by omega
              rw [hsplit, pow_add] at hsq
              have h1 : (2 : ZMod (oddPart n)) ^ (2 * (n - i)) = 1 :=
                (h2unit.pow (i * 2)).mul_left_cancel (by simpa [mul_one] using hsq)
              have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
              have hcast : Int.natAbs (2 * ((n : ℤ) - i)) = 2 * (n - i) := by omega
              rwa [hcast]
            · have hsplit : i * 2 = n * 2 + 2 * (i - n) := by omega
              rw [hsplit, pow_add] at hsq
              have h1 : (2 : ZMod (oddPart n)) ^ (2 * (i - n)) = 1 :=
                (h2unit.pow (n * 2)).mul_left_cancel (by simpa [mul_one] using hsq.symm)
              have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
              have hcast : Int.natAbs (2 * ((n : ℤ) - i)) = 2 * (i - n) := by omega
              rwa [hcast]
          have hdvdZ : (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣ 2 * ((n : ℤ) - i) :=
            Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hord_dvd_abs)
          have hlin : 2 * (A_coeff * i + B) = 2 * (A_coeff * n + B) - A_coeff * (2 * ((n : ℤ) - i)) := by
            ring
          have hdvd_L : (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣ 2 * (A_coeff * i + B) := by
            rw [hlin]
            exact dvd_sub (dvd_mul_of_dvd_right hord 2) (dvd_mul_of_dvd_right hdvdZ A_coeff)
          exact Int.natCast_dvd.mp (by simpa [L] using hdvd_L)
      · push Not at hk2p hk2n
        rcases lt_trichotomy A_coeff 0 with hnegA | rfl | hposA
        · have hA_pos : 1 ≤ (-A_coeff).toNat := by omega
          have hfin := finite_mem_A_of_linear_order_dvd hk0 hk2p hk2n hA_pos (-B)
          refine hfin.subset fun n ⟨hn, hord⟩ => ⟨hn, ?_⟩
          have hcast : ((-A_coeff).toNat : ℤ) = -A_coeff := Int.toNat_of_nonneg (by omega)
          rw [hcast]
          have heq : (-A_coeff) * n + (-B) = -(A_coeff * n + B) := by ring
          rw [heq]
          exact dvd_neg.mpr hord
        · exact absurd rfl hA
        · have hA_pos : 1 ≤ A_coeff.toNat := by omega
          have hfin := finite_mem_A_of_linear_order_dvd hk0 hk2p hk2n hA_pos B
          refine hfin.subset fun n ⟨hn, hord⟩ => ⟨hn, ?_⟩
          have hcast : (A_coeff.toNat : ℤ) = A_coeff := Int.toNat_of_nonneg (by omega)
          rwa [hcast]

/-- Unconditional odd-modulus collapse: for ANY `n > 0` and `d`,
`orderOf (2 : ZMod (oddPart n)) ∣ (oddPart n) ^ d → oddPart n = 1`. -/
theorem orderOf_two_dvd_oddPart_pow_imp_eq_one {n d : ℕ} (hn : 0 < n)
    (hdvd : orderOf (2 : ZMod (oddPart n)) ∣ (oddPart n) ^ d) :
    oddPart n = 1 := by
  by_contra hne1
  let m := oddPart n
  have hm_pos : 0 < m := oddPart_pos hn
  have hm_gt1 : 1 < m := by omega
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp2 : p ≠ 2 := fun h =>
    not_two_dvd_oddPart hn.ne' (h ▸ hpm)
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hord_p_dvd_m : orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod m) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hm1 : (2 : ZMod m) ^ orderOf (2 : ZMod m) = 1 := pow_orderOf_eq_one _
    have hdvd_Z : (p : ℤ) ∣ (2 : ℤ) ^ orderOf (2 : ZMod m) - 1 := by
      have hmZ : (m : ℤ) ∣ (2 : ℤ) ^ orderOf (2 : ZMod m) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hm1, sub_self]
      exact (Int.natCast_dvd_natCast.mpr hpm).trans hmZ
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd_Z
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hord_p_dvd_md : orderOf (2 : ZMod p) ∣ m ^ d := hord_p_dvd_m.trans hdvd
  have hord_p_dvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hcop_m_p1 : Nat.Coprime m (p - 1) := by
    refine Nat.coprime_of_dvd fun q hq hqm hqp1 => ?_
    have hmin_le : m.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm
    have hq_le : q ≤ m.minFac - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hqp1
    have hp_ge2 : 2 ≤ m.minFac := hp.two_le
    omega
  have hcop_md_p1 : Nat.Coprime (m ^ d) (p - 1) := hcop_m_p1.pow_left d
  have hord_eq1 : orderOf (2 : ZMod p) = 1 := by
    have hdvd_gcd : orderOf (2 : ZMod p) ∣ Nat.gcd (m ^ d) (p - 1) :=
      Nat.dvd_gcd hord_p_dvd_md hord_p_dvd_p1
    rw [hcop_md_p1] at hdvd_gcd
    exact Nat.dvd_one.mp hdvd_gcd
  have h21 : (2 : ZMod p) = 1 := by
    have h1 := pow_orderOf_eq_one (2 : ZMod p)
    rwa [hord_eq1, pow_one] at h1
  have hp1 : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).1 (by
    have h12 : ((1 : ℕ) : ZMod p) = (2 : ZMod p) - 1 := by norm_num
    rw [h12, h21, sub_self])
  exact hp.not_dvd_one hp1

/-- General `A * (oddPart n)^d` bound on `(oddPart n).minFac`:
if `1 < oddPart n`, `1 ≤ A`, and `orderOf (2 : ZMod (oddPart n)) ∣ A * (oddPart n)^d`,
then `(oddPart n).minFac ∣ 2^A - 1`. -/
theorem oddPart_minFac_dvd_of_orderOf_two_dvd_mul_pow {n A d : ℕ} (hn : 0 < n)
    (hm_gt1 : 1 < oddPart n) (_hA : 1 ≤ A)
    (hdvd : orderOf (2 : ZMod (oddPart n)) ∣ A * (oddPart n) ^ d) :
    (oddPart n).minFac ∣ 2 ^ A - 1 := by
  let m := oddPart n
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp2 : p ≠ 2 := fun h =>
    not_two_dvd_oddPart hn.ne' (h ▸ hpm)
  have : Fact p.Prime := ⟨hp⟩
  have hm_pos : 0 < m := oddPart_pos hn
  have : NeZero m := ⟨hm_pos.ne'⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hord_p_dvd_m : orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod m) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hm1 : (2 : ZMod m) ^ orderOf (2 : ZMod m) = 1 := pow_orderOf_eq_one _
    have hdvd_Z : (p : ℤ) ∣ (2 : ℤ) ^ orderOf (2 : ZMod m) - 1 :=
      (Int.natCast_dvd_natCast.mpr hpm).trans (by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hm1, sub_self])
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd_Z
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hord_p_dvd_Amd : orderOf (2 : ZMod p) ∣ A * m ^ d := hord_p_dvd_m.trans hdvd
  have hord_p_dvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hcop_m_p1 : Nat.Coprime m (p - 1) := by
    refine Nat.coprime_of_dvd fun q hq hqm hqp1 => ?_
    have hmin_le : m.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm
    have hq_le : q ≤ m.minFac - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hqp1
    have hp_ge2 : 2 ≤ m.minFac := hp.two_le
    omega
  have hcop_ord_md : Nat.Coprime (orderOf (2 : ZMod p)) (m ^ d) :=
    (hcop_m_p1.pow_left d).symm.coprime_dvd_left hord_p_dvd_p1
  have hord_dvd_A : orderOf (2 : ZMod p) ∣ A := hcop_ord_md.dvd_of_dvd_mul_right hord_p_dvd_Amd
  have h2A : (2 : ZMod p) ^ A = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_A
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [h2A, sub_self]

/-- `d = 1` linear-cofactor finiteness for ALL `k ∉ {-1, 0, 1}`:
`{ n ∈ A k | orderOf (2 : ZMod (oddPart n)) ∣ A * n }.Finite`. -/
theorem finite_mem_A_of_orderOf_two_dvd_mul_oddPart {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) {A_coeff : ℕ} (hA : 1 ≤ A_coeff) :
    { n : ℕ | n ∈ A k ∧ orderOf (2 : ZMod (oddPart n)) ∣ A_coeff * n }.Finite := by
  have hk_pow_ne0 : ∀ e : ℕ, 1 ≤ e → k ^ e - 1 ≠ 0 := by
    intro e he h0
    have h1 : k ^ e = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ e = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right (by omega)
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  let Mbound : ℕ := ∏ e ∈ Finset.Icc 1 (A_coeff * k.natAbs), (k ^ e - 1).natAbs
  refine (Set.finite_Iic (k.natAbs * Mbound)).subset ?_
  intro n ⟨hn, hord⟩
  change n ≤ k.natAbs * Mbound
  have ho_pos : 0 < oddPart n := oddPart_pos hn.1
  have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
  have h2_dvd_k : ((2 ^ (n.factorization 2) : ℕ) : ℤ) ∣ k :=
    two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)
  have h2_le : 2 ^ (n.factorization 2) ≤ k.natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
      (Int.natCast_dvd.mp (by simpa using h2_dvd_k))
  let e := A_coeff * 2 ^ (n.factorization 2)
  have he_pos : 1 ≤ e := Nat.mul_pos hA (by positivity)
  have he_le : e ≤ A_coeff * k.natAbs := Nat.mul_le_mul_left A_coeff h2_le
  have h2e_eq : (2 : ZMod (oddPart n)) ^ (A_coeff * n) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hord
  have ho_dvd : ((oddPart n : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - k :=
    (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))).trans hn.2
  have h2n_k : (2 : ZMod (oddPart n)) ^ n = (k : ZMod (oddPart n)) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n)).2 ho_dvd
    push_cast at hz; exact sub_eq_zero.mp hz
  have hke_1 : (k : ZMod (oddPart n)) ^ A_coeff = 1 := by
    rw [← h2n_k, ← pow_mul, mul_comm, h2e_eq]
  -- Wait: `hord : ord ∣ A_coeff * n` gives `2^(A_coeff * n) = 1`, hence `k^A_coeff = 1 (mod oddPart n)`!
  -- Even simpler: `oddPart n ∣ (k ^ A_coeff - 1).natAbs` (no `2^(n.factorization 2)` in exponent of `k` needed!!)!
  have ho_dvd_kA : ((oddPart n : ℕ) : ℤ) ∣ k ^ A_coeff - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hke_1, sub_self]
  have ho_le : oddPart n ≤ (k ^ A_coeff - 1).natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hk_pow_ne0 A_coeff hA)))
      (Int.natCast_dvd.mp (by simpa using ho_dvd_kA))
  -- Also `(k ^ A_coeff - 1).natAbs ∣ Mbound` since `A_coeff ∈ Icc 1 (A_coeff * k.natAbs)`!
  have hk_abs_pos : 1 ≤ k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
  have hA_mem : A_coeff ∈ Finset.Icc 1 (A_coeff * k.natAbs) :=
    Finset.mem_Icc.mpr ⟨hA, Nat.le_mul_of_pos_right A_coeff hk_abs_pos⟩
  have hdvd_M : (k ^ A_coeff - 1).natAbs ∣ Mbound := Finset.dvd_prod_of_mem _ hA_mem
  have hM_pos : 0 < Mbound := Finset.prod_pos fun x hx =>
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hk_pow_ne0 x (Finset.mem_Icc.mp hx).1))
  have ho_le_M : oddPart n ≤ Mbound := ho_le.trans (Nat.le_of_dvd hM_pos hdvd_M)
  rw [← two_pow_mul_oddPart (n := n)]
  exact Nat.mul_le_mul h2_le ho_le_M

/-! ## 4. Cycle 4 Extensions: Generalized `(v₂, gcd)` Bridge, Geometric Progressions & Bounded-`ω_o` Monomial Bounds -/

/-- `(n.factorization 2, Nat.gcd n M)`-dependent linear order-bridge finiteness on `K_remaining`. -/
theorem finite_mem_A_of_linear_order_dvd_v2_gcd {k : ℤ}
    (hk0 : k ≠ 0) (hk_pos : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk_neg : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i))
    {M : ℕ} (hM : 1 ≤ M) (A_fn B_fn : ℕ → ℕ → ℤ) (hA : ∀ a g, A_fn a g ≠ 0) :
    { n : ℕ | n ∈ A k ∧
      ((orderOf (2 : ZMod (oddPart n)) : ℕ) : ℤ) ∣
        A_fn (n.factorization 2) (Nat.gcd n M) * (n : ℤ) +
          B_fn (n.factorization 2) (Nat.gcd n M) }.Finite := by
  have hk1 : k ≠ 1 := by simpa using hk_pos 0
  let S_ag : ℕ → ℕ → Set ℕ := fun a g =>
    { n : ℕ | n ∈ A k ∧ ((orderOf (2 : ZMod (oddPart n)) : ℕ) : ℤ) ∣
      A_fn a g * (n : ℤ) + B_fn a g }
  have hT : (Set.Iic k.natAbs).Finite := Set.finite_Iic _
  have hU : (Set.Iic M).Finite := Set.finite_Iic _
  have hfin_uni : (⋃ a ∈ Set.Iic k.natAbs, ⋃ g ∈ Set.Iic M, S_ag a g).Finite :=
    hT.biUnion fun a _ => hU.biUnion fun g _ =>
      (finite_mem_A_of_linear_order_dvd_iff hk0 hk1 (hA a g) (B_fn a g)).mpr
        ⟨fun i hi => absurd hi (hk_pos i), fun i hi _ => absurd hi (hk_neg i)⟩
  refine hfin_uni.subset ?_
  intro n ⟨hn, hord⟩
  have hk_abs_pos : 0 < k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
  have h2_dvd_k : ((2 ^ n.factorization 2 : ℕ) : ℤ) ∣ k :=
    two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)
  have h2_le : 2 ^ n.factorization 2 ≤ k.natAbs :=
    Nat.le_of_dvd hk_abs_pos (Int.natCast_dvd.mp (by simpa using h2_dvd_k))
  have ha_le : n.factorization 2 ≤ k.natAbs := Nat.lt_two_pow_self.le.trans h2_le
  have hg_le : Nat.gcd n M ≤ M := Nat.gcd_le_right n (by omega)
  exact Set.mem_iUnion₂.mpr ⟨n.factorization 2, ha_le,
    Set.mem_iUnion₂.mpr ⟨Nat.gcd n M, hg_le, hn, hord⟩⟩

/-- Geometric-progression impossibility: for `k ∉ {-1, 0, 1}`, `M ≥ 1`, and `b ≥ 2`,
`M * b ^ t ∈ A k` holds for only finitely many `t : ℕ`. -/
theorem finite_mem_A_of_geometric_progression {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) {M b : ℕ} (hM : 1 ≤ M) (hb : 2 ≤ b) :
    { t : ℕ | M * b ^ t ∈ A k }.Finite := by
  have hfin := finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 (M * b).primeFactors
  have hinj : Function.Injective (fun t : ℕ => M * b ^ t) := fun t₁ t₂ h =>
    Nat.pow_right_injective hb (Nat.mul_left_cancel hM h)
  refine (hfin.preimage hinj.injOn).subset ?_
  intro t ht
  refine ⟨ht, fun p hp => ?_⟩
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpdvd := Nat.dvd_of_mem_primeFactors hp
  have hm_ne0 : M ≠ 0 := by omega
  have hb_ne0 : b ≠ 0 := by omega
  rw [Nat.mem_primeFactors]
  refine ⟨hpr, ?_, Nat.mul_ne_zero hm_ne0 hb_ne0⟩
  rcases hpr.dvd_mul.mp hpdvd with hM_dvd | hbt_dvd
  · exact hM_dvd.trans (dvd_mul_right M b)
  · exact (hpr.dvd_of_dvd_pow hbt_dvd).trans (dvd_mul_left b M)

private noncomputable def monomialOrderStepBound (k : ℤ) (A d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let M := monomialOrderStepBound k A d j
    M * (∏ q ∈ Finset.Icc 3 (2 ^ (A * M ^ d)), (k ^ (q - 1) - 1).natAbs)

private lemma pow_sub_one_natAbs_pos {k : ℤ} (_hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {e : ℕ} (he : 1 ≤ e) : 0 < (k ^ e - 1).natAbs := by
  rw [Int.natAbs_pos]
  intro h0
  have heq : k ^ e = 1 := sub_eq_zero.mp h0
  have habs : k.natAbs ^ e = 1 := by rw [← Int.natAbs_pow, heq]; rfl
  have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right (by omega)
  rcases Int.natAbs_eq k with hpos | hneg
  · exact hk1 (by omega)
  · exact hkm1 (by omega)

private lemma monomialOrderStepBound_pos {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (A d j : ℕ) : 0 < monomialOrderStepBound k A d j := by
  induction j with
  | zero => norm_num [monomialOrderStepBound]
  | succ j ih =>
    dsimp [monomialOrderStepBound]
    refine Nat.mul_pos ih (Finset.prod_pos fun q hq => ?_)
    have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hq).1
    exact pow_sub_one_natAbs_pos hk0 hk1 hkm1 (by omega)

private lemma monomialOrderStepBound_mono {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (A d : ℕ) {i j : ℕ} (hij : i ≤ j) :
    monomialOrderStepBound k A d i ≤ monomialOrderStepBound k A d j := by
  refine monotone_nat_of_le_succ (fun s => ?_) hij
  dsimp [monomialOrderStepBound]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q hq => ?_)
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hq).1
  exact pow_sub_one_natAbs_pos hk0 hk1 hkm1 (by omega)

/-- General `d ≥ 0` monomial order-bridge finiteness under bounded odd support `omegaO n ≤ R`:
`{ n ∈ A k | omegaO n ≤ R ∧ orderOf (2 : ZMod (oddPart n)) ∣ A_coeff * n ^ d }.Finite`
for every `k ∉ {-1, 0, 1}` and `A_coeff ≥ 1`. -/
theorem finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) {A_coeff : ℕ} (hA : 1 ≤ A_coeff)
    (d R : ℕ) :
    { n : ℕ | n ∈ A k ∧ omegaO n ≤ R ∧
      orderOf (2 : ZMod (oddPart n)) ∣ A_coeff * n ^ d }.Finite := by
  let A' := A_coeff * k.natAbs ^ d
  let Mbound := monomialOrderStepBound k A' d R
  refine (Set.finite_Iic (k.natAbs * Mbound)).subset ?_
  intro n ⟨hn, hω, hord_n⟩
  change n ≤ k.natAbs * Mbound
  have hk_abs_pos : 0 < k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
  have h2_dvd_k : ((2 ^ n.factorization 2 : ℕ) : ℤ) ∣ k :=
    two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)
  have h2_le : 2 ^ n.factorization 2 ≤ k.natAbs :=
    Nat.le_of_dvd hk_abs_pos (Int.natCast_dvd.mp (by simpa using h2_dvd_k))
  have hA'_pos : 1 ≤ A' := Nat.mul_pos hA (pow_pos hk_abs_pos d)
  have hord_odd : orderOf (2 : ZMod (oddPart n)) ∣ A' * (oddPart n) ^ d := by
    have hn_eq : n = 2 ^ n.factorization 2 * oddPart n := (two_pow_mul_oddPart).symm
    have hmul : A_coeff * n ^ d ∣ A' * (oddPart n) ^ d := by
      conv_lhs => rw [hn_eq, mul_pow]
      have hpow_le : (2 ^ n.factorization 2) ^ d ∣ (k.natAbs) ^ d := by
        exact pow_dvd_pow_of_dvd (Int.natCast_dvd.mp (by simpa using h2_dvd_k)) d
      calc A_coeff * ((2 ^ n.factorization 2) ^ d * (oddPart n) ^ d)
          = (A_coeff * (2 ^ n.factorization 2) ^ d) * (oddPart n) ^ d := by ring
        _ ∣ (A_coeff * k.natAbs ^ d) * (oddPart n) ^ d :=
            mul_dvd_mul_right (mul_dvd_mul_left A_coeff hpow_le) _
    exact hord_n.trans hmul
  have ho_pos : 0 < oddPart n := oddPart_pos hn.1
  have hodd_step : ∀ r j C m : ℕ,
      C * m = oddPart n → m.primeFactors.card ≤ r →
      C ≤ monomialOrderStepBound k A' d j →
      oddPart n ≤ monomialOrderStepBound k A' d (j + r) := by
    intro r
    induction r with
    | zero =>
      intro j C m hCm hcard hC
      have hm_dvd_o : m ∣ oddPart n := ⟨C, by rw [← hCm, mul_comm]⟩
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd_o ho_pos
      have hcard0 : m.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hm1 : m = 1 := by
        by_contra hne
        have hgt1 : 1 < m := by omega
        have hp := Nat.minFac_prime hne
        have hmem : m.minFac ∈ m.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, hm_pos.ne'⟩
        rw [hcard0] at hmem
        exact (Finset.notMem_empty _) hmem
      rw [hm1, mul_one] at hCm
      rw [← hCm, add_zero]
      exact hC
    | succ r ih =>
      intro j C m hCm hcard hC
      by_cases hm1 : m = 1
      · rw [hm1, mul_one] at hCm
        rw [← hCm]
        exact hC.trans (monomialOrderStepBound_mono hk0 hk1 hkm1 A' d (Nat.le_add_right j (r + 1)))
      · have hm_dvd_o : m ∣ oddPart n := ⟨C, by rw [← hCm, mul_comm]⟩
        have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd_o ho_pos
        have hm_gt1 : 1 < m := by omega
        have hm_not2 : ¬ 2 ∣ m := fun h2m =>
          not_two_dvd_oddPart hn.1.ne' (h2m.trans hm_dvd_o)
        have hm_oddPart : oddPart m = m := by
          have hf : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hm_not2
          unfold oddPart
          rw [hf, pow_zero, Nat.div_one]
        have hord_m_dvd_o : orderOf (2 : ZMod m) ∣ orderOf (2 : ZMod (oddPart n)) := by
          have : NeZero m := ⟨hm_pos.ne'⟩
          have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
          let φ := ZMod.castHom hm_dvd_o (ZMod m)
          have h1 : (2 : ZMod (oddPart n)) ^ orderOf (2 : ZMod (oddPart n)) = 1 :=
            pow_orderOf_eq_one _
          have h2 : φ ((2 : ZMod (oddPart n)) ^ orderOf (2 : ZMod (oddPart n))) = φ 1 := by
            rw [h1]
          rw [map_pow, map_one, show φ 2 = (2 : ZMod m) from map_ofNat φ 2] at h2
          exact orderOf_dvd_iff_pow_eq_one.mpr h2
        have hord_m : orderOf (2 : ZMod (oddPart m)) ∣ (A' * C ^ d) * (oddPart m) ^ d := by
          rw [hm_oddPart]
          calc orderOf (2 : ZMod m)
              ∣ orderOf (2 : ZMod (oddPart n)) := hord_m_dvd_o
            _ ∣ A' * (oddPart n) ^ d := hord_odd
            _ = (A' * C ^ d) * m ^ d := by rw [← hCm, mul_pow]; ring
        have hAC_pos : 1 ≤ A' * C ^ d := by
          have hC_pos : 0 < C := by
            by_contra h0
            have hC0 : C = 0 := by omega
            rw [hC0, zero_mul] at hCm
            exact ho_pos.ne' hCm.symm
          exact Nat.mul_pos hA'_pos (pow_pos hC_pos d)
        have hp_dvd_pow := oddPart_minFac_dvd_of_orderOf_two_dvd_mul_pow hm_pos
          (by rwa [hm_oddPart]) hAC_pos hord_m
        rw [hm_oddPart] at hp_dvd_pow
        let p := m.minFac
        let e := m.factorization p
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpm : p ∣ m := Nat.minFac_dvd m
        have hp2 : p ≠ 2 := fun h => hm_not2 (h ▸ hpm)
        have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hm_pos.ne' hpm
        have hpe_m : p ^ e ∣ m := Nat.ordProj_dvd m p
        have hpe_n : p ^ e ∣ n :=
          hpe_m.trans (hm_dvd_o.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)))
        have hpe_k : ((p ^ e : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 :=
          odd_prime_pow_dvd_k_pow_pred_sub_one hn hp hp2 hpe_n
        have hpe_le_k : p ^ e ≤ (k ^ (p - 1) - 1).natAbs :=
          Nat.le_of_dvd (pow_sub_one_natAbs_pos hk0 hk1 hkm1 (by have := hp.two_le; omega))
            (Int.natCast_dvd.mp (by simpa using hpe_k))
        let Mj := monomialOrderStepBound k A' d j
        let P := 2 ^ (A' * Mj ^ d)
        have hp_le_P : p ≤ P := by
          have h2AC_pos : 0 < 2 ^ (A' * C ^ d) - 1 := by
            have : 2 ≤ 2 ^ (A' * C ^ d) := Nat.le_self_pow (Nat.ne_of_gt hAC_pos) 2
            omega
          have hp_le1 : p ≤ 2 ^ (A' * C ^ d) - 1 := Nat.le_of_dvd h2AC_pos hp_dvd_pow
          have hAC_le : A' * C ^ d ≤ A' * Mj ^ d :=
            Nat.mul_le_mul_left A' (Nat.pow_le_pow_left hC d)
          have hpow_le : 2 ^ (A' * C ^ d) ≤ P := Nat.pow_le_pow_right (by decide) hAC_le
          omega
        have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        have hp_mem_Icc : p ∈ Finset.Icc 3 P := Finset.mem_Icc.mpr ⟨hp3, hp_le_P⟩
        have hprod_pos : 0 < ∏ q ∈ Finset.Icc 3 P, (k ^ (q - 1) - 1).natAbs :=
          Finset.prod_pos fun q hq =>
            pow_sub_one_natAbs_pos hk0 hk1 hkm1 (by have := (Finset.mem_Icc.mp hq).1; omega)
        have hpe_le_prod : p ^ e ≤ ∏ q ∈ Finset.Icc 3 P, (k ^ (q - 1) - 1).natAbs :=
          hpe_le_k.trans (Nat.le_of_dvd hprod_pos (Finset.dvd_prod_of_mem _ hp_mem_Icc))
        let C' := C * p ^ e
        let m' := m / p ^ e
        have hC'm' : C' * m' = oddPart n := by
          calc C' * m' = C * (p ^ e * (m / p ^ e)) := by ring
            _ = C * m := by rw [Nat.mul_div_cancel' hpe_m]
            _ = oddPart n := hCm
        have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm_pos hpe_m) (pow_pos hp.pos e)
        have hm'_not_p : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp hm_pos.ne'
        have hm'_sub : m'.primeFactors ⊆ m.primeFactors.erase p := by
          intro q hq
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hqm' := Nat.dvd_of_mem_primeFactors hq
          have hqm : q ∣ m := hqm'.trans (Nat.div_dvd_of_dvd hpe_m)
          refine Finset.mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr ⟨hq_pr, hqm, hm_pos.ne'⟩⟩
          rintro rfl
          exact hm'_not_p hqm'
        have hm'_card : m'.primeFactors.card ≤ r := by
          have hp_mem_pf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm_pos.ne'⟩
          have h1 : m'.primeFactors.card ≤ (m.primeFactors.erase p).card := Finset.card_le_card hm'_sub
          rw [Finset.card_erase_of_mem hp_mem_pf] at h1
          omega
        have hC'_le : C' ≤ monomialOrderStepBound k A' d (j + 1) := by
          dsimp [monomialOrderStepBound, C', Mj, P]
          exact Nat.mul_le_mul hC hpe_le_prod
        have hrec := ih (j + 1) C' m' hC'm' hm'_card hC'_le
        simpa [Nat.add_assoc, Nat.add_comm 1 r] using hrec
  have hodd_card : (oddPart n).primeFactors.card ≤ R := by
    have hpf_eq : (oddPart n).primeFactors = oddPrimeSupport n := by
      ext p
      rw [mem_oddPrimeSupport, Nat.mem_primeFactors, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpo, _⟩
        exact ⟨⟨hp, hpo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)), hn.1.ne'⟩,
          fun h => not_two_dvd_oddPart hn.1.ne' (h ▸ hpo)⟩
      · rintro ⟨⟨hp, hpn, _⟩, hp2⟩
        have hcop2p : Nat.Coprime (2 ^ n.factorization 2) p :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
            hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left _
        have hpo : p ∣ oddPart n :=
          hcop2p.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hpn)
        exact ⟨hp, hpo, ho_pos.ne'⟩
    rw [hpf_eq]
    exact hω
  have ho_le : oddPart n ≤ Mbound := by
    simpa [Mbound] using hodd_step R 0 1 (oddPart n) (one_mul _) hodd_card (le_refl 1)
  rw [← two_pow_mul_oddPart (n := n)]
  exact Nat.mul_le_mul h2_le ho_le

end ProofGen.Erdos479
