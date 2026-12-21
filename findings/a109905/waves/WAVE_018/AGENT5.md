Blueprint (Mathlib v4.36.0, no `sorry`, no `native_decide`; project lemmas used by name, not machine-checked in this session):

```lean
import ProofGen.Erdos479.Defs
open Nat

/-- A109905: the survival factor is even exactly when `4 ∣ n`. -/
theorem surv_even_iff_four_dvd {n : ℕ} (hn : 0 < n) :
    Even (survFactor n) ↔ 4 ∣ n := by
  -- survFactor n = ∏ p ∈ n.primeFactors, p ^ (e p - 1) * (p - 2);
  -- every odd prime contributes an odd factor, so parity is the 2-adic part.
  have hodd : ∀ p ∈ n.primeFactors, p ≠ 2 →
      Odd (p ^ (n.factorization p - 1) * (p - 2)) := by
    intro p hp hp2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    obtain ⟨k, rfl⟩ := hpo
    exact (Odd.pow ⟨k, rfl⟩ _).mul ⟨k - 1, by omega⟩
  have hpar : Even (survFactor n) ↔ 2 ≤ n.factorization 2 := by
    rw [survFactor_eq_prod hn, Finset.even_prod]
    constructor
    · rintro ⟨p, hp, hpe⟩
      by_contra hlt
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact hpe.ne_of_odd (odd_two_pow_sub hlt)   -- 2^(e-2) is odd if e < 2
      exact hpe.ne_of_odd (hodd p hp hp2)
    · intro h2
      have h1 : 1 ≤ n.factorization 2 := by omega
      refine ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.ne').mpr h1,
        hn.ne'⟩, ?_⟩
      exact even_two_pow_sub h2                     -- 2^(e-2) is even if 2 ≤ e
  rw [hpar, ← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn.ne']
  norm_num
```

```lean
/-- A109905: `a n = 0` forces at least five survival classes outside the four exceptions. -/
theorem a_zero_imp_card_surv_ge_five_of_eq {n N : ℕ}
    (hN : survFactor n = N) (hn : 0 < n) (ha : a n = 0)
    (hne : n ∉ ({1, 6, 30, 54} : Finset ℕ)) :
    5 ≤ (N - 1 + if 4 ∣ n then 1 else 0) / 2 := by
  have h10 : 10 ≤ N := by
    by_contra hlt
    exact no_zero_with_survFactor_le_nine hn ha hne (by omega)
  by_cases h4 : 4 ∣ n
  · simp only [h4, if_true]
    rw [Nat.sub_add_cancel (by omega)]
    omega
  · have hodd : Odd N := by
      rw [Nat.odd_iff_not_even, ← hN, surv_even_iff_four_dvd hn]
      exact h4
    simp only [h4, if_false, Nat.add_zero]
    obtain ⟨k, hk⟩ := hodd
    omega
```

```lean
/-- Strengthened horn-one bound: both primorials divide their moduli. -/
theorem primorial_horn_one_bis {N : ℕ} (hN : 0 < N)
    {Q_in Q_ram : Finset ℕ}
    (hin : Q_in ⊆ N.primeFactors)
    (hram : Q_ram ⊆ (N ^ 2 + 4).primeFactors) :
    (∏ p ∈ Q_in, p) * (∏ q ∈ Q_ram, q) ≤ N * (N ^ 2 + 4) := by
  have h1 : (∏ p ∈ Q_in, p) ∣ N :=
    (Finset.prod_dvd_prod_of_subset hin id).trans (Nat.prod_primeFactors_dvd N)
  have h2 : (∏ q ∈ Q_ram, q) ∣ N ^ 2 + 4 :=
    (Finset.prod_dvd_prod_of_subset hram id).trans (Nat.prod_primeFactors_dvd _)
  exact Nat.mul_le_mul (Nat.le_of_dvd hN h1) (Nat.le_of_dvd (by positivity) h2)
```

```lean
/-- Odd `j < m` are exactly those with `m^2 + 1 - j^2` odd. -/
theorem even_n_two_adic_count {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    ((Finset.range m).filter (fun j => Odd (m ^ 2 + 1 - j ^ 2))).card
      = (m - 1) / 2 := by
  have hmeven : Even (m ^ 2 + 1) := by
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨2 * k ^ 2 + 2 * k + 1, by ring⟩
  have hfilter : (Finset.range m).filter (fun j => Odd (m ^ 2 + 1 - j ^ 2))
      = (Finset.range m).filter Odd := by
    refine Finset.filter_congr fun j hj => ?_
    have hle : j ^ 2 ≤ m ^ 2 + 1 := by
      have := Finset.mem_range.mp hj
      nlinarith
    have hsub : Odd (m ^ 2 + 1 - j ^ 2) ↔ Odd (j ^ 2) := by
      obtain ⟨c, rfl⟩ := hmeven
      constructor <;> intro h <;> obtain ⟨d, hd⟩ := h <;> exact ⟨_, by omega⟩
    rw [hsub, Nat.odd_iff, Nat.odd_iff, Nat.pow_mod]
    have := Nat.mod_lt j (by norm_num : 0 < 2)
    omega
  rw [hfilter]
  refine Finset.card_bij (fun j _ => (j - 1) / 2) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjlt, hjo⟩ := Finset.mem_filter.mp hj
    obtain ⟨k, rfl⟩ := hjo
    rw [Finset.mem_range] at hjlt ⊢
    omega
  · intro b hb
    rw [Finset.mem_range] at hb
    refine ⟨2 * b + 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro j hj j' hj' heq
    obtain ⟨_, hjo⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hjo'⟩ := Finset.mem_filter.mp hj'
    obtain ⟨k, rfl⟩ := hjo
    obtain ⟨k', rfl⟩ := hjo'
    simp only at heq
    omega
```

Summary:
1. Evenness of `survFactor` reduces to the 2-adic exponent, giving `Even ↔ 4 ∣ n`.
2. With `survFactor n ≥ 10`, both `4 ∣ n` (`N/2 ≥ 5`) and `4 ∤ n` (odd `N ≥ 11`) close by `omega`.
3. Subset primorials divide their moduli; multiplication and `Nat.le_of_dvd` finish; the odd-`j` filter is counted by the bijection `j ↦ (j-1)/2`.