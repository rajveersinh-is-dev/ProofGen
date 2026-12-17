module

public import ProofGen.Erdos479.Phase66OddEval

/-!
# Erdős Problem 479: Phase 67 — Odd Evaluation over ℚ

Power/dependence criteria for `a₁ = 4^(l/m)`, `a₂ = k^(l/n)` in
`ℚ` via `padicValRat` (odd prime `q`): `4^e` is a `q`-th power
iff `q ∣ e`; `k^e` is a `q`-th power iff `q ∣ e`, given an odd
prime `r₀ ∣ k` with `q ∤ v_{r₀}(k)`; and dependence
`k^(l/n) = c^q·(4^(l/m))^i` forces `q ∣ l/n` (via `r₀`), while
`4^(l/m) = c^q·(k^(l/n))^i` forces `q ∣ l/m ∨ q ∣ l/n`.
(Phase 43 §3.3 computation, formalized.)
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- `v₂(4) = 2`. -/
theorem padicValRat_two_four : padicValRat 2 (4 : ℚ) = 2 := by
  have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have h := padicValRat.self (p := 2) (by norm_num : 1 < 2)
    norm_num at h
    exact h
  rw [h4, padicValRat.pow, h2]
  norm_num

/-- `v_r(4) = 0` for odd primes `r`. -/
theorem padicValRat_four_eq_zero {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    padicValRat r (4 : ℚ) = 0 := by
  have hnum4 : (4 : ℚ).num.natAbs = 4 := by norm_num
  have hden4 : (4 : ℚ).den = 1 := by norm_num
  rw [padicValRat_eq_factorization_sub hr, hnum4, hden4]
  simp only [Nat.factorization_one, Finsupp.zero_apply, Nat.cast_zero, sub_zero]
  rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.Prime.factorization (by norm_num : Nat.Prime 2), Finsupp.single_apply,
    if_neg (fun h => hr2 h.symm), smul_eq_mul, mul_zero]
  rfl

/-- `4^e` is a `q`-th power in `ℚ` (odd prime `q`) iff `q ∣ e`. -/
theorem exists_pow_four_pow_iff {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) {e : ℕ} :
    (∃ x : ℚ, x ^ q = (4 : ℚ) ^ e) ↔ q ∣ e := by
  constructor
  · rintro ⟨x, hx⟩
    have h2 := (exists_pow_rat_iff_forall_dvd hq hqodd
      (show (4 : ℚ) ^ e ≠ 0 by positivity)).mp ⟨x, hx⟩ 2 (by norm_num)
    rw [padicValRat.pow, padicValRat_two_four] at h2
    -- `(q:ℤ) ∣ e * 2` → `q ∣ e` (q odd prime)
    have h2' : q ∣ e * 2 := by
      have h3 : (q : ℤ) ∣ ((e * 2 : ℕ) : ℤ) := by
        push_cast
        push_cast at h2
        exact h2
      exact Int.natCast_dvd_natCast.mp h3
    rcases (Nat.Prime.dvd_mul hq).mp h2' with h | h
    · exact h
    · have : q ∣ 2 := h
      have hle := Nat.le_of_dvd (by norm_num) this
      have hq2 : 2 ≤ q := hq.two_le
      omega
  · intro hqe
    obtain ⟨f, hf⟩ := hqe
    refine ⟨(4 : ℚ) ^ f, ?_⟩
    rw [hf, ← pow_mul, mul_comm f q]

/-- `k^e` is a `q`-th power in `ℚ` iff `q ∣ e`, given an odd prime
`r₀` with `q ∤ v_{r₀}(k)`. -/
theorem exists_pow_k_pow_iff {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) {e : ℕ}
    {k : ℤ} (hk : k ≠ 0)
    (hr : ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    (∃ y : ℚ, y ^ q = (k : ℚ) ^ e) ↔ q ∣ e := by
  obtain ⟨r₀, hr₀prime, hr₀2, hr₀ndvd⟩ := hr
  constructor
  · rintro ⟨y, hy⟩
    haveI : Fact r₀.Prime := ⟨hr₀prime⟩
    have h := (exists_pow_rat_iff_forall_dvd hq hqodd
      (show (k : ℚ) ^ e ≠ 0 by
        exact pow_ne_zero e (by exact_mod_cast hk))).mp ⟨y, hy⟩ r₀ hr₀prime
    rw [padicValRat.pow] at h
    -- `(q:ℤ) ∣ e * padicValRat r₀ k`, prime `q`, `q ∤ v_{r₀}(k)` ⟹ `q ∣ e`
    rcases (Prime.dvd_mul (Nat.prime_iff_prime_int.mp hq)).mp h with h1 | h1
    · exact Int.natCast_dvd_natCast.mp h1
    · exact absurd h1 hr₀ndvd
  · intro hqe
    obtain ⟨f, hf⟩ := hqe
    refine ⟨(k : ℚ) ^ f, ?_⟩
    rw [hf, ← pow_mul, mul_comm f q]

/-- Dependence `k^e₂ = c^q·(4^e₁)^i` forces `q ∣ e₂`. -/
theorem dvd_of_depends_k_four {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) {e1 e2 : ℕ}
    {k : ℤ} (hk : k ≠ 0)
    (hr : ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ))
    (hdep : ∃ i : ℕ, i < q ∧ ∃ c : ℚ, (k : ℚ) ^ e2 = c ^ q * ((4 : ℚ) ^ e1) ^ i) :
    q ∣ e2 := by
  obtain ⟨i, -, c, hc⟩ := hdep
  obtain ⟨r₀, hr₀prime, hr₀2, hr₀ndvd⟩ := hr
  haveI : Fact r₀.Prime := ⟨hr₀prime⟩
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow hq.pos.ne', zero_mul] at hc
    exact pow_ne_zero e2 (by exact_mod_cast hk) hc
  have hval : (q : ℤ) ∣ (e2 : ℤ) * padicValRat r₀ (k : ℚ) := by
    have h1 : padicValRat r₀ ((k : ℚ) ^ e2) =
        padicValRat r₀ (c ^ q * ((4 : ℚ) ^ e1) ^ i) := by rw [hc]
    rw [padicValRat.pow, padicValRat.mul (pow_ne_zero q hc0)
      (pow_ne_zero i (by norm_num)), padicValRat.pow, padicValRat.pow, padicValRat.pow,
      padicValRat_four_eq_zero hr₀prime hr₀2] at h1
    simp at h1
    refine ⟨padicValRat r₀ c, ?_⟩
    simp only [padicValRat.of_int] at h1 ⊢
    linear_combination h1
  rcases (Prime.dvd_mul (Nat.prime_iff_prime_int.mp hq)).mp hval with h1 | h1
  · exact Int.natCast_dvd_natCast.mp h1
  · exact absurd h1 hr₀ndvd

/-- Dependence `4^e₁ = c^q·(k^e₂)^i` forces `q ∣ e₁ ∨ q ∣ e₂`. -/
theorem dvd_of_depends_four_k {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) {e1 e2 : ℕ}
    {k : ℤ} (hk : k ≠ 0)
    (hr : ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ))
    (hdep : ∃ i : ℕ, i < q ∧ ∃ c : ℚ, (4 : ℚ) ^ e1 = c ^ q * ((k : ℚ) ^ e2) ^ i) :
    q ∣ e1 ∨ q ∣ e2 := by
  obtain ⟨i, hiq, c, hc⟩ := hdep
  obtain ⟨r₀, hr₀prime, hr₀2, hr₀ndvd⟩ := hr
  haveI : Fact r₀.Prime := ⟨hr₀prime⟩
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow hq.pos.ne', zero_mul] at hc
    exact pow_ne_zero e1 (by norm_num) hc
  have hval : (q : ℤ) ∣ (i : ℤ) * ((e2 : ℤ) * padicValRat r₀ (k : ℚ)) := by
    have h1 : padicValRat r₀ ((4 : ℚ) ^ e1) =
        padicValRat r₀ (c ^ q * ((k : ℚ) ^ e2) ^ i) := by rw [hc]
    rw [padicValRat.pow, padicValRat_four_eq_zero hr₀prime hr₀2,
      padicValRat.mul (pow_ne_zero q hc0) (pow_ne_zero i
        (pow_ne_zero e2 (by exact_mod_cast hk))),
      padicValRat.pow, padicValRat.pow] at h1
    simp at h1
    refine ⟨-padicValRat r₀ c, ?_⟩
    rw [padicValRat.of_int]
    linear_combination -h1
  rcases (Prime.dvd_mul (Nat.prime_iff_prime_int.mp hq)).mp hval with h1 | h1
  · -- `q ∣ i`, so `i = 0` and `4^e₁` is a power.
    have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp h1) hiq
    left
    apply (exists_pow_four_pow_iff hq hqodd).mp
    refine ⟨c, ?_⟩
    rw [hi0] at hc
    simpa using hc.symm
  · rcases (Prime.dvd_mul (Nat.prime_iff_prime_int.mp hq)).mp h1 with h2 | h2
    · right
      exact Int.natCast_dvd_natCast.mp h2
    · exact absurd h2 hr₀ndvd

end ProofGen.Erdos479
