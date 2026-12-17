module

public import ProofGen.Erdos479.Phase137HrAllClass

/-!
# Erdős Problem 479: Phase 183 — exact `HrAll ↔ valGcd = 2 ^ e`

Wall-1 structural lead L02. Phase 137 proved the two directions of the
`HrAll` classification separately:

- `not_hrAll_iff_exists_dvd_valGcd` (failure iff an odd prime divides
  `valGcd k`),
- `hrAll_of_valGcd_eq_pow_two` (a power-of-two `valGcd` suffices).

Here they are combined into the exact characterization
`HrAll k ↔ ∃ e, valGcd k = 2 ^ e`: the odd-prime divisors of `valGcd k`
are precisely the obstructions, so `HrAll k` holds iff `valGcd k` has no
odd prime factor, i.e. is a power of two (Mathlib's
`Nat.eq_two_pow_or_exists_odd_prime_and_dvd`).

The statement is unconditional and valid for every `k : ℤ`, including
`k = 0` and `k` with no odd prime divisors: then `valGcd k = 0` is not a
power of two and `HrAll k` fails (Phase 137's `not_hrAll_zero` and
`not_hrAll_of_natAbs_eq_two_pow`).

Conditional only in the surrounding program; Erdős 479 remains open.
No infinitude is claimed here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **(L02) Exact classification.** `HrAll k` holds iff the gcd of the
odd-prime valuations of `k` is a power of two. Forward direction: if
`valGcd k` had an odd prime divisor `p`, then `p` would block `HrAll k`
by `not_hrAll_iff_exists_dvd_valGcd`. Converse:
`hrAll_of_valGcd_eq_pow_two`. -/
theorem hrAll_iff_valGcd_eq_pow_two {k : ℤ} :
    HrAll k ↔ ∃ e : ℕ, valGcd k = 2 ^ e := by
  constructor
  · intro h
    have hno : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ valGcd k :=
      (hrAll_iff_forall_not_dvd_valGcd (k := k)).mp h
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (valGcd k) with
      ⟨e, he⟩ | ⟨p, hp, hpdvd, hodd⟩
    · exact ⟨e, he⟩
    · exfalso
      have hp2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨m, hm⟩ := hodd
        omega
      exact hno p hp hp2 hpdvd
  · rintro ⟨e, he⟩
    exact hrAll_of_valGcd_eq_pow_two he

/-- `valGcd 162` is a power of two, from `hrAll_162` via the
classification (its odd prime divisor `3` has valuation `4 = 2 ^ 2`). -/
theorem exists_valGcd_162_eq_pow_two : ∃ e : ℕ, valGcd 162 = 2 ^ e :=
  (hrAll_iff_valGcd_eq_pow_two (k := 162)).mp hrAll_162

/-- `valGcd 108` is not a power of two, from `not_hrAll_108`
(`108 = 2 ^ 2 · 3 ^ 3`, odd valuation `3` at `3`). -/
theorem not_exists_valGcd_108_eq_pow_two : ¬ ∃ e : ℕ, valGcd 108 = 2 ^ e :=
  fun h => not_hrAll_108 ((hrAll_iff_valGcd_eq_pow_two (k := 108)).mpr h)

/-- The prime divisors of `162 = 2 · 3 ^ 4`. -/
theorem primeFactors_162 : (162 : ℕ).primeFactors = {2, 3} := by
  ext r
  rw [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, hrdvd, -⟩
    rw [show (162 : ℕ) = 2 * 3 ^ 4 by norm_num] at hrdvd
    rcases hr.dvd_mul.mp hrdvd with h2 | h3
    · left
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
      · have hrge := hr.two_le
        omega
      · exact h
    · right
      exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h3)
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- The odd prime divisors of `162 = 2 · 3 ^ 4` are just `{3}`. -/
theorem oddPrimeDivisors_162 : oddPrimeDivisors 162 = {3} := by
  simp only [oddPrimeDivisors]
  rw [show (162 : ℤ).natAbs = 162 by norm_num, primeFactors_162]
  decide

/-- The `3`-adic valuation of `162 = 2 · 3 ^ 4` is `4`. -/
theorem valAt_162_three : valAt 162 3 = 4 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [valAt]
  rw [show (162 : ℤ).natAbs = 162 by norm_num,
    show (162 : ℕ) = 2 ^ 1 * 3 ^ 4 by norm_num]
  exact multiplicity_mul_pow_right 1 4 (by norm_num)

/-- `valGcd 162 = 4`: the unique odd prime divisor `3` has valuation
`4 = 2 ^ 2`, so the classification exhibits `e = 2`. -/
theorem valGcd_162 : valGcd 162 = 4 := by
  rw [valGcd, oddPrimeDivisors_162, Finset.gcd_singleton, valAt_162_three]
  simp

/-- The odd prime divisors of `108 = 2 ^ 2 · 3 ^ 3` are just `{3}`. -/
theorem oddPrimeDivisors_108 : oddPrimeDivisors 108 = {3} := by
  have hpf : (108 : ℕ).primeFactors = {2, 3} := by
    ext r
    rw [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hrdvd, -⟩
      rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num] at hrdvd
      rcases hr.dvd_mul.mp hrdvd with h2 | h3
      · left
        rcases (Nat.dvd_prime Nat.prime_two).mp (hr.dvd_of_dvd_pow h2) with h | h
        · have hrge := hr.two_le
          omega
        · exact h
      · right
        exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h3)
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num, by norm_num⟩
  simp only [oddPrimeDivisors]
  rw [show (108 : ℤ).natAbs = 108 by norm_num, hpf]
  decide

/-- The `3`-adic valuation of `108 = 2 ^ 2 · 3 ^ 3` is `3`. -/
theorem valAt_108_three : valAt 108 3 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [valAt]
  rw [show (108 : ℤ).natAbs = 108 by norm_num,
    show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num]
  exact multiplicity_mul_pow_right 2 3 (by norm_num)

/-- `valGcd 108 = 3`, not a power of two, matching `¬ HrAll 108`. -/
theorem valGcd_108 : valGcd 108 = 3 := by
  rw [valGcd, oddPrimeDivisors_108, Finset.gcd_singleton, valAt_108_three]
  simp

end ProofGen.Erdos479
