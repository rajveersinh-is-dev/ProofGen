module

public import ProofGen.Erdos479.Phase75Delta
public import ProofGen.Erdos479.Phase82MoreK

/-!
# Erdős Problem 479: Phase 137 — general classification of `HrAll k`

`HrAll k` (Phase 75: for every odd prime `q` there is an odd prime `r₀`
with `¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)`) is classified here once and
for all, replacing per-`k` checks at the characterization level:

- (A) `not_hrAll_of_exists_dvd_all`: one odd prime `q` dividing every
  odd-prime valuation blocks `HrAll`.
- (B) `not_hrAll_iff`: failure reduces to the finitely many odd primes
  `r ∣ k.natAbs` (for `r ∤ k.natAbs` the valuation is `0`, hit by every
  `q`). This form is valid for *all* `k`, including `k = 0` (where
  `padicValRat r 0 = 0`, and every `r` divides `0.natAbs = 0`) and `k`
  with no odd prime divisors such as `±1, ±2 ^ a` (where the
  right-hand side is vacuously true for `q = 3`, and indeed `HrAll`
  fails because every odd-prime valuation is `0`).
- (C) `not_hrAll_iff_exists_dvd_valGcd`: with `valGcd k` the gcd of the
  valuations at the odd prime divisors of `k` (`0` if there are none),
  `¬ HrAll k ↔ ∃` odd prime `q`, `q ∣ valGcd k`; equivalently
  `hrAll_iff_forall_not_dvd_valGcd` and
  `hrAll_iff_nonempty_and_forall_not_dvd_valGcd`. The gcd form is
  unconditional (no nonempty hypothesis needed): on the empty case
  both sides are true, since `valGcd k = 0` is divisible by `3` and
  every valuation of such a `k` is `0`.
- (D) `hrAll_of_valGcd_eq_pow_two`: if `valGcd k = 2 ^ e` then `HrAll k`.
  This is strictly more general than Phase 82's `HrAll_of_val_mem`
  (some valuation in `{1, 2}`): valuations `4` and `6` at distinct odd
  prime divisors would give gcd `2` and hence `HrAll`, with no
  valuation in `{1, 2}` present. The parametric val-`1`/`2` family is
  already covered by `HrAll_of_val_mem`/`HrAll_of_HrOne`, so it is not
  reproved here.
- (E) Instances: `¬ HrAll` at `108, 216, 250, -54` via the generic
  helper `not_hrAll_of_natAbs_eq_two_pow_mul_prime_pow`. Deviation
  from the brief: `162 = 2 · 3 ^ 4` has `HrAll` *true* (its only odd
  prime divisor `3` has valuation `4 = 2 ^ 2`, so no odd prime blocks
  it), so `hrAll_162` is proved instead of the false negation; it is
  the showcase instance of (D) beyond `val_mem` (no valuation of `162`
  at any odd prime lies in `{1, 2}`: `v₃ = 4`, all others `0`).

Conditional only in the surrounding program; Erdős 479 remains open.
No infinitude is claimed here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Step A: valuations of integers, and the one-blocking-prime form -/

/-- The odd prime divisors of `k` (prime factors of `k.natAbs` other
than `2`). Empty iff `k.natAbs` is a power of `2` or `1`, or `k = 0`. -/
def oddPrimeDivisors (k : ℤ) : Finset ℕ :=
  k.natAbs.primeFactors.filter (· ≠ 2)

/-- The `r`-adic valuation of `k` as a natural number (the
multiplicity of `r` in `k.natAbs`, junk `0` at `k = 0`, matching
`padicValRat`). -/
noncomputable def valAt (k : ℤ) (r : ℕ) : ℕ := multiplicity r k.natAbs

/-- The gcd of the `r`-adic valuations of `k` over the odd prime
divisors `r` of `k`; `0` when there are no odd prime divisors
(`Finset.gcd` of the empty finset). -/
noncomputable def valGcd (k : ℤ) : ℕ := (oddPrimeDivisors k).gcd (fun r => valAt k r)

/-- `padicValRat r (k : ℚ)` is the cast of the natural valuation:
`padicValRat.of_int` identifies it with `padicValInt r k`, whose
definition is `multiplicity r k.natAbs`. -/
theorem padicValRat_int_eq_natCast_valAt {k : ℤ} {r : ℕ} :
    padicValRat r (k : ℚ) = (valAt k r : ℤ) := by
  rw [padicValRat.of_int]
  rfl

/-- If the prime `r` does not divide `k.natAbs`, its valuation of `k`
is `0` (hence divisible by every `q`). The hypothesis is impossible
at `k = 0` (every `r` divides `0`), where the conclusion also holds
since `padicValRat r 0 = 0`. -/
theorem padicValRat_int_eq_zero_of_not_dvd {k : ℤ} {r : ℕ}
    (h : ¬ r ∣ k.natAbs) :
    padicValRat r (k : ℚ) = 0 := by
  rw [padicValRat_int_eq_natCast_valAt]
  simp only [valAt, multiplicity_eq_zero_of_not_dvd h, Nat.cast_zero]

/-- **(A) One blocking prime.** If some odd prime `q` divides the
`r`-adic valuation of `k` for *every* odd prime `r`, then `HrAll k`
fails: the `r₀` demanded by `HrAll` at this `q` cannot exist. -/
theorem not_hrAll_of_exists_dvd_all {k : ℤ}
    (h : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → (q : ℤ) ∣ padicValRat r (k : ℚ)) :
    ¬ HrAll k := by
  intro hall
  obtain ⟨q, hq, hq2, hqdvd⟩ := h
  obtain ⟨r₀, hr₀, hr₀2, hndvd⟩ := hall q hq hq2
  exact hndvd (hqdvd r₀ hr₀ hr₀2)

/-! ## Step B: failure only sees the prime divisors of `k` -/

/-- **(B) Finite-support characterization of `¬ HrAll k`.** Failure is
witnessed by an odd prime `q` dividing the valuations at the odd
prime divisors of `k` only: primes `r ∤ k.natAbs` have valuation `0`.
Valid for all `k` (see module docstring for `k = 0` and the
no-odd-prime-divisor cases, where the right side is vacuous/zero). -/
theorem not_hrAll_iff {k : ℤ} :
    ¬ HrAll k ↔ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k.natAbs →
        (q : ℤ) ∣ padicValRat r (k : ℚ) := by
  constructor
  · intro h
    unfold HrAll at h
    push Not at h
    obtain ⟨q, hq, hq2, hqdvd⟩ := h
    exact ⟨q, hq, hq2, fun r hr hr2 _ => hqdvd r hr hr2⟩
  · rintro ⟨q, hq, hq2, hqdvd⟩
    apply not_hrAll_of_exists_dvd_all
    refine ⟨q, hq, hq2, fun r hr hr2 => ?_⟩
    by_cases hrdvd : r ∣ k.natAbs
    · exact hqdvd r hr hr2 hrdvd
    · rw [padicValRat_int_eq_zero_of_not_dvd hrdvd]
      exact dvd_zero _

/-- Positive form of (B): `HrAll k` iff for every odd prime `q` some
odd prime divisor `r` of `k` has valuation not divisible by `q`
(the witness from the definition must divide `k`, since otherwise
its valuation is `0` and is hit by `q`). -/
theorem hrAll_iff {k : ℤ} :
    HrAll k ↔ ∀ q : ℕ, q.Prime → q ≠ 2 →
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ k.natAbs ∧
        ¬ ((q : ℤ) ∣ padicValRat r (k : ℚ)) := by
  constructor
  · intro h q hq hq2
    obtain ⟨r, hr, hr2, hndvd⟩ := h q hq hq2
    refine ⟨r, hr, hr2, ?_, hndvd⟩
    by_contra hndvd2
    apply hndvd
    rw [padicValRat_int_eq_zero_of_not_dvd hndvd2]
    exact dvd_zero _
  · intro h
    by_contra hnot
    rw [not_hrAll_iff] at hnot
    obtain ⟨q, hq, hq2, hqdvd⟩ := hnot
    obtain ⟨r, hr, hr2, hrdvd, hndvd⟩ := h q hq hq2
    exact hndvd (hqdvd r hr hr2 hrdvd)

/-! ## Step C: the gcd form -/

/-- Membership in `oddPrimeDivisors`, for `k ≠ 0` (the `n ≠ 0` clause
of `Nat.mem_primeFactors`). -/
theorem mem_oddPrimeDivisors_iff {k : ℤ} {r : ℕ} (hk : k.natAbs ≠ 0) :
    r ∈ oddPrimeDivisors k ↔ r.Prime ∧ r ≠ 2 ∧ r ∣ k.natAbs := by
  simp only [oddPrimeDivisors, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    exact ⟨h1, h4, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h3, hk⟩, h2⟩

/-- **(C) Gcd characterization of `¬ HrAll k`, unconditional.** An odd
prime blocks `HrAll k` iff it divides `valGcd k`, the gcd of the
valuations at the odd prime divisors. Empty-divisor case included:
then `valGcd k = 0`, divisible by `3`, and `HrAll k` indeed fails. -/
theorem not_hrAll_iff_exists_dvd_valGcd {k : ℤ} :
    ¬ HrAll k ↔ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ valGcd k := by
  constructor
  · intro h
    rw [not_hrAll_iff] at h
    obtain ⟨q, hq, hq2, hqdvd⟩ := h
    refine ⟨q, hq, hq2, ?_⟩
    apply Finset.dvd_gcd
    intro r hr
    obtain ⟨hrmem, hr2⟩ := Finset.mem_filter.mp hr
    obtain ⟨hprime, hrdvd, -⟩ := Nat.mem_primeFactors.mp hrmem
    have hcast := hqdvd r hprime hr2 hrdvd
    rw [padicValRat_int_eq_natCast_valAt] at hcast
    exact Int.natCast_dvd_natCast.mp hcast
  · rintro ⟨q, hq, hq2, hqg⟩
    rw [not_hrAll_iff]
    refine ⟨q, hq, hq2, fun r hr hr2 hrdvd => ?_⟩
    by_cases hk0 : k.natAbs = 0
    · have hk : k = 0 := Int.natAbs_eq_zero.mp hk0
      subst hk
      simp
    · have hmem : r ∈ oddPrimeDivisors k :=
        (mem_oddPrimeDivisors_iff hk0).mpr ⟨hr, hr2, hrdvd⟩
      have hdvdm := dvd_trans hqg (Finset.gcd_dvd hmem)
      rw [padicValRat_int_eq_natCast_valAt]
      exact_mod_cast hdvdm

/-- Positive gcd characterization: `HrAll k` iff no odd prime divides
`valGcd k`. -/
theorem hrAll_iff_forall_not_dvd_valGcd {k : ℤ} :
    HrAll k ↔ ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ valGcd k := by
  constructor
  · intro h q hq hq2 hqdvd
    exact (not_hrAll_iff_exists_dvd_valGcd.mpr ⟨q, hq, hq2, hqdvd⟩) h
  · intro h
    by_contra hnot
    rw [not_hrAll_iff_exists_dvd_valGcd] at hnot
    obtain ⟨q, hq, hq2, hqdvd⟩ := hnot
    exact h q hq hq2 hqdvd

/-- `HrAll k` iff odd prime divisors exist and no odd prime divides
`valGcd k` (the existence clause is logically redundant on the empty
case, where `valGcd k = 0`, but kept for readability). -/
theorem hrAll_iff_nonempty_and_forall_not_dvd_valGcd {k : ℤ} :
    HrAll k ↔ (oddPrimeDivisors k).Nonempty ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ valGcd k := by
  rw [hrAll_iff_forall_not_dvd_valGcd]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hg0 : valGcd k = 0 := by simp [valGcd, hne]
    exact h 3 (by norm_num) (by norm_num) (by rw [hg0]; exact dvd_zero 3)
  · rintro ⟨-, h⟩
    exact h

/-! ## Step D: gcd a power of two suffices -/

/-- **(D) Gcd a power of two gives `HrAll`.** Strictly more general
than `HrAll_of_val_mem`: e.g. valuations `4` and `6` (gcd `2`) give
`HrAll` with no valuation in `{1, 2}`, since only the gcd matters. -/
theorem hrAll_of_valGcd_eq_pow_two {k : ℤ} {e : ℕ}
    (hg : valGcd k = 2 ^ e) : HrAll k := by
  rw [hrAll_iff_forall_not_dvd_valGcd]
  intro q hq hq2 hqdvd
  rw [hg] at hqdvd
  have hq2dvd : q ∣ 2 := hq.dvd_of_dvd_pow hqdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hq2dvd with h | h
  · have hqge := hq.two_le
    omega
  · exact hq2 h

/-! ## Step E: instances -/

/-- Generic single-odd-prime-power blocking criterion: if
`k.natAbs = 2 ^ a * p ^ e` with `p` an odd prime, `e ≠ 0`, and an odd
prime `q ∣ e`, then `¬ HrAll k` (the only odd prime divisor of `k` is
`p`, with valuation `e`, hit by `q`; all other valuations are `0`). -/
theorem not_hrAll_of_natAbs_eq_two_pow_mul_prime_pow {k : ℤ} {p q a e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hk : k.natAbs = 2 ^ a * p ^ e) (_he : e ≠ 0) (hqe : q ∣ e) :
    ¬ HrAll k := by
  rw [not_hrAll_iff]
  refine ⟨q, hq, hq2, ?_⟩
  intro r hr hr2 hrdvd
  rw [hk] at hrdvd
  rcases (hr.dvd_mul).mp hrdvd with h1 | h1
  · exfalso
    have hr2dvd : r ∣ 2 := hr.dvd_of_dvd_pow h1
    rcases (Nat.dvd_prime Nat.prime_two).mp hr2dvd with h | h
    · have hrge := hr.two_le
      omega
    · exact hr2 h
  · have hrpdvd : r ∣ p := hr.dvd_of_dvd_pow h1
    have hrpeq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrpdvd
    rw [hrpeq]
    have : Fact p.Prime := ⟨hp⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval : padicValRat p (k : ℚ) = (e : ℤ) := by
      rw [padicValRat_int_eq_natCast_valAt]
      simp only [valAt, hk]
      rw [multiplicity_mul_pow_right a e hp2]
    rw [hval]
    exact_mod_cast hqe

/-- `¬ HrAll 108`: `108 = 2 ^ 2 · 3 ^ 3`, blocking prime `q = 3`. -/
theorem not_hrAll_108 : ¬ HrAll (108 : ℤ) :=
  not_hrAll_of_natAbs_eq_two_pow_mul_prime_pow (p := 3) (q := 3) (a := 2) (e := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `¬ HrAll 216`: `216 = 2 ^ 3 · 3 ^ 3`, blocking prime `q = 3`. -/
theorem not_hrAll_216 : ¬ HrAll (216 : ℤ) :=
  not_hrAll_of_natAbs_eq_two_pow_mul_prime_pow (p := 3) (q := 3) (a := 3) (e := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `¬ HrAll 250`: `250 = 2 · 5 ^ 3`, blocking prime `q = 3 ∣ 3`
(the valuation at the unique odd prime divisor `5` is `3`). -/
theorem not_hrAll_250 : ¬ HrAll (250 : ℤ) :=
  not_hrAll_of_natAbs_eq_two_pow_mul_prime_pow (p := 5) (q := 3) (a := 1) (e := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `¬ HrAll (-54)`: `-54`, `natAbs = 2 · 3 ^ 3`, blocking prime `q = 3`. -/
theorem not_hrAll_neg_54 : ¬ HrAll (-54 : ℤ) :=
  not_hrAll_of_natAbs_eq_two_pow_mul_prime_pow (p := 3) (q := 3) (a := 1) (e := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `HrAll 162` (true, despite `162 = 2 · 3 ^ 4` having exponent
`4 ≥ 3`): the unique odd prime divisor `3` has valuation `4`, and no
odd prime divides `4`, so `r₀ = 3` witnesses `HrAll` at every odd
prime `q`. This is the gcd-form phenomenon (`valGcd 162 = 4 = 2 ^ 2`)
beyond `HrAll_of_val_mem`, whose hypothesis no valuation of `162`
satisfies. -/
theorem hrAll_162 : HrAll (162 : ℤ) := by
  intro q hq hq2
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hval : padicValRat 3 ((162 : ℤ) : ℚ) = 4 := by
    rw [show ((162 : ℤ) : ℚ) = 2 * 3 ^ 4 by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow,
      padicValRat_three_two, padicValRat_three_three]
    norm_num
  rw [hval]
  intro hdvd
  have hq4 : q ∣ 4 := by exact_mod_cast hdvd
  have hq2dvd : q ∣ 2 :=
    hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by norm_num [hq4])
  rcases (Nat.dvd_prime Nat.prime_two).mp hq2dvd with h | h
  · have hqge := hq.two_le
    omega
  · exact hq2 h

/-! ## Edge cases: no odd prime divisors, and `k = 0` -/

/-- If `k.natAbs` is a power of two (including `1`), every odd-prime
valuation of `k` is `0`, so `HrAll k` fails (blocked by `q = 3`). -/
theorem not_hrAll_of_natAbs_eq_two_pow {k : ℤ} {a : ℕ}
    (hk : k.natAbs = 2 ^ a) : ¬ HrAll k := by
  rw [not_hrAll_iff]
  refine ⟨3, by norm_num, by norm_num, fun r hr hr2 hrdvd => ?_⟩
  exfalso
  rw [hk] at hrdvd
  have h2 : r ∣ 2 := hr.dvd_of_dvd_pow hrdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
  · have hrge := hr.two_le
    omega
  · exact hr2 h

/-- `¬ HrAll 1`: no odd prime divisors. -/
theorem not_hrAll_one : ¬ HrAll (1 : ℤ) :=
  not_hrAll_of_natAbs_eq_two_pow (a := 0) (by norm_num)

/-- `¬ HrAll (-1)`: no odd prime divisors. -/
theorem not_hrAll_neg_one : ¬ HrAll (-1 : ℤ) :=
  not_hrAll_of_natAbs_eq_two_pow (a := 0) (by norm_num)

/-- `¬ HrAll 0`: every valuation is the junk value `0`
(`padicValRat r 0 = 0`), hit by `q = 3`. In (B) this is the case
where every `r` divides `0.natAbs`, with `valGcd 0 = 0`. -/
theorem not_hrAll_zero : ¬ HrAll (0 : ℤ) := by
  apply not_hrAll_of_exists_dvd_all
  exact ⟨3, by norm_num, by norm_num, fun r _ _ => by simp⟩

end ProofGen.Erdos479
