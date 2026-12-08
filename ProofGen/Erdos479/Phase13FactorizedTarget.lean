module

public import ProofGen.Erdos479.Phase12SupplyEquivalence
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Erdős Problem 479: Phase 13 — Factorized Target

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes factorized-target results:

1. `compositeSharp_of_squarefree_carmichael`: if `M` is odd and squarefree and
   `r - 1 ∣ M - 1` for every prime `r ∣ M` (a Korselt/Carmichael condition),
   then `CompositeSharp p M` for every `p`.
2. `carmichael_divisor_mem_A`: consequently, a Carmichael-type divisor `M` of
   `4 ^ p - k` in the discrete-log class `a_p (mod d_p)` yields `2 * p * M ∈ A k`
   for even `k`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **Carmichael implies sharp.** If `M` is odd and squarefree and every prime
`r ∣ M` satisfies `r - 1 ∣ M - 1`, then `CompositeSharp p M` for every `p`.

Proof: `r ^ e ∣ M` with `M` squarefree forces `e = 1`; then
`orderOf (4 : ZMod r) ∣ r - 1 ∣ M - 1 ∣ p * (M - 1)`. -/
theorem compositeSharp_of_squarefree_carmichael {p M : ℕ} (hM_odd : Odd M)
    (hsqf : Squarefree M) (hcarm : ∀ r : ℕ, r.Prime → r ∣ M → r - 1 ∣ M - 1) :
    CompositeSharp p M := by
  intro r e hr he hre_dvd
  have hr_dvd_M : r ∣ M := (dvd_pow_self r (by omega : e ≠ 0)).trans hre_dvd
  have hr_ne2 : r ≠ 2 := by
    intro h2
    rw [h2] at hr_dvd_M
    obtain ⟨t, ht⟩ := hM_odd
    obtain ⟨u, hu⟩ := hr_dvd_M
    omega
  have he1 : e = 1 := by
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · omega
    · by_contra hne
      have he2 : 2 ≤ e := by omega
      have hsq_dvd : r ^ 2 ∣ M := (Nat.pow_dvd_pow r he2).trans hre_dvd
      exact (Nat.squarefree_iff_prime_squarefree.mp hsqf r hr)
        (by simpa [pow_two] using hsq_dvd)
  subst he1
  have : Fact r.Prime := ⟨hr⟩
  have h4ne : (4 : ZMod r) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 4 r).1 (by simpa using hz)
    have hr2dvd : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hh)
    exact hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2dvd)
  have hord : orderOf (4 : ZMod r) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one h4ne
  have hres : orderOf (4 : ZMod r) ∣ p * (M - 1) := by
    rw [mul_comm]
    exact hord.trans ((hcarm r hr hr_dvd_M).trans (dvd_mul_right (M - 1) p))
  rw [pow_one]
  exact hres

/-- **Carmichael divisor in the discrete-log class gives a solution.**
For even `k`, `p > 2` prime, odd squarefree `M > 1` coprime to `p`, if
`M ∣ 4 ^ p - k`, `M ≡ a (mod orderOf (4 : ZMod p))` with `4 ^ a ≡ k`, and
`r - 1 ∣ M - 1` for every prime `r ∣ M`, then `2 * p * M ∈ A k`. -/
theorem carmichael_divisor_mem_A {k : ℤ} {p M a : ℕ} (hk_even : Even k)
    (hp : p.Prime) (hp2 : 2 < p) (hM : 1 < M) (hM_odd : Odd M)
    (hcop : Nat.Coprime p M)
    (hsqf : Squarefree M) (hcarm : ∀ r : ℕ, r.Prime → r ∣ M → r - 1 ∣ M - 1)
    (ha_lt : a < orderOf (4 : ZMod p)) (ha_eq : (4 : ZMod p) ^ a = (k : ZMod p))
    (hMa : M ≡ a [MOD orderOf (4 : ZMod p)])
    (hMdvd : (M : ℤ) ∣ (4 : ℤ) ^ p - k) :
    2 * p * M ∈ A k :=
  composite_spectrum_mem_A hk_even hp hp2 hM hM_odd hcop ha_lt ha_eq hMa hMdvd
    (compositeSharp_of_squarefree_carmichael hM_odd hsqf hcarm)

/-- **The `A(5) → A(125)` transfer.** For every `t ∈ A 5`, `3 * t ∈ A 125`.

This is a new transfer chain assembled from two existing mechanisms:
if `3 ∣ t`, `odd_prime_pow_transfer_mem_A` (LTE route) gives
`3 * t ∈ A (5 ^ 3)`; if `3 ∤ t`, then `t` is odd, so `3 ∣ 2 ^ t - 5`, and the
Fermat-on-base transfer `mem_A_prime_mul_of_prime_dvd_two_pow_sub` gives
`3 * t ∈ A (5 ^ 3)`. -/
theorem three_mul_mem_A_125_of_mem_A_five {t : ℕ} (ht : t ∈ A 5) : 3 * t ∈ A 125 := by
  by_cases h3 : 3 ∣ t
  · have h := odd_prime_pow_transfer_mem_A (c := (5 : ℤ)) (p := 3) (r := 1) (t := t)
      (by norm_num) (by norm_num) h3 ht
    simpa using h
  · have h := mem_A_prime_mul_of_prime_dvd_two_pow_sub (c := (5 : ℤ)) (t := t) (r := 3)
      (by norm_num) h3 ht ?_
    · simpa using h
    · have hodd : Odd t := odd_of_mem_A_of_odd (k := (5 : ℤ)) (by norm_num) ht
      obtain ⟨s, rfl⟩ := hodd
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have h2 : (2 : ZMod 3) ^ (2 * s + 1) = -1 := by
        rw [pow_add, pow_mul]
        have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
        rw [h4, one_pow, one_mul]
        decide
      rw [h2]
      decide

/-- **Conditional `A(125)` infinitude:** `(A 5).Infinite` implies `(A 125).Infinite`
via the transfer `t ↦ 3 * t`. -/
theorem A_125_infinite_of_A_five_infinite (h : (A 5).Infinite) : (A 125).Infinite := by
  have hinj : Set.InjOn (fun t : ℕ => 3 * t) (A 5) :=
    fun x _ y _ hxy => Nat.mul_left_cancel (by norm_num) hxy
  exact (h.image hinj).mono (by
    rintro _ ⟨t, ht, rfl⟩
    exact three_mul_mem_A_125_of_mem_A_five ht)

/-! ## 5. Homogeneity rigidity core -/

/-- **Infinite prime divisors force zero.** If an integer `x` is divisible by every
prime in an infinite set `S`, then `x = 0`.

Proof: for `x ≠ 0` the prime divisors of `x` are contained in the finite set
`x.natAbs.primeFactors`, contradicting infinitude of `S`. -/
theorem eq_zero_of_infinite_prime_dvd {x : ℤ} {S : Set ℕ} (hS : S.Infinite)
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, (p : ℤ) ∣ x) : x = 0 := by
  by_contra hx
  have hxne : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hsub : S ⊆ ↑(x.natAbs.primeFactors) := by
    intro p hp
    obtain ⟨c, hc⟩ := hdvd p hp
    have hp_dvd : p ∣ x.natAbs := by
      refine ⟨c.natAbs, ?_⟩
      rw [hc, Int.natAbs_mul]
      simp
    exact Nat.mem_primeFactors.mpr ⟨hprime p hp, hp_dvd, hxne⟩
  exact hS (Set.Finite.subset (Finset.finite_toSet _) hsub)

/-- **Homogeneity rigidity (core of S4 Fact 0.5).** If infinitely many primes `p`
satisfy `p ∣ k − 2 ^ A`, then `k = 2 ^ A`. Consequently any mechanism whose target
exponent is a constant `A` at every prime divisor can only reach `k = 2 ^ A`. -/
theorem eq_two_pow_of_infinite_prime_dvd_sub {k : ℤ} {A : ℕ} {S : Set ℕ}
    (hS : S.Infinite) (hprime : ∀ p ∈ S, p.Prime)
    (hdvd : ∀ p ∈ S, (p : ℤ) ∣ k - (2 : ℤ) ^ A) :
    k = (2 : ℤ) ^ A :=
  sub_eq_zero.mp (eq_zero_of_infinite_prime_dvd hS hprime hdvd)

/-! ## 6. Parity obstruction for square targets `k = c²` -/

/-- For `p ≡ 3, 5 (mod 8)`, `2` is not a square modulo `p`. -/
theorem not_isSquare_two_of_mod_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) : ¬ IsSquare (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have h' := (ZMod.exists_sq_eq_two_iff hp2).mp h
  omega

/-- **Parity obstruction.** If `2` is not a square modulo the odd prime `p`, `c ≢ 0`,
and `2 ^ a ≡ c² (mod p)`, then `a` is even.

Proof: `z = 2 ^ (p / 2)` satisfies `z² = 1`, so `z = ±1`; `z = 1` would make `2` a
square (Euler criterion), hence `z = -1`. But `(2^a)^(p/2) = (c²)^(p/2) = 1`, so
`(-1)^a = 1`, which forces `a` even. -/
theorem even_of_two_pow_eq_sq_of_not_isSquare {p a c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h2 : ¬ IsSquare (2 : ZMod p)) (hc0 : (c : ZMod p) ≠ 0)
    (ha : (2 : ZMod p) ^ a = (c : ZMod p) ^ 2) : Even a := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hp_odd : 2 * (p / 2) = p - 1 := by
    obtain ⟨s, hs⟩ := hp.odd_of_ne_two hp2
    omega
  have hz_sq : (2 : ZMod p) ^ (p / 2) * (2 : ZMod p) ^ (p / 2) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, hp_odd]
    exact ZMod.pow_card_sub_one_eq_one h2ne0
  have hz_ne1 : (2 : ZMod p) ^ (p / 2) ≠ 1 := by
    intro h
    exact h2 ((ZMod.euler_criterion p h2ne0).mpr h)
  have hz : (2 : ZMod p) ^ (p / 2) = -1 := by
    have hfac : ((2 : ZMod p) ^ (p / 2) - 1) * ((2 : ZMod p) ^ (p / 2) + 1) = 0 := by
      calc ((2 : ZMod p) ^ (p / 2) - 1) * ((2 : ZMod p) ^ (p / 2) + 1)
          = (2 : ZMod p) ^ (p / 2) * (2 : ZMod p) ^ (p / 2) - 1 := by ring
        _ = 1 - 1 := by rw [hz_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hz_ne1
    · rw [add_comm] at h
      exact eq_neg_of_add_eq_zero_right h
  have h := congrArg (fun x : ZMod p => x ^ (p / 2)) ha
  rw [← pow_mul, ← pow_mul] at h
  rw [hp_odd, ZMod.pow_card_sub_one_eq_one hc0] at h
  have h' : ((2 : ZMod p) ^ (p / 2)) ^ a = 1 := by
    rw [← pow_mul, mul_comm (p / 2) a]
    exact h
  rw [hz] at h'
  rcases Nat.even_or_odd a with he | ho
  · exact he
  · rw [ho.neg_one_pow] at h'
    have h2 : (2 : ZMod p) = 0 := by
      have hh : (1 : ZMod p) - (-1) = 0 := by rw [h', sub_self]
      have h2eq : (1 : ZMod p) - (-1) = 2 := by norm_num
      rwa [h2eq] at hh
    exact (h2ne0 h2).elim

/-- **No self-log hit at a square target for `p ≡ 3, 5 (mod 8)`.**
If `p ≡ 3,5 (mod 8)`, `c ≢ 0`, and `a` is an odd prime `> 2` with
`2 ^ a ≡ c² (mod p)`, then `False`. In particular `a` cannot be the prime discrete log
of `k = c²`. -/
theorem not_selfLog_of_mod_eight {p a c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) (hc0 : (c : ZMod p) ≠ 0)
    (ha_prime : a.Prime) (ha2 : 2 < a)
    (ha : (2 : ZMod p) ^ a = (c : ZMod p) ^ 2) : False := by
  have heven : Even a :=
    even_of_two_pow_eq_sq_of_not_isSquare hp hp2
      (not_isSquare_two_of_mod_eight hp hp2 hp8) hc0 ha
  have hodd : Odd a := ha_prime.odd_of_ne_two (by omega)
  obtain ⟨s, hs⟩ := heven
  obtain ⟨u, hu⟩ := hodd
  omega

/-! ## 7. Norm-form character constraint for `k = -3` -/

/-- **Eisenstein constraint.** If the odd prime `q ≠ 3` divides `4 ^ p + 3`, then
`q ≡ 1 (mod 3)`.

Proof: in `ZMod q`, `x = 2 ^ p` satisfies `x ^ 2 = -3`. Then `y = (x - 1) / 2`
satisfies `y ^ 2 + y + 1 = 0`, hence `y ^ 3 = 1` and `y ≠ 1` (else `q ∣ 3`).
So `y` has order `3`, and `3 ∣ q - 1`. -/
theorem mod_three_eq_one_of_prime_dvd_four_pow_add_three {p q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hdvd : q ∣ 4 ^ p + 3) : q % 3 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h4p : (4 : ZMod q) ^ p = -3 := by
    have hz : ((4 ^ p + 3 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).2 hdvd
    push_cast at hz
    linear_combination hz
  have hx2 : ((2 : ZMod q) ^ p) ^ 2 = -3 := by
    have h : ((2 : ZMod q) ^ p) ^ 2 = (4 : ZMod q) ^ p := by
      rw [← pow_mul, show (4 : ZMod q) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm p 2]
    rw [h, h4p]
  set x : ZMod q := (2 : ZMod q) ^ p with hx
  have hx2' : x ^ 2 = -3 := by rw [hx]; exact hx2
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro hz
    have := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using hz)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  set y : ZMod q := (x - 1) * (2 : ZMod q)⁻¹ with hy
  have hquad : y ^ 2 + y + 1 = 0 := by
    rw [hy]
    field_simp
    ring_nf
    have hx3 : x ^ 2 + 3 = 0 := by rw [hx2']; ring
    rw [add_comm]
    exact hx3
  have hy3 : y ^ 3 = 1 := by
    have h : y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) := by ring
    have h0 : y ^ 3 - 1 = 0 := by rw [h, hquad, mul_zero]
    exact sub_eq_zero.mp h0
  have hy_ne1 : y ≠ 1 := by
    intro h
    rw [h] at hquad
    have h3 : (3 : ZMod q) = 0 := by
      have h' : (1 : ZMod q) + 1 + 1 = 0 := by simpa using hquad
      have h3eq : (3 : ZMod q) = 1 + 1 + 1 := by norm_num
      rw [h3eq]
      exact h'
    have hqdvd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).1 (by simpa using h3)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hqdvd3)
  have hy_ne0 : y ≠ 0 := by
    intro h
    rw [h] at hy3
    norm_num at hy3
  have hyord : orderOf y = 3 := by
    have hdvd : orderOf y ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hy3
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hy_ne1
    · exact h3
  have h3dvd : 3 ∣ q - 1 := hyord ▸ ZMod.orderOf_dvd_card_sub_one hy_ne0
  have hmod : q % 3 = 1 := by
    have h := ((Nat.modEq_iff_dvd' hq.one_le).mpr h3dvd).symm
    rwa [Nat.ModEq, show (1 : ℕ) % 3 = 1 by norm_num] at h
  exact hmod

/-- Squares of nonzero residues modulo `5` are `1` or `4`. -/
private lemma zmod_five_sq_vals : ∀ w : ZMod 5, w ≠ 0 → w ^ 2 = 1 ∨ w ^ 2 = 4 := by
  decide

/-- **Golden-ratio constraint.** If `p ≥ 2` and the odd prime `q ≠ 5` divides
`4 ^ p - 5`, then `q ≡ ±1 (mod 5)`.

Proof: `5 ≡ (2^p)² (mod q)`, so `legendreSym q 5 = 1`; quadratic reciprocity at `5`
(which is `1 mod 4`) gives `legendreSym 5 q = 1`; hence `q` is a square modulo `5`,
i.e. `q ≡ 1` or `4 (mod 5)`.

The hypothesis `2 ≤ p` is necessary: for `p = 0, 1`, `4 ^ p - 5 = 0` in `ℕ`, so every
`q` divides it, and e.g. `q = 3` has `3 % 5 = 3`. -/
theorem mod_five_eq_one_or_four_of_prime_dvd_four_pow_sub_five {p q : ℕ}
    (hp : 2 ≤ p) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hdvd : q ∣ 4 ^ p - 5) :
    q % 5 = 1 ∨ q % 5 = 4 := by
  have : Fact q.Prime := ⟨hq⟩
  have h5fact : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5le : 5 ≤ 4 ^ p := by
    calc 5 ≤ 16 := by norm_num
      _ = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have h4p : (4 : ZMod q) ^ p = 5 := by
    have hz0 : ((4 ^ p - 5 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).2 hdvd
    rw [Nat.cast_sub h5le] at hz0
    push_cast at hz0
    linear_combination hz0
  have h5sq : IsSquare (5 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ p, ?_⟩
    rw [← pow_two]
    have h : ((2 : ZMod q) ^ p) ^ 2 = (4 : ZMod q) ^ p := by
      rw [← pow_mul, show (4 : ZMod q) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm p 2]
    rw [h, h4p]
  have h5ne : (5 : ZMod q) ≠ 0 := by
    intro hz
    have hq_dvd : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).1 (by simpa using hz)
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hq_dvd with h1 | hq_eq
    · exact hq.ne_one h1
    · exact hq5 hq_eq
  have hleg_q5 : legendreSym q 5 = 1 := (legendreSym.eq_one_iff' (p := q) h5ne).mpr h5sq
  have hleg_5q : legendreSym 5 q = 1 := by
    rw [← hleg_q5]
    exact (legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := q)
      (by norm_num) hq2).symm
  have hq5ne : (q : ZMod 5) ≠ 0 := by
    intro hz
    have h5dvdq : 5 ∣ q := (ZMod.natCast_eq_zero_iff q 5).1 (by simpa using hz)
    rcases (Nat.dvd_prime hq).mp h5dvdq with h1 | h5q
    · exact absurd h1 (by norm_num)
    · exact hq5 h5q.symm
  have hqsq : IsSquare (q : ZMod 5) := (legendreSym.eq_one_iff' (p := 5) hq5ne).mp hleg_5q
  obtain ⟨z, hz⟩ := hqsq
  have hqz : (q : ZMod 5) = z ^ 2 := by rw [pow_two]; exact hz
  have hz_ne0 : z ≠ 0 := by
    intro h
    rw [h] at hqz
    exact hq5ne (by simpa using hqz)
  have hsq_vals := zmod_five_sq_vals
  have hqmod : (q : ZMod 5) = 1 ∨ (q : ZMod 5) = 4 := by
    rcases hsq_vals z hz_ne0 with h | h
    · exact Or.inl (hqz.trans h)
    · exact Or.inr (hqz.trans h)
  rcases hqmod with h | h
  · left
    have h' := (ZMod.natCast_eq_natCast_iff q 1 5).mp h
    rwa [Nat.ModEq, show (1 : ℕ) % 5 = 1 by norm_num] at h'
  · right
    have h' := (ZMod.natCast_eq_natCast_iff q 4 5).mp h
    rwa [Nat.ModEq, show (4 : ℕ) % 5 = 4 by norm_num] at h'

/-- **Host-factor criterion for square targets** (guarded; all operations in `ℕ`).
If `c ≤ 2 ^ p` and a prime `q` divides `4 ^ p - c ^ 2`, then `q` divides one of
the two factors `2 ^ p - c` or `2 ^ p + c` of `(2 ^ p - c)(2 ^ p + c) = 4 ^ p - c ^ 2`.
The guard is essential: without it, the `ℕ` statement is still true but vacuous
for `c > 2 ^ p` (both sides truncate to `0`), which does not give the integer
factor reading. -/
theorem prime_dvd_two_pow_sub_or_add_of_dvd_four_pow_sub_sq {p c q : ℕ} (hq : q.Prime)
    (_hc : c ≤ 2 ^ p) (hdvd : q ∣ 4 ^ p - c ^ 2) :
    q ∣ 2 ^ p - c ∨ q ∣ 2 ^ p + c := by
  have h4 : (4 : ℕ) ^ p = (2 ^ p) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [mul_comm 2 p, pow_mul]
  have hfac : 4 ^ p - c ^ 2 = (2 ^ p + c) * (2 ^ p - c) := by
    rw [h4, Nat.sq_sub_sq]
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h | h
  · exact Or.inr h
  · exact Or.inl h

/-! ## 8. Squarefree-network supply bridge -/

/-- **Squarefree-network supply** for `k`: for every bound `B` there is an
anchored squarefree network `n = 2 ^ c * ∏ S` with `n > B` satisfying the exact
Phase 10 criteria (`2 ^ c ∣ k` and every per-prime discrete-log condition). -/
def NetworkSupply (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ c : ℕ, ∃ S : Finset ℕ,
    1 ≤ c ∧ (∀ p ∈ S, p.Prime ∧ 2 < p) ∧ B < 2 ^ c * S.prod id ∧
    (((2 ^ c : ℕ) : ℤ) ∣ k) ∧
    (∀ p ∈ S, (4 : ZMod p) ^ (2 ^ (c - 1) * (S.erase p).prod id) = (k : ZMod p))

/-- **Network supply implies infinitude.** Every witness of `NetworkSupply k` is a
member of `A k` by the exact squarefree anchored network criterion, and the
witnesses are unbounded. -/
theorem networkSupply_implies_infinite {k : ℤ} (H : NetworkSupply k) : (A k).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨c, S, hc, hS, hB, h2c, hcond⟩ := H B
  have hk_even : Even k := by
    have h2dvd : (2 : ℤ) ∣ k := by
      have h2c' : (2 : ℤ) ∣ ((2 ^ c : ℕ) : ℤ) := by
        rw [show ((2 ^ c : ℕ) : ℤ) = (2 : ℤ) ^ c by push_cast; ring]
        exact dvd_pow_self 2 (by omega)
      exact h2c'.trans h2c
    exact even_iff_two_dvd.mpr h2dvd
  exact ⟨2 ^ c * S.prod id,
    (squarefree_anchored_network_mem_A_iff hk_even hc hS).mpr ⟨h2c, hcond⟩, hB⟩

/-- **Network supply implies `solutionSet k` infinitude** for `k ≠ 1`. -/
theorem networkSupply_implies_solutionSet_infinite {k : ℤ} (hk1 : k ≠ 1)
    (H : NetworkSupply k) : (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk1]
  exact networkSupply_implies_infinite H

/-! ## 9. Odd-track composite sharpness criterion -/

/-- **Odd-track composite criterion.** Let `p` be prime, `M > 0`, `Nat.Coprime p M`,
`p ∣ 2 ^ M − k`, `M ∣ 2 ^ p − k`, and suppose the sharpness condition
`orderOf (2 : ZMod M) ∣ p * (M − 1)` holds. Then `p * M ∈ A k`.

The coprimality `p ∤ M` is essential (the `p = M = 5` case of the `k = −3` census
fails without it). -/
theorem trackF_composite_mem_A {k : ℤ} {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hpM : Nat.Coprime p M)
    (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ M - k)
    (hMdvd : (M : ℤ) ∣ (2 : ℤ) ^ p - k)
    (hsharp : orderOf (2 : ZMod M) ∣ p * (M - 1)) :
    p * M ∈ A k := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Nat.mul_pos hp.pos hM, ?_⟩
  have hcopZ : IsCoprime (p : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hpM
  have hcast : ((p * M : ℕ) : ℤ) = (p : ℤ) * (M : ℤ) := by push_cast; ring
  rw [hcast]
  refine hcopZ.mul_dvd ?_ ?_
  · have h2M : (2 : ZMod p) ^ M = (k : ZMod p) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    have hpow : (2 : ZMod p) ^ (p * M) = (k : ZMod p) := by
      rw [mul_comm p M, pow_mul, h2M, ZMod.pow_card]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hpow, sub_self]
  · have h2p : (2 : ZMod M) ^ p = (k : ZMod M) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 hMdvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    have hsharp' : (2 : ZMod M) ^ (p * (M - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hsharp
    have hpow : (2 : ZMod M) ^ (p * M) = (k : ZMod M) := by
      have hsplit : p * M = p + p * (M - 1) := by
        have hM1 : M - 1 + 1 = M := by omega
        calc p * M = p * (M - 1 + 1) := by rw [hM1]
          _ = p * (M - 1) + p := by rw [Nat.mul_add, Nat.mul_one]
          _ = p + p * (M - 1) := by rw [add_comm]
      rw [hsplit, pow_add, hsharp', mul_one, h2p]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hpow, sub_self]

end ProofGen.Erdos479
