module

public import ProofGen.Erdos479.Statement
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Erdős Problem 479: Independent Programme E (Group-Theoretic Obstructions)

Independent of the Phase 9 reciprocal-prime route.  This module formalizes two
sharp group-theoretic/algebraic obstructions to the most naive infinite
families for a remaining parameter `k ∈ K_remaining`:

1. **Fixed-prime power obstruction (`finite_prime_pow_mem_A_of_not_novak`):**
   for an odd prime `p`, the set `{e | p^e ∈ A k}` is finite unless
   `(p, k) = (3, -1)` (Novák's family).  The proof is the elementary
   Teichmüller stabilization of `2^(p^e)` in `ZMod (p^E)`: the sequence is
   eventually constant modulo every fixed prime power, forcing
   `k^(p-1) = 1` in `ℤ`, hence `k = -1` and `p = 3`.
2. **Prime cyclotomic (Mersenne) norm obstruction
   (`finite_mersenne_prime_mem_A_of_ne_two`):**
   `Φ_r(2) = 2^r - 1 = Norm(2 - ζ_r)` can lie in `A k` for infinitely many
   primes `r` only when `k = 2`.  Indeed the order of `2` modulo `2^r - 1`
   divides `r` and the exponent is `≡ 1 [MOD r]`, so membership forces
   `2^r - 1 ∣ 2 - k` in `ℤ`.

Both results rule out entire algebraic families for every
`k ∈ K_remaining`; they are obstructions, not infinitude proofs.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Generic Teichmüller stabilization in a monoid: if `b^(p-1) = 1` and
`1 ≤ p`, then `b^(p^j) = b` for every `j` (since `b^p = b`). -/
theorem pow_prime_pow_eq_of_pow_sub_one_eq_one {G : Type*} [Monoid G] {p : ℕ}
    (hp1 : 1 ≤ p) {b : G} (hb : b ^ (p - 1) = 1) (j : ℕ) : b ^ (p ^ j) = b := by
  have hbp : b ^ p = b := by
    calc b ^ p = b ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp1]
      _ = b := by rw [pow_succ, hb, one_mul]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih]
    exact hbp

/-- **Teichmüller stabilization at a fixed prime power:** for an odd prime `p`,
`E ≥ 1`, and every `e ≥ E`, `(2 : ZMod (p^E))^(p^e) = (2 : ZMod (p^E))^(p^E)`.
The common value `b` satisfies `b^(p-1) = 1` (Euler's theorem), so `b^p = b`,
and raising to further `p`-powers fixes `b`. -/
theorem zmod_two_pow_prime_pow_stable {p E e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hE : 1 ≤ E) (he : E ≤ e) :
    (2 : ZMod (p ^ E)) ^ (p ^ e) = (2 : ZMod (p ^ E)) ^ (p ^ E) := by
  have hcop : Nat.Coprime 2 (p ^ E) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm).pow_right E
  have htot : (p ^ E).totient = p ^ (E - 1) * (p - 1) := Nat.totient_prime_pow hp hE
  have heuler : (2 : ZMod (p ^ E)) ^ (p ^ E).totient = 1 := by
    have hmod : (2 : ℕ) ^ (p ^ E).totient ≡ 1 [MOD p ^ E] := Nat.ModEq.pow_totient hcop
    rw [← ZMod.natCast_eq_natCast_iff] at hmod
    simpa using hmod
  set b : ZMod (p ^ E) := (2 : ZMod (p ^ E)) ^ (p ^ E) with hb_def
  have hb1 : b ^ (p - 1) = 1 := by
    have hexp : p ^ E * (p - 1) = (p ^ E).totient * p := by
      rw [htot]
      have hpe : p ^ E = p * p ^ (E - 1) := by
        conv_lhs => rw [show E = (E - 1) + 1 by omega, pow_succ]
        ring
      rw [hpe]
      ring
    calc b ^ (p - 1) = (2 : ZMod (p ^ E)) ^ (p ^ E * (p - 1)) := by
          rw [hb_def, ← pow_mul]
      _ = (2 : ZMod (p ^ E)) ^ ((p ^ E).totient * p) := by rw [hexp]
      _ = 1 := by rw [pow_mul, heuler, one_pow]
  obtain ⟨j, hj⟩ : ∃ j, e = E + j := ⟨e - E, by omega⟩
  rw [hj, pow_add, pow_mul]
  exact pow_prime_pow_eq_of_pow_sub_one_eq_one hp.one_lt.le hb1 j

/-- Fermat iteration in `ZMod p`: `(2 : ZMod p)^(p^e) = 2` for every `e`. -/
theorem zmod_two_pow_prime_pow_eq_two {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (2 : ZMod p) ^ (p ^ e) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih]
    exact ZMod.pow_card 2

/-- **Fixed-prime Teichmüller obstruction:** for an odd prime `p`, the set of
exponents `e` with `p^e ∈ A k` is finite unless `(p, k) = (3, -1)`.
In particular, no Novak-type prime-power family `n = p^e` (or `n = c * p^e`
with fixed `c`, by the same argument modulo `p^E`) can prove infinitude for
any `k ∈ K_remaining`. -/
theorem finite_prime_pow_mem_A_of_not_novak {p : ℕ} {k : ℤ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : ¬ (p = 3 ∧ k = -1)) :
    { e : ℕ | p ^ e ∈ A k }.Finite := by
  by_contra hinf
  -- Key divisibility: `p^E ∣ k^(p-1) - 1` in `ℤ` for every `E ≥ 1`.
  have hkey : ∀ E : ℕ, 1 ≤ E → ((p ^ E : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 := by
    intro E hE
    obtain ⟨e, heA, hegt⟩ : ∃ e : ℕ, p ^ e ∈ A k ∧ E < e := by
      by_contra hcon
      push Not at hcon
      exact hinf ((Set.finite_Iic E).subset hcon)
    have hdvd : ((p ^ E : ℕ) : ℤ) ∣ (2 : ℤ) ^ (p ^ e) - k :=
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hegt.le)).trans heA.2
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ E)).2 hdvd
    push_cast at hz
    have h2e : (2 : ZMod (p ^ E)) ^ (p ^ e) = (k : ZMod (p ^ E)) := sub_eq_zero.mp hz
    rw [zmod_two_pow_prime_pow_stable hp hp2 hE hegt.le] at h2e
    have hkpow : (k : ZMod (p ^ E)) ^ (p - 1) = 1 := by
      have hb1 : ((2 : ZMod (p ^ E)) ^ (p ^ E)) ^ (p - 1) = 1 := by
        have hcop : Nat.Coprime 2 (p ^ E) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
            hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm).pow_right E
        have htot : (p ^ E).totient = p ^ (E - 1) * (p - 1) :=
          Nat.totient_prime_pow hp hE
        have heuler : (2 : ZMod (p ^ E)) ^ (p ^ E).totient = 1 := by
          have hmod : (2 : ℕ) ^ (p ^ E).totient ≡ 1 [MOD p ^ E] :=
            Nat.ModEq.pow_totient hcop
          rw [← ZMod.natCast_eq_natCast_iff] at hmod
          simpa using hmod
        have hexp : p ^ E * (p - 1) = (p ^ E).totient * p := by
          rw [htot]
          have hpe : p ^ E = p * p ^ (E - 1) := by
            conv_lhs => rw [show E = (E - 1) + 1 by omega, pow_succ]
            ring
          rw [hpe]
          ring
        calc ((2 : ZMod (p ^ E)) ^ (p ^ E)) ^ (p - 1)
            = (2 : ZMod (p ^ E)) ^ (p ^ E * (p - 1)) := by rw [← pow_mul]
          _ = (2 : ZMod (p ^ E)) ^ ((p ^ E).totient * p) := by rw [hexp]
          _ = 1 := by rw [pow_mul, heuler, one_pow]
      rw [← h2e]
      exact hb1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hkpow, sub_self]
  -- Hence `k^(p-1) = 1` in `ℤ`.
  have hkpow1 : k ^ (p - 1) = 1 := by
    by_contra hne
    obtain ⟨E0, hE0⟩ := pow_unbounded_of_one_lt (k ^ (p - 1) - 1).natAbs hp.one_lt
    have hE1 : 1 ≤ E0 + 1 := by omega
    have hdvd := hkey (E0 + 1) hE1
    have hle : p ^ (E0 + 1) ≤ (k ^ (p - 1) - 1).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)))
        (Int.natCast_dvd.mp (by simpa using hdvd))
    have hmono : p ^ E0 ≤ p ^ (E0 + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ hp.pos
    omega
  have hnatabs : k.natAbs = 1 := by
    have hnat : k.natAbs ^ (p - 1) = 1 := by
      have h := congrArg Int.natAbs hkpow1
      simpa [Int.natAbs_pow] using h
    by_contra hne1
    have hge2 : 2 ≤ k.natAbs := by
      have hpos : 0 < k.natAbs := by
        by_contra h0
        have : k.natAbs = 0 := by omega
        rw [this] at hnat
        simp [show p - 1 ≠ 0 by have := hp.two_le; omega] at hnat
      omega
    have hle : 2 ^ (p - 1) ≤ k.natAbs ^ (p - 1) := Nat.pow_le_pow_left hge2 _
    have h2le : 2 ≤ 2 ^ (p - 1) :=
      Nat.le_self_pow (by have := hp.two_le; omega) 2
    omega
  have hkcases : k = 1 ∨ k = -1 := by
    rcases Int.natAbs_eq k with h | h <;> rw [hnatabs] at h <;> push_cast at h <;> omega
  -- A member with `e ≥ 1` forces `p ∣ k - 2` in `ℤ`.
  obtain ⟨e, heA, hegt⟩ : ∃ e : ℕ, p ^ e ∈ A k ∧ 1 < e := by
    by_contra hcon
    push Not at hcon
    exact hinf ((Set.finite_Iic 1).subset hcon)
  have hdvd_pk : ((p : ℕ) : ℤ) ∣ k - 2 := by
    have hdvd : ((p : ℕ) : ℤ) ∣ (2 : ℤ) ^ (p ^ e) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega : e ≠ 0))).trans heA.2
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
    push_cast at hz
    have h2e : (2 : ZMod p) ^ (p ^ e) = (k : ZMod p) := sub_eq_zero.mp hz
    rw [zmod_two_pow_prime_pow_eq_two hp e] at h2e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← h2e]
    ring_nf
  rcases hkcases with rfl | rfl
  · -- `k = 1`: `p ∣ -1`, impossible.
    have h1 : p ∣ 1 := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvd_pk
      simpa using h
    exact hp.not_dvd_one h1
  · -- `k = -1`: `p ∣ 3`, so `p = 3`, contradicting the hypothesis.
    have h3 : p ∣ 3 := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvd_pk
      simpa using h
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
    exact hk ⟨hp3, rfl⟩

/-- **Prime cyclotomic norm membership reduction:** for a prime `r` and
`M = 2^r - 1 = Φ_r(2)`, one has `(2 : ZMod M)^M = 2`, because the order of `2`
modulo `M` divides the prime `r` while `M ≡ 1 [MOD r]`. -/
theorem zmod_mersenne_pow_eq_two {r : ℕ} (hr : r.Prime) :
    (2 : ZMod (2 ^ r - 1)) ^ (2 ^ r - 1) = 2 := by
  have hr2 : 2 ≤ r := hr.two_le
  have hMpos : 0 < 2 ^ r - 1 := by
    have h : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    omega
  have : NeZero (2 ^ r - 1) := ⟨hMpos.ne'⟩
  have hcast_r : ((2 ^ r - 1 : ℕ) : ZMod r) = 1 := by
    have hfact : Fact r.Prime := ⟨hr⟩
    have h1 : (1 : ℕ) ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub h1]
    push_cast
    rw [ZMod.pow_card]
    ring
  have hmod : (2 ^ r - 1) % r = 1 := by
    have hcast1 : ((2 ^ r - 1 : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
      simpa using hcast_r
    have h := (ZMod.natCast_eq_natCast_iff (2 ^ r - 1) 1 r).mp hcast1
    have hr1 : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
    have h' : (2 ^ r - 1) % r = 1 % r := h
    rwa [hr1] at h'
  have hsplit : 2 ^ r - 1 = r * ((2 ^ r - 1) / r) + 1 := by
    calc 2 ^ r - 1 = r * ((2 ^ r - 1) / r) + (2 ^ r - 1) % r :=
          (Nat.div_add_mod (2 ^ r - 1) r).symm
      _ = r * ((2 ^ r - 1) / r) + 1 := by rw [hmod]
  have h2r : (2 : ZMod (2 ^ r - 1)) ^ r = 1 := by
    have hz : ((2 ^ r - 1 : ℕ) : ZMod (2 ^ r - 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at hz
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hpow : (2 : ZMod (2 ^ r - 1)) ^ (2 ^ r - 1) =
      (2 : ZMod (2 ^ r - 1)) ^ (r * ((2 ^ r - 1) / r) + 1) :=
    congrArg (fun n : ℕ => (2 : ZMod (2 ^ r - 1)) ^ n) hsplit
  rw [hpow, pow_add, pow_mul, h2r, one_pow, one_mul, pow_one]

/-- **Prime cyclotomic norm obstruction:** for `k ≠ 2`, only finitely many
primes `r` satisfy `Φ_r(2) = 2^r - 1 ∈ A k`.  Membership would force
`2^r - 1 ∣ 2 - k` in `ℤ`, bounding `r`. -/
theorem finite_mersenne_prime_mem_A_of_ne_two {k : ℤ} (hk : k ≠ 2) :
    { r : ℕ | r.Prime ∧ 2 ^ r - 1 ∈ A k }.Finite := by
  refine (Set.finite_Iic (2 - k).natAbs).subset ?_
  rintro r ⟨hr, hrA⟩
  have hr2 : 2 ≤ r := hr.two_le
  have hMpos : 0 < 2 ^ r - 1 := by
    have h : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    omega
  have hdvd : ((2 ^ r - 1 : ℕ) : ℤ) ∣ 2 - k := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ r - 1)).2 hrA.2
    push_cast at hz
    have h2M : (2 : ZMod (2 ^ r - 1)) ^ (2 ^ r - 1) = (k : ZMod (2 ^ r - 1)) :=
      sub_eq_zero.mp hz
    rw [zmod_mersenne_pow_eq_two hr] at h2M
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← h2M]
    ring_nf
  have hle : 2 ^ r - 1 ≤ (2 - k).natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hk))))
      (Int.natCast_dvd.mp (by simpa using hdvd))
  have hrle : r ≤ 2 ^ r - 1 := by
    have h := Nat.lt_two_pow_self (n := r)
    omega
  change r ≤ (2 - k).natAbs
  omega

/-- The prime cyclotomic norm family does lie in `A 2` for every prime `r`
(the sharp boundary case of `finite_mersenne_prime_mem_A_of_ne_two`). -/
theorem mersenne_prime_mem_A_two {r : ℕ} (hr : r.Prime) :
    2 ^ r - 1 ∈ A 2 := by
  have hr2 : 2 ≤ r := hr.two_le
  have hMpos : 0 < 2 ^ r - 1 := by
    have h : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    omega
  refine ⟨hMpos, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [zmod_mersenne_pow_eq_two hr]
  simp

end ProofGen.Erdos479
