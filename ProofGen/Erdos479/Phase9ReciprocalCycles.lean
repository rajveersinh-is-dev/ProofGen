module

public import ProofGen.Erdos479.MultiPrime
public import ProofGen.Erdos479.Phase9ReciprocalOrders

/-!
# Erdős Problem 479: Phase 9 — Anchored Reciprocal Cycles (r ≥ 3)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Generalization of the anchored two-prime reciprocal construction to an arbitrary
finite set of odd primes.  With anchor `C = 2 ^ c`, a finite set `P` of distinct odd
primes and `n = C * ∏ p ∈ P, p`, the full-complement cycle condition

`∀ p ∈ P, (p : ℤ) ∣ 2 ^ (C * ((∏ q ∈ P, q) / p)) - k`

together with `C ∣ k` forces `n ∈ A k`.  The proof is the `r`-prime CRT collapse:
for each `p ∈ P`, Fermat's little theorem gives `(2 ^ (C * (Q / p))) ^ p = 2 ^ (C * Q)`,
so the hypothesis `p ∣ 2 ^ (C * (Q / p)) - k` is exactly the residue needed modulo `p`.

The construction strictly contains the two-prime anchored pair (`r = 2`, `C = 2`)
and, for `r ≥ 3`, can bypass two-prime obstructions (e.g. `k = -4`, where no
anchored reciprocal pair exists but `4 * 5 * 37 * 109 ∈ A (-4)`).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- If `2 ^ c` divides `k`, then `2 ^ c ∈ A k` (the anchor is a seed). -/
theorem two_pow_mem_A_of_dvd {k : ℤ} {c : ℕ} (hk : ((2 ^ c : ℕ) : ℤ) ∣ k) :
    2 ^ c ∈ A k := by
  refine ⟨by positivity, ?_⟩
  have hle : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have h1 : ((2 ^ c : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ c) := by
    push_cast
    exact pow_dvd_pow 2 hle
  exact dvd_sub h1 hk

/-- **Anchored `r`-cycle membership (full-complement form).**

Let `C = 2 ^ c`, let `P` be a finite set of distinct odd primes and put
`Q = ∏ p ∈ P, p`.  If `C ∣ k` and `p ∣ 2 ^ (C * (Q / p)) - k` for every `p ∈ P`,
then `C * Q ∈ A k`.

For `P = {p, q}` and `C = 2` this is the anchored reciprocal-pair step
`2 * p * q ∈ A k`; for `|P| ≥ 3` it is the directed-cycle generalization. -/
theorem anchored_cycle_mem_A {k : ℤ} {c : ℕ}
    (hk : ((2 ^ c : ℕ) : ℤ) ∣ k) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hP2 : ∀ p ∈ P, p ≠ 2)
    (hcycle : ∀ p ∈ P, (p : ℤ) ∣
      (2 : ℤ) ^ (2 ^ c * ((∏ q ∈ P, q) / p)) - k) :
    (2 ^ c * ∏ p ∈ P, p) ∈ A k := by
  have hn : 2 ^ c ∈ A k := two_pow_mem_A_of_dvd hk
  have hQpos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have hQne : ∏ p ∈ P, p ≠ 0 := hQpos.ne'
  have hdisj : ∀ p ∈ P, ¬ p ∣ 2 ^ c := by
    intro p hp hpd
    have hp2dvd : p ∣ 2 := (hP p hp).dvd_of_dvd_pow hpd
    exact hP2 p hp ((Nat.prime_dvd_prime_iff_eq (hP p hp) Nat.prime_two).mp hp2dvd)
  have hcongr : k ^ (∏ p ∈ P, p) ≡ k [ZMOD ((2 ^ c : ℕ) : ℤ)] := by
    have hdvd : ((2 ^ c : ℕ) : ℤ) ∣ k ^ (∏ p ∈ P, p) - k :=
      dvd_sub (dvd_pow hk hQne) hk
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd)
  exact (adjoin_squarefree_finset_iff hn hP hdisj).mpr ⟨hcongr, hcycle⟩

/-- **Exact characterization for the anchored full-complement cycle.**

For `C = 2 ^ c` and a finite set `P` of distinct odd primes,
`C * ∏ p ∈ P, p ∈ A k` if and only if `C ∣ k` and `p ∣ 2 ^ (C * (Q / p)) - k`
for every `p ∈ P`.  The forward direction uses `2 ^ c ∣ n` together with
Fermat's little theorem `x ^ p = x` in `ZMod p`. -/
theorem anchor_mul_prod_mem_A_iff {k : ℤ} {c : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hP2 : ∀ p ∈ P, p ≠ 2) :
    (2 ^ c * ∏ p ∈ P, p) ∈ A k ↔
      ((2 ^ c : ℕ) : ℤ) ∣ k ∧
        ∀ p ∈ P, (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ c * ((∏ q ∈ P, q) / p)) - k := by
  constructor
  · intro hmem
    have hk : ((2 ^ c : ℕ) : ℤ) ∣ k :=
      two_pow_dvd_k_of_mem_A hmem (dvd_mul_right _ _)
    refine ⟨hk, fun p hp => ?_⟩
    have hp_dvd_n : p ∣ 2 ^ c * ∏ q ∈ P, q :=
      (Finset.dvd_prod_of_mem _ hp).trans
        (dvd_mul_left (∏ q ∈ P, q) (2 ^ c))
    have hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ c * ∏ q ∈ P, q) - k :=
      (Int.natCast_dvd_natCast.mpr hp_dvd_n).trans hmem.2
    have : Fact p.Prime := ⟨hP p hp⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
    push_cast at hz
    have hP_eq : 2 ^ c * (∏ q ∈ P, q) = 2 ^ c * ((∏ q ∈ P, q) / p) * p := by
      rw [mul_assoc, Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hp)]
    have h2P : (2 : ZMod p) ^ (2 ^ c * ((∏ q ∈ P, q) / p)) = (k : ZMod p) := by
      rw [hP_eq, pow_mul] at hz
      rw [ZMod.pow_card] at hz
      exact sub_eq_zero.mp hz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h2P, sub_self]
  · rintro ⟨hk, hcycle⟩
    exact anchored_cycle_mem_A hk P hP hP2 hcycle

/-! ## 3. General Exponent Divisors (Directed-Graph Form) -/

/-- A finite product of distinct primes divides an integer as soon as each
prime factor does. -/
private lemma prod_dvd_of_forall_prime_dvd {S : Finset ℕ} {x : ℤ}
    (hS : ∀ p ∈ S, p.Prime) (h : ∀ p ∈ S, (p : ℤ) ∣ x) :
    ((S.prod id : ℕ) : ℤ) ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (s.prod id) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr : p.Prime := hS p (Finset.mem_insert_of_mem hp)
      exact (Nat.coprime_primes ha hp_pr).mpr (by rintro rfl; exact has hp)
    rw [Finset.prod_insert has, Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
      (h a (Finset.mem_insert_self a s))
      (ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
        (fun p hp => h p (Finset.mem_insert_of_mem hp)))

/-- **Anchored network with general exponent divisors (directed-graph form).**

Let `C = 2 ^ c`, `P` a finite set of distinct odd primes and `Q = ∏ p ∈ P, p`.
For each `p ∈ P` choose an exponent `M p` dividing `Q` (in the graph case
`p ∤ M p`, i.e. there are no loops).  If `C ∣ k`, `p ∣ 2 ^ (C * M p) - k`, and
`orderOf (k : ZMod p) ∣ Q / M p - 1`, then `C * Q ∈ A k`.

The complete `r`-cycle is the special case `M p = Q / p` (then `Q / M p = p`,
so the order condition is automatic).  A sparse directed cycle takes `M p` a
single out-neighbour; the order condition is then the neutrality condition of
`neutral_rest_cycle_mem_A_iff`.  Unlike `adjoin_squarefree_finset_iff`, the
exponents `M p` need not be the full complement of `p`. -/
theorem anchored_network_divisor_mem_A {k : ℤ} {c : ℕ}
    (hk : ((2 ^ c : ℕ) : ℤ) ∣ k) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hP2 : ∀ p ∈ P, p ≠ 2)
    (M : ℕ → ℕ) (hM : ∀ p ∈ P, M p ∣ ∏ q ∈ P, q)
    (hpow : ∀ p ∈ P, (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ c * M p) - k)
    (hord : ∀ p ∈ P, orderOf (k : ZMod p) ∣ (∏ q ∈ P, q) / M p - 1) :
    (2 ^ c * ∏ p ∈ P, p) ∈ A k := by
  have hQpos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have hMpos : ∀ p ∈ P, 0 < M p := fun p hp => Nat.pos_of_dvd_of_pos (hM p hp) hQpos
  refine ⟨by positivity, ?_⟩
  have h2 : ((2 ^ c : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ c * ∏ p ∈ P, p) - k := by
    have hle : c ≤ 2 ^ c * ∏ p ∈ P, p :=
      Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hQpos)
    have hpow : ((2 ^ c : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ c * ∏ p ∈ P, p) := by
      push_cast
      exact pow_dvd_pow 2 hle
    exact dvd_sub hpow hk
  have hp_dvd : ∀ p ∈ P, (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ c * ∏ p ∈ P, p) - k := by
    intro p hp
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (hpow p hp)
    push_cast at hz
    have h2M : (2 : ZMod p) ^ (2 ^ c * M p) = (k : ZMod p) := sub_eq_zero.mp hz
    have hquot : 1 ≤ (∏ q ∈ P, q) / M p :=
      Nat.div_pos (Nat.le_of_dvd hQpos (hM p hp)) (hMpos p hp)
    have hkPow : (k : ZMod p) ^ ((∏ q ∈ P, q) / M p) = (k : ZMod p) := by
      have h1 : (k : ZMod p) ^ ((∏ q ∈ P, q) / M p - 1) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hord p hp)
      conv_lhs => rw [← Nat.sub_add_cancel hquot]
      rw [pow_add, h1, one_mul, pow_one]
    have hP_eq : 2 ^ c * (∏ q ∈ P, q) = 2 ^ c * M p * ((∏ q ∈ P, q) / M p) := by
      rw [mul_assoc, mul_comm (M p), Nat.div_mul_cancel (hM p hp)]
    have hmain : (2 : ZMod p) ^ (2 ^ c * ∏ q ∈ P, q) = (k : ZMod p) := by
      rw [hP_eq, pow_mul, h2M, hkPow]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hmain, sub_self]
  have hP_dvd : ((∏ p ∈ P, p : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ c * ∏ p ∈ P, p) - k :=
    prod_dvd_of_forall_prime_dvd hP hp_dvd
  have hcop : Nat.Coprime (2 ^ c) (∏ p ∈ P, p) := by
    refine Nat.Coprime.pow_left c (Nat.Coprime.prod_right fun p hp => ?_)
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hP2 p hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp)).mp h).symm
  rw [Nat.cast_mul]
  exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd h2 hP_dvd

end ProofGen.Erdos479
