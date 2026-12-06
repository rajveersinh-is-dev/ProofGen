module

public import ProofGen.Erdos479.BoundedSupport

/-!
# Erdős Problem 479: Phase 3 Track A — Two-Prime Structure & Order-Aligned Barriers

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module extends the Phase 2 bounded-support classification in `BoundedSupport.lean`
with four Phase 3 Track A theorems:

1. `A_two_pow_two_pow_omegaO_eq_two`: For EVERY `s : ℕ`,
   `(A ((2 : ℤ) ^ (2 ^ s)) ∩ {n | omegaO n = 2}).Infinite`
   (covering `k = 2, 4, 16, 256, ...` via `n = 2^s * p * q` with Aurifeuillean primes).
2. `finite_fixed_cofactor_prime_ne_two_pow_exp`: For ANY `k : ℤ` and `M ≥ 1` with
   `(2 : ℤ) ^ M ≠ k`, `{ p | p.Prime ∧ ¬ p ∣ M ∧ M * p ∈ A k }.Finite`
   (refining `finite_fixed_cofactor_prime_of_not_two_pow` to `k = 2^i` when `M ≠ i`).
3. `finite_mem_A_of_order_aligned_outside_support` & `peel_aligned_prime_dvd_two_pow_sub`:
   Carmichael / order-aligned outside-support finiteness barrier for
   `k ∉ {0, -1} ∪ {2^i : i ≥ 0}`: any `n = M * Q ∈ A k` (`M` supported on `S ∪ {2}`)
   whose odd outside primes all satisfy `orderOf (2 : ZMod p) ∣ Q - 1` lies in a finite set!
4. `finite_mem_A_of_equal_order_outside_support` & `finite_two_pow_equal_order_odd_primes`:
   Equal-order outside-support sets are finite for `k ∉ {0, -1} ∪ {2^i}` (and for
   `k = 2^i` with `S = ∅`, i.e. all odd primes sharing a common order, when `i` is not
   a power of `2`), sharply contrasting with the `k = 2^(2^s)` Aurifeuillean family.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- The odd cofactor of `n` outside a finite prime set `S ∪ {2}`:
`outsideOddCofactor S n = ∏ p ∈ n.primeFactors \ insert 2 S, p ^ n.factorization p`. -/
def outsideOddCofactor (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors \ insert 2 S, p ^ n.factorization p

/-- The `S ∪ {2}`-supported cofactor of `n`:
`insideCofactor S n = ∏ p ∈ n.primeFactors ∩ insert 2 S, p ^ n.factorization p`. -/
def insideCofactor (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors ∩ insert 2 S, p ^ n.factorization p

lemma insideCofactor_mul_outsideOddCofactor {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) :
    insideCofactor S n * outsideOddCofactor S n = n := by
  have hdisj : Disjoint (n.primeFactors ∩ insert 2 S) (n.primeFactors \ insert 2 S) :=
    disjoint_inf_sdiff
  have hunion :
      (n.primeFactors ∩ insert 2 S) ∪ (n.primeFactors \ insert 2 S) = n.primeFactors := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  calc insideCofactor S n * outsideOddCofactor S n
      = ∏ p ∈ (n.primeFactors ∩ insert 2 S) ∪ (n.primeFactors \ insert 2 S),
          p ^ n.factorization p := (Finset.prod_union hdisj).symm
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by rw [hunion]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- Track A1 (`k = 2^(2^s)` for ALL `s : ℕ`):
`(A ((2 : ℤ) ^ (2 ^ s)) ∩ {n | omegaO n = 2}).Infinite` via `n = 2^s * p * q`
using the Aurifeuillean primes `p, q` of common order `4 * l`. -/
theorem A_two_pow_two_pow_omegaO_eq_two (s : ℕ) :
    (A ((2 : ℤ) ^ (2 ^ s)) ∩ { n : ℕ | omegaO n = 2 }).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨l, p, q, _, _, hp, hq, hpq, hp2, hq2, hp_ord, hq_ord, hp_p1, hq_p1, hMp, _⟩ :=
    exists_aurifeuillean_primes_gt M
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hs_pos : 0 < 2 ^ s := by positivity
  have h2s_cop_p : Nat.Coprime (2 ^ s) p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left s
  have h2s_cop_q : Nat.Coprime (2 ^ s) q :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm).pow_left s
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpq_mod : 4 * l ∣ p * q - 1 := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hq1 : 1 ≤ q := hq.one_lt.le
    have h1 : p ≡ 1 [MOD 4 * l] := ((Nat.modEq_iff_dvd' hp1).mpr hp_p1).symm
    have h2 : q ≡ 1 [MOD 4 * l] := ((Nat.modEq_iff_dvd' hq1).mpr hq_p1).symm
    have hmul : p * q ≡ 1 [MOD 4 * l] := by simpa using h1.mul h2
    exact (Nat.modEq_iff_dvd' (Nat.mul_pos hp_pos hq_pos)).mp hmul.symm
  have h_ord_dvd : ∀ r : ℕ, r.Prime → orderOf (2 : ZMod r) = 4 * l →
      (r : ℤ) ∣ (2 : ℤ) ^ (2 ^ s * (p * q)) - (2 : ℤ) ^ (2 ^ s) := by
    intro r hr hr_ord
    have : Fact r.Prime := ⟨hr⟩
    have hpow_sub : (2 : ℤ) ^ (2 ^ s * (p * q)) - (2 : ℤ) ^ (2 ^ s) =
        (2 : ℤ) ^ (2 ^ s) * ((2 : ℤ) ^ (2 ^ s * (p * q - 1)) - 1) := by
      have hpq1 : 1 ≤ p * q := Nat.mul_pos hp_pos hq_pos
      have hexp : 2 ^ s * (p * q) = 2 ^ s + 2 ^ s * (p * q - 1) := by
        calc 2 ^ s * (p * q) = 2 ^ s * (1 + (p * q - 1)) := by congr 1; omega
          _ = 2 ^ s + 2 ^ s * (p * q - 1) := by ring
      rw [hexp, pow_add]; ring
    rw [hpow_sub]
    refine dvd_mul_of_dvd_right ?_ _
    have hdvd_exp : orderOf (2 : ZMod r) ∣ 2 ^ s * (p * q - 1) := by
      rw [hr_ord]
      exact dvd_mul_of_dvd_right hpq_mod _
    have h1 : (2 : ZMod r) ^ (2 ^ s * (p * q - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdvd_exp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h1, sub_self]
  have hmem : 2 ^ s * (p * q) ∈ A ((2 : ℤ) ^ (2 ^ s)) := by
    refine ⟨Nat.mul_pos hs_pos (Nat.mul_pos hp_pos hq_pos), ?_⟩
    have hcop1 : IsCoprime ((2 ^ s : ℕ) : ℤ) ((p : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr h2s_cop_p
    have hcop2 : IsCoprime (((2 ^ s : ℕ) : ℤ) * (p : ℤ)) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (h2s_cop_q.mul_left hpq_cop)
    have hcast : ((2 ^ s * (p * q) : ℕ) : ℤ) = ((2 ^ s : ℕ) : ℤ) * (p : ℤ) * (q : ℤ) := by
      push_cast; ring
    rw [hcast]
    refine hcop2.mul_dvd (hcop1.mul_dvd ?_ (h_ord_dvd p hp hp_ord)) (h_ord_dvd q hq hq_ord)
    have hpow_sub : (2 : ℤ) ^ (2 ^ s * (p * q)) - (2 : ℤ) ^ (2 ^ s) =
        (2 : ℤ) ^ (2 ^ s) * ((2 : ℤ) ^ (2 ^ s * (p * q - 1)) - 1) := by
      have hpq1 : 1 ≤ p * q := Nat.mul_pos hp_pos hq_pos
      have hexp : 2 ^ s * (p * q) = 2 ^ s + 2 ^ s * (p * q - 1) := by
        calc 2 ^ s * (p * q) = 2 ^ s * (1 + (p * q - 1)) := by congr 1; omega
          _ = 2 ^ s + 2 ^ s * (p * q - 1) := by ring
      rw [hexp, pow_add]; ring
    rw [hpow_sub]
    refine dvd_mul_of_dvd_left ?_ _
    push_cast
    exact pow_dvd_pow (2 : ℤ) Nat.lt_two_pow_self.le
  have hsupp : oddPrimeSupport (2 ^ s * (p * q)) = {p, q} := by
    have hmul : (2 ^ s * (p * q)).primeFactors = (2 ^ s).primeFactors ∪ (p * q).primeFactors :=
      Nat.primeFactors_mul hs_pos.ne' (Nat.mul_pos hp_pos hq_pos).ne'
    have hpq_pf : (p * q).primeFactors = {p, q} := by
      rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
      simp
    ext r
    simp only [mem_oddPrimeSupport, hmul, hpq_pf, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hr2s | (rfl | rfl), hne2⟩
      · exfalso
        have hr_pr := Nat.prime_of_mem_primeFactors hr2s
        have hr_dvd := Nat.dvd_of_mem_primeFactors hr2s
        exact hne2 ((Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp
          (hr_pr.dvd_of_dvd_pow hr_dvd))
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hp2⟩
      · exact ⟨Or.inr (Or.inr rfl), hq2⟩
  have hw2 : omegaO (2 ^ s * (p * q)) = 2 := by
    rw [omegaO, hsupp, Finset.card_pair hpq]
  have hMlt : M < 2 ^ s * (p * q) := by
    have h1 : p ≤ 2 ^ s * (p * q) := by
      calc p ≤ p * q := Nat.le_mul_of_pos_right p hq_pos
        _ = 1 * (p * q) := (one_mul _).symm
        _ ≤ 2 ^ s * (p * q) := Nat.mul_le_mul_right _ hs_pos
    exact lt_of_lt_of_le hMp h1
  exact ⟨2 ^ s * (p * q), ⟨hmem, hw2⟩, hMlt⟩

/-- Generalized fixed-cofactor finiteness: for ANY `k : ℤ` and ANY `M ≥ 1` with `(2 : ℤ) ^ M ≠ k`,
there are only finitely many primes `p ∤ M` with `M * p ∈ A k`.
(Covers `k = 2^i` whenever `M ≠ i` as well as all non-power-of-two `k`.) -/
theorem finite_fixed_cofactor_prime_ne_two_pow_exp {k : ℤ} {M : ℕ}
    (_hM : 0 < M) (hMk : (2 : ℤ) ^ M ≠ k) :
    { p : ℕ | p.Prime ∧ ¬ p ∣ M ∧ M * p ∈ A k }.Finite := by
  have hne : (2 : ℤ) ^ M - k ≠ 0 := sub_ne_zero.mpr hMk
  refine (Set.finite_Iic ((2 : ℤ) ^ M - k).natAbs).subset ?_
  intro p ⟨hp, _, hMp⟩
  change p ≤ ((2 : ℤ) ^ M - k).natAbs
  have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (M * p) - k :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_left p M)).trans hMp.2
  have : Fact p.Prime := ⟨hp⟩
  have hflt : (2 : ZMod p) ^ (M * p) = (2 : ZMod p) ^ M := by
    rw [mul_comm, pow_mul, ZMod.pow_card]
  have hz : (((2 : ℤ) ^ M - k : ℤ) : ZMod p) = 0 := by
    have h0 : (((2 : ℤ) ^ (M * p) - k : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
    push_cast at h0 ⊢
    rwa [← hflt]
  have hp_dvd_diff : (p : ℤ) ∣ (2 : ℤ) ^ M - k :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz
  have hnat : p ∣ ((2 : ℤ) ^ M - k).natAbs :=
    Int.natCast_dvd.mp (by simpa using hp_dvd_diff)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)) hnat

private lemma insideCofactor_le_max {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (S : Finset ℕ) :
    ∃ Mmax : ℕ, 0 < Mmax ∧ ∀ n ∈ A k, insideCofactor S n ≤ Mmax := by
  let B : ℕ → ℕ := fun p =>
    if p = 2 then k.natAbs
    else if p.Prime then (k ^ (p - 1) - 1).natAbs
    else 1
  have hkp1_ne0 : ∀ p : ℕ, p.Prime → k ^ (p - 1) - 1 ≠ 0 := by
    intro p hp h0
    have h1 : k ^ (p - 1) = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ (p - 1) = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hp1
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  have hB_pos : ∀ p, 1 ≤ B p := by
    intro p
    dsimp only [B]
    split_ifs with h2 hp
    · exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
    · exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hkp1_ne0 p hp))
    · exact le_rfl
  refine ⟨∏ p ∈ insert 2 S, B p, Finset.prod_pos fun p _ => hB_pos p, fun n hn => ?_⟩
  have hterm : ∀ p ∈ n.primeFactors ∩ insert 2 S, p ^ n.factorization p ≤ B p := by
    intro p hp_mem
    have hp_pf : p ∈ n.primeFactors := (Finset.mem_inter.mp hp_mem).1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hpow_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    dsimp only [B]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte]
      have hnat : 2 ^ n.factorization 2 ∣ k.natAbs :=
        Int.natCast_dvd.mp (by simpa using two_pow_dvd_k_of_mem_A hn hpow_dvd)
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)) hnat
    · simp only [hp2, ↓reduceIte, hp]
      have hnat : p ^ n.factorization p ∣ (k ^ (p - 1) - 1).natAbs :=
        Int.natCast_dvd.mp (by
          simpa using odd_prime_pow_dvd_k_pow_pred_sub_one hn hp hp2 hpow_dvd)
      exact Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hkp1_ne0 p hp))) hnat
  calc insideCofactor S n
      ≤ ∏ p ∈ n.primeFactors ∩ insert 2 S, B p := Finset.prod_le_prod hterm
    _ ≤ ∏ p ∈ insert 2 S, B p :=
        Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
          (fun p _ _ => hB_pos p)

/-- Peel-off lemma for an aligned outside prime: if `n ∈ A k` and an odd prime
`p ∈ n.primeFactors \ insert 2 S` satisfies `orderOf (2 : ZMod p) ∣ outsideOddCofactor S n - 1`,
then `(p : ℤ) ∣ (2 : ℤ) ^ (insideCofactor S n) - k`. -/
lemma peel_aligned_prime_dvd_two_pow_sub {k : ℤ} {S : Finset ℕ} {n p : ℕ}
    (hn : n ∈ A k) (hp_mem : p ∈ n.primeFactors \ insert 2 S)
    (halign : orderOf (2 : ZMod p) ∣ outsideOddCofactor S n - 1) :
    (p : ℤ) ∣ (2 : ℤ) ^ (insideCofactor S n) - k := by
  have hp_pf : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hp_mem).1
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have : Fact p.Prime := ⟨hp⟩
  let M := insideCofactor S n
  let Q := outsideOddCofactor S n
  have hQ_pos : 0 < Q := Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos _
  have hn_eq : M * Q = n := insideCofactor_mul_outsideOddCofactor hn.1.ne'
  have hord_dvd : orderOf (2 : ZMod p) ∣ n - M := by
    have hdiff : n - M = M * (Q - 1) := by
      calc n - M = M * Q - M := by rw [hn_eq]
        _ = M * (1 + (Q - 1)) - M := by congr 2; omega
        _ = M * (Q - 1) := by rw [mul_add, mul_one, add_tsub_cancel_left]
    rw [hdiff]
    exact dvd_mul_of_dvd_right halign M
  have hM_le_n : M ≤ n := by
    rw [← hn_eq]
    exact Nat.le_mul_of_pos_right M hQ_pos
  have h2n_eq : (2 : ZMod p) ^ n = (2 : ZMod p) ^ M := by
    have hsplit : n = M + (n - M) := (Nat.add_sub_cancel' hM_le_n).symm
    have h1 : (2 : ZMod p) ^ (n - M) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    rw [hsplit, pow_add, h1, mul_one]
  have hdiv : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp_pf)).trans hn.2
  have hz : ((2 : ZMod p) ^ n - k : ZMod p) = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdiv
    simpa [Int.cast_sub, Int.cast_pow] using h0
  rw [h2n_eq] at hz
  have hz' : (((2 : ℤ) ^ M - k : ℤ) : ZMod p) = 0 := by
    simpa [Int.cast_sub, Int.cast_pow] using hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz'

private lemma orderOf_dvd_outsideOddCofactor_sub_one_of_equal_order
    {S : Finset ℕ} {n d : ℕ}
    (hd : ∀ p ∈ n.primeFactors \ insert 2 S, orderOf (2 : ZMod p) = d) :
    ∀ p ∈ n.primeFactors \ insert 2 S,
      orderOf (2 : ZMod p) ∣ outsideOddCofactor S n - 1 := by
  have hmod_one : ∀ q ∈ n.primeFactors \ insert 2 S, q ^ n.factorization q ≡ 1 [MOD d] := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hq_ne2 : q ≠ 2 := fun h => (Finset.mem_sdiff.mp hq).2 (by simp [h])
    have : Fact q.Prime := ⟨hq_pr⟩
    have h2ne0 : (2 : ZMod q) ≠ 0 := fun h => hq_ne2 (by
      have := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h)
      exact (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp this)
    have hd_dvd : d ∣ q - 1 := (hd q hq) ▸ ZMod.orderOf_dvd_card_sub_one h2ne0
    have hq1 : q ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' hq_pr.one_lt.le).mpr hd_dvd).symm
    simpa [one_pow] using hq1.pow (n.factorization q)
  have hprod_one : outsideOddCofactor S n ≡ 1 [MOD d] := by
    unfold outsideOddCofactor
    exact Finset.prod_induction (fun q => q ^ n.factorization q) (fun x => x ≡ 1 [MOD d])
      (fun a b ha hb => by simpa [one_mul] using ha.mul hb)
      (by simp [Nat.ModEq])
      hmod_one
  have hQ_pos : 0 < outsideOddCofactor S n := Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos _
  intro p hp
  rw [hd p hp]
  exact (Nat.modEq_iff_dvd' hQ_pos).mp hprod_one.symm

/-- Track A3 / Track B4 Carmichael & Order-Aligned Outside-Support Finiteness Barrier:
For any `k ∉ {0, -1} ∪ {2^i : i ≥ 0}` and any finite set `S : Finset ℕ`,
there are only finitely many `n ∈ A k` such that every odd prime `p ∉ insert 2 S` dividing `n`
satisfies `orderOf (2 : ZMod p) ∣ outsideOddCofactor S n - 1`.
(Strictly generalizes `finite_mem_A_of_primeFactors_sdiff_card_le_one` and rules out
both equal-order families and AGP-style Carmichael alignments `Q ≡ 1 [MOD lcm ord_p(2)]`.) -/
theorem finite_mem_A_of_order_aligned_outside_support {k : ℤ}
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (S : Finset ℕ) :
    { n : ℕ | n ∈ A k ∧
      ∀ p ∈ n.primeFactors \ insert 2 S,
        orderOf (2 : ZMod p) ∣ outsideOddCofactor S n - 1 }.Finite := by
  have hk1 : k ≠ 1 := by simpa using hk2pow 0
  obtain ⟨Mmax, _, hM_bound⟩ := insideCofactor_le_max hk0 hk1 hkm1 S
  let S' : Finset ℕ := insert 2 (S ∪ Finset.range (2 ^ Mmax + k.natAbs + 1))
  refine (finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 S').subset ?_
  intro n ⟨hn, halign⟩
  refine ⟨hn, fun p hp_pf => ?_⟩
  by_cases hp_in : p ∈ insert 2 S
  · rcases Finset.mem_insert.mp hp_in with rfl | hpS
    · simp [S']
    · simp [S', hpS]
  · have hp_diff : p ∈ n.primeFactors \ insert 2 S := Finset.mem_sdiff.mpr ⟨hp_pf, hp_in⟩
    have hp_dvd_diff : (p : ℤ) ∣ (2 : ℤ) ^ (insideCofactor S n) - k :=
      peel_aligned_prime_dvd_two_pow_sub hn hp_diff (halign p hp_diff)
    have hne0 : (2 : ℤ) ^ (insideCofactor S n) - k ≠ 0 :=
      sub_ne_zero.mpr (hk2pow _).symm
    have hp_le : p ≤ ((2 : ℤ) ^ (insideCofactor S n) - k).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0))
        (Int.natCast_dvd.mp (by simpa using hp_dvd_diff))
    have hp_bound : p ≤ 2 ^ Mmax + k.natAbs := by
      have htri : ((2 : ℤ) ^ (insideCofactor S n) - k).natAbs ≤
          ((2 : ℤ) ^ (insideCofactor S n)).natAbs + k.natAbs := by
        simpa [sub_eq_add_neg, Int.natAbs_neg] using
          Int.natAbs_add_le ((2 : ℤ) ^ (insideCofactor S n)) (-k)
      have h2M : ((2 : ℤ) ^ (insideCofactor S n)).natAbs = 2 ^ (insideCofactor S n) := by
        rw [Int.natAbs_pow]; simp
      have h2_le : 2 ^ (insideCofactor S n) ≤ 2 ^ Mmax :=
        Nat.pow_le_pow_right (by norm_num) (hM_bound n hn)
      omega
    simp only [S', Finset.mem_insert, Finset.mem_union, Finset.mem_range]
    exact Or.inr (Or.inr (Nat.lt_succ_of_le hp_bound))

/-- Equal-order corollary: for `k ∉ {0, -1} ∪ {2^i : i ≥ 0}` and finite `S`,
the set of `n ∈ A k` whose odd prime factors outside `S` all share a single common
multiplicative order `d` (which may depend on `n`) is finite. -/
theorem finite_mem_A_of_equal_order_outside_support {k : ℤ}
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (S : Finset ℕ) :
    { n : ℕ | n ∈ A k ∧
      ∃ d : ℕ, ∀ p ∈ n.primeFactors \ insert 2 S, orderOf (2 : ZMod p) = d }.Finite := by
  refine (finite_mem_A_of_order_aligned_outside_support hk0 hkm1 hk2pow S).subset ?_
  rintro n ⟨hn, d, hd⟩
  exact ⟨hn, orderOf_dvd_outsideOddCofactor_sub_one_of_equal_order hd⟩

/-- Contrast with `A_two_pow_two_pow_omegaO_eq_two`:
if `k = 2^i` where `i` is NOT a power of `2` (`∀ s, i ≠ 2^s`), then the equal-order
odd-prime family `{n = 2^a * Q ∈ A (2^i)}` with all odd primes of `n` sharing
a common multiplicative order `d` is FINITE. -/
theorem finite_two_pow_equal_order_odd_primes {i : ℕ} (hi : ∀ s : ℕ, i ≠ 2 ^ s) :
    { n : ℕ | n ∈ A ((2 : ℤ) ^ i) ∧
      ∃ d : ℕ, ∀ p ∈ n.primeFactors \ {2}, orderOf (2 : ZMod p) = d }.Finite := by
  have hk2_pos : 0 < 2 ^ i := by positivity
  have hk2_ne0 : (2 : ℤ) ^ i ≠ 0 := by positivity
  have hinside_eq : ∀ n : ℕ, insideCofactor ∅ n =
      if 2 ∈ n.primeFactors then 2 ^ n.factorization 2 else 1 := by
    intro n
    unfold insideCofactor
    split_ifs with h2
    · have heq : n.primeFactors ∩ insert 2 (∅ : Finset ℕ) = {2} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, or_false,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hx ▸ h2, hx⟩⟩
      rw [heq, Finset.prod_singleton]
    · have heq : n.primeFactors ∩ insert 2 (∅ : Finset ℕ) = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, or_false,
          iff_false]
        rintro ⟨hx, rfl⟩
        exact h2 hx
      rw [heq, Finset.prod_empty]
  have hinside_le : ∀ n ∈ A ((2 : ℤ) ^ i), insideCofactor ∅ n ≤ 2 ^ i := by
    intro n hn
    rw [hinside_eq n]
    split_ifs with h2
    · have h2n_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
      have hk_dvd : ((2 ^ n.factorization 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ i :=
        two_pow_dvd_k_of_mem_A hn h2n_dvd
      have hnat_dvd : 2 ^ n.factorization 2 ∣ 2 ^ i := by exact_mod_cast hk_dvd
      exact Nat.le_of_dvd hk2_pos hnat_dvd
    · exact hk2_pos
  have hinside_eq_two_pow : ∀ n : ℕ, ∃ s : ℕ, insideCofactor ∅ n = 2 ^ s := by
    intro n
    rw [hinside_eq n]
    split_ifs
    · exact ⟨n.factorization 2, rfl⟩
    · exact ⟨0, by simp⟩
  by_cases hi_zero : i = 0
  · subst hi_zero
    exact (Set.finite_singleton 1).subset (fun n hn => mem_A_one_iff.mp (by simpa using hn.1))
  have hi_ne1 : (2 : ℤ) ^ i ≠ 1 := by
    intro h
    have h1 : 2 ^ i = 1 := by exact_mod_cast h
    have : 1 < 2 ^ i := one_lt_pow₀ (by norm_num) hi_zero
    omega
  have hi_nem1 : (2 : ℤ) ^ i ≠ -1 := by
    have : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
    omega
  let Mmax : ℕ := 2 ^ i
  let S' : Finset ℕ := insert 2 (Finset.range (2 ^ Mmax + 2 ^ i + 1))
  refine (finite_mem_A_of_primeFactors_subset hk2_ne0 hi_ne1 hi_nem1 S').subset ?_
  intro n ⟨hn, d, hd⟩
  refine ⟨hn, fun p hp_pf => ?_⟩
  by_cases hp2 : p = 2
  · subst hp2; simp [S']
  · have hp_diff : p ∈ n.primeFactors \ insert 2 (∅ : Finset ℕ) :=
      Finset.mem_sdiff.mpr ⟨hp_pf, by simp [hp2]⟩
    have hd' : ∀ q ∈ n.primeFactors \ insert 2 (∅ : Finset ℕ), orderOf (2 : ZMod q) = d :=
      fun q hq => hd q (by simpa using hq)
    have halign := orderOf_dvd_outsideOddCofactor_sub_one_of_equal_order hd' p hp_diff
    have hp_dvd_diff : (p : ℤ) ∣ (2 : ℤ) ^ (insideCofactor ∅ n) - (2 : ℤ) ^ i :=
      peel_aligned_prime_dvd_two_pow_sub hn hp_diff halign
    obtain ⟨s, hs⟩ := hinside_eq_two_pow n
    have hne0 : (2 : ℤ) ^ (insideCofactor ∅ n) - (2 : ℤ) ^ i ≠ 0 := by
      rw [hs]
      intro h0
      have hpow_eq : 2 ^ (2 ^ s) = 2 ^ i := by exact_mod_cast sub_eq_zero.mp h0
      exact hi s (Nat.pow_right_injective (by norm_num) hpow_eq).symm
    have hp_le : p ≤ ((2 : ℤ) ^ (insideCofactor ∅ n) - (2 : ℤ) ^ i).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0))
        (Int.natCast_dvd.mp (by simpa using hp_dvd_diff))
    have hp_bound : p ≤ 2 ^ Mmax + 2 ^ i := by
      have htri : ((2 : ℤ) ^ (insideCofactor ∅ n) - (2 : ℤ) ^ i).natAbs ≤
          ((2 : ℤ) ^ (insideCofactor ∅ n)).natAbs + ((2 : ℤ) ^ i).natAbs := by
        simpa [sub_eq_add_neg, Int.natAbs_neg] using
          Int.natAbs_add_le ((2 : ℤ) ^ (insideCofactor ∅ n)) (-((2 : ℤ) ^ i))
      have h2M : ((2 : ℤ) ^ (insideCofactor ∅ n)).natAbs = 2 ^ (insideCofactor ∅ n) := by
        rw [Int.natAbs_pow]; simp
      have h2i : ((2 : ℤ) ^ i).natAbs = 2 ^ i := by rw [Int.natAbs_pow]; simp
      have h2_le : 2 ^ (insideCofactor ∅ n) ≤ 2 ^ Mmax :=
        Nat.pow_le_pow_right (by norm_num) (hinside_le n hn)
      omega
    simp only [S', Finset.mem_insert, Finset.mem_range]
    exact Or.inr (Nat.lt_succ_of_le hp_bound)

end ProofGen.Erdos479
