module

public import ProofGen.Erdos479.LocalObstructions
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Prod

/-!
# Erdős Problem 479: New Structural Obstruction and Barrier Theorems

We formalize two sharp structural theorems explaining the boundaries of known
proof strategies:

1. `odd_prime_pow_dvd_k_pow_pred_sub_one` and `finite_mem_A_of_primeFactors_subset`:
   For every `k ∉ {-1, 0, 1}` and every `n ∈ A k`:
   - `2 ^ v_2(n) ∣ k` (so `2 ^ v_2(n) ≤ k.natAbs`), and
   - for every odd prime `p`, `p ^ v_p(n) ∣ k ^ (p - 1) - 1`!
   Consequently, for any finite set of primes `S`, `{ n ∈ A k | n.primeFactors ⊆ S }` is finite.
   Thus any infinite subset of `A k` (`k ∉ {-1, 0, 1}`) must introduce infinitely many
   distinct prime factors.

2. `finite_fixed_cofactor_prime_of_not_two_pow`:
   For every `k : ℤ` that is not of the form `(2 : ℤ) ^ i` (`i : ℕ`) and every fixed
   cofactor `M ≥ 1`, the set `{ p : ℕ | p.Prime ∧ ¬ p ∣ M ∧ M * p ∈ A k }` is finite.
   Thus fixed-cofactor constructions `n = M * p` (as used by Tang for `k = 2^i`)
   cannot yield infinitely many solutions for any `k ≠ 2^i`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- If `n ∈ A k`, `p` is an odd prime, and `p ^ a ∣ n`, then `(p ^ a : ℤ) ∣ k ^ (p - 1) - 1`.
Proof: `(2 ^ n) ^ (p - 1) ≡ 1 [ZMOD p^a]` by Euler's theorem since `φ(p^a) = p^(a-1)*(p-1)`
divides `n * (p - 1)` whenever `p ^ a ∣ n`. -/
theorem odd_prime_pow_dvd_k_pow_pred_sub_one {k : ℤ} {n p a : ℕ}
    (hn : n ∈ A k) (hp : p.Prime) (hp2 : p ≠ 2) (hpa : p ^ a ∣ n) :
    ((p ^ a : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  obtain ⟨u, rfl⟩ := hpa
  have h2n_mod : (2 : ℤ) ^ (p ^ a * u) ≡ k [ZMOD ((p ^ a : ℕ) : ℤ)] := by
    have hdiv : ((p ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (p ^ a * u) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right (p ^ a) u)).trans hn.2
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdiv)
  have hpow_k : (2 : ℤ) ^ (p ^ a * u * (p - 1)) ≡ k ^ (p - 1) [ZMOD ((p ^ a : ℕ) : ℤ)] := by
    simpa [pow_mul] using h2n_mod.pow (p - 1)
  have hcop : Nat.Coprime 2 (p ^ a) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm)).pow_right a
  have heul : (2 : ℕ) ^ (p ^ a).totient ≡ 1 [MOD p ^ a] := Nat.ModEq.pow_totient hcop
  have htot : (p ^ a).totient = p ^ (a - 1) * (p - 1) := Nat.totient_prime_pow hp ha
  have htot_dvd : (p ^ a).totient ∣ p ^ a * u * (p - 1) := by
    rw [htot]
    have hpow_dvd : p ^ (a - 1) ∣ p ^ a := pow_dvd_pow p (Nat.sub_le a 1)
    calc p ^ (a - 1) * (p - 1)
        ∣ p ^ a * (p - 1) := mul_dvd_mul_right hpow_dvd (p - 1)
      _ ∣ p ^ a * u * (p - 1) := by
          rw [mul_assoc (p ^ a) u (p - 1), mul_comm u (p - 1), ← mul_assoc]
          exact dvd_mul_right _ u
  obtain ⟨t, ht⟩ := htot_dvd
  have h2_nat : (2 : ℕ) ^ (p ^ a * u * (p - 1)) ≡ 1 [MOD p ^ a] := by
    rw [ht, pow_mul]
    simpa [one_pow] using heul.pow t
  have h2_int : (2 : ℤ) ^ (p ^ a * u * (p - 1)) ≡ 1 [ZMOD ((p ^ a : ℕ) : ℤ)] := by
    exact_mod_cast h2_nat
  exact (h2_int.symm.trans hpow_k).dvd

private lemma k_pow_pred_sub_one_ne_zero {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {p : ℕ} (hp : p.Prime) : k ^ (p - 1) - 1 ≠ 0 := by
  intro h0
  have h1 : k ^ (p - 1) = 1 := sub_eq_zero.mp h0
  have habs : k.natAbs ^ (p - 1) = 1 := by
    rw [← Int.natAbs_pow, h1]
    rfl
  have hp1 : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hp1
  rcases Int.natAbs_eq k with hk | hk
  · exact hk1 (by omega)
  · exact hkm1 (by omega)

/-- If `k ∉ {-1, 0, 1}`, then for any finite set of primes `S`, there are only finitely
many `n ∈ A k` whose prime factors all lie in `S`. -/
theorem finite_mem_A_of_primeFactors_subset {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (S : Finset ℕ) :
    { n : ℕ | n ∈ A k ∧ n.primeFactors ⊆ S }.Finite := by
  let B : ℕ → ℕ := fun p =>
    if p = 2 then k.natAbs
    else if p.Prime then (k ^ (p - 1) - 1).natAbs
    else 1
  have hB_pos : ∀ p, 1 ≤ B p := by
    intro p
    dsimp only [B]
    split_ifs with h2 hp
    · exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
    · exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (k_pow_pred_sub_one_ne_zero hk1 hkm1 hp))
    · exact le_rfl
  refine (Set.finite_Iic (∏ p ∈ S, B p)).subset ?_
  intro n ⟨hn, hnS⟩
  change n ≤ ∏ p ∈ S, B p
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Nat.prod_primeFactors_pow_factorization hn.1.ne'
  rw [hprod]
  have hterm : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ B p := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpow_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    dsimp only [B]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte]
      have hdvd_k : ((2 ^ n.factorization 2 : ℕ) : ℤ) ∣ k :=
        two_pow_dvd_k_of_mem_A hn hpow_dvd
      have hnat : 2 ^ n.factorization 2 ∣ k.natAbs :=
        Int.natCast_dvd.mp (by simpa using hdvd_k)
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)) hnat
    · simp only [hp2, ↓reduceIte, hp]
      have hdvd_k : ((p ^ n.factorization p : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 :=
        odd_prime_pow_dvd_k_pow_pred_sub_one hn hp hp2 hpow_dvd
      have hnat : p ^ n.factorization p ∣ (k ^ (p - 1) - 1).natAbs :=
        Int.natCast_dvd.mp (by simpa using hdvd_k)
      exact Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (k_pow_pred_sub_one_ne_zero hk1 hkm1 hp)))
        hnat
  calc ∏ p ∈ n.primeFactors, p ^ n.factorization p
      ≤ ∏ p ∈ n.primeFactors, B p := Finset.prod_le_prod hterm
    _ ≤ ∏ p ∈ S, B p := Finset.prod_le_prod_of_subset_of_one_le hnS (fun p _ _ => hB_pos p)

/-- Fixed-cofactor barrier: if `k` is NOT a non-negative power of `2`
(`∀ i : ℕ, k ≠ 2 ^ i`), then for any fixed `M ≥ 1`, there are only finitely many
primes `p ∤ M` such that `M * p ∈ A k`.
In particular, Tang's `n = i * p` construction cannot yield infinitely many solutions
for `k ≠ 2^i`. -/
theorem finite_fixed_cofactor_prime_of_not_two_pow {k : ℤ}
    (hk : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) {M : ℕ} (_hM : 0 < M) :
    { p : ℕ | p.Prime ∧ ¬ p ∣ M ∧ M * p ∈ A k }.Finite := by
  have hne : (2 : ℤ) ^ M - k ≠ 0 := by
    intro h0
    exact hk M (sub_eq_zero.mp h0).symm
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

end ProofGen.Erdos479
