module

public import ProofGen.Erdos479.Statement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Erdős Problem 479: Track 1 — Prime-Adjoining and Composite-Adjoining Lemmas

We formalize the foundational prime-adjoining and coprime-extension lemmas from first
principles, without assuming `gcd(k, n) = 1`:

1. `adjoin_coprime_of_dvd`: If `n ∈ A k`, `0 < m`, `Nat.Coprime n m`,
   `(m : ℤ) ∣ 2 ^ (n * m) - k`, and `k ^ m ≡ k [ZMOD (n : ℤ)]`, then `n * m ∈ A k`.
2. `adjoin_prime_of_dvd`: Specializes to prime `p ∤ n` with `(p : ℤ) ∣ 2 ^ n - k`
   and `k ^ p ≡ k [ZMOD (n : ℤ)]`, proving `n * p ∈ A k` via Fermat's Little Theorem.
3. `pow_modEq_self_of_orderOf_dvd`: When `(k : ZMod n)` has finite order dividing `p - 1`
   (e.g. `IsCoprime k n` and `orderOf (k : ZMod n) ∣ p - 1`), `k ^ p ≡ k [ZMOD (n : ℤ)]`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- General coprime-adjoining lemma: if `n ∈ A k`, `0 < m`, `Nat.Coprime n m`,
`(m : ℤ) ∣ 2 ^ (n * m) - k`, and `k ^ m ≡ k [ZMOD (n : ℤ)]`, then `n * m ∈ A k`. -/
lemma adjoin_coprime_of_dvd {k : ℤ} {n m : ℕ}
    (hn : n ∈ A k) (hm : 0 < m) (hcop : Nat.Coprime n m)
    (hm_dvd : (m : ℤ) ∣ (2 : ℤ) ^ (n * m) - k)
    (hk_pow : k ^ m ≡ k [ZMOD (n : ℤ)]) :
    n * m ∈ A k := by
  refine ⟨Nat.mul_pos hn.1 hm, ?_⟩
  have hcopZ : IsCoprime (n : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  push_cast
  refine hcopZ.mul_dvd ?_ hm_dvd
  have hmod_n : (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] := Int.ModEq.symm (Int.modEq_iff_dvd.mpr hn.2)
  have hpow_n : ((2 : ℤ) ^ n) ^ m ≡ k ^ m [ZMOD (n : ℤ)] := hmod_n.pow m
  rw [← pow_mul] at hpow_n
  exact (hpow_n.trans hk_pow).symm.dvd

/-- Prime-adjoining lemma (Track 1): if `n ∈ A k`, `p` is prime, `p ∤ n`,
`(p : ℤ) ∣ 2 ^ n - k`, and `k ^ p ≡ k [ZMOD (n : ℤ)]`, then `n * p ∈ A k`.
Does NOT require `gcd(k, n) = 1`. -/
theorem adjoin_prime_of_dvd {k : ℤ} {n p : ℕ}
    (hn : n ∈ A k) (hp : p.Prime) (hp_ndvd : ¬ p ∣ n)
    (hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k)
    (hk_pow : k ^ p ≡ k [ZMOD (n : ℤ)]) :
    n * p ∈ A k := by
  have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
  refine adjoin_coprime_of_dvd hn hp.pos hcop ?_ hk_pow
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2n : ((2 : ℤ) ^ n - k : ZMod p) = 0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
    simpa using hz
  have h2n' : (2 : ZMod p) ^ n = (k : ZMod p) := by
    have := sub_eq_zero.mp h2n
    simpa using this
  push_cast
  rw [mul_comm, pow_mul, ZMod.pow_card, h2n', sub_self]

/-- If `1 ≤ p` and `(k : ZMod n) ^ (p - 1) = 1` (for instance, when
`orderOf (k : ZMod n) ∣ p - 1`), then `k ^ p ≡ k [ZMOD (n : ℤ)]`. -/
lemma pow_modEq_self_of_pow_sub_one_eq_one {k : ℤ} {n p : ℕ}
    (hp : 1 ≤ p) (hpow : (k : ZMod n) ^ (p - 1) = 1) :
    k ^ p ≡ k [ZMOD (n : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
  conv_lhs => rw [hp_eq]
  push_cast
  rw [pow_succ, hpow, one_mul]

/-- Order-divisibility criterion for `k ^ p ≡ k [ZMOD (n : ℤ)]`. -/
lemma pow_modEq_self_of_orderOf_dvd {k : ℤ} {n p : ℕ}
    (hp : 1 ≤ p) (hord : orderOf (k : ZMod n) ∣ p - 1) :
    k ^ p ≡ k [ZMOD (n : ℤ)] :=
  pow_modEq_self_of_pow_sub_one_eq_one hp (orderOf_dvd_iff_pow_eq_one.mp hord)

end ProofGen.Erdos479
