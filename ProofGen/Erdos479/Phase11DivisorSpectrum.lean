module

public import ProofGen.Erdos479.Phase9ReciprocalOrders
public import ProofGen.Erdos479.Phase9PrimePairConstruction
public import ProofGen.Erdos479.Phase10ReciprocalNetworks
public import ProofGen.Erdos479.TrackFAnalyticDynamics
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 479: Phase 11 — Self-Log Reciprocal Pairs

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A prime `p` is *admissible* for `k` when `k ∈ ⟨4⟩` modulo `p` (equivalently
`orderOf (k : ZMod p) = orderOf (4 : ZMod p)`), and then the discrete log
`a_p` is the unique `a < orderOf (4 : ZMod p)` with `4^a ≡ k (mod p)`.

The **self-log** phenomenon is the special case where the reciprocal partner
is the discrete log itself: `a_p` is an odd prime and `a_p ∣ 4^p - k`. Since
`p ∣ 4^(a_p) - k` holds by definition of the discrete log, the pair `(p, a_p)`
is automatically reciprocal, and the pair bridges of Phase 8/9 turn it into a
solution:

1. `selfLog_two_mul_mem_A` (even `k`, base `4`): `2 * p * a ∈ A k`.
2. `selfLog_mem_A` (odd `k`, base `2`): `p * a ∈ A k`.
3. `SelfLogSupply` and `selfLogSupply_implies_infinite`: unbounded self-log
   pairs imply `(solutionSet k).Infinite`.
4. Kernel-checked witnesses: `3634 ∈ A (-30)`, `1738 ∈ A 36`,
   `15 ∈ A (-7)`, and `1727 ∈ A 7`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Cast helpers -/

/-- Cast form of `(m : ℤ) ∣ 2 ^ n - k` in `ZMod m`. -/
private lemma selfLog_zmod_pow_eq_of_dvd {k : ℤ} {m n : ℕ}
    (h : (m : ℤ) ∣ (2 : ℤ) ^ n - k) : (2 : ZMod m) ^ n = (k : ZMod m) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 h
  push_cast at hz
  exact sub_eq_zero.mp hz

/-- Reverse cast form: `(2 : ZMod m) ^ n = k` gives `(m : ℤ) ∣ 2 ^ n - k`. -/
private lemma selfLog_int_dvd_of_zmod_pow_eq {k : ℤ} {m n : ℕ}
    (h : (2 : ZMod m) ^ n = (k : ZMod m)) : (m : ℤ) ∣ (2 : ℤ) ^ n - k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h, sub_self]

/-- `4 ^ x = 2 ^ (2 * x)` over the integers. -/
private lemma selfLog_four_pow_eq_two_pow (x : ℕ) :
    (4 : ℤ) ^ x = (2 : ℤ) ^ (2 * x) := by
  rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]

/-! ## 2. Self-log pairs give solutions -/

/-- **Self-log pair, even `k` (base `4`).**
If `k` is even, `p > 2` is prime, `a > 2` is prime, `a < p`,
`4 ^ a ≡ k (mod p)`, and `a ∣ 4 ^ p - k`, then `2 * p * a ∈ A k`.

The hypothesis `a < p` is the only size input needed; for a genuine discrete
log `a = a_p` it follows from `a_p < orderOf (4 : ZMod p) ≤ p - 1`. -/
theorem selfLog_two_mul_mem_A {k : ℤ} {p a : ℕ} (hk_even : Even k)
    (hp : p.Prime) (hp2 : 2 < p) (ha : a.Prime) (ha2 : 2 < a) (hpa : a < p)
    (ha_eq : (4 : ZMod p) ^ a = (k : ZMod p))
    (ha_dvd : (a : ℤ) ∣ (4 : ℤ) ^ p - k) :
    2 * p * a ∈ A k := by
  have hpa_ne : p ≠ a := by omega
  have hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 * a) - k := by
    apply selfLog_int_dvd_of_zmod_pow_eq
    have h : (2 : ZMod p) ^ (2 * a) = (4 : ZMod p) ^ a := by
      rw [pow_mul]
      norm_num
    rw [h, ha_eq]
  have hadvd : (a : ℤ) ∣ (2 : ℤ) ^ (2 * p) - k := by
    rw [← selfLog_four_pow_eq_two_pow p]
    exact ha_dvd
  exact reciprocalTwo_mem_A hk_even hp ha hpa_ne hp2 ha2 hpdvd hadvd

/-- **Self-log pair, odd `k` (base `2`).**
If `p > 2` is prime, `a > 2` is prime, `a < p`,
`2 ^ a ≡ k (mod p)`, and `a ∣ 2 ^ p - k`, then `p * a ∈ A k`. -/
theorem selfLog_mem_A {k : ℤ} {p a : ℕ}
    (hp : p.Prime) (ha : a.Prime) (hpa : a < p)
    (ha_eq : (2 : ZMod p) ^ a = (k : ZMod p))
    (ha_dvd : (a : ℤ) ∣ (2 : ℤ) ^ p - k) :
    p * a ∈ A k := by
  have hpa_ne : p ≠ a := by omega
  have hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ a - k :=
    selfLog_int_dvd_of_zmod_pow_eq ha_eq
  exact trackF_pair_mem_A hp ha hpa_ne ha_dvd hpdvd

/-! ## 3. The smaller prime of a pair is admissible -/

/-- **Admissible partner:** if `p ∈ P_k` and `2 < q < p` is a prime divisor of
`4 ^ p - k`, then `q ∈ P_k` as well.

Indeed `4 ^ p ≡ k (mod q)`, so `k ∈ ⟨4⟩` modulo `q`; and
`orderOf (4 : ZMod q) ∣ q - 1 < p` forces `gcd (orderOf (4 : ZMod q)) p = 1`,
hence `orderOf (k : ZMod q) = orderOf (4 : ZMod q)` by `orderOf_pow'`. -/
theorem prime_dvd_four_pow_sub_mem_admissibleFourPrimes {k : ℤ} {p q : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hq : q.Prime) (hq2 : 2 < q)
    (hqdvd : (q : ℤ) ∣ (4 : ℤ) ^ p - k) (hqlt : q < p) :
    q ∈ admissibleFourPrimes k := by
  obtain ⟨hp_pr, -, -, -⟩ := hp
  have : Fact q.Prime := ⟨hq⟩
  have hk_ne : ¬ (q : ℤ) ∣ k := by
    intro hqk
    have hq4p : (q : ℤ) ∣ (4 : ℤ) ^ p := by
      have h := dvd_add hqdvd hqk
      simpa [sub_add_cancel] using h
    have hq4p_nat : q ∣ 4 ^ p := by
      rw [← Int.natCast_dvd_natCast]
      push_cast
      exact hq4p
    have hq4 : q ∣ 4 := hq.dvd_of_dvd_pow hq4p_nat
    have hq2' : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by simpa using hq4)
    exact hq2.ne' ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
  have h4ne0 : (4 : ZMod q) ≠ 0 := by
    intro hz
    have hq4 : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).1 (by simpa using hz)
    have hq2' : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by simpa using hq4)
    exact hq2.ne' ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
  have h4ord_dvd : orderOf (4 : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h4ne0
  have hgcd : Nat.gcd (orderOf (4 : ZMod q)) p = 1 := by
    have hdvd_p : Nat.gcd (orderOf (4 : ZMod q)) p ∣ p := Nat.gcd_dvd_right _ _
    have hdvd_d : Nat.gcd (orderOf (4 : ZMod q)) p ∣ orderOf (4 : ZMod q) :=
      Nat.gcd_dvd_left _ _
    have hdvd_q1 : Nat.gcd (orderOf (4 : ZMod q)) p ∣ q - 1 := hdvd_d.trans h4ord_dvd
    rcases (Nat.dvd_prime hp_pr).mp hdvd_p with h1 | hp_eq
    · exact h1
    · exfalso
      have hp_dvd : p ∣ q - 1 := hp_eq ▸ hdvd_q1
      have hle : p ≤ q - 1 := Nat.le_of_dvd (by omega) hp_dvd
      omega
  have hk_eq : (k : ZMod q) = (4 : ZMod q) ^ p := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqdvd
    push_cast at hz
    exact (sub_eq_zero.mp hz).symm
  have hordq : orderOf (k : ZMod q) = orderOf (4 : ZMod q) := by
    rw [hk_eq, orderOf_pow' _ hp_pr.pos.ne', hgcd, Nat.div_one]
  exact ⟨hq, hq2, hk_ne, hordq⟩

/-! ## 4. Unbounded self-log supply implies infinitude -/

/-- Unbounded self-log supply for even `k`: for every bound `B` there are
`p > B` and an odd prime `a > 2` with `a < p`, `4 ^ a ≡ k (mod p)`, and
`a ∣ 4 ^ p - k`. -/
def SelfLogSupply (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p a : ℕ, B < p ∧ p.Prime ∧ 2 < p ∧ a.Prime ∧ 2 < a ∧
    a < p ∧ (4 : ZMod p) ^ a = (k : ZMod p) ∧ (a : ℤ) ∣ (4 : ℤ) ^ p - k

/-- **Self-log supply implies infinitude** for even `k ≠ 0`. -/
theorem selfLogSupply_implies_infinite {k : ℤ} (hk_even : Even k) (_hk0 : k ≠ 0)
    (H : SelfLogSupply k) : (solutionSet k).Infinite := by
  have hk1 : k ≠ 1 := by
    obtain ⟨s, hs⟩ := hk_even
    omega
  rw [solutionSet_eq_A hk1]
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨p, a, hBp, hp, hp2, ha, ha2, hpa, ha_eq, ha_dvd⟩ := H B
  refine ⟨2 * p * a, selfLog_two_mul_mem_A hk_even hp hp2 ha ha2 hpa ha_eq ha_dvd, ?_⟩
  have hp_pos : 0 < p := hp.pos
  nlinarith

/-! ## 5. Divisor-spectrum criterion for composite partners -/

/-- **Divisor-spectrum criterion (composite partner).**
Let `k` be even, `p > 2` prime, `a < orderOf (4 : ZMod p)` with
`4 ^ a ≡ k (mod p)`, and let `M > 1` be odd, coprime to `p`, with
`M ∣ 4 ^ p - k` and `M ≡ a (mod orderOf (4 : ZMod p))`.
If the sharpness condition `CompositeSharp p M` holds, then `2 * p * M ∈ A k`.

The residue condition makes `p ∣ 4 ^ M - k` automatic, so this is exactly
Phase 10's `two_mul_prime_mul_composite_mem_A_iff` with that hypothesis
discharged by the divisor spectrum. -/
theorem composite_spectrum_mem_A {k : ℤ} {p M a : ℕ} (hk_even : Even k)
    (hp : p.Prime) (hp2 : 2 < p) (hM : 1 < M) (hM_odd : Odd M)
    (hcop : Nat.Coprime p M)
    (_ha_lt : a < orderOf (4 : ZMod p)) (ha_eq : (4 : ZMod p) ^ a = (k : ZMod p))
    (hMa : M ≡ a [MOD orderOf (4 : ZMod p)])
    (hMdvd : (M : ℤ) ∣ (4 : ℤ) ^ p - k) (hsharp : CompositeSharp p M) :
    2 * p * M ∈ A k := by
  have hM_eq : (4 : ZMod p) ^ M = (4 : ZMod p) ^ a := by
    have h1 : (4 : ZMod p) ^ M = (4 : ZMod p) ^ (M % orderOf (4 : ZMod p)) := by
      conv_lhs => rw [← Nat.div_add_mod M (orderOf (4 : ZMod p))]
      rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    have h2 : (4 : ZMod p) ^ a = (4 : ZMod p) ^ (a % orderOf (4 : ZMod p)) := by
      conv_lhs => rw [← Nat.div_add_mod a (orderOf (4 : ZMod p))]
      rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    rw [h1, h2]
    exact congrArg _ hMa
  have hpdvd : (p : ℤ) ∣ (4 : ℤ) ^ M - k := by
    have hz : (4 : ZMod p) ^ M = (k : ZMod p) := by rw [hM_eq, ha_eq]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hz, sub_self]
  exact (two_mul_prime_mul_composite_mem_A_iff hk_even hp hp2 hM hM_odd hcop
    hpdvd hMdvd).mpr hsharp

/-! ## 6. Fermat-on-base power transfer -/

/-- **Fermat-on-base power transfer.**
If `t ∈ A c`, `r` is prime, `r ∤ t`, and `r ∣ 2 ^ t - c`, then
`r * t ∈ A (c ^ r)`.

This is a genuinely different transfer route from `even_or_odd_power_transfer_mem_A`:
the latter handles a prime `r | m` either by LTE (`r | t`) or by Euler
(`r - 1 | m`), whereas here we use `2 ^ t ≡ c (mod r)` to get
`(2 ^ t) ^ r ≡ c ^ r (mod r)`, with no divisibility of `r - 1` or `t` by `r`. -/
theorem mem_A_prime_mul_of_prime_dvd_two_pow_sub {c : ℤ} {t r : ℕ}
    (hr : r.Prime) (hrt : ¬ r ∣ t) (ht : t ∈ A c)
    (hrdvd : (r : ℤ) ∣ (2 : ℤ) ^ t - c) :
    r * t ∈ A (c ^ r) := by
  obtain ⟨ht_pos, ht_dvd⟩ := ht
  refine ⟨Nat.mul_pos hr.pos ht_pos, ?_⟩
  have hcop : Nat.Coprime r t := (hr.coprime_iff_not_dvd).mpr hrt
  have hcopZ : IsCoprime (r : ℤ) (t : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have h2t_r : (2 : ZMod r) ^ t = (c : ZMod r) := selfLog_zmod_pow_eq_of_dvd hrdvd
  have h2t_t : (2 : ZMod t) ^ t = (c : ZMod t) := selfLog_zmod_pow_eq_of_dvd ht_dvd
  have hr_dvd : (r : ℤ) ∣ (2 : ℤ) ^ (r * t) - c ^ r := by
    apply selfLog_int_dvd_of_zmod_pow_eq (m := r) (n := r * t) (k := c ^ r)
    rw [mul_comm r t, pow_mul, h2t_r]
    push_cast
    ring
  have ht_dvd' : (t : ℤ) ∣ (2 : ℤ) ^ (r * t) - c ^ r := by
    apply selfLog_int_dvd_of_zmod_pow_eq (m := t) (n := r * t) (k := c ^ r)
    rw [mul_comm r t, pow_mul, h2t_t]
    push_cast
    ring
  have hcast : ((r * t : ℕ) : ℤ) = (r : ℤ) * (t : ℤ) := by push_cast; ring
  rw [hcast]
  exact hcopZ.mul_dvd hr_dvd ht_dvd'

/-- **Infinite power transfer from a supply of `r | 2 ^ t - c`.**
If infinitely many `t ∈ A c` are not divisible by the prime `r` and satisfy
`r ∣ 2 ^ t - c`, then `(A (c ^ r)).Infinite`. -/
theorem infinite_pow_of_infinite_prime_dvd_two_pow_sub {c : ℤ} {r : ℕ}
    (hr : r.Prime)
    (hinf : {t : ℕ | t ∈ A c ∧ ¬ r ∣ t ∧ (r : ℤ) ∣ (2 : ℤ) ^ t - c}.Infinite) :
    (A (c ^ r)).Infinite := by
  have hinj : Set.InjOn (fun t => r * t)
      {t : ℕ | t ∈ A c ∧ ¬ r ∣ t ∧ (r : ℤ) ∣ (2 : ℤ) ^ t - c} :=
    fun x _ y _ hxy => Nat.mul_left_cancel hr.pos hxy
  refine (hinf.image hinj).mono ?_
  rintro _ ⟨t, ⟨htA, hrt, hrtdvd⟩, rfl⟩
  exact mem_A_prime_mul_of_prime_dvd_two_pow_sub hr hrt htA hrtdvd

/-! ## 7. Kernel-checked witnesses -/

/-- Self-log witness at `k = -30`: `3634 = 2 * 79 * 23 ∈ A (-30)`
(`4 ^ 23 ≡ -30 (mod 79)` and `23 ∣ 4 ^ 79 + 30`). -/
theorem selfLog_witness_neg_thirty : 3634 ∈ A (-30) := by
  have h := selfLog_two_mul_mem_A (k := -30) (p := 79) (a := 23)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- Self-log witness at `k = 36`: `1738 = 2 * 79 * 11 ∈ A 36`
(`4 ^ 11 ≡ 36 (mod 79)` and `11 ∣ 4 ^ 79 - 36`). -/
theorem selfLog_witness_thirty_six : 1738 ∈ A 36 := by
  have h := selfLog_two_mul_mem_A (k := 36) (p := 79) (a := 11)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- Odd self-log witness at `k = -7`: `15 = 5 * 3 ∈ A (-7)`
(`2 ^ 3 ≡ -7 (mod 5)` and `3 ∣ 2 ^ 5 + 7`). -/
theorem selfLog_witness_neg_seven : 15 ∈ A (-7) := by
  have h := selfLog_mem_A (k := -7) (p := 5) (a := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- Odd self-log witness at `k = 7`: `1727 = 157 * 11 ∈ A 7`
(`2 ^ 11 ≡ 7 (mod 157)` and `11 ∣ 2 ^ 157 - 7`). -/
theorem selfLog_witness_seven : 1727 ∈ A 7 := by
  have h := selfLog_mem_A (k := 7) (p := 157) (a := 11)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- Concrete instance of the Fermat-on-base transfer:
`13 ∣ 2 ^ 1727 - 7` and `1727 ∈ A 7`, `13 ∤ 1727`, hence
`13 * 1727 ∈ A (7 ^ 13)`. -/
theorem powerTransfer_witness : 13 * 1727 ∈ A (7 ^ 13) := by
  apply mem_A_prime_mul_of_prime_dvd_two_pow_sub (c := 7) (t := 1727) (r := 13)
    (by norm_num) (by decide) selfLog_witness_seven
  apply selfLog_int_dvd_of_zmod_pow_eq
  have h12 : (2 : ZMod 13) ^ 12 = 1 := by decide
  rw [show (1727 : ℕ) = 12 * 143 + 11 by norm_num, pow_add, pow_mul, h12, one_pow,
    one_mul]
  decide

end ProofGen.Erdos479
