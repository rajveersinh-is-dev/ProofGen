module

public import ProofGen.Erdos479.ReductionAudit
public import ProofGen.Erdos479.OrderLiftingAndShift
public import ProofGen.Erdos479.TransferAndMultiplicity

/-!
# Erdős Problem 479: Bridge Theorems — Lifting Dichotomy (Track A) × Power Transfer (Track B)

This module synthesizes the Track A lifting dichotomy
(`orderOf_k_prime_pow_eq_of_mem_A`, `wieferichOrderPrimes`, `outsideOrderIndex`)
with the Track B exact power transfer (`exact_power_transfer_mem_A_iff`) and the
non-coprime prime-power boost (`adjoin_odd_prime_pow_boost_iff` /
`non_coprime_odd_prime_pow_mul_mem_A_iff`).  The distinguished prime defining the
special forms `k = ±ℓ^a` and `k = 2 ± ℓ^a` is always called `ℓ`, while `q, p`
denote test primes (dividing `n`, the transfer exponent, or `W_k^*`).

Main bridges proved here:

1. **Valuation cap ⇔ Wieferich membership.**  For odd prime `q`, `q^e ∣ n ∈ A k`
   forces `e ≤ v_q(k^{ord_q(k)} - 1)`; in particular `q^2 ∣ n ∈ A k` iff (⇒)
   forces `q ∈ W_k^* = wieferichOrderPrimes k`.
2. **Distinguished prime for `k = ±ℓ^a`.**  `ℓ ∣ k`, so `ℓ` divides no
   `n ∈ A k`, `ℓ ∉ oddPrimeSupport n` (hence `ℓ` never enters
   `Λ(n)`, `X(n)`, `U(n)`), `ℓ ∉ W_k^*`, and every boost `M * ℓ^a ∈ A k`
   with `a ≥ 1` is vacuous.
3. **Distinguished prime for `k = 2 ± ℓ^a`.**  `ℓ ∣ 2 - k`, `ℓ ∤ k`,
   `ord_ℓ(k) = ord_ℓ(2)`, and — when `ℓ^2 ∣ 2 - k` (i.e. `a ≥ 2`) —
   `ℓ^2 ∈ A k ↔ ℓ ∈ W_k^*`.
4. **Power transfer monotonicity of `W^*`.**  `W_c^* ⊆ W_{c^m}^*` for `m ≥ 1`,
   with the reverse inclusion for those `q` with `q ∤ m / gcd(ord_q(c), m)`
   (in particular for all `q > m`); hence `W_{c^m}^*` is infinite iff `W_c^*`
   is.  Combined with the dichotomy, finiteness of `W_c^*` plus infinitude of
   `A(c^m)` forces `outsideOrderIndex` unbounded on `A(c^m)`.
5. **Gap-prime transfer exponent.**  For `ℓ ∣ 2 - k`, `t ∈ A k`:
   `ℓ * t ∈ A(k^ℓ) ↔ ord_ℓ(2) ∣ t - 1`.
6. **Boost finiteness.**  Pure `p`-power boosting `M * p^a` is capped by
   `v_p(k^{ord_p(k)} - 1)`: no infinite pure prime-power chain exists, so any
   `H_seeded_noncoprime_adjoin` chain must infinitely often leave the
   fixed-`M`, fixed-`p` boost regime.  The boost step `e` must additionally
   satisfy `ord_{oddPart M}(k) ∣ p^e - 1`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 0. Valuation cap and Wieferich membership -/

/-- For `k ∉ {-1, 1}` and `q ∤ k`, `k^{ord_q(k)} - 1 ≠ 0`
(so its `q`-adic factorization is a genuine finite cap). -/
theorem pow_orderOf_sub_one_ne_zero {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {q : ℕ} (hq : q.Prime) (hpk : ¬ (q : ℤ) ∣ k) :
    k ^ orderOf (k : ZMod q) - 1 ≠ 0 := by
  intro h0
  have : Fact q.Prime := ⟨hq⟩
  have hkne0 : (k : ZMod q) ≠ 0 := fun hz =>
    hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd k q).1 hz)
  have hord_pos : 0 < orderOf (k : ZMod q) := by
    obtain ⟨u, hu⟩ := Ne.isUnit hkne0
    have huk : (u : ZMod q) = k := hu
    rw [← huk, orderOf_units]
    exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
  have h1 : k ^ orderOf (k : ZMod q) = 1 := sub_eq_zero.mp h0
  have habs : k.natAbs ^ orderOf (k : ZMod q) = 1 := by
    rw [← Int.natAbs_pow, h1]; rfl
  have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hord_pos.ne'
  rcases Int.natAbs_eq k with hpos | hneg
  · exact hk1 (by omega)
  · exact hkm1 (by omega)

/-- **Exponent cap (Track A × Track B bridge):** if `q^e ∣ n ∈ A k` for an odd
prime `q`, then `e ≤ v_q(k^{ord_q(k)} - 1)`.  This is the valuation form of
`odd_prime_pow_dvd_k_pow_orderOf_sub_one`. -/
theorem factorization_le_of_pow_dvd_mem_A {k : ℤ} {n q e : ℕ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hq : q.Prime) (hq2 : q ≠ 2)
    (he : 1 ≤ e) (hpe : q ^ e ∣ n) (hn : n ∈ A k) :
    e ≤ (k ^ orderOf (k : ZMod q) - 1).natAbs.factorization q := by
  have hqdvd : q ∣ n := (dvd_pow_self q (by omega : e ≠ 0)).trans hpe
  have hpk : ¬ (q : ℤ) ∣ k := fun hpk =>
    not_dvd_of_mem_A_of_odd_prime_dvd_k hq hq2 hpk hn hqdvd
  have hne : k ^ orderOf (k : ZMod q) - 1 ≠ 0 :=
    pow_orderOf_sub_one_ne_zero hk1 hkm1 hq hpk
  have hdvd_nat : q ^ e ∣ (k ^ orderOf (k : ZMod q) - 1).natAbs :=
    Int.natCast_dvd.mp (by simpa using
      odd_prime_pow_dvd_k_pow_orderOf_sub_one hq hq2 he hpe hn)
  exact (Nat.Prime.pow_dvd_iff_le_factorization hq (Int.natAbs_ne_zero.mpr hne)).mp hdvd_nat

/-- If `q^2 ∣ n ∈ A k` for an odd prime `q`, then `q ∈ W_k^*`.  (Converse
direction: `q ∈ W_k^*` is exactly the `q^2`-valuation condition; existence of
`n ∈ A k` with `q^2 ∣ n` is the extra hypothesis in the dichotomy.) -/
theorem mem_wieferichOrderPrimes_of_pow_two_dvd_of_mem_A {k : ℤ} {n q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hn : n ∈ A k) (h : q ^ 2 ∣ n) :
    q ∈ wieferichOrderPrimes k := by
  refine ⟨hq, hq2, ?_, ?_⟩
  · exact fun hpk => not_dvd_of_mem_A_of_odd_prime_dvd_k hq hq2 hpk hn
      ((dvd_pow_self q (by norm_num : (2 : ℕ) ≠ 0)).trans h)
  · exact odd_prime_pow_dvd_k_pow_orderOf_sub_one hq hq2 (by norm_num) h hn

/-! ## 1. Distinguished prime: `k = ±ℓ^a` versus `k = 2 ± ℓ^a` -/

/-- `ℓ ∣ k` when `k = ±ℓ^a` with `a ≥ 1`. -/
private lemma int_prime_dvd_of_prime_pow_abs {k : ℤ} {ℓ a : ℕ} (ha : 1 ≤ a)
    (hk : k = (ℓ : ℤ) ^ a ∨ k = -((ℓ : ℤ) ^ a)) : (ℓ : ℤ) ∣ k := by
  rcases hk with rfl | rfl
  · exact dvd_pow_self _ (by omega)
  · exact dvd_neg.mpr (dvd_pow_self _ (by omega))

/-- For `k = ±ℓ^a` (`ℓ` odd prime, `a ≥ 1`), `ℓ` divides no `n ∈ A k`. -/
theorem not_prime_dvd_mem_A_of_prime_pow_abs {k : ℤ} {ℓ a n : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (ha : 1 ≤ a)
    (hk : k = (ℓ : ℤ) ^ a ∨ k = -((ℓ : ℤ) ^ a)) (hn : n ∈ A k) : ¬ ℓ ∣ n :=
  not_dvd_of_mem_A_of_odd_prime_dvd_k hℓ hℓ2
    (int_prime_dvd_of_prime_pow_abs ha hk) hn

/-- For `k = ±ℓ^a`, the distinguished prime `ℓ ∉ W_k^*` (it divides `k`). -/
theorem prime_pow_abs_not_mem_wieferichOrderPrimes {k : ℤ} {ℓ a : ℕ}
    (ha : 1 ≤ a) (hk : k = (ℓ : ℤ) ^ a ∨ k = -((ℓ : ℤ) ^ a)) :
    ℓ ∉ wieferichOrderPrimes k :=
  fun h => h.2.2.1 (int_prime_dvd_of_prime_pow_abs ha hk)

/-- For `k = ±ℓ^a` and `n ∈ A k`, `ℓ ∉ oddPrimeSupport n`: the distinguished
prime never contributes to `Λ(n)`, hence not to `X(n)` or `U(n)` either. -/
theorem prime_pow_abs_not_mem_oddPrimeSupport {k : ℤ} {ℓ a n : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (ha : 1 ≤ a)
    (hk : k = (ℓ : ℤ) ^ a ∨ k = -((ℓ : ℤ) ^ a)) (hn : n ∈ A k) :
    ℓ ∉ oddPrimeSupport n := fun h =>
  not_prime_dvd_mem_A_of_prime_pow_abs hℓ hℓ2 ha hk hn
    (Nat.dvd_of_mem_primeFactors (mem_oddPrimeSupport.mp h).1)

/-- For `k = ±ℓ^a`, every same-prime boost is vacuous: `M * ℓ^a ∉ A k`
for any `M` and `a ≥ 1`. -/
theorem mul_prime_pow_abs_not_mem_A {k : ℤ} {ℓ a M : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (ha : 1 ≤ a)
    (hk : k = (ℓ : ℤ) ^ a ∨ k = -((ℓ : ℤ) ^ a)) : M * ℓ ^ a ∉ A k := fun hn =>
  not_prime_dvd_mem_A_of_prime_pow_abs hℓ hℓ2 ha hk hn
    ((dvd_pow_self ℓ (by omega : a ≠ 0)).trans (dvd_mul_left (ℓ ^ a) M))

/-- If odd prime `ℓ ∣ 2 - k` (the `k = 2 ± ℓ^a` regime), then `ℓ ∤ k`. -/
theorem not_int_prime_dvd_of_dvd_two_sub {k : ℤ} {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (h : (ℓ : ℤ) ∣ 2 - k) : ¬ (ℓ : ℤ) ∣ k := by
  intro hpk
  have h2 : (ℓ : ℤ) ∣ (2 : ℤ) := by simpa using dvd_add h hpk
  have hnat : ℓ ∣ 2 := Int.natCast_dvd.mp (by simpa using h2)
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hnat)

/-- If `ℓ ∣ 2 - k` then `ord_ℓ(k) = ord_ℓ(2)`. -/
theorem orderOf_eq_orderOf_two_of_dvd_two_sub {k : ℤ} {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h : (ℓ : ℤ) ∣ 2 - k) :
    orderOf (k : ZMod ℓ) = orderOf (2 : ZMod ℓ) := by
  have hz : ((2 - k : ℤ) : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).2 h
  push_cast at hz
  have hk2 : (k : ZMod ℓ) = (2 : ZMod ℓ) := (sub_eq_zero.mp hz).symm
  rw [hk2]

/-- Gap membership: `ℓ ∈ W_k^* ↔ ℓ^2 ∣ k^{ord_ℓ(2)} - 1` when `ℓ ∣ 2 - k`. -/
theorem mem_wieferichOrderPrimes_iff_of_dvd_two_sub {k : ℤ} {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (h : (ℓ : ℤ) ∣ 2 - k) :
    ℓ ∈ wieferichOrderPrimes k ↔
      ((ℓ ^ 2 : ℕ) : ℤ) ∣ k ^ orderOf (2 : ZMod ℓ) - 1 := by
  have hord : orderOf (k : ZMod ℓ) = orderOf (2 : ZMod ℓ) :=
    orderOf_eq_orderOf_two_of_dvd_two_sub hℓ h
  constructor
  · intro hw
    have hdvd := hw.2.2.2
    rw [hord] at hdvd
    exact hdvd
  · intro hdvd
    refine ⟨hℓ, hℓ2, not_int_prime_dvd_of_dvd_two_sub hℓ hℓ2 h, ?_⟩
    rw [hord]
    exact hdvd

/-- **Square at the gap prime:** if `ℓ^2 ∣ 2 - k`, then
`ℓ^2 ∈ A k ↔ ℓ ∈ W_k^*`.  Forward is the valuation cap; backward is
`prime_sq_mem_A_iff` plus `ord_ℓ(2) ∣ ℓ - 1`. -/
theorem prime_sq_mem_A_iff_mem_wieferich_of_sq_dvd_two_sub {k : ℤ} {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (h : (ℓ : ℤ) ∣ 2 - k)
    (hsq : ((ℓ ^ 2 : ℕ) : ℤ) ∣ 2 - k) :
    ℓ ^ 2 ∈ A k ↔ ℓ ∈ wieferichOrderPrimes k := by
  constructor
  · intro hmem
    exact mem_wieferichOrderPrimes_of_pow_two_dvd_of_mem_A hℓ hℓ2 hmem dvd_rfl
  · intro hw
    rw [prime_sq_mem_A_iff hℓ hℓ2]
    have hdvd : ((ℓ ^ 2 : ℕ) : ℤ) ∣ k ^ orderOf (2 : ZMod ℓ) - 1 :=
      (mem_wieferichOrderPrimes_iff_of_dvd_two_sub hℓ hℓ2 h).mp hw
    have h2ne0 : (2 : ZMod ℓ) ≠ 0 := fun h0 => hℓ2 (by
      have hh := (ZMod.natCast_eq_zero_iff 2 ℓ).1 (by simpa using h0)
      exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hh)
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hdvdord : orderOf (2 : ZMod ℓ) ∣ ℓ - 1 :=
      ZMod.orderOf_dvd_card_sub_one h2ne0
    obtain ⟨t, ht⟩ := hdvdord
    set d := orderOf (2 : ZMod ℓ) with hd
    have hkmod : k ≡ (2 : ℤ) [ZMOD ((ℓ ^ 2 : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr hsq
    have hkpowmod : k ^ d ≡ (1 : ℤ) [ZMOD ((ℓ ^ 2 : ℕ) : ℤ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd)
    have h2powmod : (2 : ℤ) ^ d ≡ (1 : ℤ) [ZMOD ((ℓ ^ 2 : ℕ) : ℤ)] :=
      (hkmod.pow d).symm.trans hkpowmod
    have hexp : ℓ = d * t + 1 := by have := hℓ.two_le; omega
    have hℓpow : (2 : ℤ) ^ ℓ ≡ (2 : ℤ) [ZMOD ((ℓ ^ 2 : ℕ) : ℤ)] := by
      have h1 : ((2 : ℤ) ^ d) ^ t ≡ (1 : ℤ) [ZMOD ((ℓ ^ 2 : ℕ) : ℤ)] := by
        simpa using h2powmod.pow t
      have h2 : ((2 : ℤ) ^ d) ^ t * 2 ≡ (2 : ℤ) [ZMOD ((ℓ ^ 2 : ℕ) : ℤ)] := by
        simpa using h1.mul_right (2 : ℤ)
      have heq : (2 : ℤ) ^ ℓ = ((2 : ℤ) ^ d) ^ t * 2 := by
        rw [hexp, pow_add, pow_mul]; simp
      rw [heq]; exact h2
    exact hℓpow.trans hkmod.symm

/-- `ℓ ∈ A (2 + ℓ^a)` (the seed of the prime-power gap, `+` sign). -/
theorem prime_mem_A_two_add_prime_pow {ℓ a : ℕ} (hℓ : ℓ.Prime) (ha : 1 ≤ a) :
    ℓ ∈ A (2 + (ℓ : ℤ) ^ a) := by
  refine (prime_mem_A_iff hℓ).mpr ?_
  rw [show (2 : ℤ) - (2 + (ℓ : ℤ) ^ a) = -((ℓ : ℤ) ^ a) by ring]
  exact dvd_neg.mpr (dvd_pow_self _ (by omega))

/-- `ℓ ∈ A (2 - ℓ^a)` (the seed of the prime-power gap, `-` sign). -/
theorem prime_mem_A_two_sub_prime_pow {ℓ a : ℕ} (hℓ : ℓ.Prime) (ha : 1 ≤ a) :
    ℓ ∈ A (2 - (ℓ : ℤ) ^ a) := by
  refine (prime_mem_A_iff hℓ).mpr ?_
  rw [show (2 : ℤ) - (2 - (ℓ : ℤ) ^ a) = (ℓ : ℤ) ^ a by ring]
  exact dvd_pow_self _ (by omega)

/-- Square criterion at the gap prime for `k = 2 + ℓ^a`, `a ≥ 2`:
`ℓ^2 ∈ A k ↔ ℓ ∈ W_k^*`. -/
theorem prime_sq_mem_A_iff_wieferich_two_add_prime_pow {ℓ a : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (ha : 2 ≤ a) :
    ℓ ^ 2 ∈ A (2 + (ℓ : ℤ) ^ a) ↔ ℓ ∈ wieferichOrderPrimes (2 + (ℓ : ℤ) ^ a) := by
  have h1a : 1 ≤ a := by omega
  have hdvd1 : (ℓ : ℤ) ∣ 2 - (2 + (ℓ : ℤ) ^ a) := by
    rw [show (2 : ℤ) - (2 + (ℓ : ℤ) ^ a) = -((ℓ : ℤ) ^ a) by ring]
    exact dvd_neg.mpr (dvd_pow_self _ (by omega))
  have hdvd2 : ((ℓ ^ 2 : ℕ) : ℤ) ∣ 2 - (2 + (ℓ : ℤ) ^ a) := by
    rw [show (2 : ℤ) - (2 + (ℓ : ℤ) ^ a) = -((ℓ : ℤ) ^ a) by ring]
    refine dvd_neg.mpr ?_
    exact_mod_cast Nat.pow_dvd_pow ℓ ha
  exact prime_sq_mem_A_iff_mem_wieferich_of_sq_dvd_two_sub hℓ hℓ2 hdvd1 hdvd2

/-- Square criterion at the gap prime for `k = 2 - ℓ^a`, `a ≥ 2`:
`ℓ^2 ∈ A k ↔ ℓ ∈ W_k^*`. -/
theorem prime_sq_mem_A_iff_wieferich_two_sub_prime_pow {ℓ a : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (ha : 2 ≤ a) :
    ℓ ^ 2 ∈ A (2 - (ℓ : ℤ) ^ a) ↔ ℓ ∈ wieferichOrderPrimes (2 - (ℓ : ℤ) ^ a) := by
  have h1a : 1 ≤ a := by omega
  have hdvd1 : (ℓ : ℤ) ∣ 2 - (2 - (ℓ : ℤ) ^ a) := by
    rw [show (2 : ℤ) - (2 - (ℓ : ℤ) ^ a) = (ℓ : ℤ) ^ a by ring]
    exact dvd_pow_self _ (by omega)
  have hdvd2 : ((ℓ ^ 2 : ℕ) : ℤ) ∣ 2 - (2 - (ℓ : ℤ) ^ a) := by
    rw [show (2 : ℤ) - (2 - (ℓ : ℤ) ^ a) = (ℓ : ℤ) ^ a by ring]
    exact_mod_cast Nat.pow_dvd_pow ℓ ha
  exact prime_sq_mem_A_iff_mem_wieferich_of_sq_dvd_two_sub hℓ hℓ2 hdvd1 hdvd2

end ProofGen.Erdos479
