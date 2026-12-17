module

public import ProofGen.Erdos479.ReductionAudit
public import ProofGen.Erdos479.OrderLiftingAndShift
public import ProofGen.Erdos479.TransferAndMultiplicity
public import ProofGen.Erdos479.Phase6LiftingDichotomy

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

/-! ## 2. Power transfer meets the lifting dichotomy:

`W_c^* ⊆ W_{c^m}^*`, its converse for `q ∤ m / gcd(ord_q(c), m)`, infinitude
transfer, and the gap-prime transfer exponent. -/

/-- Arithmetic identity behind both monotonicity directions:
`m * (d / gcd(d,m)) = d * (m / gcd(d,m))`. -/
private lemma mul_div_gcd_eq {d m : ℕ} (hm : 0 < m) :
    m * (d / Nat.gcd d m) = d * (m / Nat.gcd d m) := by
  have hgpos : 0 < Nat.gcd d m := Nat.gcd_pos_of_pos_right d hm
  have hkey : (m * (d / Nat.gcd d m)) * Nat.gcd d m =
      (d * (m / Nat.gcd d m)) * Nat.gcd d m := by
    calc (m * (d / Nat.gcd d m)) * Nat.gcd d m
        = m * ((d / Nat.gcd d m) * Nat.gcd d m) := by ring
      _ = m * d := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d m)]
      _ = d * m := by ring
      _ = d * ((m / Nat.gcd d m) * Nat.gcd d m) := by
          rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d m)]
      _ = (d * (m / Nat.gcd d m)) * Nat.gcd d m := by ring
  exact mul_right_cancel₀ hgpos.ne' hkey

/-- `ord_q(c^m) = ord_q(c) / gcd(ord_q(c), m)` as an integer cast. -/
private lemma orderOf_intCast_pow {c : ℤ} {m q : ℕ} (hm : m ≠ 0) :
    orderOf ((c ^ m : ℤ) : ZMod q) =
      orderOf (c : ZMod q) / Nat.gcd (orderOf (c : ZMod q)) m := by
  have hcast : ((c ^ m : ℤ) : ZMod q) = (c : ZMod q) ^ m := by push_cast; ring
  rw [hcast]; exact orderOf_pow' _ hm

/-- **Monotonicity of `W^*` under power transfer:** `W_c^* ⊆ W_{c^m}^*`
for every `m ≥ 1`.  (If `q^2 ∣ c^{ord_q(c)} - 1` then
`q^2 ∣ (c^m)^{ord_q(c^m)} - 1`, since `ord_q(c^m) * m` is a multiple of
`ord_q(c)`.) -/
theorem wieferichOrderPrimes_subset_pow {c : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    wieferichOrderPrimes c ⊆ wieferichOrderPrimes (c ^ m) := by
  have hmpos : 0 < m := hm
  intro q hq
  obtain ⟨hqprime, hq2, hqc, hdvd⟩ := hq
  refine ⟨hqprime, hq2, ?_, ?_⟩
  · intro hpow
    apply hqc
    have hnat : q ∣ (c ^ m).natAbs := Int.natCast_dvd.mp (by simpa using hpow)
    rw [Int.natAbs_pow] at hnat
    exact Int.natCast_dvd.mpr (hqprime.dvd_of_dvd_pow hnat)
  · set d := orderOf (c : ZMod q) with hd
    have hordpow : orderOf ((c ^ m : ℤ) : ZMod q) = d / Nat.gcd d m :=
      orderOf_intCast_pow (by omega : m ≠ 0)
    rw [hordpow]
    have hceq : (c ^ m) ^ (d / Nat.gcd d m) = (c ^ d) ^ (m / Nat.gcd d m) := by
      rw [← pow_mul, mul_div_gcd_eq hmpos, pow_mul]
    rw [hceq]
    exact hdvd.trans (sub_one_dvd_pow_sub_one (c ^ d) (m / Nat.gcd d m))

/-- **Converse monotonicity (per prime):** if `q ∈ W_{c^m}^*` and
`q ∤ m / gcd(ord_q(c), m)`, then `q ∈ W_c^*`.  Writing
`(c^m)^{ord_q(c^m)} = (c^{ord_q(c)})^s` with `s = m / gcd(ord_q(c), m)`,
the geometric sum `∑_{i<s} (c^d)^i ≡ s ≢ 0 [MOD q]` is prime to `q`, so
`q^2 ∣ (c^d)^s - 1` forces `q^2 ∣ c^d - 1`. -/
theorem mem_wieferichOrderPrimes_pow_imp_mem_wieferichOrderPrimes_of_not_dvd
    {c : ℤ} {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hnot : ¬ q ∣ m / Nat.gcd (orderOf (c : ZMod q)) m)
    (h : q ∈ wieferichOrderPrimes (c ^ m)) :
    q ∈ wieferichOrderPrimes c := by
  have hmpos : 0 < m := hm
  obtain ⟨-, -, hpcm, hdvd⟩ := h
  have hpc : ¬ (q : ℤ) ∣ c := fun hc =>
    hpcm (hc.trans (dvd_pow_self c (by omega : m ≠ 0)))
  refine ⟨hq, hq2, hpc, ?_⟩
  set d := orderOf (c : ZMod q) with hd
  set s := m / Nat.gcd d m with hs
  have hordpow : orderOf ((c ^ m : ℤ) : ZMod q) = d / Nat.gcd d m :=
    orderOf_intCast_pow (by omega : m ≠ 0)
  have hceq : (c ^ m) ^ orderOf ((c ^ m : ℤ) : ZMod q) = (c ^ d) ^ s := by
    rw [hordpow, ← pow_mul, mul_div_gcd_eq hmpos, pow_mul]
  rw [hceq] at hdvd
  -- Factor `(c^d)^s - 1 = (c^d - 1) * S` and show `q ∤ S`.
  set S : ℤ := ∑ i ∈ Finset.range s, (c ^ d) ^ i with hS
  have hfact : (c ^ d) ^ s - 1 = (c ^ d - 1) * S := by
    have hgeom := geom_sum_mul (c ^ d) s
    rw [mul_comm] at hgeom
    exact hgeom.symm
  have hSd' : (c : ZMod q) ^ d = 1 := pow_orderOf_eq_one _
  have hcastS : (S : ZMod q) = (s : ZMod q) := by
    have hsum : (S : ZMod q) = ∑ i ∈ Finset.range s, (1 : ZMod q) := by
      rw [hS]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ((c : ZMod q) ^ d) ^ i = 1 := by rw [hSd', one_pow]
      simpa [pow_mul] using h1
    rw [hsum]
    simp
  have hqS : ¬ q ∣ S.natAbs := by
    intro hqS
    have hqS_int : (q : ℤ) ∣ S := Int.natCast_dvd.mpr hqS
    have hz : (S : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd S q).2 hqS_int
    rw [hcastS] at hz
    have hqs : q ∣ s := (ZMod.natCast_eq_zero_iff s q).1 hz
    exact hnot hqs
  have hcop : Nat.Coprime (q ^ 2) S.natAbs :=
    (hq.coprime_iff_not_dvd.mpr hqS).pow_left 2
  have hdvd_nat : q ^ 2 ∣ (c ^ d - 1).natAbs * S.natAbs := by
    have hdvd2 := hdvd
    rw [hfact] at hdvd2
    have h2 := Int.natCast_dvd.mp hdvd2
    rwa [Int.natAbs_mul] at h2
  have hfinal : q ^ 2 ∣ (c ^ d - 1).natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
  exact Int.natCast_dvd.mpr hfinal

/-- **Per-prime iff:** under `q ∤ m / gcd(ord_q(c), m)`,
`q ∈ W_{c^m}^* ↔ q ∈ W_c^*`. -/
theorem mem_wieferichOrderPrimes_pow_iff_of_not_dvd {c : ℤ} {m q : ℕ}
    (hm : 1 ≤ m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hnot : ¬ q ∣ m / Nat.gcd (orderOf (c : ZMod q)) m) :
    q ∈ wieferichOrderPrimes (c ^ m) ↔ q ∈ wieferichOrderPrimes c :=
  ⟨fun h => mem_wieferichOrderPrimes_pow_imp_mem_wieferichOrderPrimes_of_not_dvd
      hm hq hq2 hnot h,
    fun h => wieferichOrderPrimes_subset_pow hm h⟩

/-- **Infinitude of `W^*` is power-transfer invariant:** for `m ≥ 1`,
`W_{c^m}^*` is infinite iff `W_c^*` is.  (Forward: discard the finitely many
`q ≤ m`, where `q ∤ m / gcd(ord_q(c), m)` holds since the quotient is a
positive integer `≤ m < q`.) -/
theorem wieferichOrderPrimes_pow_infinite_iff {c : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    (wieferichOrderPrimes (c ^ m)).Infinite ↔ (wieferichOrderPrimes c).Infinite := by
  have hmpos : 0 < m := hm
  constructor
  · intro hinf
    have hsub : wieferichOrderPrimes (c ^ m) \ Set.Iic m ⊆ wieferichOrderPrimes c := by
      rintro q ⟨hqW, hqnot⟩
      simp only [Set.mem_Iic, not_le] at hqnot
      have hspos : 0 < m / Nat.gcd (orderOf (c : ZMod q)) m :=
        Nat.div_pos (Nat.le_of_dvd hmpos (Nat.gcd_dvd_right _ _))
          (Nat.gcd_pos_of_pos_right _ hmpos)
      have hnot : ¬ q ∣ m / Nat.gcd (orderOf (c : ZMod q)) m := fun hdvdq => by
        have hle := Nat.le_of_dvd hspos hdvdq
        have hle2 := Nat.div_le_self m (Nat.gcd (orderOf (c : ZMod q)) m)
        omega
      exact mem_wieferichOrderPrimes_pow_imp_mem_wieferichOrderPrimes_of_not_dvd
        hm hqW.1 hqW.2.1 hnot hqW
    exact (hinf.sdiff (Set.finite_Iic m)).mono hsub
  · intro hinf
    exact hinf.mono (wieferichOrderPrimes_subset_pow hm)

/-- **Refined dichotomy under power transfer:** if `W_c^*` is finite and
`A(c^m)` is infinite, then `outsideOrderIndex` is unbounded on `A(c^m)`
(the second dichotomy branch is excluded by infinitude invariance of `W^*`). -/
theorem unbounded_outsideOrderIndex_pow_of_finite_wieferich {c : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (h0 : c ^ m ≠ 0) (h1 : c ^ m ≠ 1) (hm1 : c ^ m ≠ -1)
    (hWfin : (wieferichOrderPrimes c).Finite)
    (hinf : (A (c ^ m)).Infinite) :
    ∀ B : ℕ, ∃ n ∈ A (c ^ m), B < outsideOrderIndex n := by
  rcases infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes
      h0 h1 hm1 hinf with h | h
  · exact h
  · exfalso
    have hsub : { p : ℕ | p ∈ wieferichOrderPrimes (c ^ m) ∧
        ∃ n ∈ A (c ^ m), p ^ 2 ∣ n } ⊆ wieferichOrderPrimes (c ^ m) :=
      fun _ hp => hp.1
    have hfinpow : (wieferichOrderPrimes (c ^ m)).Finite :=
      Set.not_infinite.mp (fun hinfpow =>
        (Set.not_infinite.mpr hWfin)
          ((wieferichOrderPrimes_pow_infinite_iff hm).mp hinfpow))
    exact (Set.not_infinite.mpr (hfinpow.subset hsub)) h

/-- **Aligned-transfer form:** if `A c` has infinitely many elements aligned
for exponent `m` (the hypothesis of `power_transfer_infinite_of_infinite_A`)
and `W_c^*` is finite, then `outsideOrderIndex` is unbounded on `A(c^m)`. -/
theorem unbounded_outsideOrderIndex_pow_of_aligned_infinite {c : ℤ} {m : ℕ}
    (hc0 : c ≠ 0) (hm : 1 ≤ m) (h2c : 2 ∣ m → Even c)
    (hcm0 : c ^ m ≠ 0) (hcm1 : c ^ m ≠ 1) (hcm_1 : c ^ m ≠ -1)
    (hWfin : (wieferichOrderPrimes c).Finite)
    (hinf : { t : ℕ | t ∈ A c ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
      ¬ (p : ℤ) ∣ c ∧ orderOf ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹) ∣ m }.Infinite) :
    ∀ B : ℕ, ∃ n ∈ A (c ^ m), B < outsideOrderIndex n :=
  unbounded_outsideOrderIndex_pow_of_finite_wieferich hm hcm0 hcm1 hcm_1 hWfin
    (power_transfer_infinite_of_infinite_A hc0 hm h2c hinf)

/-- Collapse corollary (Phase 6): for `c^m ∉ {-1, 0, 1}`, infinitude of
`A(c^m)` alone already forces `outsideOrderIndex` unbounded on `A(c^m)`
(`infinite_A_iff_unbounded_outsideOrderIndex`); the finite-`W_c^*`
hypothesis in `unbounded_outsideOrderIndex_pow_of_finite_wieferich` is
therefore unnecessary in hindsight — the `W^*` branch of the Phase 5
dichotomy is eliminated by `orderOf_k_mod_oddPart_eq_outsideOrderIndex`. -/
theorem unbounded_outsideOrderIndex_pow_of_infinite {c : ℤ} {m : ℕ}
    (h0 : c ^ m ≠ 0) (h1 : c ^ m ≠ 1) (hm1 : c ^ m ≠ -1)
    (hinf : (A (c ^ m)).Infinite) :
    ∀ B : ℕ, ∃ n ∈ A (c ^ m), B < outsideOrderIndex n :=
  (infinite_A_iff_unbounded_outsideOrderIndex h0 h1 hm1).mp hinf

/-- Even transfer exponents never work over an odd base: if `¬Even c`,
`2 ∣ m`, and `t ∈ A c`, then `m * t ∉ A(c^m)` (first clause of
`exact_power_transfer_mem_A_iff`).  In particular for `c = ±ℓ^a` with `ℓ`
odd, no even exponent `m` transfers any `t`. -/
theorem not_mul_mem_pow_of_odd_of_two_dvd {c : ℤ} {t m : ℕ}
    (hc0 : c ≠ 0) (hcodd : ¬ Even c) (ht : t ∈ A c) (hm : 1 ≤ m) (h2m : 2 ∣ m) :
    m * t ∉ A (c ^ m) := fun h =>
  hcodd (((exact_power_transfer_mem_A_iff hc0 ht hm).mp h).1 h2m)

/-- **Gap-prime transfer exponent:** for odd prime `ℓ ∣ 2 - k` and
`t ∈ A k`, `ℓ * t ∈ A(k^ℓ) ↔ ord_ℓ(2) ∣ t - 1`.  This is the exact
alignment condition of `exact_power_transfer_mem_A_iff` at the single prime
dividing the exponent `ℓ`, simplified by `k ≡ 2 [MOD ℓ]`: the ratio
`2^t / k` in `ZMod ℓ` is `2^{t-1}`. -/
theorem mem_A_pow_prime_iff_orderOf_two_dvd {k : ℤ} {t ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓk : (ℓ : ℤ) ∣ 2 - k) (ht : t ∈ A k) :
    ℓ * t ∈ A (k ^ ℓ) ↔ orderOf (2 : ZMod ℓ) ∣ t - 1 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h2 : ℓ ∣ 2 := by
      have := Int.natCast_dvd.mp (by simpa using hℓk)
      simpa using this
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2)
  have hkcast : (k : ZMod ℓ) = (2 : ZMod ℓ) := by
    have hz : ((2 - k : ℤ) : ZMod ℓ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).2 hℓk
    push_cast at hz
    exact (sub_eq_zero.mp hz).symm
  have h2ne0 : (2 : ZMod ℓ) ≠ 0 := fun h0 => hℓ2 (by
    have hh := (ZMod.natCast_eq_zero_iff 2 ℓ).1 (by simpa using h0)
    exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hh)
  have hkne : (k : ZMod ℓ) ≠ 0 := by rw [hkcast]; exact h2ne0
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ht1 : 1 ≤ t := ht.1
  have hexact := exact_power_transfer_mem_A_iff hk0 ht hℓ.pos
  constructor
  · intro hmem
    obtain ⟨-, hodd⟩ := hexact.mp hmem
    obtain ⟨-, hordℓ⟩ := hodd ℓ hℓ hℓ2 dvd_rfl
    have hxne : (2 : ZMod ℓ) ^ t * (k : ZMod ℓ)⁻¹ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h2ne0) (inv_ne_zero hkne)
    have hord_dvd_pred : orderOf ((2 : ZMod ℓ) ^ t * (k : ZMod ℓ)⁻¹) ∣ ℓ - 1 :=
      ZMod.orderOf_dvd_card_sub_one hxne
    have hord1 : orderOf ((2 : ZMod ℓ) ^ t * (k : ZMod ℓ)⁻¹) = 1 := by
      rcases (Nat.dvd_prime hℓ).mp hordℓ with h | h
      · exact h
      · exfalso
        have hdvd1 : ℓ ∣ ℓ - 1 := by
          nth_rewrite 1 [← h]
          exact hord_dvd_pred
        have hdvd2 : ℓ ∣ 1 := by
          have hsub := Nat.dvd_sub dvd_rfl hdvd1
          have he1 : ℓ - (ℓ - 1) = 1 := by have := hℓ.two_le; omega
          rwa [he1] at hsub
        exact hℓ.not_dvd_one hdvd2
    have hx1 : (2 : ZMod ℓ) ^ t * (k : ZMod ℓ)⁻¹ = 1 := by
      have hpow := pow_orderOf_eq_one ((2 : ZMod ℓ) ^ t * (k : ZMod ℓ)⁻¹)
      rw [hord1, pow_one] at hpow
      exact hpow
    have h2t : (2 : ZMod ℓ) ^ t = (2 : ZMod ℓ) := by
      have hmul : ((2 : ZMod ℓ) ^ t * (k : ZMod ℓ)⁻¹) * (k : ZMod ℓ) =
          (k : ZMod ℓ) := by rw [hx1, one_mul]
      rw [mul_assoc, inv_mul_cancel₀ hkne, mul_one] at hmul
      rw [hmul, hkcast]
    rw [orderOf_dvd_iff_pow_eq_one]
    have hpow_eq : (2 : ZMod ℓ) ^ t = (2 : ZMod ℓ) ^ (t - 1) * (2 : ZMod ℓ) := by
      conv_lhs => rw [show t = (t - 1) + 1 from (Nat.sub_add_cancel ht1).symm]
      rw [pow_succ]
    rw [hpow_eq] at h2t
    exact mul_right_cancel₀ h2ne0 (by simpa using h2t)
  · intro hord
    refine hexact.mpr ⟨?_, ?_⟩
    · intro h2ℓ
      exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h2ℓ).symm hℓ2
    · intro p hp hp2 hpℓ
      have hpeq : p = ℓ := by
        rcases (Nat.dvd_prime hℓ).mp hpℓ with h | h
        · exact absurd h hp.ne_one
        · exact h
      rw [hpeq]
      refine ⟨not_int_prime_dvd_of_dvd_two_sub hℓ hℓ2 hℓk, ?_⟩
      rw [orderOf_dvd_iff_pow_eq_one]
      have hx1 : (2 : ZMod ℓ) ^ t * (k : ZMod ℓ)⁻¹ = 1 := by
        rw [hkcast]
        have hpow_eq : (2 : ZMod ℓ) ^ t = (2 : ZMod ℓ) ^ (t - 1) * (2 : ZMod ℓ) := by
          conv_lhs => rw [show t = (t - 1) + 1 from (Nat.sub_add_cancel ht1).symm]
          rw [pow_succ]
        have h1 : (2 : ZMod ℓ) ^ (t - 1) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp hord
        rw [hpow_eq, h1, one_mul, mul_inv_cancel₀ h2ne0]
      rw [hx1, one_pow]

/-! ## 3. Prime-power boosting: the two conditions, the valuation cap, and
why pure boosts cannot form an infinite `H_seeded` chain. -/

/-- Factorization at the boosted prime: `(M * p^a).factorization p = a`
when `p` prime and `p ∤ M`. -/
private lemma factorization_mul_prime_pow_eq {M p a : ℕ} (hp : p.Prime)
    (hM : M ≠ 0) (hpM : ¬ p ∣ M) :
    (M * p ^ a).factorization p = a := by
  have h1 : (M * p ^ a).factorization p =
      M.factorization p + (p ^ a).factorization p := by
    rw [Nat.factorization_mul hM (pow_ne_zero a hp.ne_zero), Finsupp.add_apply]
  have hM0 : M.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpM
  have hpow : (p ^ a).factorization p = a := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self hp, mul_one]
  rw [h1, hM0, hpow, zero_add]

/-- Removing the boosted prime from the odd part: if `p` is an odd prime,
`oddPart (M * p^a) / p^a = oddPart M`. -/
private lemma oddPart_mul_prime_pow_div {M p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hM : M ≠ 0) :
    oddPart (M * p ^ a) / p ^ a = oddPart M := by
  have hfac2 : (M * p ^ a).factorization 2 = M.factorization 2 := by
    have h1 : (M * p ^ a).factorization 2 =
        M.factorization 2 + (p ^ a).factorization 2 := by
      rw [Nat.factorization_mul hM (pow_ne_zero a hp.ne_zero), Finsupp.add_apply]
    have h2 : (p ^ a).factorization 2 = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hp.factorization, Finsupp.single_eq_of_ne (show (2 : ℕ) ≠ p from
          fun h => hp2 h.symm), mul_zero]
    rw [h1, h2, add_zero]
  have hdvd : 2 ^ M.factorization 2 ∣ M := Nat.ordProj_dvd M 2
  unfold oddPart
  rw [hfac2, mul_comm M (p ^ a), Nat.mul_div_assoc _ hdvd,
    Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]

/-- **Boost iff, cleaned form.**  For `n = M * p^a ∈ A k` with `p ∤ M`:
`(M * p^a) * p^e ∈ A k` iff **both**
(i) the Wieferich-type valuation condition `p^{a+e} ∣ k^{p-1} - 1`, and
(ii) the order condition `ord_{oddPart M}(k) ∣ p^e - 1`
(the `2`-part of `M` is automatic since `2^{v_2(n)} ∣ k`).
This is `non_coprime_odd_prime_pow_mul_mem_A_iff` with the `p`-part removed. -/
theorem mul_prime_pow_mul_prime_pow_mem_A_iff {k : ℤ} {M p a e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (he : 1 ≤ e) (hpM : ¬ p ∣ M)
    (hn : M * p ^ a ∈ A k) :
    (M * p ^ a) * p ^ e ∈ A k ↔
      ((p ^ (a + e) : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 ∧
        orderOf (k : ZMod (oddPart M)) ∣ p ^ e - 1 := by
  have hMne : M ≠ 0 := by
    rintro rfl
    simp only [zero_mul] at hn
    exact hn.1.ne' rfl
  have hpn : p ∣ M * p ^ a :=
    (dvd_pow_self p (by omega : a ≠ 0)).trans (dvd_mul_left (p ^ a) M)
  have hmul : (M * p ^ a) * p ^ e = p ^ e * (M * p ^ a) := by ring
  rw [hmul, non_coprime_odd_prime_pow_mul_mem_A_iff hn hp hp2 hpn he,
    factorization_mul_prime_pow_eq hp hMne hpM,
    oddPart_mul_prime_pow_div hp hp2 hMne]

/-- **Pure boosts are capped:** `M * p^e ∉ A k` once
`e > v_p(k^{ord_p(k)} - 1)`, for any fixed `M, p` (here `k ∉ {-1, 1}`).
In particular the first boost condition `p^{a+e} ∣ k^{p-1} - 1` can only be
pushed finitely far in the exponent `a + e`. -/
theorem mul_prime_pow_not_mem_A_of_gt_bound {k : ℤ} {M p e : ℕ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : (k ^ orderOf (k : ZMod p) - 1).natAbs.factorization p < e) :
    M * p ^ e ∉ A k := fun hn =>
  not_lt_of_ge (factorization_le_of_pow_dvd_mem_A hk1 hkm1 hp hp2
    (by omega) (dvd_mul_left (p ^ e) M) hn) he

/-- **No infinite pure prime-power chain:** there is no strictly increasing
sequence in `A k` (`k ∉ {-1, 1}`) consisting entirely of numbers
`M * p^{a_i}` with fixed `M` and fixed odd prime `p`.  The exponents `a_i`
would have to increase yet are all `≤ v_p(k^{ord_p(k)} - 1)`. -/
theorem not_pure_prime_pow_chain {k : ℤ} {M p : ℕ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hp : p.Prime) (hp2 : p ≠ 2)
    (f : ℕ → ℕ) (hfA : ∀ i, f i ∈ A k) (hflt : ∀ i, f i < f (i + 1))
    (hform : ∀ i, ∃ a : ℕ, 1 ≤ a ∧ f i = M * p ^ a) : False := by
  choose a ha1 hfa using hform
  have hMpos : 0 < M := by
    have hpos := (hfA 0).1
    rw [hfa 0] at hpos
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hpos; simp at hpos)
  have halt : ∀ i, a i < a (i + 1) := by
    intro i
    by_contra hnot
    push Not at hnot
    have hle : M * p ^ a (i + 1) ≤ M * p ^ a i :=
      Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp.pos hnot)
    rw [← hfa i, ← hfa (i + 1)] at hle
    exact not_lt_of_ge hle (hflt i)
  have hAi : ∀ i, a 0 + i ≤ a i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => have := halt i; omega
  set B := (k ^ orderOf (k : ZMod p) - 1).natAbs.factorization p with hB
  have hcap : ∀ i, a i ≤ B := fun i =>
    factorization_le_of_pow_dvd_mem_A hk1 hkm1 hp hp2 (ha1 i)
      (by rw [hfa i]; exact dvd_mul_left (p ^ a i) M) (hfA i)
  have h1 := hAi (B + 1)
  have h2 := hcap (B + 1)
  have ha0 := ha1 0
  omega

/-- **Connection to `H_seeded_noncoprime_adjoin`:** the infinite chain
provided by `H_seeded_noncoprime_adjoin_iff_chain` can never be a pure
prime-power boost chain (fixed `M`, fixed odd prime `p`): some step must
introduce a new prime factor (or a `2`-power, likewise capped by `v_2(k)`).
Equivalently, seeded adjoining cannot be witnessed by iterating
`adjoin_odd_prime_pow_boost_iff` at a single prime. -/
theorem exists_chain_not_pure_prime_pow_of_H_seeded {k : ℤ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hseed : H_seeded_noncoprime_adjoin k) :
    ∃ f : ℕ → ℕ, (∀ i, f i ∈ A k) ∧ (∀ i, f i < f (i + 1)) ∧
      ¬ ∃ M p : ℕ, p.Prime ∧ p ≠ 2 ∧
        ∀ i, ∃ a : ℕ, 1 ≤ a ∧ f i = M * p ^ a := by
  obtain ⟨f, hfA, -, hflt⟩ := H_seeded_noncoprime_adjoin_iff_chain.mp hseed
  refine ⟨f, hfA, hflt, ?_⟩
  rintro ⟨M, p, hp, hp2, hform⟩
  exact not_pure_prime_pow_chain hk1 hkm1 hp hp2 f hfA hflt hform

/-- **Minimal boost step:** if a boost by `p^e` at `M * p^a` succeeds, then
the multiplicative order of `p` modulo `ord_{oddPart M}(k)` divides `e`.
(Equivalently `ord_{oddPart M}(k) ∣ p^e - 1`, the second boost condition;
in particular `gcd(p, ord_{oddPart M}(k)) = 1`.) -/
theorem orderOf_prime_dvd_of_prime_pow_boost {k : ℤ} {M p a e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (he : 1 ≤ e) (hpM : ¬ p ∣ M)
    (hn : M * p ^ a ∈ A k) (hboost : (M * p ^ a) * p ^ e ∈ A k) :
    orderOf ((p : ZMod (orderOf (k : ZMod (oddPart M))))) ∣ e := by
  have hord : orderOf (k : ZMod (oddPart M)) ∣ p ^ e - 1 :=
    ((mul_prime_pow_mul_prime_pow_mem_A_iff hp hp2 ha he hpM hn).mp hboost).2
  have hpe_gt : 1 < p ^ e := by
    calc (1 : ℕ) < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hordpos : 0 < orderOf (k : ZMod (oddPart M)) :=
    Nat.pos_of_dvd_of_pos hord (by omega)
  have : NeZero (orderOf (k : ZMod (oddPart M))) := ⟨hordpos.ne'⟩
  rw [orderOf_dvd_iff_pow_eq_one]
  have hmodeq : p ^ e ≡ 1 [MOD orderOf (k : ZMod (oddPart M))] :=
    ((Nat.modEq_iff_dvd' (pow_pos hp.pos e)).mpr hord).symm
  have hz1 : ((p ^ e : ℕ) : ZMod (orderOf (k : ZMod (oddPart M)))) = 1 := by
    have h0 : ((p ^ e - 1 : ℕ) : ZMod (orderOf (k : ZMod (oddPart M)))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hord
    rw [Nat.cast_sub (pow_pos hp.pos e), Nat.cast_pow, Nat.cast_one,
      sub_eq_zero] at h0
    rwa [Nat.cast_pow]
  rwa [Nat.cast_pow] at hz1

end ProofGen.Erdos479
