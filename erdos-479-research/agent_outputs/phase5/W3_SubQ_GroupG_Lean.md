Convention: `A k : Set ℕ := {n | 1 ≤ n ∧ (n : ℤ) ∣ (2 : ℤ)^n - k}`, `card = Set.encard`, `ω n = n.primeFactors.card`.
```lean
theorem card_A_gt_one_ge_omega_two_sub {k : ℤ} (h1 : k ≠ 1) (h2 : k ≠ 2) :
    1 < (A k).encard ∧ ((2 - k).natAbs.primeFactors.card : ℕ∞) ≤ (A k).encard := by
  -- p ∣ 2-k ⇒ 2^p ≡ 2 ≡ k (mod p), so p ∈ A k and 1 < p; p ↦ p is injective.
  exact ⟨by ..., by ...⟩
theorem orderOf_k_prime_pow_eq_of_mem_A {k : ℤ} {n p e : ℕ}
    (hp : p.Prime) (hpodd : Odd p) (he : 0 < e) (hpe : p ^ e ∣ n)
    (hn : n ∈ A k) (hk : k ∉ ({-1, 0, 1} : Set ℤ)) :
    orderOf (k : ZMod (p ^ e)) = orderOf (k : ZMod p) := by
  -- k ≡ 2^n (mod p^e); orderOf_pow gives order(2^n)=order(2)/gcd(order(2),n).
  -- For odd p, order(2 mod p^e)=order(2 mod p)*p^j (j<e), and p^e ∣ n kills p^j.
  exact ...
theorem shift_step_mem_A_iff {k : ℤ} {s n : ℕ} {u : ℤ}
    (hk : k = (2 : ℤ)^s * u) (hs : s ≤ n) (hn : Odd n) :
    n ∈ A k ↔ (n : ℤ) ∣ (2 : ℤ)^(n - s) - u := by
  -- 2^n-k = 2^s*((2^(n-s))-u); Odd n ⇒ IsCoprime (n:ℤ) (2^s).
  exact Int.dvd_mul_left_iff_coprime ...
theorem shift_order_dvd_u_pow_bound {k : ℤ} {s n p e : ℕ} {u : ℤ}
    (hk : k = (2 : ℤ)^s * u) (hs : s ≤ n) (hp : p.Prime) (hpodd : Odd p)
    (he : 0 < e) (hpe : p ^ e ∣ n) (hn : n ∈ A k) :
    orderOf (u : ZMod (p ^ e)) ∣ orderOf (2 : ZMod (p ^ e)) := by
  -- p^e ∣ n ∣ 2^s*((2^(n-s))-u), p∤2 ⇒ p^e ∣ (2^(n-s))-u, so u = 2^(n-s).
  exact orderOf_pow_dvd ...
```
