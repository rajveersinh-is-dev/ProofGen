module

public import ProofGen.Erdos479.Phase255SignedLinearL2
public import ProofGen.Erdos479.Phase237SignedEquid2
public import ProofGen.Erdos479.Phase15HDBridge
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Erdős Problem 479: Phase 275 — the two-adic split (M2)

Formalises M2.1–M2.2 of `research/wave21/SIGNED_BUDGET_NEXT.md` §M2: on the
`+` side `q ∣ 2 ^ (p − 1) + 1` of the base-2 splitting
`4 ^ (p−1) − 1 = (2 ^ (p−1) − 1)(2 ^ (p−1) + 1)`, the `2`-adic valuation of the
order of `4` modulo a retained prime `q` is exactly that of `p − 1`.

## Refuted targets (M2.3–M2.5)

The remaining statements of §M2 are **false as written**; they conflate the
`2`-part of the modulus `d = ordFour p` with the `2`-part of the unit group
`(ZMod d)ˣ`, whose order `φ(d)` is even whenever `d > 2` (even for odd `d`).

* M2.3 (`char_eq_one_of_twoPowOrder_of_dvd_two_pow_add_one`): at `p = 13`,
  `q = 17` one has `d = ordFour 13 = 6`, `q ∣ 2 ^ 12 + 1` and `q ∈
  bigPrimeDivsFour`, but the order-`2` character `χ` mod `6` satisfies
  `χ (17) = χ (5) = -1 ≠ 1`.
* M2.4 (`re_charSum_twoPart_eq`): at `p = 7` (`d = 3`, `bigPrimeDivs = {13}`)
  the left side is `1` (the order-`2` character gives `χ (13) = χ (1) = 1`)
  while the right side is `0`.
* M2.5 (`twoPowMean_eq_zero_of_odd_ordFour`): at `p = 7`, `d = ordFour 7 = 3`
  is odd but `φ(3) = 2` is even, so the `2`-primary filter is `{1, χ}` with
  `χ` of order `2`; the erased sum is `1 ≠ 0`.

Erdős 479 remains **OPEN**: nothing here claims an infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **M2.1**: `ord_q(2) ∣ 2(p − 1)` for a retained prime. -/
theorem orderOf_two_dvd_two_mul_pred {p q : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) (hq : q ∈ bigPrimeDivsFour (4 : ℤ) p) :
    orderOf (2 : ZMod q) ∣ 2 * (p - 1) := by
  have h4 : (4 : ZMod q) = (2 : ZMod q) ^ 2 := by norm_num
  have hpow : orderOf ((2 : ZMod q) ^ 2) =
      orderOf (2 : ZMod q) / Nat.gcd (orderOf (2 : ZMod q)) 2 :=
    orderOf_pow' (x := (2 : ZMod q)) (n := 2) (by norm_num)
  have hdvd : orderOf (2 : ZMod q) / Nat.gcd (orderOf (2 : ZMod q)) 2 ∣ p - 1 := by
    rw [← hpow, ← h4]
    exact orderOf_four_dvd_pred255 hp hq
  have hg : Nat.gcd (orderOf (2 : ZMod q)) 2 ∣ 2 := Nat.gcd_dvd_right _ _
  have hgn : Nat.gcd (orderOf (2 : ZMod q)) 2 ∣ orderOf (2 : ZMod q) := Nat.gcd_dvd_left _ _
  have hn : orderOf (2 : ZMod q) =
      Nat.gcd (orderOf (2 : ZMod q)) 2 *
        (orderOf (2 : ZMod q) / Nat.gcd (orderOf (2 : ZMod q)) 2) := by
    rw [Nat.mul_div_cancel' hgn]
  rw [hn]
  exact Nat.mul_dvd_mul hg hdvd

/-- **M2.2**: on the `+` side `q ∣ 2 ^ (p − 1) + 1` the `2`-part of
`ord_q(4)` is exactly that of `p − 1`. -/
theorem twoPowPart_orderOf_four_eq_of_dvd_two_pow_add_one {p q : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) (hq : q ∈ bigPrimeDivsFour (4 : ℤ) p)
    (hplus : (q : ℤ) ∣ 2 ^ (p - 1) + 1) :
    (orderOf (4 : ZMod q)).factorization 2 = (p - 1).factorization 2 := by
  obtain ⟨hpPrime, hp2⟩ := mem_admissibleFourPrimes_four237.mp hp
  have hp3 : 3 ≤ p := by omega
  have hN : (4 : ℤ) ^ p - 4 ≠ 0 := by
    have hlt : (4 : ℤ) < (4 : ℤ) ^ p :=
      lt_self_pow₀ (by norm_num) (by omega : 1 < p)
    linarith
  obtain ⟨hqPrime, hpq, -, -⟩ := (mem_bigPrimeDivsFour_iff hN).mp hq
  have hqgt2 : 2 < q := by have := hqPrime.two_le; omega
  have hfact : Fact (2 < q) := ⟨hqgt2⟩
  have hm_ne : p - 1 ≠ 0 := by omega
  -- `2 ^ (p − 1) = −1` in `ZMod q`
  have hx_pow : (2 : ZMod q) ^ (p - 1) = -1 := by
    have h0 : (((2 : ℤ) ^ (p - 1) + 1 : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hplus
    push_cast at h0
    exact add_eq_zero_iff_eq_neg.mp h0
  have hx_2m : (2 : ZMod q) ^ (2 * (p - 1)) = 1 := by
    rw [mul_comm, pow_mul, hx_pow]
    norm_num
  have hn_dvd : orderOf (2 : ZMod q) ∣ 2 * (p - 1) :=
    orderOf_dvd_iff_pow_eq_one.mpr hx_2m
  have hn_not_dvd : ¬ orderOf (2 : ZMod q) ∣ (p - 1) := by
    intro h
    have h1 : (2 : ZMod q) ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hx_pow] at h1
    exact ZMod.neg_one_ne_one h1
  have hd_dvd : orderOf (4 : ZMod q) ∣ (p - 1) := orderOf_four_dvd_pred255 hp hq
  have h4 : (4 : ZMod q) = (2 : ZMod q) ^ 2 := by norm_num
  have hpow : orderOf ((2 : ZMod q) ^ 2) =
      orderOf (2 : ZMod q) / Nat.gcd (orderOf (2 : ZMod q)) 2 :=
    orderOf_pow' (x := (2 : ZMod q)) (n := 2) (by norm_num)
  have hd_eq : orderOf (4 : ZMod q) =
      orderOf (2 : ZMod q) / Nat.gcd (orderOf (2 : ZMod q)) 2 := by
    rw [h4]; exact hpow
  have hn_even : Even (orderOf (2 : ZMod q)) := by
    rcases Nat.even_or_odd (orderOf (2 : ZMod q)) with he | ho
    · exact he
    · exact absurd (ho.coprime_two_right.dvd_of_dvd_mul_left hn_dvd) hn_not_dvd
  have hgcd : Nat.gcd (orderOf (2 : ZMod q)) 2 = 2 :=
    Nat.gcd_eq_right_iff_dvd.mpr hn_even.two_dvd
  have h2d : 2 * orderOf (4 : ZMod q) = orderOf (2 : ZMod q) := by
    rw [hd_eq, hgcd]
    exact Nat.mul_div_cancel' hn_even.two_dvd
  have hd_ne : orderOf (4 : ZMod q) ≠ 0 := by
    intro h
    rw [h] at hd_dvd
    exact hm_ne (Nat.zero_dvd.mp hd_dvd)
  have hnot2d : ¬ 2 * orderOf (4 : ZMod q) ∣ (p - 1) := by
    rw [h2d]; exact hn_not_dvd
  obtain ⟨e, he⟩ := hd_dvd
  have he_ne : e ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact hm_ne he
  have hnot2e : ¬ 2 ∣ e := by
    intro h2dvd
    apply hnot2d
    rw [he]
    have hh := mul_dvd_mul_left (orderOf (4 : ZMod q)) h2dvd
    rwa [mul_comm (orderOf (4 : ZMod q)) 2] at hh
  have he_fac : e.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot2e
  have hm_fac : (p - 1).factorization 2 =
      (orderOf (4 : ZMod q)).factorization 2 := by
    rw [he, Nat.factorization_mul hd_ne he_ne, Finsupp.add_apply, he_fac, add_zero]
  exact hm_fac.symm

end ProofGen.Erdos479
