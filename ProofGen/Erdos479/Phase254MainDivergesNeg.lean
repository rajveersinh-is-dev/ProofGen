module

public import ProofGen.Erdos479.Phase253APRecip
public import ProofGen.Erdos479.Phase21Base2Bang
public import ProofGen.Erdos479.Phase249Mersenne

/-!
# Erdős Problem 479: Phase 254 — `MainDivergesTwo ((-2) ^ i)` for all `i ≥ 1`

Implementation of `research/wave13/WALL_PPOW4.md` items T1 and T2: the mod-8
forcing engine for `v₂(ord_p 2)` plus the CRT class `p ≡ 2 (mod oddPartN i)`,
assembled into `PPowSubseqTwo ((-2) ^ i)` and hence
`MainDivergesTwo ((-2) ^ i)` for every `i ≥ 1`.

Splitting by the parity of `i` (the sign of `(-2)^i`):

* `i` even: `(-2)^i = 2^i`.  On the class `p ≡ 7 (mod 8)` (so `ord_p(2)` is
  odd) and `p ≡ 2 (mod oddPartN i)` (so no odd prime divisor of `i` divides
  `ord_p(2)`), admissibility is forced; Bang for `2^(p-i) - 1` supplies a
  prime divisor `q > p` because `q = p-i+1` is even and `> 2`.
* `i` odd: `(-2)^i = -2^i`.  On the class `p ≡ 5 (mod 8)` (so `4 ∣ ord_p(2)`,
  whence `-1 = 2^(ord/2)`) and `p ≡ 2 (mod i)`, admissibility is forced;
  the Bang supply `2^(p-i) + 1` of `Phase21Base2Bang` gives `q > p`.

Erdős 479 remains **OPEN**: nothing here claims infinitude of `A k`.
-/

@[expose] public section

open Filter
open Classical
open scoped Topology

namespace ProofGen.Erdos479

/-! ## 1. The mod-8 forcing engine for `v₂(ord_p 2)` -/

/-- For an odd prime `p` at which `2` is a quadratic residue, `ord_p(2)` divides
`p / 2` (Euler's criterion: `2 ^ (p/2) = 1`). -/
theorem orderOf_two_dvd_half_of_isSquare {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsSquare (2 : ZMod p)) : orderOf (2 : ZMod p) ∣ p / 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  have hpow : (2 : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p h2ne0).mp h
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow

/-- **`p % 8 = 7` forces `ord_p(2)` odd**: `2` is a square, so the order divides
the odd number `(p-1)/2 = p/2`. -/
theorem odd_orderOf_two_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 7) :
    Odd (orderOf (2 : ZMod p)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h8
  have hp8 : p = 8 * (p / 8) + 7 := by omega
  have hhalf : p / 2 = 4 * (p / 8) + 3 := by omega
  have hodd : Odd (p / 2) := ⟨2 * (p / 8) + 1, by omega⟩
  exact Odd.of_dvd_nat hodd (orderOf_two_dvd_half_of_isSquare hp hp2
    ((ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h8)))

/-- **`p % 8 = 5` forces `v₂(ord_p(2)) = 2`**: `4 ∣ ord` (else the order would
divide `p/2 = 2u` with `u` odd, contradicting non-residue) and `8 ∤ ord`
(`8 ∤ p-1`). -/
theorem four_dvd_orderOf_two_of_mod_eight_eq_five {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) :
    4 ∣ orderOf (2 : ZMod p) ∧ ¬ 8 ∣ orderOf (2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h8
  have hp8 : p = 8 * (p / 8) + 5 := by omega
  obtain ⟨u, hu, huodd⟩ : ∃ u, p - 1 = 4 * u ∧ Odd u :=
    ⟨2 * (p / 8) + 1, by omega, ⟨p / 8, by ring⟩⟩
  have hp2u : p / 2 = 2 * u := by omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hnot8 : ¬ 8 ∣ orderOf (2 : ZMod p) := by
    intro h
    have h8dvd : 8 ∣ p - 1 := dvd_trans h horddvd
    have hp1mod : (p - 1) % 8 = 4 := by omega
    have h0 : (p - 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8dvd
    omega
  refine ⟨?_, hnot8⟩
  by_contra h4
  have hnsq : ¬ IsSquare (2 : ZMod p) := by
    intro hsq
    rcases (ZMod.exists_sq_eq_two_iff hp2).mp hsq with h1 | h7
    · omega
    · omega
  have hpowne : (2 : ZMod p) ^ (p / 2) ≠ 1 := fun h1 =>
    hnsq ((ZMod.euler_criterion p h2ne0).mpr h1)
  have hndvd : ¬ orderOf (2 : ZMod p) ∣ p / 2 := fun hd =>
    hpowne (orderOf_dvd_iff_pow_eq_one.mp hd)
  apply hndvd
  have ht4u : orderOf (2 : ZMod p) ∣ 4 * u := by
    rw [← hu]
    exact horddvd
  rw [hp2u]
  rcases Nat.even_or_odd (orderOf (2 : ZMod p)) with hte | hto
  · -- `ord = 2 * t₁`, `t₁` odd; cancel the factor `2` and use `t₁` odd
    obtain ⟨t1, ht1⟩ := hte.two_dvd
    rw [ht1] at h4 ht4u ⊢
    have ht1odd : Odd t1 := by
      rcases Nat.even_or_odd t1 with h | h
      · obtain ⟨s, hs⟩ := h
        exact absurd ⟨s, by omega⟩ h4
      · exact h
    have h2u : t1 ∣ 2 * u := by
      obtain ⟨c, hc⟩ := ht4u
      refine ⟨c, ?_⟩
      have h : 2 * (2 * u) = 2 * (t1 * c) := by
        rw [show 2 * (2 * u) = 4 * u by ring, hc]
        ring
      exact Nat.mul_left_cancel (by norm_num : 0 < 2) h
    obtain ⟨d, hd⟩ := ht1odd.coprime_two_right.dvd_of_dvd_mul_left h2u
    exact ⟨d, by rw [hd]; ring⟩
  · -- `ord` odd: it already divides `u` inside `4 * u = 2 * (2 * u)`
    have hcop : Nat.Coprime (orderOf (2 : ZMod p)) 2 := hto.coprime_two_right
    exact hcop.dvd_of_dvd_mul_left (by
      rwa [show 2 * (2 * u) = 4 * u by ring])

/-! ## 2. Odd-part helpers -/

/-- The odd part of a nonzero natural number is odd. -/
theorem odd_oddPartN {i : ℕ} (hi : i ≠ 0) : Odd (oddPartN i) := by
  have h2 : 2 ^ (i.factorization 2) ∣ i := Nat.ordProj_dvd i 2
  have heq : 2 ^ (i.factorization 2) * oddPartN i = i := by
    rw [mul_comm]
    exact Nat.div_mul_cancel h2
  rw [Nat.odd_iff]
  by_contra hne
  have hpos : 0 < oddPartN i := oddPartN_pos hi
  have hmod : oddPartN i % 2 = 0 := by
    have := Nat.mod_lt (oddPartN i) (by norm_num : 0 < 2)
    omega
  have h2dvd : 2 ∣ oddPartN i := Nat.dvd_of_mod_eq_zero hmod
  have h2s1 : 2 ^ (i.factorization 2 + 1) ∣ i := by
    have h : 2 ^ (i.factorization 2 + 1) ∣ 2 ^ (i.factorization 2) * oddPartN i := by
      rw [pow_succ]
      exact mul_dvd_mul_left _ h2dvd
    rwa [heq] at h
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hi).mp h2s1
  omega

/-- The odd part divides the number. -/
theorem oddPartN_dvd (i : ℕ) : oddPartN i ∣ i :=
  Nat.div_dvd_of_dvd (Nat.ordProj_dvd i 2)

/-- An odd prime divisor of `i` also divides `oddPartN i`. -/
theorem dvd_oddPartN_of_dvd {ℓ i : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓi : ℓ ∣ i) :
    ℓ ∣ oddPartN i := by
  have h2 : 2 ^ (i.factorization 2) ∣ i := Nat.ordProj_dvd i 2
  have heq : 2 ^ (i.factorization 2) * oddPartN i = i := by
    rw [mul_comm]
    exact Nat.div_mul_cancel h2
  have hcop : Nat.Coprime ℓ (2 ^ (i.factorization 2)) :=
    (hℓ.odd_of_ne_two hℓ2).coprime_two_right.pow_right _
  refine hcop.dvd_of_dvd_mul_left ?_
  rwa [heq]

/-! ## 3. Admissibility forced by the mod-8 class and the CRT class -/

/-- For an odd prime `p` with `t = ord_p(2)` even, `2 ^ (t/2) = -1` in `ZMod p`. -/
theorem two_pow_half_orderOf_eq_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hte : Even (orderOf (2 : ZMod p))) :
    (2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2) = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  set t := orderOf (2 : ZMod p) with ht
  have htpos : 0 < t :=
    Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one h2ne0) (by have := hp.two_le; omega)
  have h2dvd : 2 ∣ t := hte.two_dvd
  have hsq : ((2 : ZMod p) ^ (t / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel h2dvd, pow_orderOf_eq_one]
  have hne1 : (2 : ZMod p) ^ (t / 2) ≠ 1 := by
    intro h1
    have hdvd : t ∣ t / 2 := orderOf_dvd_iff_pow_eq_one.mpr h1
    have hhalfpos : 0 < t / 2 := Nat.div_pos (Nat.le_of_dvd htpos h2dvd) (by norm_num)
    have hle := Nat.le_of_dvd hhalfpos hdvd
    have hlt : t / 2 < t := Nat.div_lt_self htpos (by norm_num)
    omega
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h hne1
  · exact h

/-- **Admissibility at `k = 2 ^ i`** from `p ≡ 7 (mod 8)` and `p ≡ 2 (mod oddPartN i)`:
`ord_p(2)` is odd and coprime to `i`, so `ord_p(2 ^ i) = ord_p(2)`. -/
theorem admissibleTwoPrimes_two_pow_of_mod_eight_seven {i p : ℕ} (hi : 1 ≤ i)
    (hp : p.Prime) (hp8 : p % 8 = 7) (hpi : p % oddPartN i = 2 % oddPartN i) :
    p ∈ admissibleTwoPrimes ((2 : ℤ) ^ i) := by
  have hp2lt : 2 < p := by
    have hp8' : p = 8 * (p / 8) + 7 := by omega
    omega
  refine ⟨hp, hp2lt, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hZ : (p : ℤ) ∣ (2 : ℤ) ^ i := ⟨c, hc⟩
    have hnat : p ∣ 2 ^ i := by
      have hZ' : (p : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by
        push_cast
        exact hZ
      exact Int.natCast_dvd_natCast.mp hZ'
    have h2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hnat
    have hle := Nat.le_of_dvd (by norm_num) h2dvd
    omega
  · haveI : Fact p.Prime := ⟨hp⟩
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have htodd : Odd (orderOf (2 : ZMod p)) := odd_orderOf_two_of_mod_eight_eq_seven hp hp8
    have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hgcd : Nat.gcd (orderOf (2 : ZMod p)) i = 1 := by
      by_contra hne
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
      have hℓt : ℓ ∣ orderOf (2 : ZMod p) := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
      have hℓi : ℓ ∣ i := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        obtain ⟨s, hs⟩ := htodd
        obtain ⟨c, hc⟩ := hℓt
        omega
      exact not_dvd_sub_one_of_modEq_two (i := oddPartN i) (x := p) (ℓ := ℓ) hpi hℓ hℓ2
        (dvd_oddPartN_of_dvd hℓ hℓ2 hℓi) (dvd_trans hℓt horddvd)
    have hcast : (((2 : ℤ) ^ i : ℤ) : ZMod p) = (2 : ZMod p) ^ i := by
      push_cast
      rfl
    rw [hcast, orderOf_pow' (x := (2 : ZMod p)) (by omega : i ≠ 0), hgcd, Nat.div_one]

/-- **Admissibility at `k = -2 ^ i`** (`i` odd) from `p ≡ 5 (mod 8)` and
`p ≡ 2 (mod i)`: in `ZMod p`, `-2^i = 2 ^ (i + t/2)` with `t = ord_p(2)`, and
`gcd (t) (i + t/2) = 1`. -/
theorem admissibleTwoPrimes_neg_two_pow_of_mod_eight_five {i p : ℕ} (hi : Odd i)
    (hp : p.Prime) (hp8 : p % 8 = 5) (hpi : p % i = 2 % i) :
    p ∈ admissibleTwoPrimes (-((2 : ℤ) ^ i)) := by
  have hp2lt : 2 < p := by
    have hp8' : p = 8 * (p / 8) + 5 := by omega
    omega
  obtain ⟨h4t, -⟩ := four_dvd_orderOf_two_of_mod_eight_eq_five hp hp8
  refine ⟨hp, hp2lt, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hZ : (p : ℤ) ∣ (2 : ℤ) ^ i := by
      have hneg : (p : ℤ) ∣ -((2 : ℤ) ^ i) := ⟨c, hc⟩
      exact dvd_neg.mp hneg
    have hnat : p ∣ 2 ^ i := by
      have hZ' : (p : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by
        push_cast
        exact hZ
      exact Int.natCast_dvd_natCast.mp hZ'
    have h2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hnat
    have hle := Nat.le_of_dvd (by norm_num) h2dvd
    omega
  · haveI : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hte : Even (orderOf (2 : ZMod p)) :=
      even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 4) h4t)
    have hneg : (2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2) = -1 :=
      two_pow_half_orderOf_eq_neg_one hp hp2 hte
    have hgcd : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) = 1 := by
      set t := orderOf (2 : ZMod p) with ht
      by_contra hne
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
      have hℓt : ℓ ∣ t := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
      have hℓe : ℓ ∣ i + t / 2 := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        obtain ⟨a, ha⟩ := hi
        obtain ⟨b, hb⟩ := h4t
        have hhalf : t / 2 = 2 * b := by omega
        obtain ⟨d, hd⟩ := hℓe
        omega
      have hℓi : ℓ ∣ i := by
        have ht2 : t = 2 * (t / 2) := by omega
        have hℓhalf : ℓ ∣ t / 2 :=
          (hℓ.odd_of_ne_two hℓ2).coprime_two_right.dvd_of_dvd_mul_left (ht2 ▸ hℓt)
        have hsub := Nat.dvd_sub hℓe hℓhalf
        rwa [show i + t / 2 - t / 2 = i by omega] at hsub
      exact not_dvd_sub_one_of_modEq_two (i := i) (x := p) (ℓ := ℓ) hpi hℓ hℓ2 hℓi
        (dvd_trans hℓt horddvd)
    have hcast : ((-((2 : ℤ) ^ i) : ℤ) : ZMod p) =
        (2 : ZMod p) ^ (i + orderOf (2 : ZMod p) / 2) := by
      push_cast
      rw [show -((2 : ZMod p) ^ i) = (-1) * (2 : ZMod p) ^ i by ring, ← hneg, ← pow_add]
      congr 1
      omega
    have hi1 : 1 ≤ i := by
      obtain ⟨a, ha⟩ := hi
      omega
    rw [hcast, orderOf_pow' (x := (2 : ZMod p)) (by omega :
      i + orderOf (2 : ZMod p) / 2 ≠ 0), hgcd, Nat.div_one]

/-! ## 4. Subsequence supplies -/

/-- **Even exponent**: `PPowSubseqTwo (2 ^ i)` for even `i ≥ 1`, on the class
`p ≡ 7 (mod 8)`, `p ≡ 2 (mod oddPartN i)`. -/
theorem ppowSubseqTwo_two_pow_of_even {i : ℕ} (hi : Even i) (hi1 : 1 ≤ i) :
    PPowSubseqTwo ((2 : ℤ) ^ i) := by
  classical
  have hi0 : i ≠ 0 := by omega
  have hodd : Odd (oddPartN i) := odd_oddPartN hi0
  have hco : Nat.Coprime 8 (oddPartN i) := by
    rw [show 8 = 2 ^ 3 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact hodd.coprime_two_left
  let a := (Nat.chineseRemainder hco 7 2).val
  have ha8 : a % 8 = 7 % 8 := (Nat.chineseRemainder hco 7 2).prop.1
  have hai : a % oddPartN i = 2 % oddPartN i := (Nat.chineseRemainder hco 7 2).prop.2
  let B := 2 ^ i + 2 * i + 6
  let S : Set ℕ := {p : ℕ | p.Prime ∧ p % (8 * oddPartN i) = a % (8 * oddPartN i) ∧ B < p}
  have hBval : B = 2 ^ i + 2 * i + 6 := rfl
  have hSB : ∀ p : ℕ, B < p → p.Prime → p % (8 * oddPartN i) = a % (8 * oddPartN i) → p ∈ S :=
    fun p hB hp hmod => ⟨hp, hmod, hB⟩
  have hp8_of : ∀ p : ℕ, p % (8 * oddPartN i) = a % (8 * oddPartN i) → p % 8 = 7 := by
    intro p hpmod
    rw [← Nat.mod_mod_of_dvd p (dvd_mul_right 8 (oddPartN i)), hpmod,
      Nat.mod_mod_of_dvd a (dvd_mul_right 8 (oddPartN i)), ha8]
  have hpi_of : ∀ p : ℕ, p % (8 * oddPartN i) = a % (8 * oddPartN i) →
      p % oddPartN i = 2 % oddPartN i := by
    intro p hpmod
    rw [← Nat.mod_mod_of_dvd p (dvd_mul_left (oddPartN i) 8), hpmod,
      Nat.mod_mod_of_dvd a (dvd_mul_left (oddPartN i) 8), hai]
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    calc a % 2 = a % 8 % 2 := (Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 8)).symm
      _ = 7 % 8 % 2 := by rw [ha8]
      _ = 1 := by norm_num
  have h8a : Nat.Coprime 8 a := by
    rw [show 8 = 2 ^ 3 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact ha_odd.coprime_two_left
  have hma : Nat.Coprime (oddPartN i) a := by
    by_contra hne
    rw [Nat.coprime_iff_gcd_eq_one] at hne
    obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
    have hℓm : ℓ ∣ oddPartN i := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
    have hℓa : ℓ ∣ a := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
    exact not_dvd_of_modEq_two (i := oddPartN i) (x := a) (ℓ := ℓ) hai hℓ
      (ne_two_of_dvd_odd hodd hℓm) hℓm hℓa
  have hacop : Nat.Coprime a (8 * oddPartN i) := h8a.symm.mul_right hma.symm
  refine ⟨S, ?hsub, ?hbig, ?hsupply, ?hdiv⟩
  · intro p hpS
    obtain ⟨hp, hpmod, -⟩ := hpS
    exact admissibleTwoPrimes_two_pow_of_mod_eight_seven hi1 hp (hp8_of p hpmod)
      (hpi_of p hpmod)
  · intro p hpS
    obtain ⟨hp, hpmod, hB⟩ := hpS
    show ((2 : ℤ) ^ i).natAbs < p
    have h2 : ((2 : ℤ) ^ i).natAbs = 2 ^ i := by
      rw [Int.natAbs_pow]
      rfl
    rw [h2]
    rw [hBval] at hB
    omega
  · intro p hpS
    obtain ⟨hp, hpmod, hB⟩ := hpS
    have hp2 : 2 < p := by
      have h7 : p % 8 = 7 := hp8_of p hpmod
      have hp8' : p = 8 * (p / 8) + 7 := by omega
      omega
    have h2i : 2 * i ≤ p := by
      have h : 2 * i ≤ 2 ^ i + 2 * i := Nat.le_add_left _ _
      rw [hBval] at hB
      omega
    exact exists_prime_gt_dvd_two_pow_sub_two_pow_of_even hp hp2 hi h2i
  · exact tendsto_sum_filter_of_APRecipDiverges (M := 8 * oddPartN i) (a := a) (B := B)
      (apRecipDiverges_of_coprime (by have := oddPartN_pos hi0; positivity) hacop) hSB

/-- **Odd exponent**: `PPowSubseqTwo (-2 ^ i)` for odd `i`, on the class
`p ≡ 5 (mod 8)`, `p ≡ 2 (mod i)`. -/
theorem ppowSubseqTwo_neg_two_pow_of_odd {i : ℕ} (hi : Odd i) :
    PPowSubseqTwo (-((2 : ℤ) ^ i)) := by
  classical
  have hi0 : i ≠ 0 := by obtain ⟨j, hj⟩ := hi; omega
  have hi1 : 1 ≤ i := by obtain ⟨j, hj⟩ := hi; omega
  have hco : Nat.Coprime 8 i := by
    rw [show 8 = 2 ^ 3 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact hi.coprime_two_left
  let a := (Nat.chineseRemainder hco 5 2).val
  have ha8 : a % 8 = 5 % 8 := (Nat.chineseRemainder hco 5 2).prop.1
  have hai : a % i = 2 % i := (Nat.chineseRemainder hco 5 2).prop.2
  let B := 2 ^ i + 2 * i + 6
  let S : Set ℕ := {p : ℕ | p.Prime ∧ p % (8 * i) = a % (8 * i) ∧ B < p}
  have hBval : B = 2 ^ i + 2 * i + 6 := rfl
  have hSB : ∀ p : ℕ, B < p → p.Prime → p % (8 * i) = a % (8 * i) → p ∈ S :=
    fun p hB hp hmod => ⟨hp, hmod, hB⟩
  have hp8_of : ∀ p : ℕ, p % (8 * i) = a % (8 * i) → p % 8 = 5 := by
    intro p hpmod
    rw [← Nat.mod_mod_of_dvd p (dvd_mul_right 8 i), hpmod,
      Nat.mod_mod_of_dvd a (dvd_mul_right 8 i), ha8]
  have hpi_of : ∀ p : ℕ, p % (8 * i) = a % (8 * i) → p % i = 2 % i := by
    intro p hpmod
    rw [← Nat.mod_mod_of_dvd p (dvd_mul_left i 8), hpmod,
      Nat.mod_mod_of_dvd a (dvd_mul_left i 8), hai]
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    calc a % 2 = a % 8 % 2 := (Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 8)).symm
      _ = 5 % 8 % 2 := by rw [ha8]
      _ = 1 := by norm_num
  have h8a : Nat.Coprime 8 a := by
    rw [show 8 = 2 ^ 3 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact ha_odd.coprime_two_left
  have hia : Nat.Coprime i a := by
    by_contra hne
    rw [Nat.coprime_iff_gcd_eq_one] at hne
    obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
    have hℓi : ℓ ∣ i := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
    have hℓa : ℓ ∣ a := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
    exact not_dvd_of_modEq_two (i := i) (x := a) (ℓ := ℓ) hai hℓ
      (ne_two_of_dvd_odd hi hℓi) hℓi hℓa
  have hacop : Nat.Coprime a (8 * i) := h8a.symm.mul_right hia.symm
  refine ⟨S, ?hsub, ?hbig, ?hsupply, ?hdiv⟩
  · intro p hpS
    obtain ⟨hp, hpmod, -⟩ := hpS
    exact admissibleTwoPrimes_neg_two_pow_of_mod_eight_five hi hp (hp8_of p hpmod)
      (hpi_of p hpmod)
  · intro p hpS
    obtain ⟨hp, hpmod, hB⟩ := hpS
    show (-((2 : ℤ) ^ i)).natAbs < p
    have h2 : (-((2 : ℤ) ^ i)).natAbs = 2 ^ i := by
      rw [Int.natAbs_neg, Int.natAbs_pow]
      rfl
    rw [h2]
    rw [hBval] at hB
    omega
  · intro p hpS
    obtain ⟨hp, hpmod, hB⟩ := hpS
    rw [hBval] at hB
    have h2i : 2 * i ≤ p := by
      have h : 2 * i ≤ 2 ^ i + 2 * i := Nat.le_add_left _ _
      omega
    have hne : p ≠ i + 3 := by
      have h : i + 3 ≤ 2 ^ i + (i + 3) := Nat.le_add_left _ _
      omega
    exact exists_prime_gt_dvd_two_pow_sub_neg_two_pow hp (by omega) h2i hne
  · exact tendsto_sum_filter_of_APRecipDiverges (M := 8 * i) (a := a) (B := B)
      (apRecipDiverges_of_coprime (by omega) hacop) hSB

/-! ## 5. Headline -/

/-- **Main-term divergence at `(-2) ^ i` for every `i ≥ 1`** (wave-13 T1 + T2):
`(-2) ^ i = 2 ^ i` for even `i` and `-2 ^ i` for odd `i`, and both subsequence
supplies hold. -/
theorem mainDivergesTwo_neg_two_pow254 (i : ℕ) (hi : 1 ≤ i) :
    MainDivergesTwo ((-2 : ℤ) ^ i) := by
  rcases Nat.even_or_odd i with hiEven | hiOdd
  · rw [hiEven.neg_pow (2 : ℤ)]
    exact mainDivergesTwo_of_PPowSubseqTwo (ppowSubseqTwo_two_pow_of_even hiEven hi)
  · rw [hiOdd.neg_pow (2 : ℤ)]
    exact mainDivergesTwo_of_PPowSubseqTwo (ppowSubseqTwo_neg_two_pow_of_odd hiOdd)

end ProofGen.Erdos479
