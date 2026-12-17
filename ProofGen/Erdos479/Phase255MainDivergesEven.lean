module

public import ProofGen.Erdos479.Phase254MainDivergesNeg
public import ProofGen.Erdos479.Phase249SignedSquare

/-!
# Erdős Problem 479: Phase 255 — class-3 engine, negative even base-2 powers,
and the base-4 square-bridge corollary

Implements U1 and U2 of `research/wave14/WALL_PPOW5_ROUND2.md`:
* `p % 8 = 3` forces `2 ∣ ord_p(2)` and `¬ 4 ∣ ord_p(2)`;
* admissibility + reciprocal-AP supply at `k = -2^i` for even `i ≥ 1`;
* `MainDivergesTwo (s * 2^i)` for all `i ≥ 1`, `s = ±1`;
* `MainDivergesFour (4^j)` for all `j ≥ 1` via `mainTwo_le_mainFour_sq249`.

Erdős 479 remains **OPEN**: the weak-signed walls are not discharged.
-/

@[expose] public section

open Filter
open Classical
open scoped Topology

namespace ProofGen.Erdos479

/-! ## 1. Class-3 mod-8 engine -/

/-- Class-3 engine: `p ≡ 3 (mod 8)` forces `v₂(ord_p(2)) = 1`.  `2` is a
non-residue (`p % 8 ∉ {1, 7}`), so the order does not divide the odd number
`p / 2`, whence it is even; and `4 ∤ ord` because `4 ∤ p - 1`. -/
theorem two_dvd_orderOf_two_of_mod_eight_eq_three {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    2 ∣ orderOf (2 : ZMod p) ∧ ¬ 4 ∣ orderOf (2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h8
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  have hnsq : ¬ IsSquare (2 : ZMod p) := by
    intro hsq
    rcases (ZMod.exists_sq_eq_two_iff hp2).mp hsq with h1 | h7
    · omega
    · omega
  have hpowne : (2 : ZMod p) ^ (p / 2) ≠ 1 := fun h1 =>
    hnsq ((ZMod.euler_criterion p h2ne0).mpr h1)
  have hndvd_half : ¬ orderOf (2 : ZMod p) ∣ p / 2 := fun hd =>
    hpowne (orderOf_dvd_iff_pow_eq_one.mp hd)
  have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hp8' : p = 8 * (p / 8) + 3 := by omega
  have hp2u : p / 2 = 4 * (p / 8) + 1 := by omega
  have hu : p - 1 = 2 * (4 * (p / 8) + 1) := by omega
  have h2dvd : 2 ∣ orderOf (2 : ZMod p) := by
    rcases Nat.even_or_odd (orderOf (2 : ZMod p)) with he | ho
    · exact he.two_dvd
    · exfalso
      apply hndvd_half
      rw [hp2u]
      have h2m : orderOf (2 : ZMod p) ∣ 2 * (4 * (p / 8) + 1) := by
        rwa [hu] at horddvd
      exact ho.coprime_two_right.dvd_of_dvd_mul_left h2m
  have hnot4 : ¬ 4 ∣ orderOf (2 : ZMod p) := by
    intro h4
    have h4dvd : 4 ∣ p - 1 := dvd_trans h4 horddvd
    have hp1mod : (p - 1) % 4 = 2 := by omega
    have h0 : (p - 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4dvd
    omega
  exact ⟨h2dvd, hnot4⟩

/-- The odd part of the order at `p ≡ 3 (mod 8)` is `orderOf/2`, still odd. -/
theorem odd_half_orderOf_two_of_mod_eight_eq_three {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    Odd (orderOf (2 : ZMod p) / 2) := by
  obtain ⟨h2, h4⟩ := two_dvd_orderOf_two_of_mod_eight_eq_three hp h8
  obtain ⟨s, hs⟩ := h2
  have hsodd : Odd s := by
    rcases Nat.even_or_odd s with hse | hso
    · exfalso
      obtain ⟨a, ha⟩ := hse.two_dvd
      exact h4 ⟨a, by rw [hs, ha]; ring⟩
    · exact hso
  rw [hs, Nat.mul_div_cancel_left s (by norm_num : 0 < 2)]
  exact hsodd

/-! ## 2. Admissibility at `k = -2^i` for even `i` -/

/-- Admissibility at `k = -2^i`, `i` even, forced by `p ≡ 3 mod 8` (so
`2 ^ (t/2) = -1` with `t = ord_p(2)`) and `p ≡ 2 mod oddPartN i` (so no odd
prime divisor of `i` divides `t`). -/
theorem admissibleTwoPrimes_neg_two_pow_of_mod_eight_three {i p : ℕ}
    (hi : Even i) (hi1 : 1 ≤ i) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hpi : p % oddPartN i = 2 % oddPartN i) :
    p ∈ admissibleTwoPrimes (-((2 : ℤ) ^ i)) := by
  have hp2lt : 2 < p := by
    have hp8' : p = 8 * (p / 8) + 3 := by omega
    omega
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
    obtain ⟨h2t, -⟩ := two_dvd_orderOf_two_of_mod_eight_eq_three hp hp8
    have hte : Even (orderOf (2 : ZMod p)) := even_iff_two_dvd.mpr h2t
    have hneg : (2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2) = -1 :=
      two_pow_half_orderOf_eq_neg_one hp hp2 hte
    have hgcd : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) = 1 := by
      have hsodd : Odd (orderOf (2 : ZMod p) / 2) :=
        odd_half_orderOf_two_of_mod_eight_eq_three hp hp8
      have ht2 : 2 * (orderOf (2 : ZMod p) / 2) = orderOf (2 : ZMod p) :=
        Nat.mul_div_cancel' h2t
      by_contra hne
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
      have hℓt : ℓ ∣ orderOf (2 : ZMod p) :=
        dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
      have hℓe : ℓ ∣ i + orderOf (2 : ZMod p) / 2 :=
        dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        exact (hi.add_odd hsodd).not_two_dvd_nat hℓe
      have hℓhalf : ℓ ∣ orderOf (2 : ZMod p) / 2 := by
        have h2 : ℓ ∣ 2 * (orderOf (2 : ZMod p) / 2) := by
          rw [ht2]
          exact hℓt
        exact (hℓ.odd_of_ne_two hℓ2).coprime_two_right.dvd_of_dvd_mul_left h2
      have hℓi : ℓ ∣ i := by
        have hsub := Nat.dvd_sub hℓe hℓhalf
        rwa [show i + orderOf (2 : ZMod p) / 2 -
              orderOf (2 : ZMod p) / 2 = i by omega] at hsub
      exact not_dvd_sub_one_of_modEq_two (i := oddPartN i) (x := p) (ℓ := ℓ) hpi hℓ hℓ2
        (dvd_oddPartN_of_dvd hℓ hℓ2 hℓi) (dvd_trans hℓt horddvd)
    have hcast : ((-((2 : ℤ) ^ i) : ℤ) : ZMod p) =
        (2 : ZMod p) ^ (i + orderOf (2 : ZMod p) / 2) := by
      push_cast
      rw [show -((2 : ZMod p) ^ i) = (-1) * (2 : ZMod p) ^ i by ring,
        ← hneg, ← pow_add]
      congr 1
      omega
    rw [hcast, orderOf_pow' (x := (2 : ZMod p))
      (by omega : i + orderOf (2 : ZMod p) / 2 ≠ 0), hgcd, Nat.div_one]

/-! ## 3. Subsequence supply at `k = -2^i` for even `i` -/

/-- Subsequence supply at `k = -2^i` for even `i ≥ 1`, on `p ≡ 3 mod 8`,
`p ≡ 2 mod oddPartN i` (modulus `8 * oddPartN i`), with the Bang supply
`exists_prime_gt_dvd_two_pow_sub_neg_two_pow`. -/
theorem ppowSubseqTwo_neg_two_pow_of_even {i : ℕ} (hi : Even i) (hi1 : 1 ≤ i) :
    PPowSubseqTwo (-((2 : ℤ) ^ i)) := by
  classical
  have hi0 : i ≠ 0 := by omega
  have hodd : Odd (oddPartN i) := odd_oddPartN hi0
  have hco : Nat.Coprime 8 (oddPartN i) := by
    rw [show 8 = 2 ^ 3 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact hodd.coprime_two_left
  let a := (Nat.chineseRemainder hco 3 2).val
  have ha8 : a % 8 = 3 % 8 := (Nat.chineseRemainder hco 3 2).prop.1
  have hai : a % oddPartN i = 2 % oddPartN i := (Nat.chineseRemainder hco 3 2).prop.2
  let B := 2 ^ i + 2 * i + 6
  let S : Set ℕ := {p : ℕ | p.Prime ∧
    p % (8 * oddPartN i) = a % (8 * oddPartN i) ∧ B < p}
  have hBval : B = 2 ^ i + 2 * i + 6 := rfl
  have hSB : ∀ p : ℕ, B < p → p.Prime →
      p % (8 * oddPartN i) = a % (8 * oddPartN i) → p ∈ S :=
    fun p hB hp hmod => ⟨hp, hmod, hB⟩
  have hp8_of : ∀ p : ℕ, p % (8 * oddPartN i) = a % (8 * oddPartN i) → p % 8 = 3 := by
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
      _ = 3 % 8 % 2 := by rw [ha8]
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
    exact admissibleTwoPrimes_neg_two_pow_of_mod_eight_three hi hi1 hp (hp8_of p hpmod)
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
  · exact tendsto_sum_filter_of_APRecipDiverges (M := 8 * oddPartN i) (a := a) (B := B)
      (apRecipDiverges_of_coprime (by have := oddPartN_pos hi0; positivity) hacop) hSB

/-! ## 4. Main-term divergence and signed assembly (U1 headlines) -/

/-- Main-term divergence at `k = -2^i` for even `i ≥ 1`. -/
theorem mainDivergesTwo_neg_two_pow_of_even {i : ℕ} (hi : Even i) (hi1 : 1 ≤ i) :
    MainDivergesTwo (-((2 : ℤ) ^ i)) :=
  mainDivergesTwo_of_PPowSubseqTwo (ppowSubseqTwo_neg_two_pow_of_even hi hi1)

/-- Convenience: positive powers of two for every `i ≥ 1`. -/
theorem mainDivergesTwo_two_pow {i : ℕ} (hi : 1 ≤ i) :
    MainDivergesTwo ((2 : ℤ) ^ i) := by
  rcases Nat.even_or_odd i with he | ho
  · exact mainDivergesTwo_of_PPowSubseqTwo (ppowSubseqTwo_two_pow_of_even he hi)
  · exact mainDivergesTwo_two_pow_of_odd ho

/-- Convenience: negative powers of two for every `i ≥ 1`. -/
theorem mainDivergesTwo_neg_two_pow {i : ℕ} (hi : 1 ≤ i) :
    MainDivergesTwo (-((2 : ℤ) ^ i)) := by
  rcases Nat.even_or_odd i with he | ho
  · exact mainDivergesTwo_neg_two_pow_of_even he hi
  · exact mainDivergesTwo_of_PPowSubseqTwo (ppowSubseqTwo_neg_two_pow_of_odd ho)

/-- Assembly: all signed base-2 powers `s * 2^i`, `i ≥ 1`, `s = ±1`. -/
theorem mainDivergesTwo_signed_two_pow (i : ℕ) (hi : 1 ≤ i) (s : ℤ)
    (hs : s = 1 ∨ s = -1) :
    MainDivergesTwo (s * (2 : ℤ) ^ i) := by
  rcases hs with rfl | rfl
  · simpa using mainDivergesTwo_two_pow hi
  · simpa [neg_one_mul] using mainDivergesTwo_neg_two_pow hi

/-! ## 5. Base-4 square-bridge corollary (U2) -/

/-- Base-4 main-term divergence predicate (mirror of `MainDivergesTwo`). -/
def MainDivergesFour (k : ℤ) : Prop :=
  Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop

/-- Base-4 square-bridge corollary: `mainTwo (2^j) ≤ mainFour (4^j)` at the
divergence level, for every `j ≥ 1`. -/
theorem mainDivergesFour_four_pow {j : ℕ} (hj : 1 ≤ j) :
    MainDivergesFour ((4 : ℤ) ^ j) := by
  have htwo : MainDivergesTwo ((2 : ℤ) ^ j) := mainDivergesTwo_two_pow hj
  have hsq : ((2 : ℤ) ^ j) ^ 2 = (4 : ℤ) ^ j := by
    calc ((2 : ℤ) ^ j) ^ 2 = (2 : ℤ) ^ (j * 2) := (pow_mul _ _ _).symm
      _ = (2 : ℤ) ^ (2 * j) := by rw [mul_comm]
      _ = ((2 : ℤ) ^ 2) ^ j := pow_mul _ _ _
      _ = (4 : ℤ) ^ j := by norm_num
  unfold MainDivergesFour
  rw [← hsq]
  exact Filter.tendsto_atTop_mono
    (fun X => mainTwo_le_mainFour_sq249 ((2 : ℤ) ^ j) X) htwo

end ProofGen.Erdos479
