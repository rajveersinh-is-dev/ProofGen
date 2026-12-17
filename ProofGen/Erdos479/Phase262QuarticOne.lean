module

public import ProofGen.Erdos479.Phase259MainDivergesFourQuartic

/-!
# Erdős Problem 479: Phase 262 — the quartic modulus family at `M = 1` and `M` even

Implementation of ranks 1–2 of `research/wave18/RES_QUARTIC.md` (§5, §6):

* §1 `not_quarticAPAt_of_even262`: for **even** `M` the modulus-`M` quartic filter is
  empty (`p ≡ 1 (mod 16)` forces `p` odd, `p ≡ 2 (mod M)` forces `p` even), so
  `¬ QuarticAPAt M`.  This generalizes the machine-checked NO-GO `not_quarticAPAt_four`
  (`Phase259MainDivergesFourQuartic.lean:204`) from `M = 4` to every even `M`, and shows
  the exact support of the modulus family is the odd moduli.
* §2 the `a = -1` admissibility plumbing: `not_dvd_sub_one_of_modEq_neg_one262` and
  `admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_modEq_negOne262`, the `a = -1`
  analogues of `not_dvd_sub_one_of_modEq_two` (`Phase253APRecip.lean:733`) and
  `admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_modEq`
  (`Phase259MainDivergesFourQuartic.lean:235`).
* §3 `quarticAPAt_one262`: the `M = 1` instance of the named input
  `QuarticNonResidueTwoAPDiverges`, proved from the splitting criterion
  `splitCompletely_K2MN_iff_level240`, the split densities
  `thetaSplit_div_tendsto_of_PIT`, and the `ℚ(ζ₁₆)`/`ℚ(ζ₁₆, 2^{1/4})` θ-counts.

Erdős 479 remains **OPEN**: `QuarticNonResidueTwoAPDiverges` is still a named classical
input for odd `M > 1` (quartic reciprocity for `2` plus Hecke nonvanishing on ray classes
of `ℚ(i)`); nothing here claims infinitude of `A k`.
-/

@[expose] public section

open Filter
open Classical
open scoped Topology

namespace ProofGen.Erdos479

/-! ## 1. Exact support of the modulus family: even `M` gives an empty filter -/

/-- **For even `M`, `QuarticAPAt M` fails.**  A prime `p ≡ 1 (mod 16)` is odd, while
`p ≡ 2 (mod M)` with `M` even forces `p` even: the filter is empty, the partial sums are
identically `0`, and they do not tend to `atTop`.  (`M = 0` is included: `p % 0 = p` and
`2 % 0 = 2` force `p = 2`.) -/
theorem not_quarticAPAt_of_even262 (M : ℕ) (hM : Even M) : ¬ QuarticAPAt M := by
  intro h
  unfold QuarticAPAt at h
  have h0 : ∀ X : ℕ, (∑ p ∈ (Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ p % 16 = 1 ∧ p % M = 2 % M ∧
        (2 : ZMod p) ^ (p / 4) ≠ 1), (1 : ℝ) / p) = 0 := by
    intro X
    refine Finset.sum_eq_zero ?_
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hpp, h16, hM2, -⟩ := hp
    have hp2 : 2 ≤ p := hpp.two_le
    by_cases hM0 : M = 0
    · -- `p % 0 = p` and `2 % 0 = 2`, so `p = 2`, contradicting `p % 16 = 1`.
      rw [hM0, Nat.mod_zero, Nat.mod_zero] at hM2
      rw [hM2] at h16
      norm_num at h16
    · -- `p ≡ 2 (mod M)` with `M` even makes `p` even, so `p = 2`.
      have hMeven : Even M := hM
      have hmod : p ≡ 2 [MOD M] := hM2
      have hdvd : M ∣ p - 2 := (Nat.modEq_iff_dvd' hp2).mp hmod.symm
      obtain ⟨q, hq⟩ := hdvd
      obtain ⟨r, hr⟩ := hMeven
      have heven : Even (p - 2) := ⟨q * r, by rw [hq, hr]; ring⟩
      have hevenp : Even p := by
        obtain ⟨s, hs⟩ := heven
        exact ⟨s + 1, by omega⟩
      have hp_eq : p = 2 := by
        rcases hpp.eq_two_or_odd' with h2 | hodd
        · exact h2
        · obtain ⟨s, hs⟩ := hevenp
          obtain ⟨t, ht⟩ := hodd
          omega
      rw [hp_eq] at h16
      norm_num at h16
  have h1 : ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ 0 := by
    have hge := h.eventually (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hge] with X hX
    rwa [h0 X] at hX
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  have := hN N le_rfl
  norm_num at this

/-! ## 2. `a = -1` admissibility plumbing -/

/-- `ℓ ∤ x - 1` when `x ≡ -1 (mod i)`, `i` odd and the prime `ℓ` divides `i`.
Write `x = ℓ * q + (ℓ - 1)`; then `x - 1 = ℓ * q + (ℓ - 2)` and `ℓ > 2`. -/
theorem not_dvd_sub_one_of_modEq_neg_one262 {i x ℓ : ℕ} (hi : Odd i)
    (hxi : x % i = (i - 1) % i) (hℓ : ℓ.Prime) (hℓi : ℓ ∣ i) : ¬ ℓ ∣ x - 1 := by
  have hℓne2 : ℓ ≠ 2 := ne_two_of_dvd_odd hi hℓi
  have hℓ2 : 2 < ℓ := by have := hℓ.two_le; omega
  have hi1 : 1 ≤ i := by
    obtain ⟨s, hs⟩ := hi
    omega
  -- `x ≡ -1 (mod ℓ)`, i.e. `x % ℓ = ℓ - 1`.
  have hx : x % ℓ = ℓ - 1 := by
    rw [← Nat.mod_mod_of_dvd x hℓi, hxi, Nat.mod_mod_of_dvd (i - 1) hℓi]
    obtain ⟨t, ht⟩ := hℓi
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, mul_zero] at ht
        rw [ht] at hi
        obtain ⟨s, hs⟩ := hi
        omega
      · exact h
    have hsub : i - 1 = ℓ * (t - 1) + (ℓ - 1) := by
      rw [ht]
      have hℓpos : 0 < ℓ := hℓ.pos
      have hle : ℓ ≤ ℓ * t := Nat.le_mul_of_pos_right ℓ ht1
      have h2 : ℓ * t = ℓ * (t - 1) + ℓ := by
        rw [Nat.mul_sub_one]
        omega
      omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  intro hdvd
  have h1 : (x - 1) % ℓ = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hxeq : x = ℓ * (x / ℓ) + (ℓ - 1) := by
    have := Nat.div_add_mod x ℓ
    omega
  have hx1 : x - 1 = ℓ * (x / ℓ) + (ℓ - 2) := by omega
  rw [hx1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- **Admissibility at `k = -2^i`, `i ≡ 2 (mod 4)`, from `p ≡ -1 (mod oddPartN i)`.**

The `a = -1` analogue of `admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_modEq`
(`Phase259MainDivergesFourQuartic.lean:235`): the odd-part kill now uses
`not_dvd_sub_one_of_modEq_neg_one262` (a prime `ℓ ∣ oddPartN i` satisfies
`p ≡ -1 (mod ℓ)`, hence `p ≢ 1 (mod ℓ)`), while the rest of the gcd computation
(`gcd t (2i) = 4`, `gcd t (i + t/2) = 2`) is identical. -/
theorem admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_modEq_negOne262 {i p : ℕ}
    (hi : i % 4 = 2) (hp : p.Prime) (h16 : p % 16 = 1)
    (h4 : (2 : ZMod p) ^ (p / 4) ≠ 1)
    (hpi : p % oddPartN i = (oddPartN i - 1) % oddPartN i) :
    p ∈ admissibleFourPrimes (-((2 : ℤ) ^ i)) := by
  have hp17 : 17 ≤ p := by
    have := hp.two_le
    omega
  have hp2 : 2 < p := by omega
  have hi0 : i ≠ 0 := by omega
  refine ⟨hp, hp2, ?_, ?_⟩
  · -- `p ∤ -2^i`
    rintro ⟨c, hc⟩
    have hZ : (p : ℤ) ∣ (2 : ℤ) ^ i := dvd_neg.mp ⟨c, hc⟩
    have hnat : p ∣ 2 ^ i := by
      have hZ' : (p : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by
        push_cast
        exact hZ
      exact Int.natCast_dvd_natCast.mp hZ'
    have h2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hnat
    have hle := Nat.le_of_dvd (by norm_num) h2dvd
    omega
  · have : Fact p.Prime := ⟨hp⟩
    have hp2' : p ≠ 2 := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hneg : (2 : ZMod p) ^ (p / 4) = -1 :=
      pow_four_eq_neg_one_of_ne_one hp h16 h4
    have h8t : 8 ∣ orderOf (2 : ZMod p) :=
      eight_dvd_orderOf_two_of_pow_four_eq_neg_one hp h16 hneg
    have h2t : 2 ∣ orderOf (2 : ZMod p) := dvd_trans (by norm_num : 2 ∣ 8) h8t
    have hte : Even (orderOf (2 : ZMod p)) := even_iff_two_dvd.mpr h2t
    have hnegHalf : (2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2) = -1 :=
      two_pow_half_orderOf_eq_neg_one hp hp2' hte
    obtain ⟨u, hu⟩ := h8t
    have ht2u : orderOf (2 : ZMod p) / 2 = 4 * u := by
      rw [hu]
      omega
    obtain ⟨i', hi'⟩ : ∃ i', i = 4 * i' + 2 := ⟨i / 4, by omega⟩
    have hoddv : Odd (2 * i' + 1) := ⟨i', by ring⟩
    -- Odd part of `gcd u (2i'+1)`: killed by `p ≡ -1 (mod oddPartN i)`.
    have hguv : Nat.gcd u (2 * i' + 1) = 1 := by
      by_contra hne
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
      have hℓu : ℓ ∣ u := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
      have hℓv : ℓ ∣ 2 * i' + 1 := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        obtain ⟨c, hc⟩ := hℓv
        omega
      have hℓi : ℓ ∣ i := by
        have hmul : ℓ ∣ 2 * (2 * i' + 1) := dvd_mul_of_dvd_right hℓv 2
        have heq : 2 * (2 * i' + 1) = 4 * i' + 2 := by ring
        rw [hi']
        rwa [heq] at hmul
      have hℓm : ℓ ∣ oddPartN i := dvd_oddPartN_of_dvd hℓ hℓ2 hℓi
      have hℓt : ℓ ∣ orderOf (2 : ZMod p) := by
        rw [hu]
        exact dvd_mul_of_dvd_right hℓu 8
      exact not_dvd_sub_one_of_modEq_neg_one262 (odd_oddPartN hi0) hpi hℓ hℓm
        (dvd_trans hℓt horddvd)
    -- Remove the factor `2` in front of `u`.
    have hgu2v : Nat.gcd (2 * u) (2 * i' + 1) = 1 := by
      refine Nat.dvd_antisymm ?_ ?_
      · have hgv : Nat.gcd (2 * u) (2 * i' + 1) ∣ 2 * i' + 1 :=
          Nat.gcd_dvd_right _ _
        have hgodd : Odd (Nat.gcd (2 * u) (2 * i' + 1)) := Odd.of_dvd_nat hoddv hgv
        have hcop : Nat.Coprime (Nat.gcd (2 * u) (2 * i' + 1)) 2 :=
          hgodd.coprime_two_right
        have hgu : Nat.gcd (2 * u) (2 * i' + 1) ∣ u :=
          hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
        have hgg : Nat.gcd (2 * u) (2 * i' + 1) ∣ Nat.gcd u (2 * i' + 1) :=
          Nat.dvd_gcd hgu hgv
        rwa [hguv] at hgg
      · exact one_dvd _
    -- `gcd t (2i) = 4`
    have hgt2i : Nat.gcd (orderOf (2 : ZMod p)) (2 * i) = 4 := by
      have ht_eq : orderOf (2 : ZMod p) = 4 * (2 * u) := by rw [hu]; ring
      have h2i_eq : 2 * i = 4 * (2 * i' + 1) := by rw [hi']; ring
      rw [ht_eq, h2i_eq, Nat.gcd_mul_left, hgu2v, mul_one]
    -- Two-part: `gcd t (i + t/2)` is even, divides `4`, and is not divisible by `4`.
    have h2g : 2 ∣ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) := by
      refine Nat.dvd_gcd h2t ?_
      have hie : i + orderOf (2 : ZMod p) / 2 = 2 * (2 * i' + 1 + 2 * u) := by
        rw [hi', ht2u]
        ring
      rw [hie]
      exact dvd_mul_right 2 _
    have h4g : ¬ 4 ∣ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) := by
      intro h4gd
      have h4e : 4 ∣ i + orderOf (2 : ZMod p) / 2 := dvd_trans h4gd (Nat.gcd_dvd_right _ _)
      have hmod : (i + orderOf (2 : ZMod p) / 2) % 4 = 2 := by
        rw [hi', ht2u]
        omega
      have h0 : (i + orderOf (2 : ZMod p) / 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4e
      omega
    have hg4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 4 := by
      have hgt : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          orderOf (2 : ZMod p) := Nat.gcd_dvd_left _ _
      have hges : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          i + orderOf (2 : ZMod p) / 2 := Nat.gcd_dvd_right _ _
      have hg2e : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          2 * (i + orderOf (2 : ZMod p) / 2) := dvd_mul_of_dvd_right hges 2
      have hsub := Nat.dvd_sub hg2e hgt
      have h2i : 2 * (i + orderOf (2 : ZMod p) / 2) - orderOf (2 : ZMod p) = 2 * i := by
        rw [hu]
        omega
      have hg2i : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 2 * i := by
        rwa [h2i] at hsub
      have hgg : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          Nat.gcd (orderOf (2 : ZMod p)) (2 * i) := Nat.dvd_gcd hgt hg2i
      rwa [hgt2i] at hgg
    have hgcd : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) = 2 := by
      have hle4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≤ 4 :=
        Nat.le_of_dvd (by norm_num) hg4
      have hge2 : 2 ≤ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) :=
        Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hg4 (by norm_num)) h2g
      have hne4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≠ 4 :=
        fun heq => h4g (by rw [heq])
      have hne3 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≠ 3 := by
        intro h3
        have h34 : 3 ∣ 4 := h3 ▸ hg4
        norm_num at h34
      omega
    -- Cast `-2^i` as `2^(i + t/2)` and compare orders.
    have hcast : ((-((2 : ℤ) ^ i) : ℤ) : ZMod p) =
        (2 : ZMod p) ^ (i + orderOf (2 : ZMod p) / 2) := by
      push_cast
      rw [show -((2 : ZMod p) ^ i) = (-1) * (2 : ZMod p) ^ i by ring, ← hnegHalf, ← pow_add]
      congr 1
      omega
    have h4ord : orderOf (4 : ZMod p) = orderOf (2 : ZMod p) / 2 := by
      have h4eq : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by ring
      rw [h4eq, orderOf_pow' (x := (2 : ZMod p)) (n := 2) (by norm_num)]
      rw [Nat.gcd_eq_right h2t]
    rw [hcast, orderOf_pow' (x := (2 : ZMod p))
      (by omega : i + orderOf (2 : ZMod p) / 2 ≠ 0), hgcd, h4ord]

end ProofGen.Erdos479
