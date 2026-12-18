module

public import ProofGen.Erdos479.Phase259MainDivergesFourQuartic
public import ProofGen.Erdos479.Phase263K2MNFour16
public import ProofGen.Erdos479.Phase240K2MNDensity
public import ProofGen.Erdos479.Phase220SmallL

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

/-! ## 3. `M = 1`: `QuarticAPAt 1`

The modulus-`1` congruence `p % 1 = 2 % 1` is `0 = 0`, so `QuarticAPAt 1` is the
divergence of `∑ 1/p` over primes `p ≡ 1 (mod 16)` at which `2` is not a fourth
power (`2 ^ (p/4) ≠ 1`).

Strategy:
* in `ℚ(ζ₁₆) = Fcyc2 1 16 1` the completely split primes are exactly
  `{p : 16 ∣ p - 1}` (`forall_ramificationInertia_fcyc2_iff`), with `θ`-density
  `1/8` (`thetaSplit_div_tendsto_of_PIT`, `finrank_fcyc2_one_sixteen`);
* in `ℚ(ζ₁₆, 2^{1/4}) = K2MN 4 16 1` they are exactly
  `{p : 16 ∣ p - 1, 2^{p/4} = 1}` outside a finite exception set
  (`splitCompletely_K2MN_iff_level240`), with `θ`-density `1/16`
  (`thetaSplit_div_tendsto_of_PIT`, `finrank_K2MN_four_sixteen`);
* the target set is the difference of the two, so its `θ`-count also has
  density `1/16`;
* a geometric-block lemma turns `c·X ≤ θ X ≤ C·X` (with `2c > C`) into
  divergence of the reciprocal sum. -/

/-- The prime set of `QuarticAPAt 1`: primes `p ≤ X` with `p ≡ 1 (mod 16)` at
which `2` is not a fourth power (`2 ^ (p/4) ≠ 1`).  The congruence
`p % 1 = 2 % 1` of the definition is dropped (it is `0 = 0`). -/
noncomputable def quarticSet262 (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ p % 16 = 1 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1)

theorem mem_quarticSet262 {p X : ℕ} :
    p ∈ quarticSet262 X ↔
      p ≤ X ∧ p.Prime ∧ p % 16 = 1 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1 := by
  rw [quarticSet262, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem quarticSet262_mono {X Y : ℕ} (hXY : X ≤ Y) : quarticSet262 X ⊆ quarticSet262 Y := by
  intro p hp
  rw [mem_quarticSet262] at hp ⊢
  exact ⟨le_trans hp.1 hXY, hp.2⟩

theorem prime_of_mem_quarticSet262 {p X : ℕ} (hp : p ∈ quarticSet262 X) : p.Prime :=
  (mem_quarticSet262.mp hp).2.1

/-- For `p ≡ 1 (mod 16)`, the exponents `p/4` and `(p-1)/4` agree. -/
theorem div_four_eq_of_mod_sixteen {p : ℕ} (h : p % 16 = 1) : p / 4 = (p - 1) / 4 := by
  omega

theorem dvd_sub_one_of_mod_sixteen {p : ℕ} (hp : 0 < p) (h : p % 16 = 1) :
    16 ∣ p - 1 := by
  have hdecomp : p = 16 * (p / 16) + 1 := by
    rw [← h]
    exact (Nat.div_add_mod p 16).symm
  rw [hdecomp]
  exact ⟨p / 16, by omega⟩

theorem mod_sixteen_eq_one_of_dvd {p : ℕ} (hp : p.Prime) (h : 16 ∣ p - 1) :
    p % 16 = 1 := by
  obtain ⟨q, hq⟩ := h
  have hp1 : 1 ≤ p := hp.one_le
  have hpeq : p = 16 * q + 1 := by omega
  rw [hpeq, Nat.mul_add_mod]

theorem ne_two_of_prime_of_mod_sixteen {p : ℕ} (_hp : p.Prime) (h : p % 16 = 1) :
    p ≠ 2 := by
  intro h2
  rw [h2] at h
  norm_num at h

/-- **Cyclotomic split characterisation at `ℚ(ζ₁₆)`:** for an odd prime `p`,
`p` splits completely in `Fcyc2 1 16 1 = ℚ(ζ₁₆)` iff `p ≡ 1 (mod 16)`. -/
theorem splitCompletely_fcyc_one_sixteen_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    splitCompletely (Fcyc2 1 16 1) p ↔ 16 ∣ p - 1 := by
  haveI : NumberField (Fcyc2 1 16 1) := numberField_fcyc2 (by norm_num) (by norm_num) 1
  have hpl : ¬ p ∣ Nat.lcm 1 16 := by
    rw [Nat.lcm_one_left]
    intro hdvd
    have h2 : p ∣ 2 := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h16] at hdvd
      exact hp.dvd_of_dvd_pow hdvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have h2le : 2 ≤ p := hp.two_le
    exact hp2 (by omega)
  have key := forall_ramificationInertia_fcyc2_iff (m := 1) (n := 16) (k := 1)
    (by norm_num) (by norm_num) hp hpl
  constructor
  · rintro ⟨-, hall⟩
    exact key.mp fun 𝔓 h𝔓 hlie =>
      hall 𝔓 h𝔓 ((mem_liesOver_span_iff (Fcyc2 1 16 1) hp h𝔓).mp hlie)
  · intro h
    exact ⟨hp, fun 𝔓 h𝔓 hmem =>
      key.mpr h 𝔓 h𝔓 ((mem_liesOver_span_iff (Fcyc2 1 16 1) hp h𝔓).mpr hmem)⟩

/-- Membership in the split set of `ℚ(ζ₁₆)`, arithmetically. -/
theorem mem_splitPrimesLe_fcyc_one_sixteen {p X : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∈ splitPrimesLe (Fcyc2 1 16 1) X ↔ p ≤ X ∧ 16 ∣ p - 1 := by
  rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨-, hX⟩, -, hs⟩
    exact ⟨hX, (splitCompletely_fcyc_one_sixteen_iff hp hp2).mp hs⟩
  · rintro ⟨hX, h16⟩
    exact ⟨⟨hp.pos, hX⟩, hp, (splitCompletely_fcyc_one_sixteen_iff hp hp2).mpr h16⟩

/-- Membership in the split set of `K2MN 4 16 1`, arithmetically, outside the
exception set `E` of `exists_exception_set_K2MN_four_sixteen`. -/
theorem mem_splitPrimesLe_K2MN_four_sixteen {E : Finset ℕ}
    (hE : ∀ {p : ℕ}, p.Prime → p ∉ E →
      (splitCompletely (K2MN 4 16 1) p ↔ p % 16 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1))
    {p X : ℕ} (hp : p.Prime) (hpE : p ∉ E) :
    p ∈ splitPrimesLe (K2MN 4 16 1) X ↔
      p ≤ X ∧ p % 16 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1 := by
  rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨-, hX⟩, -, hs⟩
    exact ⟨hX, (hE hp hpE).mp hs⟩
  · rintro ⟨hX, h16, h2⟩
    exact ⟨⟨hp.pos, hX⟩, hp, (hE hp hpE).mpr ⟨h16, h2⟩⟩

/-- **Finite exception set for `K2MN 4 16 1`:** for every prime `p` outside `E`
(and `2 ∈ E`), `p` splits completely in `ℚ(ζ₁₆, 2^{1/4})` iff `p ≡ 1 (mod 16)`
and `2` is a fourth power mod `p`. -/
theorem exists_exception_set_K2MN_four_sixteen :
    ∃ E : Finset ℕ, 2 ∈ E ∧ ∀ {p : ℕ}, p.Prime → p ∉ E →
      (splitCompletely (K2MN 4 16 1) p ↔ p % 16 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1) := by
  haveI : NumberField (K2MN 4 16 1) :=
    numberField_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  haveI : NumberField (Fcyc2 4 16 1) := numberField_fcyc2 (by norm_num) (by norm_num) 1
  haveI : NumberField (Falpha2 4 16 1) :=
    numberField_falpha2 (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  obtain ⟨dα, dβ, hdα0, hdβ0, hiff⟩ :=
    splitCompletely_K2MN_iff_level240 (m := 4) (n := 16) (k := 1)
      (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  refine ⟨(2 * Nat.lcm 4 16).primeFactors ∪ (1 : ℤ).natAbs.primeFactors ∪
    (Algebra.norm ℤ dα).natAbs.primeFactors ∪ (Algebra.norm ℤ dβ).natAbs.primeFactors ∪
    (NumberField.discr (K2MN 4 16 1)).natAbs.primeFactors, ?_, ?_⟩
  · simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 _, by norm_num⟩))))
  · intro p hp hpE
    simp only [Finset.mem_union, not_or] at hpE
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hpE
    have hlcm : (2 * Nat.lcm 4 16) ≠ 0 := by norm_num
    have hkabs : (1 : ℤ).natAbs ≠ 0 := by norm_num
    have hα0 : (Algebra.norm ℤ dα).natAbs ≠ 0 := fun h =>
      algebraNorm_ringOfIntegers_ne_zero_240 hdα0 (Int.natAbs_eq_zero.mp h)
    have hβ0 : (Algebra.norm ℤ dβ).natAbs ≠ 0 := fun h =>
      algebraNorm_ringOfIntegers_ne_zero_240 hdβ0 (Int.natAbs_eq_zero.mp h)
    have hdisc0 : (NumberField.discr (K2MN 4 16 1)).natAbs ≠ 0 := fun h =>
      NumberField.discr_ne_zero (K2MN 4 16 1) (Int.natAbs_eq_zero.mp h)
    have hsp := hiff hp
      (fun hd => h1 (Nat.mem_primeFactors.mpr ⟨hp, hd, hlcm⟩))
      (fun hd => h2 (Nat.mem_primeFactors.mpr ⟨hp, hd, hkabs⟩))
      (fun hd => h3 (Nat.mem_primeFactors.mpr ⟨hp, hd, hα0⟩))
      (fun hd => h4 (Nat.mem_primeFactors.mpr ⟨hp, hd, hβ0⟩))
      (fun hd => h5 (Nat.mem_primeFactors.mpr
        ⟨hp, by simpa using Int.natAbs_dvd_natAbs.mpr hd, hdisc0⟩))
    rw [hsp]
    unfold levelPred2
    constructor
    · rintro ⟨-, -, h16, h2, -⟩
      refine ⟨mod_sixteen_eq_one_of_dvd hp h16, ?_⟩
      rw [div_four_eq_of_mod_sixteen (mod_sixteen_eq_one_of_dvd hp h16)]
      exact h2
    · rintro ⟨h16, h2⟩
      have hdvd : 16 ∣ p - 1 := dvd_sub_one_of_mod_sixteen hp.pos h16
      refine ⟨hp, dvd_trans (by norm_num : 4 ∣ 16) hdvd, hdvd, ?_, by simp⟩
      rw [div_four_eq_of_mod_sixteen h16] at h2
      exact h2

/-- **`θ`-bookkeeping.**  The log-weighted count of `quarticSet262 X` differs from
`θ_{ℚ(ζ₁₆)}(X) − θ_{ℚ(ζ₁₆,2^{1/4})}(X)` by a constant (the exceptional primes of
`exists_exception_set_K2MN_four_sixteen`, doubled). -/
theorem theta_bookkeeping262 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      |(∑ p ∈ quarticSet262 X, Real.log p) -
        (thetaSplitK (Fcyc2 1 16 1) X - thetaSplitK (K2MN 4 16 1) X)| ≤ C := by
  obtain ⟨E, h2E, hEchar⟩ := exists_exception_set_K2MN_four_sixteen
  refine ⟨2 * ∑ p ∈ E, Real.log p, ?_, ?_⟩
  · have := Finset.sum_nonneg (s := E) (f := fun p : ℕ => Real.log p)
      fun p _ => Real.log_natCast_nonneg p
    linarith
  intro X
  set Q : Finset ℕ := quarticSet262 X with hQ
  set A1 : Finset ℕ := splitPrimesLe (Fcyc2 1 16 1) X with hA1
  set A4 : Finset ℕ := splitPrimesLe (K2MN 4 16 1) X with hA4
  set f : ℕ → ℝ := fun p => Real.log p with hf
  have hfnonneg : ∀ p, 0 ≤ f p := fun p => Real.log_natCast_nonneg p
  have hprimeof : ∀ {p : ℕ}, p ∈ A1 → p.Prime := by
    intro p hp
    rw [hA1, splitPrimesLe, Finset.mem_filter] at hp
    exact hp.2.1
  have hprimeof4 : ∀ {p : ℕ}, p ∈ A4 → p.Prime := by
    intro p hp
    rw [hA4, splitPrimesLe, Finset.mem_filter] at hp
    exact hp.2.1
  -- The target set is (split in `ℚ(ζ₁₆)`) minus (split in `K2MN`), outside `E`.
  have hQA1 : ∀ p ∈ Q, p ∉ E → p ∈ A1 := by
    intro p hpQ hpE
    rw [hQ, mem_quarticSet262] at hpQ
    obtain ⟨hpX, hpp, hmod, -⟩ := hpQ
    rw [hA1, mem_splitPrimesLe_fcyc_one_sixteen hpp
      (ne_two_of_prime_of_mod_sixteen hpp hmod)]
    exact ⟨hpX, dvd_sub_one_of_mod_sixteen hpp.pos hmod⟩
  have hQA4 : ∀ p ∈ Q, p ∉ E → p ∉ A4 := by
    intro p hpQ hpE hpA4
    rw [hQ, mem_quarticSet262] at hpQ
    obtain ⟨-, hpp, hmod, hpow⟩ := hpQ
    have h := (mem_splitPrimesLe_K2MN_four_sixteen (E := E) hEchar hpp hpE).mp hpA4
    exact hpow h.2.2
  have hA1A4Q : ∀ p ∈ A1, p ∉ E → p ∉ A4 → p ∈ Q := by
    intro p hpA1 hpE hpA4
    have hpp : p.Prime := hprimeof hpA1
    have hp2 : p ≠ 2 := fun h => hpE (h ▸ h2E)
    have h := (mem_splitPrimesLe_fcyc_one_sixteen hpp hp2).mp hpA1
    rw [hQ, mem_quarticSet262]
    refine ⟨h.1, hpp, mod_sixteen_eq_one_of_dvd hpp h.2, ?_⟩
    intro hpow
    exact hpA4 ((mem_splitPrimesLe_K2MN_four_sixteen (E := E) hEchar hpp hpE).mpr
      ⟨h.1, mod_sixteen_eq_one_of_dvd hpp h.2, hpow⟩)
  have hA4A1 : ∀ p ∈ A4, p ∉ E → p ∈ A1 := by
    intro p hpA4 hpE
    have hpp : p.Prime := hprimeof4 hpA4
    have h := (mem_splitPrimesLe_K2MN_four_sixteen (E := E) hEchar hpp hpE).mp hpA4
    rw [hA1, mem_splitPrimesLe_fcyc_one_sixteen hpp (fun h2 => hpE (h2 ▸ h2E))]
    exact ⟨h.1, dvd_sub_one_of_mod_sixteen hpp.pos h.2.1⟩
  -- Splitting a finset into the part in `E` and the part outside.
  have hsplit : ∀ {Y : Finset ℕ}, ∑ p ∈ Y, f p =
      ∑ p ∈ Y \ E, f p + ∑ p ∈ Y ∩ E, f p := by
    intro Y
    have h := Finset.sum_sdiff (f := f) (s₁ := Y ∩ E) (s₂ := Y) Finset.inter_subset_left
    rw [Finset.sdiff_inter_self_left] at h
    linarith [h]
  have hcapE : ∀ {Y : Finset ℕ}, ∑ p ∈ Y ∩ E, f p ≤ ∑ p ∈ E, f p :=
    fun {Y} => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun p _ _ => hfnonneg p
  have hcapE0 : ∀ {Y : Finset ℕ}, 0 ≤ ∑ p ∈ Y ∩ E, f p :=
    fun {Y} => Finset.sum_nonneg fun p _ => hfnonneg p
  -- The target count is squeezed between `θ_{A1} - θ_{A4}` and its constant slack.
  have hQge : ∑ p ∈ A1 \ A4, f p - ∑ p ∈ E, f p ≤ ∑ p ∈ Q, f p := by
    have hsub : (A1 \ A4) \ E ⊆ Q \ E := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpA1, hpA4⟩ := Finset.mem_sdiff.mp hp1
      exact Finset.mem_sdiff.mpr ⟨hA1A4Q p hpA1 hp2 hpA4, hp2⟩
    have h1 : ∑ p ∈ (A1 \ A4) \ E, f p ≤ ∑ p ∈ Q \ E, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hfnonneg p
    have h2 : ∑ p ∈ A1 \ A4, f p ≤ ∑ p ∈ (A1 \ A4) \ E, f p + ∑ p ∈ E, f p := by
      have h := hsplit (Y := A1 \ A4)
      linarith [hcapE (Y := A1 \ A4)]
    linarith [hsplit (Y := Q), hcapE0 (Y := Q)]
  have hQle : ∑ p ∈ Q, f p ≤ ∑ p ∈ A1 \ A4, f p + ∑ p ∈ E, f p := by
    have h1 : ∑ p ∈ Q \ E, f p ≤ ∑ p ∈ A1 \ A4, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg (by
        intro p hp
        obtain ⟨hpQ, hpE⟩ := Finset.mem_sdiff.mp hp
        exact Finset.mem_sdiff.mpr ⟨hQA1 p hpQ hpE, hQA4 p hpQ hpE⟩)
        fun p _ _ => hfnonneg p
    linarith [hsplit (Y := Q), hcapE (Y := Q)]
  have hA1A4bounds : ∑ p ∈ A1 \ A4, f p - ∑ p ∈ E, f p ≤
        (∑ p ∈ A1, f p - ∑ p ∈ A4, f p) ∧
      (∑ p ∈ A1, f p - ∑ p ∈ A4, f p) ≤ ∑ p ∈ A1 \ A4, f p := by
    have hA4le : ∑ p ∈ A4, f p ≤ ∑ p ∈ A1 ∩ A4, f p + ∑ p ∈ E, f p := by
      have hsub : A4 \ A1 ⊆ E := by
        intro p hp
        obtain ⟨hpA4, hpA1⟩ := Finset.mem_sdiff.mp hp
        by_contra hpE
        exact hpA1 (hA4A1 p hpA4 hpE)
      have h1 : ∑ p ∈ A4 \ A1, f p ≤ ∑ p ∈ E, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hfnonneg p
      have h := Finset.sum_sdiff (f := f) (s₁ := A1 ∩ A4) (s₂ := A4)
        Finset.inter_subset_right
      rw [Finset.sdiff_inter_self_right] at h
      linarith [h]
    have hA1split : ∑ p ∈ A1, f p = ∑ p ∈ A1 \ A4, f p + ∑ p ∈ A1 ∩ A4, f p := by
      have h := Finset.sum_sdiff (f := f) (s₁ := A1 ∩ A4) (s₂ := A1) Finset.inter_subset_left
      rw [Finset.sdiff_inter_self_left] at h
      linarith [h]
    have hA4leA1A4 : ∑ p ∈ A1 ∩ A4, f p ≤ ∑ p ∈ A4, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ => hfnonneg p
    constructor <;> linarith [hA1split, hA4le, hA4leA1A4]
  have hθ1 : thetaSplitK (Fcyc2 1 16 1) X = ∑ p ∈ A1, f p := by
    rw [thetaSplitK, ← hA1]
  have hθ4 : thetaSplitK (K2MN 4 16 1) X = ∑ p ∈ A4, f p := by
    rw [thetaSplitK, ← hA4]
  rw [hθ1, hθ4, abs_le]
  constructor <;> linarith [hQge, hQle, hA1A4bounds.1, hA1A4bounds.2]

/-- **`θ`-density of the modulus-`1` quartic set:** `θ_T(x)/x → 1/16`.

The split density is `1/8` for `ℚ(ζ₁₆)` (`Fcyc2 1 16 1`, degree `8`) and `1/16`
for `ℚ(ζ₁₆, 2^{1/4})` (`K2MN 4 16 1`, degree `16`); the bookkeeping bound
`theta_bookkeeping262` makes `θ_T` agree with the difference up to `o(x)`. -/
theorem theta_quartic262_div_tendsto :
    Tendsto (fun X : ℕ => (∑ p ∈ quarticSet262 X, Real.log p) / (X : ℝ))
      atTop (𝓝 (1 / 16)) := by
  obtain ⟨C, hC, hbook⟩ := theta_bookkeeping262
  have h1 : Tendsto (fun X : ℕ => thetaSplitK (Fcyc2 1 16 1) X / (X : ℝ))
      atTop (𝓝 (1 / 8)) := by
    haveI : NumberField (Fcyc2 1 16 1) :=
      numberField_fcyc2 (by norm_num) (by norm_num) 1
    haveI : IsCyclotomicExtension {16} ℚ (Fcyc2 1 16 1) :=
      isCyclotomicExtension_fcyc2 (m := 1) (n := 16) (by norm_num) (by norm_num) 1
    haveI : IsGalois ℚ (Fcyc2 1 16 1) :=
      IsCyclotomicExtension.isGalois {16} ℚ (Fcyc2 1 16 1)
    have h := thetaSplit_div_tendsto_of_PIT (Fcyc2 1 16 1)
      (primeIdealTheoremHyp_all220 (Fcyc2 1 16 1))
    rwa [finrank_fcyc2_one_sixteen] at h
  have h4 : Tendsto (fun X : ℕ => thetaSplitK (K2MN 4 16 1) X / (X : ℝ))
      atTop (𝓝 (1 / 16)) := by
    haveI : NumberField (K2MN 4 16 1) :=
      numberField_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
    haveI : IsGalois ℚ (K2MN 4 16 1) :=
      isGalois_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
    have h := thetaSplit_div_tendsto_of_PIT (K2MN 4 16 1)
      (primeIdealTheoremHyp_K2MN_of_idealCounting (by norm_num) (by norm_num)
        (by norm_num : (1 : ℤ) ≠ 0))
    rwa [finrank_K2MN_four_sixteen] at h
  -- The difference of the two split counts.
  have hdiff : Tendsto (fun X : ℕ =>
      (thetaSplitK (Fcyc2 1 16 1) X - thetaSplitK (K2MN 4 16 1) X) / (X : ℝ))
      atTop (𝓝 (1 / 16)) := by
    have h := h1.sub h4
    have hval : (1 : ℝ) / 8 - 1 / 16 = 1 / 16 := by norm_num
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards with X
    exact (sub_div (thetaSplitK (Fcyc2 1 16 1) X) (thetaSplitK (K2MN 4 16 1) X)
      ((X : ℝ))).symm
  -- The bookkeeping error is `O(1/x)`.
  have herr : Tendsto (fun X : ℕ => ((∑ p ∈ quarticSet262 X, Real.log p) -
      (thetaSplitK (Fcyc2 1 16 1) X - thetaSplitK (K2MN 4 16 1) X)) / (X : ℝ))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun X : ℕ => C / (X : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    refine squeeze_zero_norm (a := fun X : ℕ => C / (X : ℝ)) ?_ hlim
    intro X
    rcases Nat.eq_zero_or_pos X with hX | hX
    · subst hX
      simp
    · have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hX0]
      exact div_le_div_of_nonneg_right (abs_le.mpr (abs_le.mp (hbook X))) hX0.le
  have hsum := hdiff.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hX0 : (X : ℝ) ≠ 0 := by
    have : X ≠ 0 := by omega
    exact_mod_cast this
  rw [← add_div]
  congr 1
  ring

/-! ## 4. Geometric-block divergence and `QuarticAPAt 1` -/

/-- **Harmonic lower bound**: `log (N + 1) ≤ Σ_{j<N} 1/(j+1)`, by induction from
`log x ≤ x - 1` at `x = (n+2)/(n+1)`. -/
theorem log_succ_le_sum_range_inv262 (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hstep : Real.log ((n : ℝ) + 2) ≤
          Real.log ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
        have hx : (0 : ℝ) < ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hx
        rw [Real.log_div (by positivity) (by positivity)] at hlog
        have hsub : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
          field_simp
          ring
        rw [hsub] at hlog
        linarith
      have hgoal : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [hgoal]
      linarith

/-- **Eventual linear bounds** for the log-weighted quartic count, from its density
limit `1/16`: for `c < 1/16 < C`, eventually `c·X ≤ θ X ≤ C·X`. -/
theorem theta_bounds262 {c C : ℝ} (hc : c < 1 / 16) (hC : 1 / 16 < C) :
    ∀ᶠ X : ℕ in atTop,
      c * X ≤ ∑ p ∈ quarticSet262 X, Real.log p ∧
      ∑ p ∈ quarticSet262 X, Real.log p ≤ C * X := by
  have hmem : ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ quarticSet262 X, Real.log p) / (X : ℝ) ∈ Set.Ioo c C :=
    theta_quartic262_div_tendsto.eventually (isOpen_Ioo.mem_nhds ⟨hc, hC⟩)
  filter_upwards [hmem, eventually_ge_atTop 1] with X hX hX1
  rw [Set.mem_Ioo] at hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  exact ⟨le_of_lt ((lt_div_iff₀ hX0).mp hX.1), le_of_lt ((div_lt_iff₀ hX0).mp hX.2)⟩

/-- **Geometric-block divergence for `quarticSet262`.**  If the log-weighted count
`θ X = Σ_{p ∈ quarticSet262 X} log p` is eventually squeezed between `c·X` and `C·X`
with `C < 2c`, then the reciprocal sum `Σ_{p ∈ quarticSet262 X} 1/p` tends to `atTop`.

On the dyadic block `2^j < p ≤ 2^{j+1}` the log-weight is at least `(2c - C)·2^j`,
and every term obeys `1/p ≥ log p / ((j+1)·log 2·2^{j+1})` because `log p ≤ (j+1)·log 2`
and `p ≤ 2^{j+1}`; hence the block contributes at least `(2c - C)/(2(j+1)·log 2)` to the
reciprocal sum.  Summing blocks and using `log(N+1) ≤ Σ_{j<N} 1/(j+1)` gives unbounded
partial sums, and monotonicity upgrades this to `Tendsto atTop atTop`. -/
theorem tendsto_quarticRecip262_atTop {c C : ℝ} (hc : 0 < c) (hCc : C < 2 * c)
    (hbound : ∀ᶠ X : ℕ in atTop,
      c * X ≤ ∑ p ∈ quarticSet262 X, Real.log p ∧
      ∑ p ∈ quarticSet262 X, Real.log p ≤ C * X) :
    Tendsto (fun X : ℕ => ∑ p ∈ quarticSet262 X, (1 : ℝ) / p) atTop atTop := by
  have hδ : 0 < 2 * c - C := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hbound
  obtain ⟨N0, hN0⟩ : ∃ N0, X0 ≤ 2 ^ N0 := ⟨X0, le_of_lt X0.lt_two_pow_self⟩
  set H : ℝ := ∑ j ∈ Finset.range N0, 1 / ((j : ℝ) + 1) with hH
  have hmono : Monotone fun X : ℕ => ∑ p ∈ quarticSet262 X, (1 : ℝ) / p := by
    intro X Y hXY
    exact Finset.sum_le_sum_of_subset_of_nonneg (quarticSet262_mono hXY)
      (fun p _ _ => by positivity)
  refine tendsto_atTop_atTop_of_monotone hmono (fun b => ?_)
  have hlogN : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨N, hbN, hNN0⟩ := ((hlogN.eventually (eventually_ge_atTop
    (b * (2 * Real.log 2) / (2 * c - C) + H + 1))).and
      (eventually_ge_atTop N0)).exists
  refine ⟨2 ^ N, ?_⟩
  -- (i) dyadic blocks telescope to the partial sum
  have hstep : ∀ j : ℕ,
      (∑ p ∈ quarticSet262 (2 ^ (j + 1)) \ quarticSet262 (2 ^ j), (1 : ℝ) / p) =
      (∑ p ∈ quarticSet262 (2 ^ (j + 1)), (1 : ℝ) / p) -
      (∑ p ∈ quarticSet262 (2 ^ j), (1 : ℝ) / p) := by
    intro j
    have hsub : quarticSet262 (2 ^ j) ⊆ quarticSet262 (2 ^ (j + 1)) :=
      quarticSet262_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have h := Finset.sum_sdiff (f := fun p : ℕ => (1 : ℝ) / p) hsub
    linarith
  have htel : ∑ j ∈ Finset.Ico N0 N,
      (∑ p ∈ quarticSet262 (2 ^ (j + 1)) \ quarticSet262 (2 ^ j), (1 : ℝ) / p) =
      ∑ p ∈ quarticSet262 (2 ^ N), (1 : ℝ) / p -
        ∑ p ∈ quarticSet262 (2 ^ N0), (1 : ℝ) / p := by
    rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_Ico_eq_sub _ hNN0]
    have h1 : ∑ k ∈ Finset.range N,
        ((∑ p ∈ quarticSet262 (2 ^ (k + 1)), (1 : ℝ) / p) -
        (∑ p ∈ quarticSet262 (2 ^ k), (1 : ℝ) / p)) =
        ∑ p ∈ quarticSet262 (2 ^ N), (1 : ℝ) / p -
          ∑ p ∈ quarticSet262 (2 ^ 0), (1 : ℝ) / p :=
      Finset.sum_range_sub (fun k : ℕ => ∑ p ∈ quarticSet262 (2 ^ k), (1 : ℝ) / p) N
    have h0 : ∑ k ∈ Finset.range N0,
        ((∑ p ∈ quarticSet262 (2 ^ (k + 1)), (1 : ℝ) / p) -
        (∑ p ∈ quarticSet262 (2 ^ k), (1 : ℝ) / p)) =
        ∑ p ∈ quarticSet262 (2 ^ N0), (1 : ℝ) / p -
          ∑ p ∈ quarticSet262 (2 ^ 0), (1 : ℝ) / p :=
      Finset.sum_range_sub (fun k : ℕ => ∑ p ∈ quarticSet262 (2 ^ k), (1 : ℝ) / p) N0
    linarith [h1, h0]
  -- (ii) per-block lower bound
  have hper : ∀ j ∈ Finset.Ico N0 N,
      (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
        ∑ p ∈ quarticSet262 (2 ^ (j + 1)) \ quarticSet262 (2 ^ j), (1 : ℝ) / p := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨hjN0, -⟩ := hj
    have hj0 : X0 ≤ 2 ^ j := le_trans hN0 (Nat.pow_le_pow_right (by norm_num) hjN0)
    have hsub : quarticSet262 (2 ^ j) ⊆ quarticSet262 (2 ^ (j + 1)) :=
      quarticSet262_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    -- log-weight of the block
    have hθ : (2 * c - C) * (2 : ℝ) ^ j ≤
        ∑ p ∈ quarticSet262 (2 ^ (j + 1)) \ quarticSet262 (2 ^ j), Real.log p := by
      have h1 : c * ((2 ^ (j + 1) : ℕ) : ℝ) ≤
          ∑ p ∈ quarticSet262 (2 ^ (j + 1)), Real.log p :=
        (hX0 _ (le_trans hj0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))).1
      have h2 : ∑ p ∈ quarticSet262 (2 ^ j), Real.log p ≤ C * ((2 ^ j : ℕ) : ℝ) :=
        (hX0 _ hj0).2
      have hcast1 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by
        rw [pow_succ]
        push_cast
        ring
      have hcast2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by
        push_cast
        ring
      rw [hcast1] at h1
      rw [hcast2] at h2
      have hsum := Finset.sum_sdiff (f := fun p : ℕ => Real.log p) hsub
      linarith
    -- termwise comparison with `1/p`
    have hK : (0 : ℝ) < ((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1) := by positivity
    have hterm : ∀ p ∈ quarticSet262 (2 ^ (j + 1)) \ quarticSet262 (2 ^ j),
        Real.log p / (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) ≤ (1 : ℝ) / p := by
      intro p hp
      obtain ⟨hp1, -⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpX, hpp, -, -⟩ := mem_quarticSet262.mp hp1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hcast : ((2 : ℕ) ^ (j + 1) : ℝ) = (2 : ℝ) ^ (j + 1) := by
        push_cast
        ring
      have hpX' : (p : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        rw [← hcast]
        exact_mod_cast hpX
      have hlogp : Real.log p ≤ ((j : ℝ) + 1) * Real.log 2 := by
        have h := Real.log_le_log hp0 hpX'
        rw [Real.log_pow] at h
        push_cast at h
        exact h
      have hinv : (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 / p := by
        rw [one_div, one_div]
        exact inv_anti₀ hp0 hpX'
      have hAB : ((j : ℝ) + 1) * Real.log 2 ≠ 0 := by positivity
      have hC2 : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      calc Real.log p / (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1))
          = Real.log p / (((j : ℝ) + 1) * Real.log 2) * (1 / (2 : ℝ) ^ (j + 1)) := by
            field_simp
        _ ≤ 1 * (1 / (2 : ℝ) ^ (j + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]
            exact hlogp
        _ ≤ 1 / p := by simpa using hinv
    have hsum : (∑ p ∈ quarticSet262 (2 ^ (j + 1)) \ quarticSet262 (2 ^ j),
          Real.log p) /
          (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) ≤
        ∑ p ∈ quarticSet262 (2 ^ (j + 1)) \ quarticSet262 (2 ^ j), (1 : ℝ) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hterm
    have hkey : (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) =
        (2 * c - C) * (2 : ℝ) ^ j /
          (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) := by
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hl2 : Real.log 2 ≠ 0 := hlog2.ne'
      rw [pow_succ]
      field_simp
    rw [hkey]
    exact le_trans (div_le_div_of_nonneg_right hθ hK.le) hsum
  -- (iii) harmonic lower bound on the block index range
  have hharm : Real.log ((N : ℝ) + 1) - H ≤
      ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) :=
      log_succ_le_sum_range_inv262 N
    have h2 : ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) =
        ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) - H := by
      rw [hH]
      exact Finset.sum_Ico_eq_sub _ hNN0
    linarith
  -- (iv) assemble the block sum
  have hblock : ∑ j ∈ Finset.Ico N0 N,
      (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
      ∑ p ∈ quarticSet262 (2 ^ N), (1 : ℝ) / p := by
    have hnonneg : (0 : ℝ) ≤ ∑ p ∈ quarticSet262 (2 ^ N0), (1 : ℝ) / p :=
      Finset.sum_nonneg fun p _ => by positivity
    have h1 : ∑ j ∈ Finset.Ico N0 N,
        (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
        ∑ j ∈ Finset.Ico N0 N,
          (∑ p ∈ quarticSet262 (2 ^ (j + 1)) \ quarticSet262 (2 ^ j), (1 : ℝ) / p) :=
      Finset.sum_le_sum hper
    rw [htel] at h1
    linarith
  have hcomb : (2 * c - C) / (2 * Real.log 2) * (Real.log ((N : ℝ) + 1) - H) ≤
      ∑ j ∈ Finset.Ico N0 N, (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) := by
    have hcoef : (0 : ℝ) ≤ (2 * c - C) / (2 * Real.log 2) :=
      div_nonneg hδ.le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hharm hcoef
    have hsum : (2 * c - C) / (2 * Real.log 2) *
        ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) =
        ∑ j ∈ Finset.Ico N0 N, (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hl2 : Real.log 2 ≠ 0 := hlog2.ne'
      field_simp
    linarith [hmul, hsum]
  have hfinal : b ≤ (2 * c - C) / (2 * Real.log 2) * (Real.log ((N : ℝ) + 1) - H) := by
    have hcoef : (0 : ℝ) ≤ (2 * c - C) / (2 * Real.log 2) :=
      div_nonneg hδ.le (by linarith)
    have hmul : (2 * c - C) / (2 * Real.log 2) *
        (b * (2 * Real.log 2) / (2 * c - C) + 1) ≤
        (2 * c - C) / (2 * Real.log 2) * (Real.log ((N : ℝ) + 1) - H) := by
      refine mul_le_mul_of_nonneg_left ?_ hcoef
      linarith
    have heq : (2 * c - C) / (2 * Real.log 2) *
        (b * (2 * Real.log 2) / (2 * c - C) + 1) =
        b + (2 * c - C) / (2 * Real.log 2) := by
      have hδne : 2 * c - C ≠ 0 := hδ.ne'
      have hl2 : 2 * Real.log 2 ≠ 0 := by positivity
      field_simp
    linarith [hmul, heq, hcoef]
  linarith [hfinal, hcomb, hblock]

/-- **`QuarticAPAt 1`**: the modulus-`1` quartic filter (`p ≡ 1 (mod 16)`, `2` not a
fourth power mod `p`) has divergent reciprocal sum, from the θ-density `1/16`. -/
theorem quarticAPAt_one262 : QuarticAPAt 1 := by
  have h := tendsto_quarticRecip262_atTop (c := 3 / 64) (C := 5 / 64)
    (by norm_num) (by norm_num) (theta_bounds262 (by norm_num) (by norm_num))
  simpa [QuarticAPAt, quarticSet262, Nat.mod_one] using h

end ProofGen.Erdos479
