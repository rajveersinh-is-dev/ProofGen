module

public import ProofGen.Erdos479.Phase257MainDivergesFourPos
public import ProofGen.Erdos479.Phase253APRecip
public import ProofGen.Erdos479.Phase219AbcReplace
public import ProofGen.Erdos479.Phase254MainDivergesNeg

/-!
# Erdős Problem 479: Phase 258 — engine reuse and base-4 main divergence at `-2 ^ i` for odd `i`

Implementation of rank-1 item **R2-1 + R2-2** of `research/wave16/WALL_ppow_R2.md`:

* `tendsto_sum_filter_of_subset` (§1): reciprocal divergence transfers from a set
  of primes to any superset (no cutoff bookkeeping).
* `admRecipDivergesFour_of_class` (§2): if every prime of one residue class is
  admissible for `k`, then the admissible set has divergent reciprocal sum.
* `mod_left_of_mod_mul` / `mod_right_of_mod_mul` (§3): residue extraction from a
  composite modulus.
* `admissibleFourPrimes_neg_two_pow_of_odd_of_modEq` (§4): at `k = -2^i` with `i`
  odd, the class `p ≡ 3 (mod 8)`, `p ≡ 2 (mod i)` forces admissibility.
* `admRecipDivergesFour_neg_two_pow_of_odd` (§5): divergence of the
  admissible-set reciprocal sum at `k = -2^i`, `i` odd.
* `mainDivergesFour_neg_two_pow_of_odd` (§6): `MainDivergesFour (-2^i)` for odd
  `i`, combining the consumer `mainDivergesFour_of_ppowHyp_admRecip257` with the
  proved supply `PPowHyp219_neg_two_pow`.
* `admissibleFourPrimes_neg_two_pow_of_four_dvd_of_modEq` / `admRecipDivergesFour_neg_two_pow_of_four_dvd`
  / `mainDivergesFour_neg_two_pow_of_four_dvd` (§7–9): the same three steps at
  `k = -2^i` with `4 ∣ i` and `i ≥ 1`, on the class `p ≡ 5 (mod 8)`,
  `p ≡ 2 (mod oddPartN i)` (Phase 254 class-5 engine).

Erdős 479 remains **OPEN**: no infinitude of `A k` is claimed; the downstream
weak-signed-equidistribution input is untouched.
-/

@[expose] public section

open Filter
open Classical
open scoped Topology

namespace ProofGen.Erdos479

/-! ## 1. Divergence transfers to supersets -/

/-- **Reciprocal divergence transfers from a set of primes to any superset.**
For each `X` the filtered range over `T` is a sub-finset of the one over `S`, and
the summand `1 / p` is nonnegative. -/
theorem tendsto_sum_filter_of_subset {T S : Set ℕ}
    (h : Tendsto (fun X : ℕ => ∑ p ∈ (Finset.range (X + 1)).filter
        (fun p => p ∈ T), (1 : ℝ) / p) atTop atTop)
    (hTS : T ⊆ S) :
    Tendsto (fun X : ℕ => ∑ p ∈ (Finset.range (X + 1)).filter
        (fun p => p ∈ S), (1 : ℝ) / p) atTop atTop := by
  refine tendsto_atTop_mono (fun X => ?_) h
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hTS hp.2⟩

/-! ## 2. From one residue class to the admissible set -/

/-- **Admissible-set reciprocal divergence from one residue class.**  If every
prime `p` of the class `a mod M` (`M > 0`, `a` coprime to `M`) is admissible for
`k`, then `AdmRecipDivergesFour k`: `APRecipDiverges M a` is definitionally the
reciprocal sum over `{p | p.Prime ∧ p % M = a % M}`, which §1 transfers to its
superset `admissibleFourPrimes k`. -/
theorem admRecipDivergesFour_of_class {k : ℤ} {M a : ℕ} (hM : 0 < M)
    (ha : Nat.Coprime a M)
    (hsub : ∀ p : ℕ, p.Prime → p % M = a % M → p ∈ admissibleFourPrimes k) :
    AdmRecipDivergesFour k :=
  tendsto_sum_filter_of_APRecipDiverges (B := 0) (apRecipDiverges_of_coprime hM ha)
    (fun p _ hp hmod => hsub p hp hmod)

/-! ## 3. Residue extraction from a composite modulus -/

/-- The `M`-residue of a `M * N`-residue. -/
theorem mod_left_of_mod_mul {M N p a : ℕ}
    (h : p % (M * N) = a % (M * N)) : p % M = a % M := by
  rw [← Nat.mod_mod_of_dvd p (dvd_mul_right M N), h,
    Nat.mod_mod_of_dvd a (dvd_mul_right M N)]

/-- The `N`-residue of a `M * N`-residue. -/
theorem mod_right_of_mod_mul {M N p a : ℕ}
    (h : p % (M * N) = a % (M * N)) : p % N = a % N := by
  rw [← Nat.mod_mod_of_dvd p (dvd_mul_left N M), h,
    Nat.mod_mod_of_dvd a (dvd_mul_left N M)]

/-! ## 4. Admissibility at `k = -2 ^ i` for odd `i` (class `p ≡ 3 (mod 8)`) -/

/-- **Admissibility at `k = -2^i`, `i` odd**, forced by `p ≡ 3 (mod 8)` and
`p ≡ 2 (mod i)`.

On the class `p ≡ 3 (mod 8)`, `t = ord_p(2)` satisfies `2 ∣ t` and `¬ 4 ∣ t`
(Phase 255), so `t/2` is odd and `2^(t/2) = -1`.  In `ZMod p`,
`-2^i = 2^(i + t/2)`; the congruence `p ≡ 2 (mod i)` kills every odd prime of
`gcd (t/2) i`, so `gcd t (i + t/2) = 2`, and `orderOf_pow'` gives
`ord_p(-2^i) = t/2 = ord_p(4)`. -/
theorem admissibleFourPrimes_neg_two_pow_of_odd_of_modEq {i p : ℕ} (hi : Odd i)
    (hp : p.Prime) (hp8 : p % 8 = 3) (hpi : p % i = 2 % i) :
    p ∈ admissibleFourPrimes (-((2 : ℤ) ^ i)) := by
  have hp2 : 2 < p := by
    have hp8' : p = 8 * (p / 8) + 3 := by omega
    omega
  refine ⟨hp, hp2, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hZ : (p : ℤ) ∣ (2 : ℤ) ^ i := dvd_neg.mp ⟨c, hc⟩
    have hnat : p ∣ 2 ^ i := by
      have hZ' : (p : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by
        push_cast
        exact hZ
      exact Int.natCast_dvd_natCast.mp hZ'
    have h2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hnat
    have hle := Nat.le_of_dvd (by norm_num) h2dvd
    omega
  · haveI : Fact p.Prime := ⟨hp⟩
    have hp2' : p ≠ 2 := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    obtain ⟨h2t, h4t⟩ := two_dvd_orderOf_two_of_mod_eight_eq_three hp hp8
    have hsodd : Odd (orderOf (2 : ZMod p) / 2) :=
      odd_half_orderOf_two_of_mod_eight_eq_three hp hp8
    have hte : Even (orderOf (2 : ZMod p)) := even_iff_two_dvd.mpr h2t
    have hneg : (2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2) = -1 :=
      two_pow_half_orderOf_eq_neg_one hp hp2' hte
    have hts : orderOf (2 : ZMod p) = 2 * (orderOf (2 : ZMod p) / 2) :=
      (Nat.mul_div_cancel' h2t).symm
    -- Odd part of the gcd: killed by `p ≡ 2 (mod i)`.
    have hgsi : Nat.gcd (orderOf (2 : ZMod p) / 2) i = 1 := by
      by_contra hne
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
      have hℓs : ℓ ∣ orderOf (2 : ZMod p) / 2 := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
      have hℓi : ℓ ∣ i := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        obtain ⟨u, hu⟩ := hsodd
        obtain ⟨v, hv⟩ := hℓs
        omega
      exact not_dvd_sub_one_of_modEq_two (i := i) (x := p) (ℓ := ℓ) hpi hℓ hℓ2 hℓi
        (dvd_trans (dvd_trans hℓs (Nat.div_dvd_of_dvd h2t)) horddvd)
    -- Two-part: `gcd` is even but not divisible by `4`.
    have hgcd : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) = 2 := by
      have h2g : 2 ∣ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) :=
        Nat.dvd_gcd h2t (even_iff_two_dvd.mp (hi.add_odd hsodd))
      have hg2 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 2 := by
        have hgt : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
            orderOf (2 : ZMod p) := Nat.gcd_dvd_left _ _
        have hges : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
            i + orderOf (2 : ZMod p) / 2 := Nat.gcd_dvd_right _ _
        have hg2s : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
            2 * (orderOf (2 : ZMod p) / 2) :=
          dvd_trans hgt ⟨1, by rw [mul_one]; exact hts.symm⟩
        have hg2e : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
            2 * (i + orderOf (2 : ZMod p) / 2) := dvd_mul_of_dvd_right hges 2
        have hg2i : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 2 * i := by
          have h := Nat.dvd_sub hg2e hg2s
          rwa [show 2 * (i + orderOf (2 : ZMod p) / 2) - 2 * (orderOf (2 : ZMod p) / 2) =
            2 * i by omega] at h
        have hgg : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
            Nat.gcd (orderOf (2 : ZMod p)) (2 * i) := Nat.dvd_gcd hgt hg2i
        have hgcd2 : Nat.gcd (orderOf (2 : ZMod p)) (2 * i) = 2 := by
          rw [hts, Nat.gcd_mul_left, hgsi, mul_one]
        rwa [hgcd2] at hgg
      exact Nat.dvd_antisymm hg2 h2g
    have hcast : ((-((2 : ℤ) ^ i) : ℤ) : ZMod p) =
        (2 : ZMod p) ^ (i + orderOf (2 : ZMod p) / 2) := by
      push_cast
      rw [show -((2 : ZMod p) ^ i) = (-1) * (2 : ZMod p) ^ i by ring, ← hneg, ← pow_add]
      congr 1
      omega
    have h4 : orderOf (4 : ZMod p) = orderOf (2 : ZMod p) / 2 := by
      have h4eq : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by ring
      rw [h4eq, orderOf_pow' (x := (2 : ZMod p)) (n := 2) (by norm_num)]
      rw [Nat.gcd_eq_right h2t]
    rw [hcast, orderOf_pow' (x := (2 : ZMod p))
      (by omega : i + orderOf (2 : ZMod p) / 2 ≠ 0), hgcd, h4]

/-! ## 5. Reciprocal divergence at `k = -2 ^ i`, `i` odd -/

/-- **Admissible-set reciprocal divergence at `k = -2^i`, `i` odd.**  The
Dirichlet class `p ≡ 3 (mod 8), p ≡ 2 (mod i)` (modulus `8 * i`, coprime residue
`a` since `i` is odd) consists of admissible primes by §4, so the class sum
diverges into the admissible set. -/
theorem admRecipDivergesFour_neg_two_pow_of_odd {i : ℕ} (hi : Odd i) :
    AdmRecipDivergesFour (-((2 : ℤ) ^ i)) := by
  classical
  have hi0 : i ≠ 0 := hi.pos.ne'
  have hco : Nat.Coprime 8 i := by
    rw [show 8 = 2 ^ 3 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact hi.coprime_two_left
  let a := (Nat.chineseRemainder hco 3 2).val
  have ha8' : a % 8 = 3 % 8 := (Nat.chineseRemainder hco 3 2).prop.1
  have ha8 : a % 8 = 3 := ha8'.trans (by norm_num)
  have hai : a % i = 2 % i := (Nat.chineseRemainder hco 3 2).prop.2
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    calc a % 2 = a % 8 % 2 := (Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 8)).symm
      _ = 3 % 8 % 2 := by rw [ha8]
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
  exact admRecipDivergesFour_of_class (k := -((2 : ℤ) ^ i)) (M := 8 * i) (a := a)
    (Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hi0)) hacop
    (fun p hp hmod =>
      admissibleFourPrimes_neg_two_pow_of_odd_of_modEq hi hp
        ((mod_left_of_mod_mul hmod).trans ha8)
        ((mod_right_of_mod_mul hmod).trans hai))

/-! ## 6. Headline: `MainDivergesFour (-2 ^ i)` for odd `i` -/

/-- **Main-term divergence at `k = -2^i`, `i` odd**: consumer §2 of Phase 257
applied to the proved supply `PPowHyp219_neg_two_pow` and the density of §5. -/
theorem mainDivergesFour_neg_two_pow_of_odd {i : ℕ} (hi : Odd i) :
    MainDivergesFour (-((2 : ℤ) ^ i)) :=
  mainDivergesFour_of_ppowHyp_admRecip257 (PPowHyp219_neg_two_pow (i := i))
    (admRecipDivergesFour_neg_two_pow_of_odd hi)

/-! ## 7. Admissibility at `k = -2 ^ i` for `4 ∣ i` (class `p ≡ 5 (mod 8)`) -/

/-- **Admissibility at `k = -2^i`, `4 ∣ i`**, forced by `p ≡ 5 (mod 8)` and
`p ≡ 2 (mod oddPartN i)`.

On the class `p ≡ 5 (mod 8)`, `t = ord_p(2)` satisfies `4 ∣ t` and `¬ 8 ∣ t`
(Phase 254), so `t = 4u` with `u` odd and `2^(t/2) = -1`.  In `ZMod p`,
`-2^i = 2^(i + t/2)`; writing `i = 4i'`, the odd part of `gcd t (i + t/2)` is
killed by `p ≡ 2 (mod oddPartN i)`, and the 2-part is exactly `2` because
`i + t/2 ≡ 2 (mod 4)`.  Hence `ord_p(-2^i) = t/2 = ord_p(4)`. -/
theorem admissibleFourPrimes_neg_two_pow_of_four_dvd_of_modEq {i p : ℕ} (hi1 : 1 ≤ i)
    (h4 : 4 ∣ i) (hp : p.Prime) (hp8 : p % 8 = 5) (hpi : p % oddPartN i = 2 % oddPartN i) :
    p ∈ admissibleFourPrimes (-((2 : ℤ) ^ i)) := by
  have hp2 : 2 < p := by
    have hp8' : p = 8 * (p / 8) + 5 := by omega
    omega
  refine ⟨hp, hp2, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hZ : (p : ℤ) ∣ (2 : ℤ) ^ i := dvd_neg.mp ⟨c, hc⟩
    have hnat : p ∣ 2 ^ i := by
      have hZ' : (p : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by
        push_cast
        exact hZ
      exact Int.natCast_dvd_natCast.mp hZ'
    have h2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hnat
    have hle := Nat.le_of_dvd (by norm_num) h2dvd
    omega
  · haveI : Fact p.Prime := ⟨hp⟩
    have hp2' : p ≠ 2 := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    obtain ⟨h4t, h8t⟩ := four_dvd_orderOf_two_of_mod_eight_eq_five hp hp8
    have h2t : 2 ∣ orderOf (2 : ZMod p) := dvd_trans (by norm_num : 2 ∣ 4) h4t
    have hte : Even (orderOf (2 : ZMod p)) := even_iff_two_dvd.mpr h2t
    have hneg : (2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2) = -1 :=
      two_pow_half_orderOf_eq_neg_one hp hp2' hte
    obtain ⟨u, hu⟩ := h4t
    have huodd : Odd u := by
      rcases Nat.even_or_odd u with he | ho
      · exfalso
        obtain ⟨v, hv⟩ := he
        exact h8t ⟨v, by rw [hu, hv]; ring⟩
      · exact ho
    obtain ⟨i', hi'⟩ := h4
    have h4i : 4 ∣ i := ⟨i', hi'⟩
    have ht2 : orderOf (2 : ZMod p) / 2 = 2 * u := by
      rw [hu]; omega
    -- Odd part of the gcd: killed by `p ≡ 2 (mod oddPartN i)`.
    have hgui : Nat.gcd u i' = 1 := by
      by_contra hne
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
      have hℓu : ℓ ∣ u := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
      have hℓi' : ℓ ∣ i' := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        obtain ⟨x, hx⟩ := huodd
        obtain ⟨y, hy⟩ := hℓu
        omega
      have hℓi : ℓ ∣ i := by rw [hi']; exact dvd_mul_of_dvd_right hℓi' 4
      exact not_dvd_sub_one_of_modEq_two (i := oddPartN i) (x := p) (ℓ := ℓ) hpi hℓ hℓ2
        (dvd_oddPartN_of_dvd hℓ hℓ2 hℓi)
        (dvd_trans (dvd_trans hℓu ⟨4, by rw [hu, mul_comm]⟩) horddvd)
    have hgu2i : Nat.gcd u (2 * i') = Nat.gcd u i' := by
      refine Nat.dvd_antisymm ?_ ?_
      · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
        have hcop : Nat.Coprime (Nat.gcd u (2 * i')) 2 :=
          (huodd.of_dvd_nat (Nat.gcd_dvd_left _ _)).coprime_two_right
        exact hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right u (2 * i'))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u i') 2)
    -- The gcd is even and divides `4`.
    have h2g : 2 ∣ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) := by
      refine Nat.dvd_gcd h2t (dvd_add ?_ ?_)
      · exact dvd_trans (by norm_num : 2 ∣ 4) h4i
      · rw [ht2]
        exact dvd_mul_right 2 u
    have h4g : ¬ 4 ∣ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) := by
      intro h
      have h4e : 4 ∣ i + orderOf (2 : ZMod p) / 2 := dvd_trans h (Nat.gcd_dvd_right _ _)
      have hmod : (i + orderOf (2 : ZMod p) / 2) % 4 = 2 := by
        rw [hi', ht2]
        obtain ⟨v, hv⟩ := huodd
        omega
      have h0 : (i + orderOf (2 : ZMod p) / 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4e
      omega
    have hg4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 4 := by
      have hgt : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          orderOf (2 : ZMod p) := Nat.gcd_dvd_left _ _
      have hges : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          i + orderOf (2 : ZMod p) / 2 := Nat.gcd_dvd_right _ _
      have hg4u : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 4 * u :=
        dvd_trans hgt (by rw [hu])
      have hg2e : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          2 * (i + orderOf (2 : ZMod p) / 2) := dvd_mul_of_dvd_right hges 2
      have hg8i : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 8 * i' := by
        have h := Nat.dvd_sub hg2e hg4u
        rwa [show 2 * (i + orderOf (2 : ZMod p) / 2) - 4 * u = 8 * i' by omega] at h
      have hgg : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          Nat.gcd (4 * u) (8 * i') := Nat.dvd_gcd hg4u hg8i
      have hgcd4 : Nat.gcd (4 * u) (8 * i') = 4 := by
        rw [show 8 * i' = 4 * (2 * i') by ring, Nat.gcd_mul_left, hgu2i, hgui, mul_one]
      rwa [hgcd4] at hgg
    -- Conclude `gcd = 2` from `2 ∣ g`, `g ∣ 4` and `g ≠ 4`.
    have hgcd : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) = 2 := by
      have hle4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≤ 4 :=
        Nat.le_of_dvd (by norm_num) hg4
      have hge2 : 2 ≤ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) :=
        Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hg4 (by norm_num)) h2g
      have hne4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≠ 4 := by
        intro h
        exact h4g (by rw [h])
      have hne3 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≠ 3 := by
        intro h
        have h34 : 3 ∣ 4 := h ▸ hg4
        norm_num at h34
      omega
    have hcast : ((-((2 : ℤ) ^ i) : ℤ) : ZMod p) =
        (2 : ZMod p) ^ (i + orderOf (2 : ZMod p) / 2) := by
      push_cast
      rw [show -((2 : ZMod p) ^ i) = (-1) * (2 : ZMod p) ^ i by ring, ← hneg, ← pow_add]
      congr 1
      omega
    have h4ord : orderOf (4 : ZMod p) = orderOf (2 : ZMod p) / 2 := by
      have h4eq : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by ring
      rw [h4eq, orderOf_pow' (x := (2 : ZMod p)) (n := 2) (by norm_num)]
      rw [Nat.gcd_eq_right h2t]
    rw [hcast, orderOf_pow' (x := (2 : ZMod p))
      (by omega : i + orderOf (2 : ZMod p) / 2 ≠ 0), hgcd, h4ord]

/-! ## 8. Reciprocal divergence at `k = -2 ^ i`, `4 ∣ i` -/

/-- **Admissible-set reciprocal divergence at `k = -2^i`, `4 ∣ i`.**  The
Dirichlet class `p ≡ 5 (mod 8), p ≡ 2 (mod oddPartN i)` consists of admissible
primes by §7, so the class sum diverges into the admissible set. -/
theorem admRecipDivergesFour_neg_two_pow_of_four_dvd {i : ℕ} (hi1 : 1 ≤ i) (h4 : 4 ∣ i) :
    AdmRecipDivergesFour (-((2 : ℤ) ^ i)) := by
  classical
  have hi0 : i ≠ 0 := by omega
  have hodd : Odd (oddPartN i) := odd_oddPartN hi0
  have hco : Nat.Coprime 8 (oddPartN i) := by
    rw [show 8 = 2 ^ 3 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact hodd.coprime_two_left
  let a := (Nat.chineseRemainder hco 5 2).val
  have ha8' : a % 8 = 5 % 8 := (Nat.chineseRemainder hco 5 2).prop.1
  have ha8 : a % 8 = 5 := ha8'.trans (by norm_num)
  have hai : a % oddPartN i = 2 % oddPartN i := (Nat.chineseRemainder hco 5 2).prop.2
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    calc a % 2 = a % 8 % 2 := (Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 8)).symm
      _ = 5 % 8 % 2 := by rw [ha8]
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
  exact admRecipDivergesFour_of_class (k := -((2 : ℤ) ^ i)) (M := 8 * oddPartN i) (a := a)
    (Nat.mul_pos (by norm_num) (oddPartN_pos hi0)) hacop
    (fun p hp hmod =>
      admissibleFourPrimes_neg_two_pow_of_four_dvd_of_modEq hi1 h4 hp
        ((mod_left_of_mod_mul hmod).trans ha8)
        ((mod_right_of_mod_mul hmod).trans hai))

/-! ## 9. Headline: `MainDivergesFour (-2 ^ i)` for `4 ∣ i` -/

/-- **Main-term divergence at `k = -2^i`, `4 ∣ i` (`i ≥ 1`)**: the consumer of
Phase 257 applied to the proved supply `PPowHyp219_neg_two_pow` and the density
of §8. -/
theorem mainDivergesFour_neg_two_pow_of_four_dvd {i : ℕ} (hi1 : 1 ≤ i) (h4 : 4 ∣ i) :
    MainDivergesFour (-((2 : ℤ) ^ i)) :=
  mainDivergesFour_of_ppowHyp_admRecip257 (PPowHyp219_neg_two_pow (i := i))
    (admRecipDivergesFour_neg_two_pow_of_four_dvd hi1 h4)

end ProofGen.Erdos479

