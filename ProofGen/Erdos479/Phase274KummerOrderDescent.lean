module

public import ProofGen.Erdos479.Phase255SignedLinearL2
public import ProofGen.Erdos479.Phase260Base2Covariance
public import ProofGen.Erdos479.Phase15HDBridge

/-!
# Erdős Problem 479: Phase 274 — the `ℓ`-part Kummer descent (M1.1–M1.4)

Formalises `research/wave21/SIGNED_BUDGET_NEXT.md` §M1 (the provable core
M1.1–M1.4) and corrects it where the memo's statements are false.

## Statement status (important)

The memo's four statements are **not** all correct:

* M1.2 (`kummerIndicatorTwo_four_eq_two`) is **true** and proved here.
* M1.1, M1.3 and M1.4 are **false as stated**.  The `→` half of
  `ℓ ∣ ord_q(4) ↔ 4^((p−1)/ℓ) ≠ 1` needs `ℓ ∤ (p−1)/ord_q(4)`; it fails as soon as
  `ℓ² ∣ p − 1` with `ℓ ∣ ord_q(4)`.  Explicit counterexample for M1.1:
  `p = 17`, `q = 257`, `ℓ = 2` (`ord_257(4) = 8`, `2 ∣ 8`, yet `4^8 = 1 mod 257`).
  For M1.3: `q = 109`, `ℓ = 3` (`ord_109(4) = 18`, `3 ∣ 18`, yet `2^36 = 1`).
  For M1.4: `p = 37`, `ℓ = 3`, `q = 241` (same failure, `ord_241(4) = 12`, `4^12 = 1`).

What is proved here instead (all unconditional and mathematically exact):

* `prime_dvd_orderOf_of_pow_div_ne_one`: the true half of M1.1,
  `4^((p−1)/ℓ) ≠ 1 → ℓ ∣ ord_q(4)`;
* `pow_div_eq_one_iff_mul_orderOf_dvd`: the correct form of the criterion,
  `4^((p−1)/ℓ) = 1 ↔ ℓ · ord_q(4) ∣ p − 1`;
* `prime_dvd_orderOf_iff_pow_div_ne_one_of_not_sq`: M1.1 under the honest extra
  hypothesis `¬ ℓ² ∣ p − 1`;
* `pow_div_eq_one_iff_mul_orderOf_dvd_zmod`: the general `ZMod` criterion
  `a^((q−1)/ℓ) = 1 ↔ ℓ · ord_q(a) ∣ q − 1`;
* `prime_dvd_orderOf_iff_kummerIndicator_eq_neg_one_of_not_sq`: M1.3 under the
  honest extra hypothesis `¬ ℓ² ∣ q − 1`;
* `card_filter_dvd_orderOf_eq_of_not_sq`: M1.4 under `ℓ ∣ q − 1` and
  `¬ ℓ² ∣ q − 1` at every retained prime `q` (the two hypotheses are exactly
  what makes the Kummer indicator governed by its spec and the order criterion
  exact).

Erdős 479 remains **OPEN**: nothing here claims an infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 0. Elementary helpers -/

/-- A prime `q` with `ℓ ∣ q − 1` for a prime `ℓ` is not `2`. -/
theorem ne_two_of_prime_dvd_pred {q ℓ : ℕ} (hℓ : ℓ.Prime) (hqℓ : ℓ ∣ q - 1) :
    q ≠ 2 := by
  intro h
  subst h
  have h1 : ℓ ∣ 1 := by simpa using hqℓ
  have hle : ℓ ≤ 1 := Nat.le_of_dvd (by norm_num) h1
  have h2 : 2 ≤ ℓ := hℓ.two_le
  omega

/-- `2` is a unit modulo an odd prime. -/
theorem two_ne_zero_zmod274 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (2 : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd)

/-- `4` is a unit modulo an odd prime. -/
theorem four_ne_zero_zmod274 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (4 : ZMod q) ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod274 hq hq2
  have h4 : (4 : ZMod q) = (2 : ZMod q) * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

/-- In a monoid, if `ζ ^ 2 = 1` and `ζ ^ ℓ = 1` with `ℓ` odd, then `ζ = 1`. -/
theorem eq_one_of_sq_eq_one_of_pow_eq_one {M : Type*} [Monoid M] {ζ : M} {ℓ : ℕ}
    (hodd : Odd ℓ) (h2 : ζ ^ 2 = 1) (hℓ : ζ ^ ℓ = 1) : ζ = 1 := by
  obtain ⟨k, hk⟩ := hodd
  have h : ζ ^ (2 * k + 1) = (ζ ^ 2) ^ k * ζ := by
    rw [pow_add, pow_mul, pow_one]
  rw [hk, h, h2, one_pow, one_mul] at hℓ
  exact hℓ

/-! ## 1. M1.2: the Kummer indicator at `4` equals that at `2` (odd `ℓ`) -/

/-- **M1.2** (memo §M1, true as stated): for an odd prime `ℓ` and a prime
`q ≡ 1 mod ℓ`, the Kummer indicator of `4 = 2²` equals that of `2`.
Both test the `ℓ`-th root of unity `ζ = 2^((q−1)/ℓ)`, and an odd-order root of
unity with `ζ² = 1` is `1`. -/
theorem kummerIndicatorTwo_four_eq_two {q ℓ : ℕ} (hℓ : ℓ.Prime) (hℓodd : ℓ ≠ 2)
    (hq : q.Prime) (hqℓ : ℓ ∣ q - 1) :
    kummerIndicatorTwo q ℓ 4 = kummerIndicatorTwo q ℓ 2 := by
  have hq2 : q ≠ 2 := ne_two_of_prime_dvd_pred hℓ hqℓ
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : ((2 : ℤ) : ZMod q) ≠ 0 := by simpa using two_ne_zero_zmod274 hq hq2
  have h4ne : ((4 : ℤ) : ZMod q) ≠ 0 := by simpa using four_ne_zero_zmod274 hq hq2
  set ζ : ZMod q := ((2 : ℤ) : ZMod q) ^ ((q - 1) / ℓ) with hζ
  have hζℓ : ζ ^ ℓ = 1 := by
    rw [hζ, ← pow_mul, Nat.div_mul_cancel hqℓ]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  have hζsq : ζ ^ 2 = ((4 : ℤ) : ZMod q) ^ ((q - 1) / ℓ) := by
    have h4 : ((4 : ℤ) : ZMod q) = ((2 : ℤ) : ZMod q) ^ 2 := by norm_num
    rw [hζ, h4, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hiff : (powResidueValTwo q ℓ 4 = 1) ↔ (powResidueValTwo q ℓ 2 = 1) := by
    rw [(powResidueValTwo_spec q ℓ 4 hℓ.pos hq hqℓ h4ne).2,
      (powResidueValTwo_spec q ℓ 2 hℓ.pos hq hqℓ h2ne).2]
    constructor
    · intro h
      have h2 : ζ ^ 2 = 1 := by rw [hζsq]; exact h
      have hζ1 : ζ = 1 :=
        eq_one_of_sq_eq_one_of_pow_eq_one (hℓ.odd_of_ne_two hℓodd) h2 hζℓ
      rwa [hζ] at hζ1
    · intro h
      have hζ1 : ζ = 1 := by rw [hζ]; exact h
      rw [← hζsq, hζ1, one_pow]
  rw [kummerIndicatorTwo_eq, kummerIndicatorTwo_eq]
  by_cases h : powResidueValTwo q ℓ 2 = 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h4 => h (hiff.mp h4)), ite_eq_right h]

/-! ## 2. M1.1: the correct order criterion

The memo's `ℓ ∣ ord_q(4) ↔ 4^((p−1)/ℓ) ≠ 1` is only valid when
`ℓ ∤ (p−1)/ord_q(4)`.  The exact content is
`4^((p−1)/ℓ) = 1 ↔ ℓ · ord_q(4) ∣ p − 1`, from which the true half of the
memo's criterion and the corrected form follow. -/

/-- **M1.1, corrected exact form**: for `q` retained at `p` and a prime
`ℓ ∣ p − 1`, `4^((p−1)/ℓ) = 1` iff `ℓ · ord_q(4) ∣ p − 1`. -/
theorem pow_div_eq_one_iff_mul_orderOf_dvd {p q ℓ : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ))
    (hq : q ∈ bigPrimeDivsFour (4 : ℤ) p)
    (hℓ : ℓ.Prime) (hℓdvd : ℓ ∣ p - 1) :
    (4 : ZMod q) ^ ((p - 1) / ℓ) = 1 ↔ ℓ * orderOf (4 : ZMod q) ∣ p - 1 := by
  have hd : orderOf (4 : ZMod q) ∣ p - 1 := orderOf_four_dvd_pred255 hp hq
  have h : ℓ * ((p - 1) / ℓ) = p - 1 := Nat.mul_div_cancel' hℓdvd
  constructor
  · intro hpow
    obtain ⟨m, hm⟩ := orderOf_dvd_iff_pow_eq_one.mpr hpow
    exact ⟨m, by rw [← h, hm, mul_assoc]⟩
  · rintro ⟨m, hm⟩
    apply orderOf_dvd_iff_pow_eq_one.mp
    refine ⟨m, ?_⟩
    have h2 : ℓ * ((p - 1) / ℓ) = ℓ * (orderOf (4 : ZMod q) * m) := by
      rw [h, hm, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hℓ.pos h2

/-- **M1.1, true half** (memo §M1): for `q` retained at `p` and a prime
`ℓ ∣ p − 1`, `4^((p−1)/ℓ) ≠ 1` implies `ℓ ∣ ord_q(4)`. -/
theorem prime_dvd_orderOf_of_pow_div_ne_one {p q ℓ : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ))
    (hq : q ∈ bigPrimeDivsFour (4 : ℤ) p)
    (hℓ : ℓ.Prime) (hℓdvd : ℓ ∣ p - 1) :
    (4 : ZMod q) ^ ((p - 1) / ℓ) ≠ 1 → ℓ ∣ orderOf (4 : ZMod q) := by
  intro hpow
  by_contra hcon
  have hd : orderOf (4 : ZMod q) ∣ p - 1 := orderOf_four_dvd_pred255 hp hq
  have hcop : Nat.Coprime ℓ (orderOf (4 : ZMod q)) :=
    (hℓ.coprime_iff_not_dvd).mpr hcon
  exact hpow ((pow_div_eq_one_iff_mul_orderOf_dvd hp hq hℓ hℓdvd).mpr
    (hcop.mul_dvd_of_dvd_of_dvd hℓdvd hd))

/-- **M1.1, corrected**: under the honest extra hypothesis `¬ ℓ² ∣ p − 1` the
memo's biconditional `ℓ ∣ ord_q(4) ↔ 4^((p−1)/ℓ) ≠ 1` holds. -/
theorem prime_dvd_orderOf_iff_pow_div_ne_one_of_not_sq {p q ℓ : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ))
    (hq : q ∈ bigPrimeDivsFour (4 : ℤ) p)
    (hℓ : ℓ.Prime) (hℓdvd : ℓ ∣ p - 1) (hsq : ¬ ℓ ^ 2 ∣ p - 1) :
    ℓ ∣ orderOf (4 : ZMod q) ↔ (4 : ZMod q) ^ ((p - 1) / ℓ) ≠ 1 := by
  refine ⟨?_, prime_dvd_orderOf_of_pow_div_ne_one hp hq hℓ hℓdvd⟩
  intro hℓd hpow
  have hmul : ℓ * orderOf (4 : ZMod q) ∣ p - 1 :=
    (pow_div_eq_one_iff_mul_orderOf_dvd hp hq hℓ hℓdvd).mp hpow
  apply hsq
  obtain ⟨d', hd'⟩ := hℓd
  obtain ⟨m, hm⟩ := hmul
  exact ⟨d' * m, by rw [hm, hd']; ring⟩

/-! ## 3. M1.3: the indicator at `−1` is the `ℓ ∣ ord_q(4)` event

The memo's M1.3 is also only valid when `ℓ² ∤ q − 1`; the correct statement
needs that hypothesis.  The proof goes through the general `ZMod` order
criterion `a^((q−1)/ℓ) = 1 ↔ ℓ · ord_q(a) ∣ q − 1` and
`ord_q(4) = ord_q(2)/gcd(ord_q(2),2)`. -/

/-- The general order criterion in `ZMod q`: for `a ≠ 0`, a prime `ℓ ∣ q − 1`,
`a^((q−1)/ℓ) = 1` iff `ℓ · ord_q(a) ∣ q − 1`. -/
theorem pow_div_eq_one_iff_mul_orderOf_dvd_zmod {q ℓ : ℕ} [Fact q.Prime] {a : ZMod q}
    (ha : a ≠ 0) (hℓ : ℓ.Prime) (hℓdvd : ℓ ∣ q - 1) :
    a ^ ((q - 1) / ℓ) = 1 ↔ ℓ * orderOf a ∣ q - 1 := by
  have hd : orderOf a ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one ha
  have h : ℓ * ((q - 1) / ℓ) = q - 1 := Nat.mul_div_cancel' hℓdvd
  constructor
  · intro hpow
    obtain ⟨m, hm⟩ := orderOf_dvd_iff_pow_eq_one.mpr hpow
    exact ⟨m, by rw [← h, hm, mul_assoc]⟩
  · rintro ⟨m, hm⟩
    apply orderOf_dvd_iff_pow_eq_one.mp
    refine ⟨m, ?_⟩
    have h2 : ℓ * ((q - 1) / ℓ) = ℓ * (orderOf a * m) := by
      rw [h, hm, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hℓ.pos h2

/-- For an odd prime `ℓ`, `ℓ ∣ m / gcd m 2 ↔ ℓ ∣ m`. -/
theorem prime_dvd_div_gcd_two_iff {m ℓ : ℕ} (hℓ : ℓ.Prime) (hℓodd : ℓ ≠ 2) :
    ℓ ∣ m / Nat.gcd m 2 ↔ ℓ ∣ m := by
  set g := Nat.gcd m 2 with hgdef
  have hg : g ∣ m := hgdef ▸ Nat.gcd_dvd_left m 2
  have hcop : Nat.Coprime ℓ g := by
    have hgdvd : g ∣ 2 := hgdef ▸ Nat.gcd_dvd_right m 2
    refine (hℓ.coprime_iff_not_dvd).mpr ?_
    intro h
    exact hℓodd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (h.trans hgdvd))
  rw [Nat.dvd_div_iff_mul_dvd hg]
  constructor
  · intro h
    exact (dvd_mul_left ℓ g).trans h
  · intro h
    obtain ⟨t, ht⟩ := h
    have hgt : g ∣ t := by
      have h1 : g ∣ ℓ * t := by rw [← ht]; exact hg
      exact hcop.symm.dvd_of_dvd_mul_left h1
    obtain ⟨u, hu⟩ := hgt
    exact ⟨u, by rw [ht, hu]; ring⟩

/-- For an odd prime `ℓ`, `ℓ ∣ ord_q(a²) ↔ ℓ ∣ ord_q(a)`. -/
theorem prime_dvd_orderOf_sq_iff {q ℓ : ℕ} (hℓ : ℓ.Prime) (hℓodd : ℓ ≠ 2) (a : ZMod q) :
    ℓ ∣ orderOf (a ^ 2) ↔ ℓ ∣ orderOf a := by
  constructor
  · intro h
    exact h.trans (orderOf_pow_dvd 2)
  · intro h
    have hdvd : orderOf a ∣ 2 * orderOf (a ^ 2) := by
      apply orderOf_dvd_iff_pow_eq_one.mpr
      rw [pow_mul]
      exact pow_orderOf_eq_one (a ^ 2)
    rcases (hℓ.dvd_mul).mp (h.trans hdvd) with h2 | h4
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2) hℓodd
    · exact h4

/-- **M1.3, corrected** (memo §M1): under the honest extra hypothesis
`¬ ℓ² ∣ q − 1`, `kummerIndicatorTwo q ℓ 2 = −1` iff `ℓ ∣ ord_q(4)`. -/
theorem prime_dvd_orderOf_iff_kummerIndicator_eq_neg_one_of_not_sq {q ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓodd : ℓ ≠ 2) (hq : q.Prime) (hqℓ : ℓ ∣ q - 1)
    (hsq : ¬ ℓ ^ 2 ∣ q - 1) :
    kummerIndicatorTwo q ℓ 2 = -1 ↔ ℓ ∣ orderOf (4 : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := ne_two_of_prime_dvd_pred hℓ hqℓ
  have h2ne : ((2 : ℤ) : ZMod q) ≠ 0 := by simpa using two_ne_zero_zmod274 hq hq2
  have hspec : powResidueValTwo q ℓ 2 = 1 ↔ ((2 : ℤ) : ZMod q) ^ ((q - 1) / ℓ) = 1 :=
    (powResidueValTwo_spec q ℓ 2 hℓ.pos hq hqℓ h2ne).2
  have hmain : ((2 : ℤ) : ZMod q) ^ ((q - 1) / ℓ) = 1 ↔
      ¬ ℓ ∣ orderOf ((2 : ℤ) : ZMod q) := by
    rw [pow_div_eq_one_iff_mul_orderOf_dvd_zmod h2ne hℓ hqℓ]
    constructor
    · rintro ⟨m, hm⟩ hdvd
      apply hsq
      obtain ⟨d', hd'⟩ := hdvd
      exact ⟨d' * m, by rw [hm, hd']; ring⟩
    · intro hnd
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((hℓ.coprime_iff_not_dvd).mpr hnd)
        hqℓ (ZMod.orderOf_dvd_card_sub_one h2ne)
  have hord : ℓ ∣ orderOf (4 : ZMod q) ↔ ℓ ∣ orderOf ((2 : ℤ) : ZMod q) := by
    have h4 : (4 : ZMod q) = ((2 : ℤ) : ZMod q) ^ 2 := by norm_num
    rw [h4]
    exact prime_dvd_orderOf_sq_iff hℓ hℓodd _
  have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  rw [kummerIndicatorTwo_eq]
  by_cases h : powResidueValTwo q ℓ 2 = 1
  · have hd2 : ¬ ℓ ∣ orderOf ((2 : ℤ) : ZMod q) := hmain.mp (hspec.mp h)
    have hd4 : ¬ ℓ ∣ orderOf (4 : ZMod q) := fun hd => hd2 (hord.mp hd)
    rw [ite_eq_left h]
    constructor
    · intro hc
      exfalso
      apply hℓR
      linarith
    · intro hd
      exact absurd hd hd4
  · have hd2 : ℓ ∣ orderOf ((2 : ℤ) : ZMod q) := by
      by_contra hnd
      exact h (hspec.mpr (hmain.mpr hnd))
    have hd4 : ℓ ∣ orderOf (4 : ZMod q) := hord.mpr hd2
    rw [ite_eq_right h]
    constructor
    · intro _
      exact hd4
    · intro _
      norm_num

/-! ## 4. M1.4: the exact `ℓ`-part count (corrected)

The memo's count is the sum of the pointwise relation
`ε_q = ℓ · 1[pow_q = 1] − 1` together with `pow_q = 1 ↔ ¬ ℓ ∣ ord_q(4)`.
The latter needs `¬ ℓ² ∣ q − 1` and `ℓ ∣ q − 1` at each retained `q`, hence the
two explicit hypotheses below. -/

/-- The `ℓ`-part count identity from the pointwise indicator relation. -/
theorem card_filter_eq_of_pow_eq_one_iff {S : Finset ℕ} {ℓ : ℕ} (hℓ0 : (ℓ : ℝ) ≠ 0)
    (h : ∀ q ∈ S, powResidueValTwo q ℓ 2 = 1 ↔ ¬ ℓ ∣ orderOf (4 : ZMod q)) :
    ((S.filter (fun q => ℓ ∣ orderOf (4 : ZMod q))).card : ℝ) =
      (((ℓ : ℝ) - 1) * (S.card : ℝ) - ∑ q ∈ S, kummerIndicatorTwo q ℓ 2) / (ℓ : ℝ) := by
  have hsum : ∑ q ∈ S, kummerIndicatorTwo q ℓ 2 =
      (ℓ : ℝ) * ((S.filter (fun q => powResidueValTwo q ℓ 2 = 1)).card : ℝ) -
        (S.card : ℝ) := by
    rw [Finset.sum_congr rfl fun q _ => kummerIndicatorTwo_eq q ℓ 2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const]
    simp
  have hfilter : S.filter (fun q => powResidueValTwo q ℓ 2 = 1) =
      S.filter (fun q => ¬ ℓ ∣ orderOf (4 : ZMod q)) :=
    Finset.filter_congr fun q hq => h q hq
  have hcard : ((S.filter (fun q => powResidueValTwo q ℓ 2 = 1)).card : ℝ) =
      (S.card : ℝ) - ((S.filter (fun q => ℓ ∣ orderOf (4 : ZMod q))).card : ℝ) := by
    rw [hfilter, Finset.filter_not, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.filter_subset (fun q => ℓ ∣ orderOf (4 : ZMod q)) S),
      Nat.cast_sub (Finset.card_le_card
        (Finset.filter_subset (fun q => ℓ ∣ orderOf (4 : ZMod q)) S))]
  rw [hsum, hcard]
  field_simp
  ring

/-- **M1.4, corrected** (memo §M1): exact `ℓ`-part count of the order lattice,
under `ℓ ∣ q − 1` and `¬ ℓ² ∣ q − 1` for every retained prime `q`. -/
theorem card_filter_dvd_orderOf_eq_of_not_sq {p ℓ : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) (hℓ : ℓ.Prime) (hℓodd : ℓ ≠ 2)
    (hqℓ : ∀ q ∈ bigPrimeDivsFour (4 : ℤ) p, ℓ ∣ q - 1)
    (hsq : ∀ q ∈ bigPrimeDivsFour (4 : ℤ) p, ¬ ℓ ^ 2 ∣ q - 1) :
    (((bigPrimeDivsFour (4 : ℤ) p).filter
        (fun q => ℓ ∣ orderOf (4 : ZMod q))).card : ℝ) =
      (((ℓ : ℝ) - 1) * (omegaFour (4 : ℤ) p : ℝ) -
        ∑ q ∈ bigPrimeDivsFour (4 : ℤ) p, kummerIndicatorTwo q ℓ 2) / (ℓ : ℝ) := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hp2 : 2 < p := (mem_admissibleFourPrimes_four237.mp hp).2
  have hN : (4 : ℤ) ^ p - 4 ≠ 0 := by
    have hlt : (4 : ℤ) < (4 : ℤ) ^ p := lt_self_pow₀ (by norm_num) (by omega)
    linarith
  have key := card_filter_eq_of_pow_eq_one_iff (S := bigPrimeDivsFour (4 : ℤ) p) hℓ0 ?_
  · simpa only [omegaFour] using key
  intro q hq
  have hqprime : q.Prime := ((mem_bigPrimeDivsFour_iff hN).mp hq).1
  have hc := prime_dvd_orderOf_iff_kummerIndicator_eq_neg_one_of_not_sq hℓ hℓodd hqprime
    (hqℓ q hq) (hsq q hq)
  have hne : (kummerIndicatorTwo q ℓ 2 = -1) ↔ powResidueValTwo q ℓ 2 ≠ 1 := by
    rw [kummerIndicatorTwo_eq]
    constructor
    · intro h1 h2
      rw [ite_eq_left h2] at h1
      have : (ℓ : ℝ) = 0 := by linarith
      exact hℓ0 this
    · intro h2
      rw [ite_eq_right h2]
      norm_num
  have h2 : powResidueValTwo q ℓ 2 ≠ 1 ↔ ℓ ∣ orderOf (4 : ZMod q) := hne.symm.trans hc
  exact (by simp : powResidueValTwo q ℓ 2 = 1 ↔ ¬ powResidueValTwo q ℓ 2 ≠ 1).trans
    (not_congr h2)

end ProofGen.Erdos479

