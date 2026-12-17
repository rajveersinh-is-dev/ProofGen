module

public import ProofGen.Erdos479.Phase240SignedEquidTwo
public import ProofGen.Erdos479.Phase240TerminalTwo
public import ProofGen.Erdos479.Phase237SignedEquid2

/-!
# Erdős Problem 479: Phase 249 — the square bridge between the signed towers

## Scope

This file implements idea 1 of `research/wave7/WALL_SIGNED.md` §3: at a square
`k = s²` the base-4 tower is the union of the base-2 towers at `s` and `−s`,
because `4^p − s² = (2^p − s)(2^p + s)` in `ℤ` and the two order moduli agree on
the odd prime divisors.  From the union we obtain the two monotonicity bridges
`nuSumTwo s X ≤ nuSumFour (s²) X` and `mainTwo s X ≤ mainFour (s²) X`, and the
conditional wall transfer: a base-2 wall at `s` plus the main-term comparability
`mainFour (s²) = O(mainTwo s)` gives the base-4 wall at `s²`.

## Honest scope of the statements

The memo states the union identity for all `p : ℕ`.  With the actual
definitions it is **false at small `p`**: for `p = 1`, `s = 2` the left side is
`bigPrimeDivsFour 4 1 = ∅` (since `4^1 − 4 = 0`), while the right side contains
`2` (`2 ∣ 2^1 − (−2) = 4` and `1 < 2`).  The identity is therefore proved under
the honest hypothesis `2 ≤ p` (`bigPrimeDivsFour_sq_eq_union249`); this is the
only range ever used downstream, since admissible primes satisfy `p > 2`.
Nothing here decides a new instance of the signed wall: the base-2 instances
`{0, ±1}` are vacuous and the transfer needs the named input
`mainFour (s²) = O(mainTwo s)`.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Orders at the two bases

`ordFour p = ordTwo p / gcd (ordTwo p) 2` by `orderOf_pow'` at `2 ^ 2`, so
`ordFour p ∣ ordTwo p` and an odd prime `q` divides one modulus iff it divides
the other. -/

/-- `ordFour` is `ordTwo` divided by `gcd (ordTwo) 2` (`orderOf_pow'` at `2²`). -/
theorem ordFour_eq_ordTwo_div_gcd249 (p : ℕ) :
    ordFour p = ordTwo p / Nat.gcd (ordTwo p) 2 := by
  have h4 : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by ring
  unfold ordFour ordTwo
  rw [h4, orderOf_pow' (x := (2 : ZMod p)) (n := 2) (by norm_num : (2 : ℕ) ≠ 0)]

/-- The base-4 order divides the base-2 order. -/
theorem ordFour_dvd_ordTwo249 (p : ℕ) : ordFour p ∣ ordTwo p := by
  rw [ordFour_eq_ordTwo_div_gcd249]
  exact ⟨Nat.gcd (ordTwo p) 2, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩

/-- An odd prime divides `ordFour p` iff it divides `ordTwo p`. -/
theorem not_dvd_ordFour_iff_not_dvd_ordTwo249 {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (¬ q ∣ ordFour p) ↔ (¬ q ∣ ordTwo p) := by
  have hsplit : ordTwo p = ordFour p * Nat.gcd (ordTwo p) 2 := by
    rw [ordFour_eq_ordTwo_div_gcd249]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hg : ¬ q ∣ Nat.gcd (ordTwo p) 2 := fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (h.trans (Nat.gcd_dvd_right _ _)))
  rw [hsplit, hq.dvd_mul]
  constructor
  · rintro h (h' | h')
    · exact h h'
    · exact hg h'
  · rintro h h'
    exact h (Or.inl h')

/-! ## 2. The union identity at a square

`4^p − s² = (2^p − s)(2^p + s)`, so the prime divisors are the union of the
prime divisors of the two factors (`Nat.primeFactors_mul`); the modulus filters
agree by §1.  When one factor vanishes (`s = ±2^p`) both sides are empty for
`p ≥ 2` (the surviving factor is a power of `2`, killed by `p < q`). -/

private theorem bigPrimeDivsTwo_two_pow249 {p : ℕ} (_hp : 2 ≤ p) :
    bigPrimeDivsTwo ((2 : ℤ) ^ p) p = ∅ := by
  rw [bigPrimeDivsTwo, show (2 : ℤ) ^ p - (2 : ℤ) ^ p = 0 by ring]
  simp

private theorem bigPrimeDivsTwo_neg_two_pow249 {p : ℕ} (hp : 2 ≤ p) :
    bigPrimeDivsTwo (-((2 : ℤ) ^ p)) p = ∅ := by
  have hbase : (2 : ℤ) ^ p - (-((2 : ℤ) ^ p)) = (2 : ℤ) ^ (p + 1) := by ring
  have h2 : (2 : ℤ).natAbs = 2 := by norm_num
  rw [bigPrimeDivsTwo, hbase, Int.natAbs_pow, h2,
    Nat.primeFactors_pow 2 (by omega : p + 1 ≠ 0), Nat.prime_two.primeFactors]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [Finset.mem_filter, Finset.mem_singleton] at hq
  omega

/-- **Square bridge**: for `2 ≤ p` the retained prime divisors at `s²` over
base `4` are the union of the retained prime divisors at `s` and at `−s` over
base `2`.  (The memo's unconditional form is false at `p = 1`, `s = 2`; see the
module docstring.) -/
theorem bigPrimeDivsFour_sq_eq_union249 (s : ℤ) (p : ℕ) (hp : 2 ≤ p) :
    bigPrimeDivsFour (s ^ 2) p = bigPrimeDivsTwo s p ∪ bigPrimeDivsTwo (-s) p := by
  have hpow : (4 : ℤ) ^ p = ((2 : ℤ) ^ p) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 p, pow_mul]
  have hfac : (4 : ℤ) ^ p - s ^ 2 = ((2 : ℤ) ^ p - s) * ((2 : ℤ) ^ p + s) := by
    rw [hpow]
    ring
  have hnat : ((4 : ℤ) ^ p - s ^ 2).natAbs =
      ((2 : ℤ) ^ p - s).natAbs * ((2 : ℤ) ^ p + s).natAbs := by
    rw [hfac, Int.natAbs_mul]
  have hplus : ((2 : ℤ) ^ p + s).natAbs = ((2 : ℤ) ^ p - (-s)).natAbs := by
    rw [show (2 : ℤ) ^ p + s = (2 : ℤ) ^ p - (-s) by ring]
  by_cases hz1 : (2 : ℤ) ^ p - s = 0
  · -- `s = 2^p`: both sides are empty.
    have hs : s = (2 : ℤ) ^ p := by linarith
    have hL : bigPrimeDivsFour (s ^ 2) p = ∅ := by
      rw [bigPrimeDivsFour, hs,
        show (4 : ℤ) ^ p - ((2 : ℤ) ^ p) ^ 2 = 0 by rw [← hpow]; ring]
      simp
    rw [hL, hs, bigPrimeDivsTwo_two_pow249 hp, bigPrimeDivsTwo_neg_two_pow249 hp,
      Finset.union_empty]
  · by_cases hz2 : (2 : ℤ) ^ p + s = 0
    · -- `s = -2^p`: both sides are empty.
      have hs : s = -((2 : ℤ) ^ p) := by linarith
      have hL : bigPrimeDivsFour (s ^ 2) p = ∅ := by
        rw [bigPrimeDivsFour, hs,
          show (4 : ℤ) ^ p - (-((2 : ℤ) ^ p)) ^ 2 = 0 by rw [neg_sq, ← hpow]; ring]
        simp
      rw [hL, hs, show -(-((2 : ℤ) ^ p)) = (2 : ℤ) ^ p by ring,
        bigPrimeDivsTwo_two_pow249 hp, bigPrimeDivsTwo_neg_two_pow249 hp,
        Finset.union_empty]
    · -- Both factors are nonzero: multiply the prime-factor sets.
      have hpf : (((2 : ℤ) ^ p - s).natAbs * ((2 : ℤ) ^ p + s).natAbs).primeFactors =
          ((2 : ℤ) ^ p - s).natAbs.primeFactors ∪ ((2 : ℤ) ^ p + s).natAbs.primeFactors :=
        Nat.primeFactors_mul
          (fun h => hz1 (Int.natAbs_eq_zero.mp h))
          (fun h => hz2 (Int.natAbs_eq_zero.mp h))
      have hPQ : ∀ x ∈ ((2 : ℤ) ^ p - s).natAbs.primeFactors ∪
            ((2 : ℤ) ^ p + s).natAbs.primeFactors,
          (p < x ∧ ¬ x ∣ ordFour p) ↔ (p < x ∧ ¬ x ∣ ordTwo p) := by
        intro x hx
        have hxp : x.Prime := by
          rcases Finset.mem_union.mp hx with h | h
          · exact Nat.prime_of_mem_primeFactors h
          · exact Nat.prime_of_mem_primeFactors h
        constructor
        · rintro ⟨hpx, hnd⟩
          exact ⟨hpx, (not_dvd_ordFour_iff_not_dvd_ordTwo249 hxp (by omega)).mp hnd⟩
        · rintro ⟨hpx, hnd⟩
          exact ⟨hpx, (not_dvd_ordFour_iff_not_dvd_ordTwo249 hxp (by omega)).mpr hnd⟩
      calc bigPrimeDivsFour (s ^ 2) p
          = ((((2 : ℤ) ^ p - s).natAbs * ((2 : ℤ) ^ p + s).natAbs).primeFactors).filter
              (fun q => p < q ∧ ¬ q ∣ ordFour p) := by
            unfold bigPrimeDivsFour
            rw [hnat]
        _ = (((2 : ℤ) ^ p - s).natAbs.primeFactors ∪
              ((2 : ℤ) ^ p + s).natAbs.primeFactors).filter
              (fun q => p < q ∧ ¬ q ∣ ordFour p) := by rw [hpf]
        _ = (((2 : ℤ) ^ p - s).natAbs.primeFactors).filter
              (fun q => p < q ∧ ¬ q ∣ ordFour p) ∪
            (((2 : ℤ) ^ p + s).natAbs.primeFactors).filter
              (fun q => p < q ∧ ¬ q ∣ ordFour p) :=
            Finset.filter_union _ _ _
        _ = (((2 : ℤ) ^ p - s).natAbs.primeFactors).filter
              (fun q => p < q ∧ ¬ q ∣ ordTwo p) ∪
            (((2 : ℤ) ^ p + s).natAbs.primeFactors).filter
              (fun q => p < q ∧ ¬ q ∣ ordTwo p) := by
            rw [Finset.filter_congr (fun x hx => hPQ x (Finset.mem_union_left _ hx)),
              Finset.filter_congr (fun x hx => hPQ x (Finset.mem_union_right _ hx))]
        _ = bigPrimeDivsTwo s p ∪ bigPrimeDivsTwo (-s) p := by
            unfold bigPrimeDivsTwo
            rw [hplus]

/-- A base-2 retained divisor is a base-4 retained divisor at the square. -/
theorem bigPrimeDivsTwo_subset_bigPrimeDivsFour_sq249 {s : ℤ} {p : ℕ}
    (hp : p ∈ admissibleTwoPrimes s) :
    bigPrimeDivsTwo s p ⊆ bigPrimeDivsFour (s ^ 2) p := by
  intro q hq
  rw [bigPrimeDivsFour_sq_eq_union249 s p hp.2.1.le]
  exact Finset.mem_union_left _ hq

/-! ## 3. Admissibility transfers to the square -/

/-- An admissible base-2 prime is admissible at base 4 for `s²`. -/
theorem admissibleTwoPrimes_subset_admissibleFourPrimes_sq249 {s : ℤ} :
    admissibleTwoPrimes s ⊆ admissibleFourPrimes (s ^ 2) := by
  intro p hp
  obtain ⟨hpprime, hp2, hpdvd, hord⟩ := hp
  refine ⟨hpprime, hp2, ?_, ?_⟩
  · -- `p ∤ s²` from `p ∤ s`
    intro hdvd
    apply hpdvd
    have h1 : p ∣ s.natAbs ^ 2 := by
      rw [← Int.natAbs_pow, ← Int.natCast_dvd]
      exact hdvd
    have h2 : p ∣ s.natAbs := hpprime.dvd_of_dvd_pow h1
    rwa [Int.natCast_dvd]
  · -- `ord_p(s²) = ord_p(4)` from `ord_p(s) = ord_p(2)`
    have hcast : ((s ^ 2 : ℤ) : ZMod p) = ((s : ZMod p)) ^ 2 := by
      push_cast
      ring
    have hcast4 : (4 : ZMod p) = ((2 : ZMod p)) ^ 2 := by
      norm_num
    rw [hcast, hcast4, orderOf_pow' (x := (s : ZMod p)) (n := 2) (by norm_num : (2 : ℕ) ≠ 0),
      orderOf_pow' (x := (2 : ZMod p)) (n := 2) (by norm_num : (2 : ℕ) ≠ 0), hord]

/-- Admissible base-2 primes up to `X` are admissible base-4 primes up to `X`
at the square. -/
theorem admLeTwo_subset_admLeFour_sq249 (s : ℤ) (X : ℕ) :
    admLeTwo s X ⊆ admLeFour (s ^ 2) X := by
  intro p hp
  rw [mem_admLeTwo_iff] at hp
  rw [mem_admLeFour_iff]
  exact ⟨hp.1, admissibleTwoPrimes_subset_admissibleFourPrimes_sq249 hp.2⟩

/-! ## 4. Hit inclusion and the two monotonicity bridges -/

/-- Base-2 hits are base-4 hits at the square: the discrete logs agree modulo
`ordFour p` because both classes solve `x ↦ 4^x = s²`. -/
theorem hitPrimeDivsTwo_subset_hitPrimeDivsFour_sq249 {s : ℤ} {p : ℕ}
    (hp : p ∈ admissibleTwoPrimes s) :
    hitPrimeDivsTwo s p ⊆ hitPrimeDivsFour (s ^ 2) p := by
  intro q hq
  rw [hitPrimeDivsTwo, Finset.mem_filter] at hq
  obtain ⟨hqbig, hqmod⟩ := hq
  have hp4 : p ∈ admissibleFourPrimes (s ^ 2) :=
    admissibleTwoPrimes_subset_admissibleFourPrimes_sq249 hp
  rw [hitPrimeDivsFour, Finset.mem_filter]
  refine ⟨bigPrimeDivsTwo_subset_bigPrimeDivsFour_sq249 hp hqbig, ?_⟩
  have hspec2 := discLogTwo_spec hp
  have hspec4 := discLogFour_spec hp4
  have h4b : (4 : ZMod p) ^ discLogTwo s p = ((s : ZMod p)) ^ 2 := by
    calc (4 : ZMod p) ^ discLogTwo s p
        = (((2 : ZMod p)) ^ 2) ^ discLogTwo s p := by
          rw [show (4 : ZMod p) = (2 : ZMod p) ^ 2 by ring]
      _ = ((2 : ZMod p) ^ discLogTwo s p) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = ((s : ZMod p)) ^ 2 := by rw [hspec2.2]
  have h4a : (4 : ZMod p) ^ discLogFour (s ^ 2) p = ((s : ZMod p)) ^ 2 := by
    calc (4 : ZMod p) ^ discLogFour (s ^ 2) p = (((s ^ 2 : ℤ)) : ZMod p) := hspec4.2
      _ = ((s : ZMod p)) ^ 2 := by push_cast; ring
  have hfin : IsOfFinOrder (4 : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨ordFour p, ordFour_pos_of_mem_admFour hp4, pow_orderOf_eq_one _⟩
  have hmodba : discLogTwo s p ≡ discLogFour (s ^ 2) p [MOD ordFour p] :=
    hfin.pow_eq_pow_iff_modEq.mp (h4b.trans h4a.symm)
  exact (hqmod.of_dvd (ordFour_dvd_ordTwo249 p)).trans hmodba

/-- `ν_p` at base 2 is at most `ν_p` at base 4 for `s²`. -/
theorem nuTwo_le_nuFour_sq249 {s : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes s) :
    nuTwo s p ≤ nuFour (s ^ 2) p :=
  Finset.card_le_card (hitPrimeDivsTwo_subset_hitPrimeDivsFour_sq249 hp)

/-- **Hit-sum bridge**: `nuSumTwo s X ≤ nuSumFour (s²) X`. -/
theorem nuSumTwo_le_nuSumFour_sq249 (s : ℤ) (X : ℕ) :
    nuSumTwo s X ≤ nuSumFour (s ^ 2) X := by
  unfold nuSumTwo nuSumFour
  have hterm : ∀ p ∈ admLeTwo s X, (nuTwo s p : ℝ) ≤ (nuFour (s ^ 2) p : ℝ) := by
    intro p hp
    exact_mod_cast nuTwo_le_nuFour_sq249 (mem_admLeTwo_iff.mp hp).2
  calc ∑ p ∈ admLeTwo s X, (nuTwo s p : ℝ)
      ≤ ∑ p ∈ admLeTwo s X, (nuFour (s ^ 2) p : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ admLeFour (s ^ 2) X, (nuFour (s ^ 2) p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (admLeTwo_subset_admLeFour_sq249 s X)
          (fun p _ _ => by positivity)

/-- Per-prime main term: `ω₂/φ(ordTwo) ≤ ω₄/φ(ordFour)` since `ω₂ ≤ ω₄` and
`φ(ordFour) ∣ φ(ordTwo)` (so `φ(ordFour) ≤ φ(ordTwo)`). -/
theorem mainTermTwo_le_mainTermFour_sq249 {s : ℤ} {p : ℕ}
    (hp : p ∈ admissibleTwoPrimes s) :
    mainTermTwo s p ≤ mainTermFour (s ^ 2) p := by
  have hp4 : p ∈ admissibleFourPrimes (s ^ 2) :=
    admissibleTwoPrimes_subset_admissibleFourPrimes_sq249 hp
  have hd2 : 0 < ordTwo p := ordTwo_pos_of_mem_admFour hp
  have hd4 : 0 < ordFour p := ordFour_pos_of_mem_admFour hp4
  have hφ2 : (0 : ℝ) < (Nat.totient (ordTwo p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hd2
  have hφ4 : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hd4
  have hφle : Nat.totient (ordFour p) ≤ Nat.totient (ordTwo p) :=
    Nat.le_of_dvd (Nat.totient_pos.mpr hd2)
      (Nat.totient_dvd_of_dvd (ordFour_dvd_ordTwo249 p))
  have homega : omegaTwo s p ≤ omegaFour (s ^ 2) p :=
    Finset.card_le_card (bigPrimeDivsTwo_subset_bigPrimeDivsFour_sq249 hp)
  unfold mainTermTwo mainTermFour
  rw [div_le_div_iff₀ hφ2 hφ4]
  have h1 : (omegaTwo s p : ℝ) ≤ (omegaFour (s ^ 2) p : ℝ) := by exact_mod_cast homega
  have h2 : (Nat.totient (ordFour p) : ℝ) ≤ (Nat.totient (ordTwo p) : ℝ) := by
    exact_mod_cast hφle
  exact mul_le_mul h1 h2 hφ4.le (by positivity)

/-- **Main-term bridge**: `mainTwo s X ≤ mainFour (s²) X`. -/
theorem mainTwo_le_mainFour_sq249 (s : ℤ) (X : ℕ) :
    mainTwo s X ≤ mainFour (s ^ 2) X := by
  unfold mainTwo mainFour
  have hterm : ∀ p ∈ admLeTwo s X, mainTermTwo s p ≤ mainTermFour (s ^ 2) p := by
    intro p hp
    exact mainTermTwo_le_mainTermFour_sq249 (mem_admLeTwo_iff.mp hp).2
  calc ∑ p ∈ admLeTwo s X, mainTermTwo s p
      ≤ ∑ p ∈ admLeTwo s X, mainTermFour (s ^ 2) p := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ admLeFour (s ^ 2) X, mainTermFour (s ^ 2) p :=
        Finset.sum_le_sum_of_subset_of_nonneg (admLeTwo_subset_admLeFour_sq249 s X)
          (fun p _ _ => by unfold mainTermFour; positivity)

/-! ## 5. Wall transfer along the square bridge

The memo's transfer form: a base-2 wall at `s` plus `mainFour (s²) = O(mainTwo s)`
with constant `C` gives the base-4 wall at `s²` with constant `c / C`. -/

/-- **Wall transfer**: `WeakSignedEquidTwo240 s c` together with
`mainFour (s²) X ≤ C · mainTwo s X` eventually (`0 < C`, `0 ≤ c`) implies
`WeakSignedEquidFour168 (s²) (c / C)`. -/
theorem weakSignedFour168_sq_of_weakSignedTwo249 {s : ℤ} {c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 < C)
    (hmain : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → mainFour (s ^ 2) X ≤ C * mainTwo s X)
    (h : WeakSignedEquidTwo240 s c) :
    WeakSignedEquidFour168 (s ^ 2) (c / C) := by
  obtain ⟨X₁, hX₁⟩ := h
  obtain ⟨X₂, hX₂⟩ := hmain
  refine ⟨max X₁ X₂, fun X hX => ?_⟩
  have h1 : c * mainTwo s X ≤ nuSumTwo s X :=
    hX₁ X (le_trans (le_max_left _ _) hX)
  have h2 : mainFour (s ^ 2) X ≤ C * mainTwo s X :=
    hX₂ X (le_trans (le_max_right _ _) hX)
  have h3 : nuSumTwo s X ≤ nuSumFour (s ^ 2) X := nuSumTwo_le_nuSumFour_sq249 s X
  have h4 : (c / C) * mainFour (s ^ 2) X ≤ c * mainTwo s X := by
    have h5 : (c / C) * mainFour (s ^ 2) X ≤ (c / C) * (C * mainTwo s X) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rwa [show c / C * (C * mainTwo s X) = c * mainTwo s X by
      field_simp] at h5
  linarith

/-! ## 6. Hit reciprocity

A retained divisor `q` is a hit exactly when the divisibility relation is
mutual: `q ∣ 4^p − k` (already true for retained divisors) **and**
`p ∣ 4^q − k`.  Both directions are the cyclic-group statement
`4^q = 4^{a_p} ↔ q ≡ a_p (MOD ordFour p)`. -/

/-- **Hit reciprocity**: for an admissible `p`, a retained divisor `q` is a hit
iff `p ∣ 4^q − k`. -/
theorem mem_hitPrimeDivsFour_iff_dvd249 {k : ℤ} {p q : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    q ∈ hitPrimeDivsFour k p ↔
      q ∈ bigPrimeDivsFour k p ∧ (p : ℤ) ∣ (4 : ℤ) ^ q - k := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hspec := discLogFour_spec hp
  have hfin : IsOfFinOrder (4 : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨ordFour p, hdpos, pow_orderOf_eq_one _⟩
  constructor
  · -- a hit gives `4^q = k` modulo `p`
    intro hq
    rw [hitPrimeDivsFour, Finset.mem_filter] at hq
    obtain ⟨hqbig, hqmod⟩ := hq
    refine ⟨hqbig, ?_⟩
    have hpow : (4 : ZMod p) ^ q = (4 : ZMod p) ^ discLogFour k p :=
      hfin.pow_eq_pow_iff_modEq.mpr hqmod
    have hk : (4 : ZMod p) ^ q = (k : ZMod p) := by rw [hpow, hspec.2]
    have hzero : (((4 : ℤ) ^ q - k : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hk]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  · -- mutual divisibility gives the class congruence
    rintro ⟨hqbig, hpdvd⟩
    rw [hitPrimeDivsFour, Finset.mem_filter]
    refine ⟨hqbig, ?_⟩
    have hzero : (((4 : ℤ) ^ q - k : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpdvd
    push_cast at hzero
    have hk : (4 : ZMod p) ^ q = (k : ZMod p) := by
      rw [sub_eq_zero] at hzero
      exact hzero
    have hpow : (4 : ZMod p) ^ q = (4 : ZMod p) ^ discLogFour k p := by
      rw [hk, hspec.2]
    exact hfin.pow_eq_pow_iff_modEq.mp hpow

/-- `ν_p` is the number of retained divisors `q` with `p ∣ 4^q − k`: the hit
count as a count of mutual divisibility pairs. -/
theorem nuFour_eq_card_mutual249 {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    nuFour k p =
      ((bigPrimeDivsFour k p).filter (fun q : ℕ => (p : ℤ) ∣ (4 : ℤ) ^ q - k)).card := by
  rw [nuFour]
  congr 1
  ext q
  rw [Finset.mem_filter, mem_hitPrimeDivsFour_iff_dvd249 hp]

end ProofGen.Erdos479
