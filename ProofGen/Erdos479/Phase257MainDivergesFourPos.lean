module

public import ProofGen.Erdos479.Phase255MainDivergesEven
public import ProofGen.Erdos479.Phase253APRecip
public import ProofGen.Erdos479.Phase219AbcReplace
public import ProofGen.Erdos479.Phase254MainDivergesNeg

/-!
# Erdős Problem 479: Phase 257 — base-4 main divergence at positive powers of two

Implementation of item **N1** (rank 1) of `research/wave15/WALL_ppow.md`, restricted
to the first case of N3 and the N4 headline:

* `AdmRecipDivergesFour k` (§1): reciprocal divergence of the base-4 admissible set
  `admissibleFourPrimes k` alone, i.e. the *density* half of the PPow wall, separated
  from the divisor *supply* half.
* `mainDivergesFour_of_ppowHyp_admRecip257` (§2): supply (`PPowHyp219 k`, eventual
  Bang-type prime divisor `q > p` of `4^p - k` on admissible `p`) plus admissible-set
  density gives `MainDivergesFour k`.  This is the consumer that replaces the bundled
  `PPowSubseqFour` route: no base-4 Bang restatement and no composite-exclusion work
  inside a subsequence is needed.
* `admissibleFourPrimes_two_pow_of_odd_of_modEq` (§3): at `k = 2^i` with `i` odd,
  the class `p ≡ 7 (mod 8)` (where `ord_p(2)` is odd, Phase 254) together with
  `p ≡ 2 (mod i)` forces admissibility.
* `admRecipDivergesFour_two_pow_of_odd` (§4): the admissible set at `k = 2^i`,
  `i` odd, contains the Dirichlet class `p ≡ 7 (mod 8), p ≡ 2 (mod i)`, hence has
  divergent reciprocal sum.
* `mainDivergesFour_two_pow` (§5): `MainDivergesFour (2^i)` for **every** `i ≥ 1`.
  The even case is free from `mainDivergesFour_four_pow` (`2^(2j) = 4^j`); the odd
  case combines the consumer with the proved supply `PPowHyp219_two_pow`.

Erdős 479 remains **OPEN**: no infinitude of `A k` is claimed here, and the
weak-signed-equidistribution wall downstream is untouched.
-/

@[expose] public section

open Filter
open Classical
open scoped Topology

namespace ProofGen.Erdos479

/-! ## 1. Admissible-set reciprocal divergence (the density half of the wall) -/

/-- **Reciprocal divergence of the base-4 admissible set.**  The partial sums of
`1 / p` over primes `p` admissible for `k` tend to infinity.  This is the density
input of the supply/density split (`WALL_ppow.md` N1): it is separated from the
divisor supply `PPowHyp219 k`, which is a purely divisor-theoretic statement on
the same set. -/
noncomputable def AdmRecipDivergesFour (k : ℤ) : Prop :=
  Tendsto (fun X : ℕ => ∑ p ∈ (Finset.range (X + 1)).filter
    (fun p => p ∈ admissibleFourPrimes k), (1 : ℝ) / p) atTop atTop

/-! ## 2. The consumer: supply + admissible-set density ⟹ main divergence -/

/-- **Consumer (base 4).**  Eventual divisor supply on the admissible set
(`PPowHyp219 k`) plus reciprocal divergence of that set (`AdmRecipDivergesFour k`)
gives main-term divergence `MainDivergesFour k`.

At every admissible `p` above the supply cutoff, a supplied prime `q > p` dividing
`4^p - k` lies in `bigPrimeDivsFour` (the order filter is automatic by
`not_dvd_ordFour_of_gt`), so `ω(p) ≥ 1` and
`mainTermFour = ω / φ(ordFour) ≥ 1 / φ(ordFour) ≥ 1 / p` using
`φ(ordFour) ≤ ordFour ≤ (p-1)/2 ≤ p`.  Summing over admissible `p` and comparing
with `mainFour` finishes; the cutoff removes only a finite initial segment. -/
theorem mainDivergesFour_of_ppowHyp_admRecip257 {k : ℤ}
    (h219 : PPowHyp219 k) (hadm : AdmRecipDivergesFour k) :
    MainDivergesFour k := by
  classical
  obtain ⟨B, hB⟩ := h219
  let C : ℕ := max B (k.natAbs + 1)
  -- (1) Pointwise lower bound `1 / p ≤ mainTermFour k p` above the cutoff.
  have hpt : ∀ X : ℕ, ∀ p ∈ (Finset.range (X + 1)).filter
      (fun p => p ∈ admissibleFourPrimes k ∧ C < p),
      (1 : ℝ) / p ≤ mainTermFour k p := by
    intro X p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨-, hpadm, hpC⟩ := hp
    obtain ⟨q, hq, hpq, hqdvd⟩ :=
      hB p (le_trans (le_max_left _ _) (le_of_lt hpC)) hpadm
    have hN : (4 : ℤ) ^ p - k ≠ 0 :=
      four_pow_sub_ne_zero_of_natAbs_add_one_le
        (le_trans (le_max_right _ _) (le_of_lt hpC))
    have hqmem : q ∈ bigPrimeDivsFour k p := by
      rw [mem_bigPrimeDivsFour_iff hN]
      exact ⟨hq, hpq, not_dvd_ordFour_of_gt hpadm hpq, hqdvd⟩
    have hω : (1 : ℕ) ≤ omegaFour k p := by
      have hpos : 0 < omegaFour k p := by
        rw [omegaFour]
        exact Finset.card_pos.mpr ⟨q, hqmem⟩
      omega
    have hp2 : 2 < p := hpadm.2.1
    have hφp : (Nat.totient (ordFour p) : ℝ) ≤ (p : ℝ) := by
      have h1 : Nat.totient (ordFour p) ≤ ordFour p := Nat.totient_le _
      have h2 : ordFour p ≤ (p - 1) / 2 :=
        Nat.le_of_dvd (by omega) (orderOf_four_dvd_half hpadm.1 (by omega))
      have h3 : (p - 1) / 2 ≤ p := by omega
      exact_mod_cast le_trans h1 (le_trans h2 h3)
    have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hpadm)
    calc (1 : ℝ) / p ≤ 1 / (Nat.totient (ordFour p) : ℝ) :=
          one_div_le_one_div_of_le hφpos hφp
      _ ≤ mainTermFour k p := by
          rw [mainTermFour]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hω) (Nat.cast_nonneg _)
  -- (2) Sum bound against `mainFour`.
  have hbound : ∀ X : ℕ,
      (∑ p ∈ (Finset.range (X + 1)).filter
        (fun p => p ∈ admissibleFourPrimes k ∧ C < p), (1 : ℝ) / p) ≤ mainFour k X := by
    intro X
    refine le_trans (Finset.sum_le_sum (fun p hp => hpt X p hp)) ?_
    rw [mainFour]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => mainTermFour_nonneg)
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact mem_admLeFour_iff.mpr ⟨by omega, hp.2.1⟩
  -- (3) The cutoff removes only a finite initial segment.
  have hdiv : Tendsto (fun X : ℕ => ∑ p ∈ (Finset.range (X + 1)).filter
      (fun p => p ∈ admissibleFourPrimes k ∧ C < p), (1 : ℝ) / p) atTop atTop := by
    refine tendsto_atTop_of_le_sub_const hadm
      (∑ p ∈ (Finset.range (C + 1)).filter (fun p => p ∈ admissibleFourPrimes k),
        (1 : ℝ) / p) ?_
    filter_upwards [eventually_ge_atTop C] with X hX
    have h := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.range (X + 1)).filter (fun p => p ∈ admissibleFourPrimes k))
      (p := fun p => C < p) (f := fun p => (1 : ℝ) / p)
    simp only [Finset.filter_filter] at h
    have hsmall : (∑ p ∈ (Finset.range (X + 1)).filter
        (fun p => p ∈ admissibleFourPrimes k ∧ ¬ C < p), (1 : ℝ) / p) ≤
        ∑ p ∈ (Finset.range (C + 1)).filter (fun p => p ∈ admissibleFourPrimes k),
          (1 : ℝ) / p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2.1⟩
    linarith
  unfold MainDivergesFour
  exact tendsto_atTop_mono hbound hdiv

/-! ## 3. Class-7 admissibility at `k = 2 ^ i` for odd `i` -/

/-- **Admissibility at `k = 2 ^ i`, `i` odd**, forced by `p ≡ 7 (mod 8)` and
`p ≡ 2 (mod i)`.

On the class `p ≡ 7 (mod 8)`, `ord_p(2)` is odd (Phase 254), so
`ord_p(4) = ord_p(2) / gcd (ord_p(2)) 2 = ord_p(2)`.  The congruence
`p ≡ 2 (mod i)` kills every prime `ℓ ∣ i` from `gcd (ord_p 2) i` (each such `ℓ`
divides `p - 1` only if it divides `p - 1`, but `ℓ ∤ p - 1`), so
`ord_p(2^i) = ord_p(2) / gcd (ord_p 2) i = ord_p(2) = ord_p(4)`. -/
theorem admissibleFourPrimes_two_pow_of_odd_of_modEq {i p : ℕ} (hi : Odd i)
    (hp : p.Prime) (hp8 : p % 8 = 7) (hpi : p % i = 2 % i) :
    p ∈ admissibleFourPrimes ((2 : ℤ) ^ i) := by
  have hp2 : 2 < p := by
    have hp8' : p = 8 * (p / 8) + 7 := by omega
    omega
  refine ⟨hp, hp2, ?_, ?_⟩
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
    have hp2' : p ≠ 2 := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hodd : Odd (orderOf (2 : ZMod p)) := odd_orderOf_two_of_mod_eight_eq_seven hp hp8
    have hi0 : i ≠ 0 := hi.pos.ne'
    have hgcd : Nat.gcd (orderOf (2 : ZMod p)) i = 1 := by
      by_contra hne
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
      have hℓi : ℓ ∣ i := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
      have hℓord : ℓ ∣ orderOf (2 : ZMod p) := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
      exact not_dvd_sub_one_of_modEq_two (i := i) (x := p) (ℓ := ℓ) hpi hℓ
        (ne_two_of_dvd_odd hi hℓi) hℓi (dvd_trans hℓord horddvd)
    have hcast : (((2 : ℤ) ^ i : ℤ) : ZMod p) = (2 : ZMod p) ^ i := by
      push_cast
      rfl
    rw [hcast, orderOf_pow' (x := (2 : ZMod p)) hi0, hgcd, Nat.div_one]
    have h4 : orderOf (4 : ZMod p) = orderOf (2 : ZMod p) := by
      have h4eq : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by ring
      rw [h4eq, orderOf_pow' (x := (2 : ZMod p)) (n := 2) (by norm_num)]
      rw [Nat.coprime_iff_gcd_eq_one.mp hodd.coprime_two_right, Nat.div_one]
    rw [h4]

/-! ## 4. Reciprocal divergence at `k = 2 ^ i`, `i` odd -/

/-- **Admissible-set reciprocal divergence at `k = 2 ^ i`, `i` odd.**  The
Dirichlet class `p ≡ 7 (mod 8), p ≡ 2 (mod i)` (modulus `8 * i`, coprime
residue `a` since `i` is odd) consists of admissible primes by §3, so the class
sum diverges into the admissible set. -/
theorem admRecipDivergesFour_two_pow_of_odd {i : ℕ} (hi : Odd i) :
    AdmRecipDivergesFour ((2 : ℤ) ^ i) := by
  classical
  have hi0 : i ≠ 0 := hi.pos.ne'
  have hco : Nat.Coprime 8 i := by
    rw [show 8 = 2 ^ 3 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact hi.coprime_two_left
  let a := (Nat.chineseRemainder hco 7 2).val
  have ha8' : a % 8 = 7 % 8 := (Nat.chineseRemainder hco 7 2).prop.1
  have ha8 : a % 8 = 7 := by rw [ha8']
  have hai : a % i = 2 % i := (Nat.chineseRemainder hco 7 2).prop.2
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    calc a % 2 = a % 8 % 2 := (Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 8)).symm
      _ = 7 % 2 := by rw [ha8]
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
  have hp8_of : ∀ p : ℕ, p % (8 * i) = a % (8 * i) → p % 8 = 7 := by
    intro p hpmod
    rw [← Nat.mod_mod_of_dvd p (dvd_mul_right 8 i), hpmod,
      Nat.mod_mod_of_dvd a (dvd_mul_right 8 i), ha8]
  have hpi_of : ∀ p : ℕ, p % (8 * i) = a % (8 * i) → p % i = 2 % i := by
    intro p hpmod
    rw [← Nat.mod_mod_of_dvd p (dvd_mul_left i 8), hpmod,
      Nat.mod_mod_of_dvd a (dvd_mul_left i 8), hai]
  exact tendsto_sum_filter_of_APRecipDiverges (M := 8 * i) (a := a) (B := 0)
    (apRecipDiverges_of_coprime (Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hi0)) hacop)
    (fun p _ hp hmod =>
      admissibleFourPrimes_two_pow_of_odd_of_modEq hi hp (hp8_of p hmod) (hpi_of p hmod))

/-! ## 5. Headline: `MainDivergesFour (2 ^ i)` for every `i ≥ 1` -/

/-- Main-term divergence at `k = 2 ^ i` for odd `i`: consumer (§2) applied to the
proved supply `PPowHyp219_two_pow` and the density of §4. -/
theorem mainDivergesFour_two_pow_of_odd {i : ℕ} (hi : Odd i) :
    MainDivergesFour ((2 : ℤ) ^ i) :=
  mainDivergesFour_of_ppowHyp_admRecip257 (PPowHyp219_two_pow (i := i))
    (admRecipDivergesFour_two_pow_of_odd hi)

/-- Main-term divergence at `k = 2 ^ i` for even `i ≥ 1` is free: `2^(2j) = 4^j`
and `MainDivergesFour (4^j)` is `mainDivergesFour_four_pow`. -/
theorem mainDivergesFour_two_pow_of_even {i : ℕ} (hi : Even i) (hi1 : 1 ≤ i) :
    MainDivergesFour ((2 : ℤ) ^ i) := by
  obtain ⟨j, rfl⟩ := hi
  have h2 : (2 : ℤ) ^ (j + j) = (4 : ℤ) ^ j := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, show j + j = 2 * j by ring]
  rw [h2]
  exact mainDivergesFour_four_pow (by omega)

/-- **Headline (N4, T3): `MainDivergesFour (2 ^ i)` for every `i ≥ 1`.**  Parity
split: even is the square-bridge/free case, odd is §5. -/
theorem mainDivergesFour_two_pow {i : ℕ} (hi : 1 ≤ i) :
    MainDivergesFour ((2 : ℤ) ^ i) := by
  rcases Nat.even_or_odd i with he | ho
  · exact mainDivergesFour_two_pow_of_even he hi
  · exact mainDivergesFour_two_pow_of_odd ho

end ProofGen.Erdos479
