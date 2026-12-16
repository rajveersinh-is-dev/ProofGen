module

public import ProofGen.Erdos479.Phase240PPowTwo
public import ProofGen.Erdos479.Phase219AbcReplace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Erdős Problem 479: Phase 249 — the Mersenne barrier in normal form

Base-2 interface work for the Mersenne wall of
`research/wave7/WALL_PPOW.md` item (b)(i) / idea P3.  The odd-`i` gap of
`PPowHypTwo (2 ^ i)` is exactly `MersenneMaxPrimeFacHyp`
(`Phase240PPowTwo.lean:248`):
```
∀ i, ∃ B, ∀ m ≥ B, 3 ≤ m → m + i < Nat.maxPrimeFac (2 ^ m - 1).
```
This file defines the normal forms of that hypothesis and proves the
equivalences between them (all `[NEW-LEAN]` items of P3):

* (i)   **admissible form** `MersenneAdmHyp i`,
        equivalent to `PPowHypTwo (2 ^ i)` itself
        (`mersenneAdmHyp_iff_PPowHypTwo_two_pow`);
* (ii)  **even-`m` form** `MersenneEvenHyp`
        (`mersenneMaxPrimeFacHyp_iff_even`): the odd-`m` half is Bang +
        parity (`mersenne_odd`, `q ≥ 2m + 1`);
* (iii) **`Tendsto` form** `MersenneTendstoHyp`, the statement
        `P(2 ^ m - 1) - m → ∞` (`mersenneMaxPrimeFacHyp_iff_tendsto`);
* (iv)  **power-gain form**: any `m ^ (1 + η)`, `η > 0`, lower bound on
        `P(2 ^ m - 1)` suffices
        (`mersenneMaxPrimeFacHyp_of_pow_succ_bound249`);
* (v)   **residual set** `MersenneResidual m` (`m` even, `m + 1` prime,
        `2` primitive mod `m + 1`), the exact set where Bang's
        congruence can be tight
        (`two_mul_add_one_le_maxPrimeFac_of_not_residual`,
        `mersenneMaxPrimeFacHyp_iff_residual`,
        `mersenneMaxPrimeFacHyp_of_residual_bounded`).

## Honest scope

`MersenneMaxPrimeFacHyp` is **not proved** here (it is a Stewart-strength
lower bound for the greatest prime factor of `2 ^ m - 1`).  It is a named
`Prop`, never an axiom.  The residual set is nonempty (`mersenneResidual_two`,
`mersenneResidual_four`) and is expected to be infinite (`MersenneResidualInfinite`,
Artin-type, **open**).  Erdős 479 remains **OPEN**; nothing here claims it.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Normal forms of the Mersenne barrier -/

/-- **Admissible form of the Mersenne barrier** (P3(i)).  The bound that
`PPowHypTwo (2 ^ i)` actually needs, on admissible primes only:
`p < P(2 ^ (p - i) - 1)`.  This is the exact statement on the primes the
terminal chain quantifies over; the full `MersenneMaxPrimeFacHyp` (all `m`)
is a stronger hypothesis (`mersenneAdmHyp_of_mersenneMaxPrimeFacHyp`). -/
def MersenneAdmHyp (i : ℕ) : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, B ≤ p → p ∈ admissibleTwoPrimes ((2 : ℤ) ^ i) →
    p < Nat.maxPrimeFac (2 ^ (p - i) - 1)

/-- **Even-`m` form of the Mersenne barrier** (P3(ii)).  For odd `m` the Bang
divisor has order `m` and `q ≡ 1 (mod 2m)` by parity, so the bound is already
unconditional (`mersenne_odd`); only even `m` carries content. -/
def MersenneEvenHyp : Prop :=
  ∀ i : ℕ, ∃ B : ℕ, ∀ m : ℕ, B ≤ m → 3 ≤ m → Even m →
    m + i < Nat.maxPrimeFac (2 ^ m - 1)

/-- **`Tendsto` form of the Mersenne barrier** (P3(iii)): the greatest prime
factor of `2 ^ m - 1` exceeds `m` by an unbounded amount,
`P(2 ^ m - 1) - m → ∞`. -/
def MersenneTendstoHyp : Prop :=
  Filter.Tendsto
    (fun m : ℕ => (Nat.maxPrimeFac (2 ^ m - 1) : ℤ) - (m : ℤ))
    Filter.atTop Filter.atTop

/-- **Residual set `R`** (P3(v)): `m` even, `m + 1` prime, and `2` primitive
modulo `m + 1`.  These are exactly the `m` where Bang's congruence alone gives
no divisor `> m + 1`: a primitive prime divisor has `orderOf (2 : ZMod q) = m`
and `q ≡ 1 (mod m)`, and `q = m + 1` is compatible exactly here.  Nonempty
(`mersenneResidual_two`, `mersenneResidual_four`); computational evidence
suggests `2, 4, 10, 12, 18, 28, ...` (exact trial division, not proof);
expected infinite (Artin-type), not known. -/
def MersenneResidual (m : ℕ) : Prop :=
  Even m ∧ (m + 1).Prime ∧ orderOf (2 : ZMod (m + 1)) = m

/-- **Infinitude of the residual set** (Artin-type): `{m | MersenneResidual m}`
is infinite.  **Open**, recorded as a named `Prop` (never an axiom). -/
def MersenneResidualInfinite : Prop := {m : ℕ | MersenneResidual m}.Infinite

/-! ## 2. Basic Mersenne fact -/

/-- `2 ^ m - 1` is nonzero for `m ≥ 1`. -/
theorem mersenne_two_pow_sub_one_ne_zero {m : ℕ} (hm : 1 ≤ m) : 2 ^ m - 1 ≠ 0 := by
  have h2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

/-! ## 3. The admissible form is exactly `PPowHypTwo (2 ^ i)` -/

/-- **`PPowHypTwo (2 ^ i)` implies the admissible Mersenne bound.**  A prime
`q > p` dividing `2 ^ p - 2 ^ i` is odd, hence `q ∤ 2 ^ i`, and
`2 ^ p - 2 ^ i = 2 ^ i * (2 ^ (p - i) - 1)` gives `q ∣ 2 ^ (p - i) - 1`, so
`q ≤ P(2 ^ (p - i) - 1)`. -/
theorem mersenneAdmHyp_of_PPowHypTwo_two_pow {i : ℕ}
    (h : PPowHypTwo ((2 : ℤ) ^ i)) : MersenneAdmHyp i := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max B (i + 1), fun p hp hpAdm => ?_⟩
  have hpB : B ≤ p := le_trans (le_max_left _ _) hp
  have hpi : i + 1 ≤ p := le_trans (le_max_right _ _) hp
  obtain ⟨q, hq, hqp, hdvd⟩ := hB p hpB hpAdm
  -- `q > p ≥ 2`, so `q` is odd and `q ∤ 2 ^ i`.
  obtain ⟨-, hp2, -, -⟩ := hpAdm
  have hqne2 : q ≠ 2 := by omega
  have hq_ndvd_two : ¬ q ∣ 2 := by
    intro h
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) h
    have := hq.two_le
    omega
  have hq_ndvd_pow : ¬ q ∣ 2 ^ i := fun h => hq_ndvd_two (hq.dvd_of_dvd_pow h)
  -- Convert the integer divisibility to `q ∣ 2 ^ p - 2 ^ i`.
  have hcast : ((2 ^ p - 2 ^ i : ℕ) : ℤ) = (2 : ℤ) ^ p - (2 : ℤ) ^ i := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ p))]
    push_cast
    ring
  have hnat : q ∣ 2 ^ p - 2 ^ i := by
    have h1 : q ∣ ((2 : ℤ) ^ p - (2 : ℤ) ^ i).natAbs := Int.natCast_dvd.mp hdvd
    rwa [← hcast, Int.natAbs_natCast] at h1
  -- Factor and strip the `2 ^ i` part.
  have hfact : 2 ^ p - 2 ^ i = 2 ^ i * (2 ^ (p - i) - 1) := by
    have hpow : 2 ^ p = 2 ^ i * 2 ^ (p - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hq_dvd_m : q ∣ 2 ^ (p - i) - 1 := by
    rw [hfact] at hnat
    exact (hq.dvd_mul.mp hnat).resolve_left hq_ndvd_pow
  have hnonzero : 2 ^ (p - i) - 1 ≠ 0 := by
    have h2 : 2 ≤ 2 ^ (p - i) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (p - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hqle : q ≤ Nat.maxPrimeFac (2 ^ (p - i) - 1) :=
    Nat.le_maxPrimeFac hnonzero hq hq_dvd_m
  omega

/-- **The admissible Mersenne bound implies `PPowHypTwo (2 ^ i)`.**  Take
`q = P(2 ^ (p - i) - 1)`: it is prime, `> p`, and divides
`2 ^ i * (2 ^ (p - i) - 1) = 2 ^ p - 2 ^ i`. -/
theorem PPowHypTwo_two_pow_of_mersenneAdmHyp {i : ℕ} (h : MersenneAdmHyp i) :
    PPowHypTwo ((2 : ℤ) ^ i) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max B (i + 3), fun p hp _hpAdm => ?_⟩
  have hpB : B ≤ p := le_trans (le_max_left _ _) hp
  have hpi : i + 3 ≤ p := le_trans (le_max_right _ _) hp
  have hlt := hB p hpB _hpAdm
  have h1lt : 1 < 2 ^ (p - i) - 1 := by
    have h4 : 4 ≤ 2 ^ (p - i) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (p - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨Nat.maxPrimeFac (2 ^ (p - i) - 1),
    Nat.prime_maxPrimeFac_of_one_lt h1lt, hlt, ?_⟩
  have hdvd : (Nat.maxPrimeFac (2 ^ (p - i) - 1) : ℤ) ∣ (2 : ℤ) ^ (p - i) - 1 := by
    have hcast : ((2 ^ (p - i) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (p - i) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow)]
      push_cast
      ring
    exact hcast ▸ Int.natCast_dvd_natCast.mpr Nat.maxPrimeFac_dvd
  have hfact : (2 : ℤ) ^ p - (2 : ℤ) ^ i =
      (2 : ℤ) ^ i * ((2 : ℤ) ^ (p - i) - 1) := by
    have hpow : (2 : ℤ) ^ p = (2 : ℤ) ^ i * (2 : ℤ) ^ (p - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  rw [hfact]
  exact dvd_mul_of_dvd_right hdvd _

/-- **Interface equivalence** (P3(i)): for `k = 2 ^ i` the base-2
greatest-prime-factor hypothesis is exactly the admissible Mersenne bound. -/
theorem mersenneAdmHyp_iff_PPowHypTwo_two_pow (i : ℕ) :
    PPowHypTwo ((2 : ℤ) ^ i) ↔ MersenneAdmHyp i :=
  ⟨mersenneAdmHyp_of_PPowHypTwo_two_pow, PPowHypTwo_two_pow_of_mersenneAdmHyp⟩

/-- The full Mersenne barrier implies its admissible form for every `i`. -/
theorem mersenneAdmHyp_of_mersenneMaxPrimeFacHyp (h : MersenneMaxPrimeFacHyp) (i : ℕ) :
    MersenneAdmHyp i :=
  mersenneAdmHyp_of_PPowHypTwo_two_pow
    (PPowHypTwo_two_pow_of_MersenneMaxPrimeFacHyp h i)

/-! ## 4. The odd-`m` half is Bang + parity -/

/-- **Odd `m` is free** (P3(ii), `[DERIVABLE]` from Bang).  For odd `m ≥ 3` a
primitive prime divisor `q` of `2 ^ m - 1` has `orderOf (2 : ZMod q) = m`,
hence `m ∣ q - 1`; `q` is odd and `m` is odd, so `2m ∣ q - 1` and
`q ≥ 2m + 1 > m + i` whenever `i ≤ m`. -/
theorem mersenne_odd {i m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hi : i ≤ m) :
    m + i < Nat.maxPrimeFac (2 ^ m - 1) := by
  have hm6 : m ≠ 6 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  obtain ⟨q, hq, hqdvd, hord, hmdvd, -⟩ :=
    exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one hm hm6
  -- `q` is odd (order `m ≠ 0` forbids `q = 2`).
  have hqne2 : q ≠ 2 := by
    intro hq2
    subst hq2
    have h1 := pow_orderOf_eq_one (2 : ZMod 2)
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [hord, hz, zero_pow (by omega : m ≠ 0)] at h1
    exact zero_ne_one h1
  have hqodd : Odd q := hq.odd_of_ne_two hqne2
  -- `q - 1` is even, so `2m ∣ q - 1`.
  have heven : Even (q - 1) := by
    obtain ⟨t, ht⟩ := hqodd
    exact ⟨t, by omega⟩
  have h2mdvd : 2 * m ∣ q - 1 := by
    have hcop : Nat.Coprime m 2 := hodd.coprime_two_right
    have h := hcop.mul_dvd_of_dvd_of_dvd hmdvd (even_iff_two_dvd.mp heven)
    rwa [Nat.mul_comm] at h
  have h2mq : 2 * m + 1 ≤ q := by
    have hpos : 0 < q - 1 := by
      have := hq.two_le
      omega
    have := Nat.le_of_dvd hpos h2mdvd
    omega
  have hqle : q ≤ Nat.maxPrimeFac (2 ^ m - 1) :=
    Nat.le_maxPrimeFac (mersenne_two_pow_sub_one_ne_zero (by omega)) hq hqdvd
  omega

/-- **Even-`m` equivalence** (P3(ii)): the barrier is equivalent to its
restriction to even `m`; odd `m` is discharged by `mersenne_odd`. -/
theorem mersenneMaxPrimeFacHyp_iff_even :
    MersenneMaxPrimeFacHyp ↔ MersenneEvenHyp := by
  constructor
  · intro h i
    obtain ⟨B, hB⟩ := h i
    exact ⟨B, fun m hm hm3 _ => hB m hm hm3⟩
  · intro h i
    obtain ⟨B, hB⟩ := h i
    refine ⟨max (max B i) 7, fun m hm hm3 => ?_⟩
    have hmB : B ≤ m := by omega
    have hmi : i ≤ m := by omega
    rcases Nat.even_or_odd m with hmEven | hmOdd
    · exact hB m hmB hm3 hmEven
    · exact mersenne_odd hm3 hmOdd hmi

/-! ## 5. The `Tendsto` form -/

/-- **`Tendsto` equivalence** (P3(iii)): the barrier is exactly
`P(2 ^ m - 1) - m → ∞`. -/
theorem mersenneMaxPrimeFacHyp_iff_tendsto :
    MersenneMaxPrimeFacHyp ↔ MersenneTendstoHyp := by
  constructor
  · intro h
    rw [MersenneTendstoHyp, Filter.tendsto_atTop_atTop]
    intro a
    obtain ⟨B, hB⟩ := h a.natAbs
    refine ⟨max B 3, fun m hm => ?_⟩
    have hmB : B ≤ m := le_trans (le_max_left _ _) hm
    have hm3 : 3 ≤ m := le_trans (le_max_right _ _) hm
    have hlt := hB m hmB hm3
    have hcast : (m : ℤ) + (a.natAbs : ℤ) < (Nat.maxPrimeFac (2 ^ m - 1) : ℤ) := by
      exact_mod_cast hlt
    have ha : a ≤ (a.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact le_abs_self a
    omega
  · intro h i
    rw [MersenneTendstoHyp, Filter.tendsto_atTop_atTop] at h
    obtain ⟨N, hN⟩ := h ((i : ℤ) + 1)
    refine ⟨N, fun m hm hm3 => ?_⟩
    have h1 := hN m hm
    have h2 : (m : ℤ) + (i : ℤ) + 1 ≤ (Nat.maxPrimeFac (2 ^ m - 1) : ℤ) := by omega
    have h3 : m + i + 1 ≤ Nat.maxPrimeFac (2 ^ m - 1) := by exact_mod_cast h2
    omega

/-- **All normal forms are equivalent**: the even-`m` form is equivalent to the
`Tendsto` form (both are equivalent to `MersenneMaxPrimeFacHyp`). -/
theorem mersenneEvenHyp_iff_tendsto : MersenneEvenHyp ↔ MersenneTendstoHyp :=
  mersenneMaxPrimeFacHyp_iff_even.symm.trans mersenneMaxPrimeFacHyp_iff_tendsto

/-! ## 6. Any power gain `m ^ (1 + η)` suffices -/

/-- **Power-gain interface** (P3(iv)): if `P(2 ^ m - 1) > m ^ (1 + η)`
eventually for some `η > 0`, then the Mersenne barrier holds.  The hypothesis
of the brief written as `m + 1 < P + m ^ (1 + η)` is trivially true and proves
nothing; the meaningful `m ^ (1 + η)` interface is the one below (it is
`P(2 ^ m - 1) ≥ m · m ^ η`, so the margin `P - m ≥ m (m ^ η - 1)` diverges).

For `m ≥ 2 ^ (1/η)` one has `m ^ η ≥ 2`, hence
`m ^ (1 + η) = m · m ^ η ≥ 2m ≥ m + i` as soon as `m ≥ i`. -/
theorem mersenneMaxPrimeFacHyp_of_pow_succ_bound249 {η : ℝ} (hη : 0 < η)
    (h : ∃ B : ℕ, ∀ m : ℕ, B ≤ m → 3 ≤ m →
      (m : ℝ) ^ (1 + η) < (Nat.maxPrimeFac (2 ^ m - 1) : ℝ)) :
    MersenneMaxPrimeFacHyp := by
  intro i
  obtain ⟨B, hB⟩ := h
  refine ⟨max B (max i (Nat.ceil ((2 : ℝ) ^ (1 / η)) + 1)), fun m hm hm3 => ?_⟩
  have hmB : B ≤ m := le_trans (le_max_left _ _) hm
  have hmi : i ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmc : Nat.ceil ((2 : ℝ) ^ (1 / η)) + 1 ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  -- `m ≥ 2 ^ (1/η)` gives `m ^ η ≥ 2`.
  have hmR : (2 : ℝ) ^ (1 / η) ≤ (m : ℝ) :=
    Nat.ceil_le.mp (by omega : Nat.ceil ((2 : ℝ) ^ (1 / η)) ≤ m)
  have hpowη : (2 : ℝ) ≤ (m : ℝ) ^ η := by
    have hxpos : (0 : ℝ) < (2 : ℝ) ^ (1 / η) := Real.rpow_pos_of_pos (by norm_num) _
    have hle := Real.rpow_le_rpow hxpos.le hmR hη.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hη.ne',
      Real.rpow_one] at hle
    exact hle
  -- `m ^ (1 + η) = m * m ^ η ≥ m + i`.
  have hsplit : (m : ℝ) ^ (1 + η) = (m : ℝ) * (m : ℝ) ^ η := by
    rw [Real.rpow_add hmpos, Real.rpow_one]
  have hmiR : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmi
  have hle : (m : ℝ) + (i : ℝ) ≤ (m : ℝ) ^ (1 + η) := by
    rw [hsplit]
    have h1 : (m : ℝ) + (i : ℝ) ≤ (m : ℝ) + (m : ℝ) := by linarith
    have h2 : (m : ℝ) + (m : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ η := by
      have h3 := mul_le_mul_of_nonneg_left hpowη hmpos.le
      nlinarith
    linarith
  have hlt : (m : ℝ) ^ (1 + η) < (Nat.maxPrimeFac (2 ^ m - 1) : ℝ) := hB m hmB hm3
  have hcast : ((m + i : ℕ) : ℝ) < (Nat.maxPrimeFac (2 ^ m - 1) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hcast

/- Higher-level reading: the barrier is exactly `P - m → ∞`; any `g` with
`g → ∞` and `P(2 ^ m - 1) > m + g m` eventually suffices. -/

/-- **Gap form**: if `g → ∞` and `P(2 ^ m - 1) > m + g m` eventually, the
Mersenne barrier holds.  (The power-gain bound above is one instance.) -/
theorem mersenneMaxPrimeFacHyp_of_eventually_add {g : ℕ → ℕ}
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop)
    (h : ∃ B : ℕ, ∀ m : ℕ, B ≤ m → 3 ≤ m →
      m + g m < Nat.maxPrimeFac (2 ^ m - 1)) :
    MersenneMaxPrimeFacHyp := by
  intro i
  obtain ⟨B, hB⟩ := h
  obtain ⟨I, hI⟩ := (Filter.tendsto_atTop_atTop.mp hg) i
  refine ⟨max B I, fun m hm hm3 => ?_⟩
  have hmB : B ≤ m := le_trans (le_max_left _ _) hm
  have hmI : I ≤ m := le_trans (le_max_right _ _) hm
  have hgi : i ≤ g m := hI m hmI
  have := hB m hmB hm3
  omega

/-! ## 7. The residual set -/

/-- Size upgrade used for the residual characterization: if `q ≥ m + 1`,
`m ∣ q - 1` and `q ≠ m + 1`, then `q ≥ 2m + 1` (write `q - 1 = m * t`,
`t ≥ 1`, `t ≠ 1`). -/
theorem two_mul_add_one_le_of_dvd_sub_one {m q : ℕ} (hm : 1 ≤ m)
    (hq1 : m + 1 ≤ q) (hdvd : m ∣ q - 1) (hne : q ≠ m + 1) : 2 * m + 1 ≤ q := by
  obtain ⟨t, ht⟩ := hdvd
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h
    · subst h0
      simp at ht
      omega
    · exact h
  have htne1 : t ≠ 1 := by
    intro h1
    apply hne
    subst h1
    omega
  have ht2 : 2 ≤ t := by omega
  have hmul : 2 * m ≤ m * t := by
    have h := Nat.mul_le_mul_left m ht2
    rwa [mul_comm m 2] at h
  omega

/-- **Off the residual set, Bang already gives `2m + 1`** (P3(v)): for
`m ≥ 3`, `m ≠ 6`, if `m ∉ R` then `P(2 ^ m - 1) ≥ 2m + 1`.

Bang gives `q ∣ 2 ^ m - 1` with `orderOf (2 : ZMod q) = m`, so `q ≡ 1 (mod m)`
and `q ≥ m + 1`.  For odd `m` parity upgrades this to `q ≥ 2m + 1`.  For even
`m`, `q = m + 1` would force `m ∈ R`; hence `q ≥ 2m + 1`.  (`m = 6` is the
Bang exception: `P(63) = 7 = m + 1` and `6 ∉ R`, see `not_mersenneResidual_six`.) -/
theorem two_mul_add_one_le_maxPrimeFac_of_not_residual {m : ℕ}
    (hm : 3 ≤ m) (h6 : m ≠ 6) (h : ¬ MersenneResidual m) :
    2 * m + 1 ≤ Nat.maxPrimeFac (2 ^ m - 1) := by
  obtain ⟨q, hq, hqdvd, hord, hmdvd, hmq⟩ :=
    exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one hm h6
  have hqle : q ≤ Nat.maxPrimeFac (2 ^ m - 1) :=
    Nat.le_maxPrimeFac (mersenne_two_pow_sub_one_ne_zero (by omega)) hq hqdvd
  have hqne2 : q ≠ 2 := by
    intro hq2
    subst hq2
    have h1 := pow_orderOf_eq_one (2 : ZMod 2)
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [hord, hz, zero_pow (by omega : m ≠ 0)] at h1
    exact zero_ne_one h1
  have hqodd : Odd q := hq.odd_of_ne_two hqne2
  rcases Nat.even_or_odd m with hmEven | hmOdd
  · -- even `m`: `q = m + 1` is exactly the residual case
    have hqne : q ≠ m + 1 := by
      intro hqeq
      apply h
      exact ⟨hmEven, hqeq ▸ hq, hqeq ▸ hord⟩
    have hmain : 2 * m + 1 ≤ q :=
      two_mul_add_one_le_of_dvd_sub_one (by omega) hmq hmdvd hqne
    omega
  · -- odd `m`: `q - 1` is even, so `2m ∣ q - 1`
    have heven : Even (q - 1) := by
      obtain ⟨t, ht⟩ := hqodd
      exact ⟨t, by omega⟩
    have h2mdvd : 2 * m ∣ q - 1 := by
      have hcop : Nat.Coprime m 2 := hmOdd.coprime_two_right
      have h := hcop.mul_dvd_of_dvd_of_dvd hmdvd (even_iff_two_dvd.mp heven)
      rwa [Nat.mul_comm] at h
    have h2mq : 2 * m + 1 ≤ q := by
      have hpos : 0 < q - 1 := by
        have := hq.two_le
        omega
      have := Nat.le_of_dvd hpos h2mdvd
      omega
    omega

/-- **Residual equivalence** (P3(v)): the Mersenne barrier is equivalent to
its restriction to the residual set `R`.  Forward is monotonicity; backward
uses `2m + 1 ≤ P` off `R` (`two_mul_add_one_le_maxPrimeFac_of_not_residual`,
`m ≥ 7` avoids `m = 6`) and `m + i < 2m + 1` for `i ≤ m`. -/
theorem mersenneMaxPrimeFacHyp_iff_residual :
    MersenneMaxPrimeFacHyp ↔
      ∀ i : ℕ, ∃ B : ℕ, ∀ m : ℕ, B ≤ m → 3 ≤ m → MersenneResidual m →
        m + i < Nat.maxPrimeFac (2 ^ m - 1) := by
  constructor
  · intro h i
    obtain ⟨B, hB⟩ := h i
    exact ⟨B, fun m hm hm3 _ => hB m hm hm3⟩
  · intro h i
    obtain ⟨B, hB⟩ := h i
    refine ⟨max (max B i) 7, fun m hm hm3 => ?_⟩
    have hmB : B ≤ m := by omega
    have hmi : i ≤ m := by omega
    by_cases hres : MersenneResidual m
    · exact hB m hmB hm3 hres
    · have h2m := two_mul_add_one_le_maxPrimeFac_of_not_residual hm3 (by omega) hres
      omega

/-- **A bounded residual set proves the Mersenne barrier.**  If every residual
`m` is `< B`, then for `m ≥ max B i 7` either `m ∈ R` (impossible) or
`2m + 1 ≤ P(2 ^ m - 1)`, and `m + i < 2m + 1`.  In particular the residual set
is the only obstruction to the barrier. -/
theorem mersenneMaxPrimeFacHyp_of_residual_bounded (B : ℕ)
    (hB : ∀ m : ℕ, MersenneResidual m → m < B) : MersenneMaxPrimeFacHyp := by
  intro i
  refine ⟨max (max B i) 7, fun m hm hm3 => ?_⟩
  have hmB : B ≤ m := by omega
  have hmi : i ≤ m := by omega
  have hnot : ¬ MersenneResidual m := fun hres => by have := hB m hres; omega
  have h2m := two_mul_add_one_le_maxPrimeFac_of_not_residual hm3 (by omega) hnot
  omega

/-- **Failures of the barrier are witnessed inside `R` at arbitrarily large
`m`**: if `MersenneMaxPrimeFacHyp` fails, then for every `B` there is a
residual `m ≥ B`.  Equivalently, a bounded `R` would prove the barrier
(`mersenneMaxPrimeFacHyp_of_residual_bounded`). -/
theorem exists_residual_ge_of_not_mersenneMaxPrimeFacHyp
    (h : ¬ MersenneMaxPrimeFacHyp) (B : ℕ) :
    ∃ m : ℕ, B ≤ m ∧ MersenneResidual m := by
  rw [mersenneMaxPrimeFacHyp_iff_residual] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨m, hmB, -, hres, -⟩ := hi B
  exact ⟨m, hmB, hres⟩

/-! ### Examples: `R` is nonempty and the `m = 6` exception is real -/

/-- `2 ∈ R` (`3` is prime and `2` has order `2` mod `3`). -/
theorem mersenneResidual_two : MersenneResidual 2 := by
  refine ⟨⟨1, by norm_num⟩, by norm_num, ?_⟩
  apply orderOf_eq_prime
  · decide
  · decide

/-- `4 ∈ R` (`5` is prime and `2` has order `4` mod `5`). -/
theorem mersenneResidual_four : MersenneResidual 4 := by
  refine ⟨⟨2, by norm_num⟩, by norm_num, ?_⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 4)]
  refine ⟨by decide, fun d hd hd0 => ?_⟩
  interval_cases d <;> decide

/-- `P(2 ^ 6 - 1) = P(63) = 7`: the `m = 6` exception of
`two_mul_add_one_le_maxPrimeFac_of_not_residual` is real. -/
theorem maxPrimeFac_sixty_three : Nat.maxPrimeFac 63 = 7 := by
  have h : (63 : ℕ) = 9 * 7 := by norm_num
  rw [h, Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
  have h9 : Nat.maxPrimeFac 9 = 3 := by
    have hh : (9 : ℕ) = 3 * 3 := by norm_num
    rw [hh, Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
    simp [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 3)]
  have h7 : Nat.maxPrimeFac 7 = 7 := Nat.Prime.maxPrimeFac_eq_self (by norm_num)
  rw [h9, h7]
  norm_num

/-- `6 ∉ R`: `2` has order `3` mod `7`, not `6`.  This is why
`two_mul_add_one_le_maxPrimeFac_of_not_residual` cannot drop `m ≠ 6`:
`P(2 ^ 6 - 1) = P(63) = 7 = 6 + 1` (`maxPrimeFac_sixty_three`). -/
theorem not_mersenneResidual_six : ¬ MersenneResidual 6 := by
  rintro ⟨-, -, hord⟩
  have h3 : orderOf (2 : ZMod 7) = 3 := by
    apply orderOf_eq_prime
    · decide
    · decide
  rw [h3] at hord
  exact absurd hord (by norm_num)

end ProofGen.Erdos479
