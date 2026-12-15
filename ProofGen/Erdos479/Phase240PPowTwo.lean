module

public import ProofGen.Erdos479.Phase219AbcReplace
public import ProofGen.Erdos479.Phase139AbcBypass
public import ProofGen.Erdos479.Phase142OddBang
public import ProofGen.Erdos479.Phase21Base2Bang
public import Mathlib.Data.Nat.MaxPrimeFac

/-!
# Erdős Problem 479: Phase 240 — `PPowHypTwo`, the base-2 greatest-prime-factor hypothesis

Base-2 analogue of `PPowHyp219` (`Phase219AbcReplace.lean:122`), the missing
analytic piece #27 of the base-2 tower plan
(`research/wave6/ODD_TOWER_DESIGN.md` §4.2).

`PPowHypTwo k` says: for every sufficiently large admissible prime `p`
(`admissibleTwoPrimes k`, `Phase15OddSupply.lean:112`), the integer `2 ^ p - k`
has a prime divisor `q > p`.  Equivalently (`PPowHypTwo_iff_maxPrimeFac`) the
greatest prime factor of `|2 ^ p - k|` exceeds `p` eventually, and equivalently
(`PPowHypTwo_iff_eventually_omegaTwo_pos`) `omegaTwo k p > 0` eventually on
admissible primes.

## Proved here (unconditional, Bang-based)

* `k = -2 ^ i` for every `i` (in particular `k = -1`),
* `k = 2 ^ i` for even `i` (in particular `k = 1`),
* `k = ±4 ^ a`,
* `k = 0` (vacuous: no admissible prime exists).

## Left open (named Prop, not axioms)

`k = 2 ^ i` with `i` odd needs a Stewart-strength lower bound for the greatest
prime factor of `2 ^ m - 1` past `m + i`; Bang only gives `q ≥ m + 1`.  This is
recorded as `MersenneMaxPrimeFacHyp` (and the family form
`PPowHypTwoTwoPowOdd`); the implication from the barrier to the family is proved.

`PPowHypTwo k` for general `k` is NOT proved (that is the classical
greatest-prime-factor problem for `2 ^ p - k`).  Erdős 479 remains OPEN; nothing
here claims infinitude of `A k`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## The base-2 greatest-prime-factor hypothesis -/

/-- **Greatest-prime-factor hypothesis at base 2 (Phase 240).** For all
sufficiently large admissible primes `p` (`admissibleTwoPrimes k`), the integer
`2 ^ p - k` has a prime divisor `q > p`.  This is the base-2 mirror of
`PPowHyp219` (`Phase219AbcReplace.lean:122`): exactly the divisor supply needed
for eventual `omegaTwo k p ≥ 1`, stripped of the `q ∤ ordTwo p` filter
(automatic for `q > p`, `not_dvd_ordTwo_of_gt`) and stated only over admissible
`p`.  In Shorey–Tijdeman/Stewart shape: `P+(2^p - k) > p` eventually. -/
def PPowHypTwo (k : ℤ) : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, B ≤ p → p ∈ admissibleTwoPrimes k →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (2 : ℤ) ^ p - k

/-! ## Basic interface -/

/-- For `p > k.natAbs`, the integer `2 ^ p - k` is nonzero. -/
theorem two_pow_sub_ne_zero_of_natAbs_add_one_le {k : ℤ} {p : ℕ}
    (hp : k.natAbs + 1 ≤ p) : (2 : ℤ) ^ p - k ≠ 0 := by
  intro h
  have hk_eq : k = (2 : ℤ) ^ p := by linear_combination -h
  have hnat : k.natAbs = 2 ^ p := by
    rw [hk_eq]
    simp
  have hlt1 : k.natAbs < p := by omega
  have hlt2 : p < 2 ^ p := Nat.lt_two_pow_self
  omega

/-! ## Bridge to `omegaTwo` -/

/-- **`PPowHypTwo` implies eventual `omegaTwo ≥ 1`.** A prime divisor
`q > p` of `2 ^ p - k` lies in `bigPrimeDivsTwo k p`: it is a prime factor of
`|2 ^ p - k|` (nonzero by size) and `q ∤ ordTwo p` because
`ordTwo p ∣ p - 1 < q` (`not_dvd_ordTwo_of_gt`). -/
theorem omegaTwo_pos_eventually_of_PPowHypTwo {k : ℤ} (h : PPowHypTwo k) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max B (k.natAbs + 1), fun p hp hpAdm => ?_⟩
  have hpB : B ≤ p := le_trans (le_max_left _ _) hp
  have hpK : k.natAbs + 1 ≤ p := le_trans (le_max_right _ _) hp
  obtain ⟨q, hq, hqp, hdvd⟩ := hB p hpB hpAdm
  have hN : (2 : ℤ) ^ p - k ≠ 0 := two_pow_sub_ne_zero_of_natAbs_add_one_le hpK
  have hqmem : q ∈ bigPrimeDivsTwo k p := by
    rw [mem_bigPrimeDivsTwo_iff hN]
    exact ⟨hq, hqp, not_dvd_ordTwo_of_gt hpAdm hqp, hdvd⟩
  exact Finset.card_pos.mpr ⟨q, hqmem⟩

/-- **Converse extraction:** eventual positivity of `omegaTwo` on admissible
primes implies `PPowHypTwo k`, since a member of the nonempty finite set
`bigPrimeDivsTwo k p` is a prime divisor `q > p` of `2 ^ p - k`. -/
theorem PPowHypTwo_of_omegaTwo_pos_eventually {k : ℤ}
    (h : ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p) :
    PPowHypTwo k := by
  obtain ⟨P₀, hP₀⟩ := h
  refine ⟨P₀, fun p hp hpAdm => ?_⟩
  have hω : 0 < omegaTwo k p := hP₀ p hp hpAdm
  obtain ⟨q, hqmem⟩ := Finset.card_pos.mp hω
  have hqpf := (Finset.mem_filter.mp hqmem).1
  rw [Nat.mem_primeFactors] at hqpf
  obtain ⟨-, -, hNnat⟩ := hqpf
  have hN : (2 : ℤ) ^ p - k ≠ 0 := Int.natAbs_ne_zero.mp hNnat
  obtain ⟨hqprime, hqp, -, hdvd⟩ := (mem_bigPrimeDivsTwo_iff hN).mp hqmem
  exact ⟨q, hqprime, hqp, hdvd⟩

/-- **Interface equivalence:** `PPowHypTwo k` is exactly eventual positivity of
`omegaTwo k` on admissible primes. -/
theorem PPowHypTwo_iff_eventually_omegaTwo_pos {k : ℤ} :
    PPowHypTwo k ↔
      ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p :=
  ⟨omegaTwo_pos_eventually_of_PPowHypTwo, PPowHypTwo_of_omegaTwo_pos_eventually⟩

/-! ## Greatest-prime-factor shape -/

/-- **`PPowHypTwo` in `Nat.maxPrimeFac` shape** (faithful to the sign of `k`):
eventually over admissible `p`, the greatest prime factor of `|2 ^ p - k|`
exceeds `p`.  Forward uses `Nat.le_maxPrimeFac` once `p > k.natAbs` forces
`2 ^ p - k ≠ 0`; backward uses `Nat.prime_maxPrimeFac_of_one_lt` and
`Nat.maxPrimeFac_dvd` (`Mathlib/Data/Nat/MaxPrimeFac.lean`). -/
theorem PPowHypTwo_iff_maxPrimeFac {k : ℤ} :
    PPowHypTwo k ↔ ∃ B : ℕ, ∀ p : ℕ, B ≤ p →
      p ∈ admissibleTwoPrimes k →
      p < Nat.maxPrimeFac (((2 : ℤ) ^ p - k).natAbs) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨max B (k.natAbs + 1), fun p hp hpAdm => ?_⟩
    have hpB : B ≤ p := le_trans (le_max_left _ _) hp
    have hpK : k.natAbs + 1 ≤ p := le_trans (le_max_right _ _) hp
    obtain ⟨q, hq, hqp, hdvd⟩ := hB p hpB hpAdm
    have hq_dvd_nat : q ∣ ((2 : ℤ) ^ p - k).natAbs :=
      Int.natCast_dvd.mp hdvd
    have hNnat : ((2 : ℤ) ^ p - k).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (two_pow_sub_ne_zero_of_natAbs_add_one_le hpK)
    exact lt_of_lt_of_le hqp
      (Nat.le_maxPrimeFac hNnat hq hq_dvd_nat)
  · rintro ⟨B, hB⟩
    refine ⟨max B (k.natAbs + 1), fun p hp hpAdm => ?_⟩
    have hpB : B ≤ p := le_trans (le_max_left _ _) hp
    have hlt := hB p hpB hpAdm
    have hNgt : 1 < ((2 : ℤ) ^ p - k).natAbs := by
      have hle := Nat.maxPrimeFac_le (n := ((2 : ℤ) ^ p - k).natAbs)
      obtain ⟨hpPrime, hp2, -, -⟩ := hpAdm
      omega
    refine ⟨Nat.maxPrimeFac (((2 : ℤ) ^ p - k).natAbs),
      Nat.prime_maxPrimeFac_of_one_lt hNgt, hlt, ?_⟩
    exact Int.natCast_dvd.mpr Nat.maxPrimeFac_dvd

/-- For `k ≥ 0` and `2 ^ p ≥ k.natAbs`, the truncating shape
`(2 : ℕ) ^ p - k.natAbs` is the honest absolute value of `2 ^ p - k`. -/
theorem natAbs_two_pow_sub_eq {k : ℤ} (hk : 0 ≤ k) {p : ℕ} (hp : k.natAbs ≤ 2 ^ p) :
    ((2 : ℤ) ^ p - k).natAbs = (2 : ℕ) ^ p - k.natAbs := by
  have h : (2 : ℤ) ^ p - k = (((2 : ℕ) ^ p - k.natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sub hp]
    push_cast
    rw [abs_of_nonneg hk]
  rw [h]
  exact Int.natAbs_natCast _

/-- **`PPowHypTwo` in the `(2 : ℕ) ^ p - k.natAbs` shape** for `k ≥ 0` (the
shape in which the hypothesis is often quoted).  For `k < 0` that shape is not
faithful to `2 ^ p - k` and the `Nat.maxPrimeFac` form above must be used. -/
theorem PPowHypTwo_iff_maxPrimeFac_sub {k : ℤ} (hk : 0 ≤ k) :
    PPowHypTwo k ↔ ∃ B : ℕ, ∀ p : ℕ, B ≤ p →
      p ∈ admissibleTwoPrimes k →
      p < Nat.maxPrimeFac ((2 : ℕ) ^ p - k.natAbs) := by
  rw [PPowHypTwo_iff_maxPrimeFac]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨max B (k.natAbs + 1), fun p hp hpAdm => ?_⟩
    have hpK : k.natAbs + 1 ≤ p := le_trans (le_max_right _ _) hp
    have h := hB p (le_trans (le_max_left _ _) hp) hpAdm
    rwa [natAbs_two_pow_sub_eq hk (by have h2 : p < 2 ^ p := Nat.lt_two_pow_self; omega)] at h
  · rintro ⟨B, hB⟩
    refine ⟨max B (k.natAbs + 1), fun p hp hpAdm => ?_⟩
    have hpK : k.natAbs + 1 ≤ p := le_trans (le_max_right _ _) hp
    have h := hB p (le_trans (le_max_left _ _) hp) hpAdm
    rwa [← natAbs_two_pow_sub_eq hk (by have h2 : p < 2 ^ p := Nat.lt_two_pow_self; omega)] at h

/-! ## Families proved by Bang
(`Phase21Base2Bang`: F2 `exists_prime_gt_dvd_two_pow_sub_neg_two_pow`,
F3 `exists_prime_gt_dvd_two_pow_sub_two_pow_of_even`) -/

/-- **Unconditional `PPowHypTwo` at `k = -2 ^ i`** (every `i`; in particular
`k = -1`).  From the Bang-based eventual positivity
`omegaTwo_pos_eventually_neg_two_pow` (`Phase21Base2Bang.lean:134`). -/
theorem PPowHypTwo_neg_two_pow {i : ℕ} : PPowHypTwo (-(2 : ℤ) ^ i) :=
  PPowHypTwo_of_omegaTwo_pos_eventually (omegaTwo_pos_eventually_neg_two_pow i)

/-- **Unconditional `PPowHypTwo` at `k = -1`** (`2 ^ p + 1`).
Bang at exponent `2 * (p - i)` with `i = 0`. -/
theorem PPowHypTwo_neg_one : PPowHypTwo (-1 : ℤ) := by
  have h := PPowHypTwo_neg_two_pow (i := 0)
  simpa using h

/-- **Unconditional `PPowHypTwo` at `k = -4 ^ a`** (every `a`; subsumed by
`PPowHypTwo_neg_two_pow` at `i = 2 * a`). -/
theorem PPowHypTwo_neg_four_pow {a : ℕ} : PPowHypTwo (-(4 : ℤ) ^ a) := by
  have h := PPowHypTwo_neg_two_pow (i := 2 * a)
  have h2 : -(2 : ℤ) ^ (2 * a) = -(4 : ℤ) ^ a := by
    rw [pow_mul]
    norm_num
  rwa [h2] at h

/-- **Unconditional `PPowHypTwo` at `k = 2 ^ i` for even `i`** (in particular
`k = 1` at `i = 0`).  From `omegaTwo_pos_eventually_two_pow_even`
(`Phase21Base2Bang.lean:154`): for `m` even, `2 ^ (p - m) - 1` has a primitive
prime divisor of odd exponent `p - m`, hence `≡ 1 (mod 2 * (p - m))` and
`> p`. -/
theorem PPowHypTwo_two_pow_even {i : ℕ} (hi : Even i) : PPowHypTwo ((2 : ℤ) ^ i) :=
  PPowHypTwo_of_omegaTwo_pos_eventually (omegaTwo_pos_eventually_two_pow_even hi)

/-- **Unconditional `PPowHypTwo` at `k = 1`** (`2 ^ p - 1`). -/
theorem PPowHypTwo_one : PPowHypTwo (1 : ℤ) := by
  have h := PPowHypTwo_two_pow_even (i := 0) ⟨0, rfl⟩
  simpa using h

/-- **Unconditional `PPowHypTwo` at `k = 4 ^ a`** (every `a`; subsumed by
`PPowHypTwo_two_pow_even` at `i = 2 * a`). -/
theorem PPowHypTwo_four_pow {a : ℕ} : PPowHypTwo ((4 : ℤ) ^ a) := by
  have h := PPowHypTwo_two_pow_even (i := 2 * a) ⟨a, by ring⟩
  have h2 : (2 : ℤ) ^ (2 * a) = (4 : ℤ) ^ a := by
    rw [pow_mul]
    norm_num
  rwa [h2] at h

/-- **`PPowHypTwo` at `k = 0` is vacuous**: no prime is admissible for `k = 0`
(`¬ (p : ℤ) ∣ 0` is impossible).  Recorded to show the edge is not a hidden
gap; the analytic masters assume `k ≠ 0` anyway. -/
theorem PPowHypTwo_zero : PPowHypTwo (0 : ℤ) := by
  refine ⟨0, fun p _ hpAdm => ?_⟩
  obtain ⟨-, -, hndvd, -⟩ := hpAdm
  exact absurd (dvd_zero _) hndvd

/-! ## The open family `k = 2 ^ i`, `i` odd

Bang at exponent `p - i` only gives `q ≥ p - i + 1`; exceeding `p` needs the
greatest prime factor of `2 ^ m - 1` to beat `m + i` for all large `m`
(Stewart-strength input, not in the tree).  Named as a `Prop`, never an axiom. -/

/-- **Open input at base 2:** the greatest prime factor of the Mersenne number
`2 ^ m - 1` eventually exceeds `m + i`, for every fixed `i`.  This is a
Stewart-type lower bound (`P(2 ^ m - 1) ≫` anything growing faster than `m` is
not available elementarily; Bang only gives a prime `≡ 1 (mod m)`).
Not proved in this tree. -/
def MersenneMaxPrimeFacHyp : Prop :=
  ∀ i : ℕ, ∃ B : ℕ, ∀ m : ℕ, B ≤ m → 3 ≤ m → m + i < Nat.maxPrimeFac (2 ^ m - 1)

/-- **The odd-exponent subfamily of `k = 2 ^ i`**, open. -/
def PPowHypTwoTwoPowOdd : Prop := ∀ i : ℕ, Odd i → PPowHypTwo ((2 : ℤ) ^ i)

/-- **`MersenneMaxPrimeFacHyp` proves the whole `k = 2 ^ i` family.** For
`p ≥ B + i + 3` and `m = p - i`,
`2 ^ p - 2 ^ i = 2 ^ i * (2 ^ m - 1)`, and the greatest prime factor of
`2 ^ m - 1` is a prime `> m + i = p` dividing `2 ^ p - 2 ^ i`. -/
theorem PPowHypTwo_two_pow_of_MersenneMaxPrimeFacHyp
    (h : MersenneMaxPrimeFacHyp) (i : ℕ) : PPowHypTwo ((2 : ℤ) ^ i) := by
  obtain ⟨B, hB⟩ := h i
  refine ⟨B + i + 3, fun p hp _hpAdm => ?_⟩
  have hpi : i ≤ p := by omega
  have hmB : B ≤ p - i := by omega
  have hm3 : 3 ≤ p - i := by omega
  have hmp : p - i + i = p := Nat.sub_add_cancel hpi
  have hlt : p < Nat.maxPrimeFac (2 ^ (p - i) - 1) := by
    have := hB (p - i) hmB hm3
    omega
  have h1lt : 1 < 2 ^ (p - i) - 1 := by
    have h8 : 8 ≤ 2 ^ (p - i) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (p - i) := Nat.pow_le_pow_right (by norm_num) hm3
    omega
  have hqprime : (Nat.maxPrimeFac (2 ^ (p - i) - 1)).Prime :=
    Nat.prime_maxPrimeFac_of_one_lt h1lt
  have hdvd_nat : Nat.maxPrimeFac (2 ^ (p - i) - 1) ∣ 2 ^ (p - i) - 1 :=
    Nat.maxPrimeFac_dvd
  have hdvd : (Nat.maxPrimeFac (2 ^ (p - i) - 1) : ℤ) ∣
      (2 : ℤ) ^ (p - i) - 1 := by
    have hcast : ((2 ^ (p - i) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (p - i) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow)]
      push_cast
      ring
    exact hcast ▸ Int.natCast_dvd_natCast.mpr hdvd_nat
  refine ⟨Nat.maxPrimeFac (2 ^ (p - i) - 1), hqprime, hlt, ?_⟩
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

/-- **The Mersenne barrier proves the open odd subfamily.** -/
theorem PPowHypTwoTwoPowOdd_of_MersenneMaxPrimeFacHyp (h : MersenneMaxPrimeFacHyp) :
    PPowHypTwoTwoPowOdd :=
  fun i _ => PPowHypTwo_two_pow_of_MersenneMaxPrimeFacHyp h i

end ProofGen.Erdos479

