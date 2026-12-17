module

public import ProofGen.Erdos479.Phase139AbcBypass
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Erdős Problem 479: Phase 142 — Odd-`a` Bang extension for base `4`

Phase 139 proved Bang's theorem for base `4`
(`exists_prime_dvd_cycloFourNatAbs_not_dvd`) and deduced the eventual
`omegaFour` positivity for **even** `a` in `k = (4 : ℤ) ^ a`.  For odd `a`
Phase 139 declined to conclude, because the primitive divisor might be in
the `t = 1` case `q = p - a + 1` (for `a = 1` this is `q = p` itself).

## The `t = 1` exclusion by squareness (no size/LTE argument needed)

The size/LTE route contemplated bounding `v_{n+1}(Φ_n(4))`.  That bound is
in fact `0`, for a reason orthogonal to size: **`4` is a square modulo an
odd prime `q`**, namely `4 = 2 ^ 2`, so by Fermat
`(4 : ZMod q) ^ ((q - 1) / 2) = (2 : ZMod q) ^ (q - 1) = 1`, i.e.
`orderOf (4 : ZMod q) ∣ (q - 1) / 2`
(`dvd_half_sub_one_of_orderOf_four_eq` below).  Hence a primitive prime
divisor `q ∤ n` of `Φ_n(4)` (order `n`) satisfies `n ∣ (q - 1) / 2`, so
`q ≥ 2 * n + 1` (`two_mul_add_one_le_of_orderOf_four_eq`) — in particular
`q ≠ n + 1` for `n ≥ 2` (`ne_add_one_of_orderOf_four_eq_of_two_le`), and
`n + 1 ∤ Φ_n(4)` whenever `n + 1` is prime
(`not_dvd_cycloFourNatAbs_add_one_of_prime`, the exact valuation bound:
`v_{n+1}(Φ_n(4)) = 0`).  No LTE estimate on a putative `t = 1` prime is
needed, because such a prime cannot divide `Φ_n(4)` at all: a square in
`ZMod q` cannot have order `q - 1`.

Consequently **tier (A) is achieved for odd `a`**, unconditionally:
`omegaFour_pos_eventually_four_pow_of_odd`.  The proof in fact never uses
the parity of `a` beyond `n = p - a ≥ 2`, so the universal form
`omegaFour_pos_eventually_four_pow` (all `a`) is proved alongside, and the
odd statement is the requested specialisation.

Computational evidence (labelled evidence, not proof; Python mirror):
no even `n < 500` has `n + 1` prime with `orderOf (4 : ZMod (n+1)) = n`,
and for `a ∈ {1, 3, 5, 7}` every admissible `p < 80` has a prime divisor
`> p` of `4 ^ (p - a) - 1` except small `p` below the eventual bound
(`a = 3, p = 5`; `a = 5, p = 7`; `a = 7, p = 13`).

## Mathlib search (performed before proving)

- `pow_card_sub_one_eq_one`: `ZMod.pow_card_sub_one_eq_one`
  (`Mathlib/FieldTheory/Finite/Basic.lean`, Fermat's little theorem:
  `a ^ (p - 1) = 1` for `a ≠ 0` in `ZMod p`).
- `orderOf_dvd_iff_pow_eq_one` / `orderOf_dvd_of_pow_eq_one`
  (`Mathlib/GroupTheory/OrderOfElement.lean`).
- `(2 : ZMod q) ≠ 0` for odd prime `q` via `ZMod.natCast_eq_zero_iff`,
  the pattern already used in `WeakenedReductions.lean`.
- Phase 139 reuse: `exists_primitive_prime_dvd_four_pow_sub_one`,
  `omegaFour_pos_four_pow_of_primitive_ne`,
  `orderOf_four_eq_of_prime_dvd_of_not_dvd`.

## Standing caveat

`k = 4 ^ a` lies in the known `2^i` family regardless of the parity of
`a`; this file is Bang infrastructure completeness (closing the odd-`a`
case left open in Phase 139), **not** new coverage of the Erdős 479
problem.  The divergence transfer still assumes divergence of
`sumInvTotientFour`, exactly as in Phase 139.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **Squareness halves the exponent.** For an odd prime `q` and
`orderOf (4 : ZMod q) = n`, one has `n ∣ (q - 1) / 2`.

Proof: `4 = 2 ^ 2` in `ZMod q`, so
`(4 : ZMod q) ^ ((q - 1) / 2) = (2 : ZMod q) ^ (q - 1) = 1` by Fermat
(`ZMod.pow_card_sub_one_eq_one`, using `(2 : ZMod q) ≠ 0`), and
`orderOf_dvd_iff_pow_eq_one` converts this into the divisibility. -/
theorem dvd_half_sub_one_of_orderOf_four_eq {q n : ℕ} (hq : q.Prime)
    (hqne2 : q ≠ 2) (hord : orderOf (4 : ZMod q) = n) :
    n ∣ (q - 1) / 2 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hqne2
  have h2ne : (2 : ZMod q) ≠ 0 := fun h => hqne2 (by
    have hdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd2)
  have hfermat : (2 : ZMod q) ^ (q - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one h2ne
  have hpow : (4 : ZMod q) ^ k = 1 := by
    have h4eq : (4 : ZMod q) = (2 : ZMod q) ^ 2 := by ring
    have h2k : 2 * k = q - 1 := by omega
    rw [h4eq, ← pow_mul, h2k]
    exact hfermat
  have hdvd : orderOf (4 : ZMod q) ∣ k :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow
  rw [hord] at hdvd
  have hk2 : k = (q - 1) / 2 := by omega
  rwa [hk2] at hdvd

/-- **Strong primitive size bound.** For an odd prime `q` with
`orderOf (4 : ZMod q) = n`, one has `2 * n + 1 ≤ q`.
This strengthens Phase 139's `dvd_sub_one_of_orderOf_four_eq`
(`n ∣ q - 1`) to `n ∣ (q - 1) / 2`, using that `4` is a square mod `q`. -/
theorem two_mul_add_one_le_of_orderOf_four_eq {q n : ℕ} (hq : q.Prime)
    (hqne2 : q ≠ 2) (hord : orderOf (4 : ZMod q) = n) :
    2 * n + 1 ≤ q := by
  have hqodd : Odd q := hq.odd_of_ne_two hqne2
  have hqmod : q % 2 = 1 := Nat.odd_iff.mp hqodd
  have hqge3 : 3 ≤ q := by
    have h2le := hq.two_le
    omega
  obtain ⟨t, ht⟩ := dvd_half_sub_one_of_orderOf_four_eq hq hqne2 hord
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0, mul_zero] at ht
      omega
    · exact htpos
  have hle : n ≤ (q - 1) / 2 := by
    rw [ht]
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * t := Nat.mul_le_mul_left n htpos
  omega

/-- **The `t = 1` case never occurs for `n ≥ 2`.** If `q` is prime,
`2 ≤ n` and `orderOf (4 : ZMod q) = n`, then `q ≠ n + 1`: otherwise `q ≥ 3`
is odd and the square bound gives `2 * n + 1 ≤ q = n + 1`, absurd. -/
theorem ne_add_one_of_orderOf_four_eq_of_two_le {q n : ℕ} (hq : q.Prime)
    (hn2 : 2 ≤ n) (hord : orderOf (4 : ZMod q) = n) :
    q ≠ n + 1 := by
  intro hqeq
  have hqne2 : q ≠ 2 := by omega
  have hge := two_mul_add_one_le_of_orderOf_four_eq hq hqne2 hord
  omega

/-- **Exact valuation bound at `n + 1`.** If `n ≥ 2` and `n + 1` is prime,
then `n + 1 ∤ |Φ_n(4)|`, i.e. `v_{n+1}(Φ_n(4)) = 0`.  This is the bound
the size/LTE route needed; squareness gives it for free, since a divisor
of `Φ_n(4)` at a prime `∤ n` would be primitive
(Phase 139 `orderOf_four_eq_of_prime_dvd_of_not_dvd`), and primitive
divisors are `≥ 2 * n + 1`. -/
theorem not_dvd_cycloFourNatAbs_add_one_of_prime {n : ℕ} (hn2 : 2 ≤ n)
    (hqprime : (n + 1).Prime) :
    ¬ (n + 1) ∣ cycloFourNatAbs n := by
  intro hdvd
  have hn : 0 < n := by omega
  have hndvd : ¬ (n + 1) ∣ n := fun h => by
    have hle := Nat.le_of_dvd hn h
    omega
  have hord := orderOf_four_eq_of_prime_dvd_of_not_dvd hn hqprime hdvd hndvd
  exact ne_add_one_of_orderOf_four_eq_of_two_le hqprime hn2 hord rfl

/-- **Per-`p` reduction via squareness.** For admissible `p` with
`a < p`, `2 * a ≤ p` and `2 ≤ p - a`, the Phase 139 Bang primitive
divisor `q` of `Φ_{p-a}(4)` satisfies `q ≠ p - a + 1` by squareness
(`ne_add_one_of_orderOf_four_eq_of_two_le`), hence `q > p` by Phase 139's
`tier-C reduction` and `0 < omegaFour ((4 : ℤ) ^ a) p`. -/
theorem omegaFour_pos_four_pow_of_primitive_square {a p : ℕ}
    (hp : p ∈ admissibleFourPrimes ((4 : ℤ) ^ a)) (hap : a < p)
    (h2a : 2 * a ≤ p) (hn2 : 2 ≤ p - a) :
    0 < omegaFour ((4 : ℤ) ^ a) p := by
  have hn : 0 < p - a := Nat.sub_pos_of_lt hap
  obtain ⟨q, hqprime, hord, -⟩ :=
    exists_primitive_prime_dvd_four_pow_sub_one hn
  have hne : q ≠ p - a + 1 :=
    ne_add_one_of_orderOf_four_eq_of_two_le hqprime hn2 hord
  exact omegaFour_pos_four_pow_of_primitive_ne hp hap h2a hqprime hord hne

/-- **Tier A for odd exponents (Phase 142 headline).** Let `a` be odd.
Then eventually (for all sufficiently large admissible `p`),
`0 < omegaFour ((4 : ℤ) ^ a) p` — **unconditionally**, with no
`AbcPow10` hypothesis.  Here `n = p - a` is even and `≥ 2`; the `t = 1`
primitive case `q = n + 1` is excluded because `4 = 2 ^ 2` is a square
modulo `q`, so a primitive divisor has `q ≥ 2 * n + 1 > p` once
`2 * a ≤ p`.  (Phase 139 left this case open; the obstruction is
squareness, not size.) -/
theorem omegaFour_pos_eventually_four_pow_of_odd {a : ℕ} (ha : Odd a) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      p ∈ admissibleFourPrimes ((4 : ℤ) ^ a) →
      0 < omegaFour ((4 : ℤ) ^ a) p := by
  refine ⟨3 * a + 2, fun p hpge hpAdm => ?_⟩
  have hpAdm0 := hpAdm
  obtain ⟨hpPrime, hp2, -, -⟩ := hpAdm
  have hap : a < p := by omega
  have h2a : 2 * a ≤ p := by omega
  have hn : 0 < p - a := Nat.sub_pos_of_lt hap
  have hpOdd : Odd p := hpPrime.odd_of_ne_two (by omega)
  have hpmod : p % 2 = 1 := Nat.odd_iff.mp hpOdd
  have hamod : a % 2 = 1 := Nat.odd_iff.mp ha
  have hnEven : Even (p - a) := Nat.even_iff.mpr (by omega)
  have hn2 : 2 ≤ p - a := by
    obtain ⟨k, hk⟩ := hnEven
    omega
  exact omegaFour_pos_four_pow_of_primitive_square hpAdm0 hap h2a hn2

/-- **Universal form.** The squareness argument does not use the parity
of `a` at all: for every `a`,
`omegaFour ((4 : ℤ) ^ a) p > 0` eventually over admissible `p`,
unconditionally.  (This subsumes both Phase 139's even case and the odd
case above; it is proved from `n = p - a ≥ 2` alone.) -/
theorem omegaFour_pos_eventually_four_pow {a : ℕ} :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      p ∈ admissibleFourPrimes ((4 : ℤ) ^ a) →
      0 < omegaFour ((4 : ℤ) ^ a) p := by
  refine ⟨3 * a + 2, fun p hpge hpAdm => ?_⟩
  have hpAdm0 := hpAdm
  obtain ⟨-, hp2, -, -⟩ := hpAdm
  have hap : a < p := by omega
  have h2a : 2 * a ≤ p := by omega
  have hn2 : 2 ≤ p - a := by omega
  exact omegaFour_pos_four_pow_of_primitive_square hpAdm0 hap h2a hn2

/-- Tier A for the concrete family member `k = 4 ^ 1 = 4`. -/
theorem omegaFour_pos_eventually_four :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      p ∈ admissibleFourPrimes ((4 : ℤ) ^ 1) →
      0 < omegaFour ((4 : ℤ) ^ 1) p :=
  omegaFour_pos_eventually_four_pow_of_odd (a := 1) odd_one

/-- **Divergence transfer for odd exponents.** The `omegaFour` clause of
the Phase-20 divergence route is now unconditional for `k = 4 ^ a` with
`a` odd: if moreover `sumInvTotientFour k` diverges (a separate
hypothesis, **not** proved here), then `mainFour k` diverges.  This
replaces the `AbcPow10` input (`omegaFour_pos_eventually_of_abcPow10`)
for this family; the remaining clauses of `HDPrimeHalf` (error bound)
are untouched. -/
theorem tendsto_mainFour_four_pow_odd_of_tendsto_sumInvTotient {a : ℕ}
    (ha : Odd a)
    (hS : Filter.Tendsto (sumInvTotientFour ((4 : ℤ) ^ a)) Filter.atTop
      Filter.atTop) :
    Filter.Tendsto (mainFour ((4 : ℤ) ^ a)) Filter.atTop Filter.atTop := by
  obtain ⟨P₀, hP₀⟩ := omegaFour_pos_eventually_four_pow_of_odd ha
  exact tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient
    (B₀ := P₀) (fun p hp hpAdm => hP₀ p hp.le hpAdm) hS

end ProofGen.Erdos479
