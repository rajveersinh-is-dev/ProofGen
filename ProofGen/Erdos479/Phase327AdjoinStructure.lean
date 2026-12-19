module

public import ProofGen.Erdos479.Phase33Adjoin
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Ring.Divisibility.Basic

/-!
# Erdős Problem 479: Phase 327 --- Structural facts about `AdjoinableAboveHyp`

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Purely structural lemmas about the eventual adjoinability hypothesis
`AdjoinableAboveHyp k B` (`Phase33Adjoin.lean`):

- `AdjoinableAboveHyp.mono`: the hypothesis is monotone in the bound `B`
  (a larger bound is a weaker requirement).
- `AdjoinableAboveHyp.of_adjoinableHyp`: the global form implies the
  eventual form for every bound `B` (membership in `A k` already gives
  `1 ≤ n`).
- `not_adjoinableAbove_three_one`: `AdjoinableAboveHyp 3 1` fails at
  `n = 1`, where `2 ^ 1 - 3 = -1` has no prime divisor.
- `not_adjoinableAbove_six_two`: `AdjoinableAboveHyp 6 2` fails at
  `n = 2`, where `2 ^ 2 - 6 = -2` has only the prime factor `2`, which is
  excluded by the `¬ p ∣ n` conjunct.

These are bookkeeping facts only: `AdjoinableAboveHyp` remains **open**
for every useful bound `B`, and nothing here proves infinitude of any
`solutionSet k`. Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **Monotonicity in the bound.** `AdjoinableAboveHyp k B` only asks for
adjoining primes above the threshold `B`; raising the threshold to `B' ≥ B`
weakens the requirement. -/
theorem AdjoinableAboveHyp.mono {k : ℤ} {B B' : ℕ} (hBB : B ≤ B')
    (h : AdjoinableAboveHyp k B) : AdjoinableAboveHyp k B' := by
  intro n hn hnB'
  exact h n hn (le_trans hBB hnB')

/-- **Global form implies eventual form.** `AdjoinableHyp k` requires
`1 ≤ n`; for `n ∈ A k` this follows from `0 < n`, so the global form
implies `AdjoinableAboveHyp k B` for every bound `B`. -/
theorem AdjoinableAboveHyp.of_adjoinableHyp {k : ℤ} {B : ℕ}
    (h : AdjoinableHyp k) : AdjoinableAboveHyp k B := by
  intro n hn _
  exact h n hn (by have := hn.1; omega)

/-- **`AdjoinableAboveHyp 3 1` is false.** At `n = 1 ∈ A 3` the difference
`2 ^ 1 - 3 = -1` has no prime divisor, so no adjoining prime exists. -/
theorem not_adjoinableAbove_three_one : ¬ AdjoinableAboveHyp (3 : ℤ) 1 := by
  intro h
  have h1 : (1 : ℕ) ∈ A 3 := by
    refine ⟨by norm_num, ?_⟩
    norm_num
  obtain ⟨p, hp, -, hpdvd, -⟩ := h 1 h1 (le_refl 1)
  -- `2 ^ 1 - 3 = -1`, so `(p : ℤ) ∣ -1`, hence `(p : ℤ) ∣ 1` and `p ∣ 1`.
  have hpow : (2 : ℤ) ^ 1 - 3 = (-1 : ℤ) := by norm_num
  rw [hpow] at hpdvd
  have hpdvd1 : (p : ℤ) ∣ (1 : ℤ) := (dvd_neg).mp hpdvd
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hpdvd1)

/-- **`AdjoinableAboveHyp 6 2` is false.** At `n = 2 ∈ A 6` the difference
`2 ^ 2 - 6 = -2` is divisible only by the prime `2`, but the `¬ p ∣ n`
conjunct excludes `p = 2` when `n = 2`. -/
theorem not_adjoinableAbove_six_two : ¬ AdjoinableAboveHyp (6 : ℤ) 2 := by
  intro h
  have h2 : (2 : ℕ) ∈ A 6 := by
    refine ⟨by norm_num, ?_⟩
    norm_num
  obtain ⟨p, hp, hpndvd, hpdvd, -⟩ := h 2 h2 (le_refl 2)
  -- `2 ^ 2 - 6 = -2`, so `(p : ℤ) ∣ -2`, hence `(p : ℤ) ∣ 2` and `p ∣ 2`.
  have hpow : (2 : ℤ) ^ 2 - 6 = (-2 : ℤ) := by norm_num
  rw [hpow] at hpdvd
  have hpdvd2 : (p : ℤ) ∣ (2 : ℤ) := (dvd_neg).mp hpdvd
  have hp2 : p ∣ 2 := Int.natCast_dvd_natCast.mp hpdvd2
  -- The only prime divisor of `2` is `2` itself.
  have hp_eq : p = 2 := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hp2
  rw [hp_eq] at hpndvd
  exact hpndvd (dvd_refl 2)

end ProofGen.Erdos479
