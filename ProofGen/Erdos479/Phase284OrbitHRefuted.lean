module

public import ProofGen.Erdos479.Phase267UniformSplit
public import ProofGen.Erdos479.Phase250Orbit1D

/-!
# Erdős Problem 479: Phase 284 — the H-centred orbit remainder is refuted at `k = 2^a`

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

## Scope

`OrbitHRemainderTwo k` (`Phase267UniformSplit.lean:103`) is the wall left by the
three-species decomposition of the base-2 uniform split remainder: it asks for
`C, X₀` with

  `Σ_ℓ∈levelRangeTwo X orbitWeighted2D X ℓ k ≤ C·X·√X/(log X)^5` for all `X ≥ X₀`.

At `k = 2^a` this is false.  The `ℓ = 3` orbit summand is already
`Ω(X²/log²X)` (`Phase250Orbit1D.lean`, §4, via the `(1,1)` class), while the
assumed bound is `O(X^{3/2}/(log X)^5)`, which is smaller on that scale; every
summand of the level sum is nonnegative, so the sum inherits the lower bound.
`Phase250Orbit1D.not_eventually_sum_levelRangeTwo_orbitWeighted2D_two_pow_le`
records exactly the summed refutation against the `X^{3/2}` form of the bound,
and `X·√X = X^{3/2}` for `X > 0` (`rpow_three_halves`) converts it to the
`X·√X` form used in `OrbitHRemainderTwo`.

Main result: `not_orbitHRemainderTwo_two_pow`.

Erdős 479 remains **OPEN**: this refutes one named route, it proves no
infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **`OrbitHRemainderTwo` is false at `k = 2^a`.**  The summed `ℓ²`-centre
orbit aggregate is not eventually `O(X·√X/(log X)^5)`: the `ℓ = 3` term alone
is `Ω(X²/log²X)` (Phase 250, §4), and all level summands are nonnegative. -/
theorem not_orbitHRemainderTwo_two_pow (a : ℕ) :
    ¬ OrbitHRemainderTwo ((2 : ℤ) ^ a) := by
  -- Unfold the existential bound `C·X·√X/(log X)^5 ≤ ...`.
  rintro ⟨C, _hC, X₀, hX⟩
  -- The Phase 250 refutation rules out the same bound with `X^{3/2}` in place
  -- of `X·√X`.
  apply not_eventually_sum_levelRangeTwo_orbitWeighted2D_two_pow_le a C
  -- Restrict to `X ≥ max X₀ 1`: `X ≥ X₀` feeds the assumed bound, `X ≥ 1`
  -- makes `X` positive so that `X^{3/2} = X·√X`.
  refine ⟨max X₀ 1, fun X hX' => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX'
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX'
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have hXposNat : (0 : ℕ) < X := by omega
    exact_mod_cast hXposNat
  have hbound := hX X hX0
  -- Convert the goal's `X^{3/2}` into `X·√X`.
  rw [rpow_three_halves hXpos]
  -- `C·X·√X` and `C·(X·√X)` agree by associativity.
  simpa only [mul_assoc] using hbound

end ProofGen.Erdos479
