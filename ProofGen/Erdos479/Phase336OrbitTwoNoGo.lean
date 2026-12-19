module

public import ProofGen.Erdos479.Phase284OrbitHRefuted

/-!
# Erdős Problem 479: Phase 336 — the base-2 weighted orbit route is dead at `k = 2^a`

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

## Scope

`OrbitTwoLogFiveWeighted k` (`Phase255FullKummerTwo.lean:58`) is the weighted
base-2 orbit hypothesis: for some `C, X₀`,

  `Σ_ℓ∈levelRangeTwo X ℓ · orbitWeighted2D X ℓ k ≤ C·X·√X/(log X)^5` for all `X ≥ X₀`.

It is the in-tree form of the memo's `OrbitTwoLogFive` (the `ℓ²`-centre orbit
aggregate over `μ_ℓ × μ_ℓ`).  Phase 267 showed that it implies the H-centred
orbit remainder `OrbitHRemainderTwo k`
(`orbitHRemainderTwo_of_orbitTwoLogFiveWeighted267`), and Phase 284 refuted
that remainder at every `k = 2^a` (`not_orbitHRemainderTwo_two_pow`).

This file records the composite no-go:

  `¬ OrbitTwoLogFiveWeighted (2^a)` for every `a : ℕ`.

The exponent range needs no restriction: at `a = 0` the point is `k = 1`,
and both cited results hold for all `k` (Phase 284 quantifies over `a : ℕ`,
Phase 267 over every `k : ℤ`).

## What this does and does not say

This records a **dead route**, not a theorem about the problem: it says
nothing about the `a = 4` wall `OrbitFourLogFive237`
(`Phase237OrbitWithin.lean:488`, which is *not* refuted here), and it gives no
infinitude statement for `A(k) = {n ≥ 1 : n ∣ 2^n − k}`.

Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **The weighted base-2 orbit hypothesis is false at `k = 2^a`.**  It implies
`OrbitHRemainderTwo k` (Phase 267), which is refuted at powers of two
(Phase 284). -/
theorem not_orbitTwoLogFiveWeighted_two_pow (a : ℕ) :
    ¬ OrbitTwoLogFiveWeighted ((2 : ℤ) ^ a) := by
  intro h
  exact not_orbitHRemainderTwo_two_pow a (orbitHRemainderTwo_of_orbitTwoLogFiveWeighted267 h)

end ProofGen.Erdos479
