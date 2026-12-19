module

public import ProofGen.Erdos479.Phase33Adjoin
public import ProofGen.Erdos479.LocalObstructions
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Erdős Problem 479: Phase 321 --- Adjoin bridge to the closing reduction

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Bridges the named adjoin route to the inline `H_adjoin` hypothesis of the
closing reduction, and records one verified sub-instance.

- `H_adjoin_of_AdjoinableHyp`: `AdjoinableHyp k` implies the inline `H_adjoin`
  shape `∀ n ∈ A k, ∃ Q, 1 < Q ∧ Nat.Coprime n Q ∧ k ^ Q ≡ k [ZMOD n] ∧
  (Q : ℤ) ∣ 2 ^ (n * Q) - k` used in `erdos_479_reduced_to_remaining`
  (`ClosingReductions.lean`).
- `H_adjoin_three_at_one`: the `n = 1` instance for `k = 3`, using the verified
  witness `4700063497 ∈ A 3`.

The bridge is only as good as `AdjoinableHyp`, which is **open**. The `n = 1`
instance is trivial (the modulus is `1`) and proves no infinitude.
Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- The named adjoinability hypothesis implies the inline `H_adjoin` shape of
the closing reduction: a nontrivial coprime multiplier `Q` satisfying
`k ^ Q ≡ k (mod n)` and `Q ∣ 2 ^ (n * Q) - k`. -/
theorem H_adjoin_of_AdjoinableHyp {k : ℤ} (h : AdjoinableHyp k) :
    ∀ n ∈ A k, ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime n Q ∧
      k ^ Q ≡ k [ZMOD (n : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k := by
  intro n hn
  have hnpos : 0 < n := hn.1
  have hn1 : 1 ≤ n := by omega
  obtain ⟨p, hp, hpndvd, hpdvd, hkpow⟩ := h n hn hn1
  refine ⟨p, hp.one_lt, (hp.coprime_iff_not_dvd.mpr hpndvd).symm, hkpow, ?_⟩
  -- From `p ∣ 2 ^ n - k` we get `2 ^ n ≡ k (mod p)`, hence
  -- `2 ^ (n * p) ≡ k ^ p ≡ k (mod p)` by Fermat's little theorem.
  have h2n : (2 : ZMod p) ^ n = (k : ZMod p) := by
    have h0 : (((2 : ℤ) ^ n - k : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ n - k) p).mpr hpdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hfermat : (k : ZMod p) ^ p = (k : ZMod p) := @ZMod.pow_card p ⟨hp⟩ (k : ZMod p)
  have h2np : (2 : ZMod p) ^ (n * p) = (k : ZMod p) := by
    rw [pow_mul, h2n, hfermat]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h2np, sub_self]

/-- The verified `n = 1` instance of `H_adjoin` for `k = 3`, via the witness
`4700063497 ∈ A 3`. The modulus is `1`, so this is a trivial instance and proves
no infinitude. -/
theorem H_adjoin_three_at_one :
    ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime 1 Q ∧
      (3 : ℤ) ^ Q ≡ 3 [ZMOD ((1 : ℕ) : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (1 * Q) - 3 :=
  ⟨4700063497, by norm_num, (Nat.coprime_one_left_iff 4700063497).mpr trivial,
    Int.modEq_one, by
      have h : (4700063497 : ℤ) ∣ (2 : ℤ) ^ 4700063497 - 3 :=
        witness_4700063497_mem_A_three.2
      have hcast : ((4700063497 : ℕ) : ℤ) = (4700063497 : ℤ) := by simp
      rw [one_mul, hcast]
      exact h⟩

end ProofGen.Erdos479
