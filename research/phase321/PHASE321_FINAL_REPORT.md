# Phase 321 Final Report

**Module:** [`Phase321AdjoinBridge.lean`](../../ProofGen/Erdos479/Phase321AdjoinBridge.lean)
**Plan:** `H_adjoin` scout Move 1 (named-route bridge) + the verified `n = 1` sub-instance.

## What was done

```lean
theorem H_adjoin_of_AdjoinableHyp {k : ℤ} (h : AdjoinableHyp k) :
    ∀ n ∈ A k, ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime n Q ∧
      k ^ Q ≡ k [ZMOD (n : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k

theorem H_adjoin_three_at_one :
    ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime 1 Q ∧
      (3 : ℤ) ^ Q ≡ 3 [ZMOD ((1 : ℕ) : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (1 * Q) - 3
```

The bridge turns a prime witness `p` from `AdjoinableHyp k`
(`Phase33Adjoin.lean:39`) into the `Q = p` witness of the inline `H_adjoin k` of
`ClosingReductions.lean:142`, using `(2 : ZMod p)^n = k` and `ZMod.pow_card`.
The `n = 1` instance uses the proved witness `4700063497 ∈ A 3`
(`LocalObstructions.lean:95`).

## Source corrections

- `Nat.coprime_one_left` does not exist in the vendored Mathlib; used
  `(Nat.coprime_one_left_iff _).mpr trivial`.
- `@ZMod.pow_card p ⟨hp⟩` is passed explicitly to avoid a `haveI` linter warning.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate: `lake build` exit 0, 19378 jobs, zero `sorry` warnings.
- Axiom audit: 27838 declarations, 0 non-standard; both theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

The bridge is only as strong as `AdjoinableHyp k`, which is OPEN; the `n = 1`
instance (modulus 1) gives no infinitude.  `H_adjoin k` remains unproved for every
remaining `k`.  Erdős 479 remains OPEN.
