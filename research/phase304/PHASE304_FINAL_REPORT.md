# Phase 304 Final Report

**Module:** [`Phase304MkM4Split.lean`](../../ProofGen/Erdos479/Phase304MkM4Split.lean)
**Plan:** M4/Mk structure audit Move 1-2.

## What was done

```lean
theorem splitPrimesLe_Mk_four_eq_M4 {ℓ : ℕ} (hℓ : ℓ.Prime) (X : ℕ) :
    splitPrimesLe (Mk ℓ (4 : ℤ)) X \ (E4' ℓ 4 ∪ Ek' ℓ 4) =
      splitPrimesLe (M4 ℓ 4) X \ (E4' ℓ 4 ∪ Ek' ℓ 4)

theorem mem_splitPrimesLe_Mk_iff_ratio_of_mem_M4 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {X p : ℕ} (hpE4 : p ∉ E4' ℓ k) (hpEk : p ∉ Ek' ℓ k)
    (hp4 : p ∈ splitPrimesLe (M4 ℓ k) X) :
    p ∈ splitPrimesLe (Mk ℓ k) X ↔
      ((k : ZMod p) * (4 : ZMod p)⁻¹) ^ ((p - 1) / (2 * ℓ)) = 1
```

Outside the exception sets the two split criteria differ only in the Kummer factor
(`4^e = 1` vs `k^e = 1`), so at `k = 4` the sets agree, and in general `Mk`
splitting is the extra ratio condition.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate (with Phases 305-306): `lake build` exit 0, 19348 jobs, zero `sorry` warnings.
- Axiom audit: 27798 declarations, 0 non-standard; both theorems standard axioms only.

## Remaining obligations

Interface lemmas only. No M4/Mk inclusion or equality in general, no infinitude.
Erdős 479 remains OPEN.
