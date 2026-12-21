# Project A109905 Wave 6 Agent 5
## Lean 4 Code Blueprints (Mathlib v4.36.0, no `sorry`, no `native_decide`)

Scope: A109905 only. No Lean toolchain was available in this session (no tools were called), so nothing below is machine-verified. This is a blueprint: final sign-off still requires `lake build`, the axiom audit, and a marker scan.

### 1. `linear_form_elim`

```lean
import Mathlib.Tactic.Ring

theorem linear_form_elim (k₁ k₂ n : ℤ) :
    k₁ * (k₂ * (n - k₂) + 1) =
      k₂ * (k₁ * (n - k₁) + 1) + (k₁ - k₂) * (1 + k₁ * k₂) := by
  ring
```

Both sides expand to `k₁*k₂*n - k₁*k₂^2 + k₁`. `ring` is kernel-checked over `ℤ`, with no `native_decide`.

### 2. `gcd_linear_form_elim`

```lean
import Mathlib.Data.Int.GCD

theorem gcd_linear_form_elim (k₁ k₂ : ℕ) :
    Nat.gcd k₂ (Int.natAbs ((k₁ - k₂ : ℤ) * (1 + (k₁ : ℤ) * (k₂ : ℤ)))) =
      Nat.gcd k₁ k₂ := by
  have h1 :
      Nat.gcd k₂ (Int.natAbs ((k₁ - k₂ : ℤ) * (1 + (k₁ : ℤ) * (k₂ : ℤ)))) =
        Int.gcd (k₂ : ℤ) ((k₁ - k₂ : ℤ) * (1 + (k₁ : ℤ) * (k₂ : ℤ))) := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_ofNat]
  have h2 : Nat.gcd k₁ k₂ = Int.gcd (k₁ : ℤ) (k₂ : ℤ) := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_ofNat, Int.natAbs_ofNat]
  have hX :
      ((k₁ - k₂ : ℤ) * (1 + (k₁ : ℤ) * (k₂ : ℤ))) =
        (k₁ : ℤ) + (k₂ : ℤ) * ((k₁ : ℤ) ^ 2 - 1 - (k₁ : ℤ) * (k₂ : ℤ)) := by
    ring
  rw [h1, h2, hX, Int.gcd_add_mul_right_right, Int.gcd_comm]
```

Mathematics: modulo `k₂`, `(k₁-k₂)*(1+k₁k₂) ≡ k₁*1 = k₁`, so the gcd is `gcd(k₂,k₁) = gcd(k₁,k₂)`. Confirm the exact Mathlib names `Int.gcd_eq_natAbs` and `Int.gcd_add_mul_right_right` with `#check` before building; if the latter is absent, the local replacement is `Int.gcd_add_mul_right_left` after `Int.gcd_comm`, or a short `dvd_antisymm` proof.

### 3. `dvd_P_iff_not_survivor_of_prime_dvd`

Exact target: for prime `p`, `p ∣ n`, `k ≤ n`,

`p ∤ P n k ↔ (if p = 2 then Even k else k % p ≠ 1 ∧ k % p ≠ p - 1)`.

`P` and the survivor predicate are project-local A109905 definitions, not in this session's context. Inventing definitions would risk changing the statement, so no code block is emitted here. Proof plan: unfold `P` as its product, use `Finset.prod_eq_zero_iff`/`dvd_prod`, and reduce each factor modulo `p` using `p ∣ n`; the only zero residues occur at `k ≡ ±1 (mod p)`, with the `p = 2` case collapsing to `Even k`.

### 4. `surv_half_card_eq`

Target for odd `n = 2m+1`: `2 * |S(n)| + 1 = surv_mod_n`. Again `S` and `surv_mod_n` are project-local. Proof plan: the involution `k ↦ n - k` is fixed-point-free on nonzero survivor residues (odd `n` has no `k = n/2`), and `0` is the unique fixed residue; counting orbits gives the displayed identity. This needs the project's `Finset` definitions to become Lean.

### 5. `totient_primorial_mul_split`

```lean
import Mathlib.NumberTheory.ArithmeticFunction

theorem totient_primorial_mul_split (Q m : ℕ) (h : Nat.Coprime Q m) :
    (Q * m).totient = Q.totient * m.totient :=
  Nat.totient_mul h
```

This is exactly multiplicativity of Euler's totient on coprime arguments; no truncated division appears.

### Summary
- Items 1, 2, 5 are self-contained Mathlib blueprints; item 1 is immediate by `ring`, item 5 by `Nat.totient_mul`.
- Items 3 and 4 are stated exactly but cannot be honestly completed without the project definitions of `P`, survivor, and `surv_mod_n`; their proof plans are recorded above.
- Nothing was built or axiom-audited in this session: treat all code as unverified until `lake build` passes.