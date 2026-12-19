module

public import ProofGen.Erdos479.Phase20AbcBridge
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Erdős Problem 479: Phase 322 — explicit abc interface

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module pins the exact interface between an *explicit* abc inequality and the
in-tree `AbcConjecture` (Phase 20). Given the hypothesis

  `∀ n ≥ 1, ∀ coprime a b > 0 with a + b = c,
     c ≤ 2 ^ (2 ^ (2 ^ (12 n + 90))) · rad(a·b·c) ^ (1 + 1/(n+1))`,

we derive `AbcConjecture`: for any `ε > 0`, choose `n ≥ 1` with
`1/(n+1) ≤ ε`. The constant is `C = 2 ^ (2 ^ (2 ^ (12 n + 90)))` and the
exponent satisfies `1 + 1/(n+1) ≤ 1 + ε`; monotonicity of `rpow` in the
exponent (valid because `rad(a·b·c) ≥ 1`) upgrades the bound. As a corollary,
`AbcPow10` (Phase 19) follows through `abcConjecture_imp_abcPow10`.

**This is an interface only.** The explicit inequality is an *unverified external
claim* supplied as a hypothesis; nothing here proves abc. Nothing here proves
infinitude of anything. Erdős 479 remains OPEN.

## Note on the constant

The literal tower `2 ^ (2 ^ (2 ^ (12 n + 90)))` is packaged as the definition
`abcConst n` so that elaboration does not repeatedly unfold the huge exponent
during proof-term unification. Unfolding `abcConst` gives exactly the tower
`2 ^ (2 ^ (2 ^ (12 n + 90)))` as a real number, so the mathematical content is
unchanged.
-/

@[expose] public section

namespace ProofGen.Erdos479

open UniqueFactorizationMonoid

/-- The explicit abc constant `2 ^ (2 ^ (2 ^ (12 n + 90)))`, as a real number.
Packaged as a definition so that the huge exponent is not unfolded during
unification; it is definitionally the literal tower. -/
noncomputable def abcConst (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((2 : ℕ) ^ ((2 : ℕ) ^ (12 * n + 90)))

/-- **Explicit abc implies `AbcConjecture`.** If for every `n ≥ 1` every coprime
positive triple `a + b = c` satisfies
`c ≤ 2 ^ (2 ^ (2 ^ (12 n + 90))) · rad(a·b·c) ^ (1 + 1/(n+1))`,
then the abc conjecture (rpow form, `∀ ε > 0`) holds. -/
theorem abcConjecture_of_explicit
    (h : ∀ n : ℕ, 1 ≤ n → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ abcConst n *
        ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) + 1 / ((n : ℝ) + 1))) :
    AbcConjecture := by
  intro ε hε
  -- Choose `n` with `1/(n+1) < ε`; then `m = max n 1 ≥ 1` keeps the hypothesis and
  -- still has `1/(m+1) ≤ 1/(n+1) < ε`.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set m : ℕ := max n 1 with hm
  have hm1 : 1 ≤ m := by rw [hm]; exact le_max_right _ _
  have hnm : n ≤ m := by rw [hm]; exact le_max_left _ _
  have hnlt : 1 / ((n : ℝ) + 1) < ε := by simpa using hn
  have hden : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
    have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    linarith
  have hfrac : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hexp : (1 : ℝ) + 1 / ((m : ℝ) + 1) ≤ 1 + ε := by
    have : 1 / ((m : ℝ) + 1) ≤ ε := le_trans hfrac hnlt.le
    linarith
  refine ⟨abcConst m, ?_⟩
  intro a b c ha hb habc hcop
  have hh := h m hm1 a b c ha hb habc hcop
  -- The radical is at least `1`, so `rpow` is monotone in the exponent.
  have hrad1 : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) := by
    have h1 : (1 : ℕ) ≤ radical (a * b * c) := Nat.radical_pos _
    have h2 : ((1 : ℕ) : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa using h2
  have hCnn : (0 : ℝ) ≤ abcConst m := by
    rw [abcConst]; positivity
  exact le_trans hh
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hrad1 hexp) hCnn)

/-- **Explicit abc implies `AbcPow10`** (Phase 19's ε = 1/10 integer-power form),
by composing `abcConjecture_of_explicit` with the Phase 20 rpow bridge. -/
theorem abcPow10_of_explicit
    (h : ∀ n : ℕ, 1 ≤ n → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ abcConst n *
        ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) + 1 / ((n : ℝ) + 1))) :
    AbcPow10 :=
  abcConjecture_imp_abcPow10 (abcConjecture_of_explicit h)

end ProofGen.Erdos479
