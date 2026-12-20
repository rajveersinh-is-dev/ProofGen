module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A109905 — Exact Formal Statement

Exact formalization matching `google-deepmind/formal-conjectures`
(`FormalConjectures/OEIS/109905.lean`):

```lean
def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n / 2))
  |>.image (fun k => k * (n - k) + 1)
  |>.filter Nat.Prime
  |>.sup id

theorem conjecture :
    ∃ n : ℕ, n > 0 ∧ a n = 0 ∧ n ∉ ({1, 6, 30, 54} : Finset ℕ)
```

We preserve the exact definition inside `ProofGen.A109905`, define the
polynomial `P n k := k * (n - k) + 1`, and define both mutually exclusive
terminal propositions (`conjecture` and `noAdditionalZeros`) as `Prop`
definitions — never with `sorry`.
-/

@[expose] public section

namespace ProofGen.A109905

/-- The quadratic value `P_n(k) = k(n - k) + 1` (in `ℕ`, matching `109905.lean`). -/
def P (n k : ℕ) : ℕ :=
  k * (n - k) + 1

/--
`a(n)` is the greatest prime of the form `k * (n - k) + 1`, where `k` ranges
over `1 ≤ k ≤ ⌊n/2⌋`, or `0` if no such prime exists.
Matches `OeisA109905.a` verbatim.
-/
def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n / 2))
  |>.image (fun k => k * (n - k) + 1)
  |>.filter Nat.Prime
  |>.sup id

/-- The four known positive integer zeros of `a`. -/
def knownZeros : Finset ℕ :=
  {1, 6, 30, 54}

/--
Exact open conjecture from `google-deepmind/formal-conjectures` (`109905.lean`):
there exists a positive integer `n ∉ {1, 6, 30, 54}` with `a n = 0`.
-/
def conjecture : Prop :=
  ∃ n : ℕ, n > 0 ∧ a n = 0 ∧ n ∉ ({1, 6, 30, 54} : Finset ℕ)

/--
Negation of `conjecture`: every positive integer zero of `a` belongs to `{1, 6, 30, 54}`.
-/
def noAdditionalZeros : Prop :=
  ∀ n : ℕ, n > 0 → a n = 0 → n ∈ ({1, 6, 30, 54} : Finset ℕ)

/-- `conjecture` and `noAdditionalZeros` are exact logical negations. -/
theorem conjecture_iff_not_noAdditionalZeros : conjecture ↔ ¬ noAdditionalZeros := by
  unfold conjecture noAdditionalZeros
  push Not
  rfl

end ProofGen.A109905
