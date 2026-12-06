module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Batteries.Util.ExtendedBinder

/-!
# Erdős Problem 479: Exact Problem Statement and Foundational Equivalence

This file preserves the exact statement of Erdős Problem 479 from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/479.lean`):

```lean
theorem erdos_479 : ∀ᵉ (k : ℤ) (k ≠ 1),
    { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite
```

We also prove elementary edge-case properties at `n = 0` and `k = 1`, and connect
the `ℕ`-indexed modular congruence set with the positive-integer divisibility set
`A k = { n : ℕ | 0 < n ∧ (n : ℤ) ∣ 2 ^ n - k }`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- The set of natural numbers `n` satisfying `2^n ≡ k [ZMOD n]`, matching `479.lean`. -/
def solutionSet (k : ℤ) : Set ℕ :=
  { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }

/-- The positive-integer divisibility set `A(k) = { n ∈ ℕ_{>0} : n ∣ 2^n - k }`. -/
def A (k : ℤ) : Set ℕ :=
  { n : ℕ | 0 < n ∧ (n : ℤ) ∣ (2 : ℤ) ^ n - k }

set_option linter.unusedVariables false in
/-- Exact target statement of Erdős Problem 479 (matching `479.lean` literally).
Note: in `Batteries.ExtendedBinder`, `∀ᵉ (k : ℤ) (k ≠ 1)` expands to
`∀ (_ : ℤ) (k : ℤ), k ≠ 1 → ...`,
which is logically equivalent to `∀ (k : ℤ), k ≠ 1 → ...` (`erdos479Statement_iff`). -/
def Erdos479Statement : Prop :=
  ∀ᵉ (k : ℤ) (k ≠ 1), (solutionSet k).Infinite

/-- Clean canonical statement without shadowed binder. -/
def Erdos479Canonical : Prop :=
  ∀ k : ℤ, k ≠ 1 → (solutionSet k).Infinite

lemma erdos479Statement_iff : Erdos479Statement ↔ Erdos479Canonical :=
  ⟨fun h k hk => h 0 k hk, fun h _ k hk => h k hk⟩

/-- When `k ≠ 1`, `0` is not in `solutionSet k` because `Int.ModEq 0` is equality
and `(2 : ℤ) ^ 0 = 1 ≠ k`. -/
lemma zero_not_mem_solutionSet {k : ℤ} (hk : k ≠ 1) : 0 ∉ solutionSet k := by
  intro h
  change (2 : ℤ) ^ 0 ≡ k [ZMOD ((0 : ℕ) : ℤ)] at h
  simp only [pow_zero, Nat.cast_zero, Int.modEq_zero_iff] at h
  exact hk h.symm

/-- For every `k ≠ 1`, `solutionSet k` coincides with `A k`. -/
lemma solutionSet_eq_A {k : ℤ} (hk : k ≠ 1) : solutionSet k = A k := by
  ext n
  constructor
  · intro hn
    have hpos : 0 < n := by
      by_contra hle
      have hn0 : n = 0 := by omega
      subst hn0
      exact zero_not_mem_solutionSet hk hn
    refine ⟨hpos, ?_⟩
    exact Int.ModEq.dvd hn.symm
  · rintro ⟨_, hdvd⟩
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd)

/-- `A(1) = {1}`: there is no `n > 1` with `2^n ≡ 1 [ZMOD n]`. -/
lemma mem_A_one_iff {n : ℕ} : n ∈ A 1 ↔ n = 1 := by
  constructor
  · rintro ⟨hnpos, hdvd⟩
    by_contra hne1
    have hgt1 : 1 < n := by omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ n - 1 := (Int.natCast_dvd_natCast.mpr hpn).trans hdvd
    have h2p : (2 : ZMod p) ^ n = 1 := by
      have hz : (((2 : ℤ) ^ n - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    have : Fact p.Prime := ⟨hp⟩
    have hord_dvd_n : orderOf (2 : ZMod p) ∣ n := orderOf_dvd_iff_pow_eq_one.mpr h2p
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h1 : (2 : ZMod p) ^ n = 0 := by rw [h0, zero_pow hnpos.ne']
      rw [h2p] at h1
      exact one_ne_zero h1
    have hord_dvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hord_lt_p : orderOf (2 : ZMod p) < p :=
      lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hord_dvd_p1)
        (by have := hp.two_le; omega)
    have hord_eq1 : orderOf (2 : ZMod p) = 1 := by
      by_contra hne
      have hpos_ord : 0 < orderOf (2 : ZMod p) :=
        Nat.pos_of_dvd_of_pos hord_dvd_p1 (by have := hp.two_le; omega)
      have hmin := Nat.minFac_le_of_dvd (by omega) hord_dvd_n
      exact absurd hmin (not_le_of_gt hord_lt_p)
    have h2eq1 : (2 : ZMod p) = 1 := by
      have hpow := pow_orderOf_eq_one (2 : ZMod p)
      rwa [hord_eq1, pow_one] at hpow
    have hp1 : ((1 : ℕ) : ZMod p) = 0 := by
      have hsub : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h2eq1
      rw [Nat.cast_one]
      norm_num at hsub
    have hdvd1 : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).1 hp1
    exact hp.not_dvd_one hdvd1
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    norm_num

end ProofGen.Erdos479
