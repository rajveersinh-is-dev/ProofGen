module

public import ProofGen.Erdos479.Phase75Delta

/-!
# Erdős Problem 479: Phase 323 — the finite base of `DeltaBasePosFour`

`DeltaBasePosFour k` (Phase 75) is the named finite-base hypothesis
`∃ yB, max 2 k.natAbs ≤ yB ∧ 0 < deltaSumOver k (primeSetUpTo yB)`.
This file shows that, for `k ≠ 0`, it is equivalent to positivity of the
single alternating sum over the *finite* prime set
`{2} ∪ primeFactors k.natAbs`:

`deltaBasePosFour_iff : DeltaBasePosFour k ↔
  0 < deltaSumOver k (insert 2 k.natAbs.primeFactors)`.

The proof is the Phase 311/319 cutoff-extension pattern: for any cutoff
`yB ≥ max 2 k.natAbs`, `primeSetUpTo yB` splits as
`({2} ∪ primeFactors k.natAbs) ∪ T`, and adjoining the primes in `T`
multiplies the sum by `∏_{q ∈ T} L_q` with every local factor `L_q > 0`
(`localFactor_spec`) because each `q ∈ T` is an odd prime not dividing `k`
(`d2InvAtPrime_of_not_dvd`).

**Scope.** This only reduces the residual to a finite per-`k` check on
`O(ω(k))` primes. It does **not** prove positivity for any new `k` (the
base sum still depends on `k`), and it proves no infinitude of any `A k`.
Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Cutoff invariance.** For `k ≠ 0` and any cutoff `yB ≥ max 2 k.natAbs`,
positivity of the alternating sum over `primeSetUpTo yB` is equivalent to
positivity over the finite prime set `{2} ∪ primeFactors k.natAbs`. -/
theorem deltaSumOver_primeSetUpTo_pos_iff {k : ℤ} (hk : k ≠ 0) {yB : ℕ}
    (hyB : max 2 k.natAbs ≤ yB) :
    0 < deltaSumOver k (primeSetUpTo yB) ↔
      0 < deltaSumOver k (insert 2 k.natAbs.primeFactors) := by
  classical
  have hnk : k.natAbs ≠ 0 := fun h => hk (Int.natAbs_eq_zero.mp h)
  have hyB2 : 2 ≤ yB := le_trans (le_max_left 2 k.natAbs) hyB
  have hmax : k.natAbs ≤ yB := le_trans (le_max_right 2 k.natAbs) hyB
  -- `2` is in the cutoff set
  have h2 : 2 ∈ primeSetUpTo yB := by
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hyB2⟩, Nat.prime_two⟩
  -- every prime divisor of `k` (and `2`) is at most the cutoff
  have hsub : insert 2 k.natAbs.primeFactors ⊆ primeSetUpTo yB := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact h2
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'
      have hple : p ≤ k.natAbs := Nat.le_of_mem_primeFactors hp'
      simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpp.two_le, le_trans hple hmax⟩, hpp⟩
  have hP : ∀ p ∈ insert 2 k.natAbs.primeFactors, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp'
  -- the complement `T` consists of odd primes
  have hT : ∀ q ∈ primeSetUpTo yB \ insert 2 k.natAbs.primeFactors,
      q.Prime ∧ q ≠ 2 := by
    intro q hq
    have hqmem : q ∈ primeSetUpTo yB := (Finset.mem_sdiff.mp hq).1
    have hqnotP : q ∉ insert 2 k.natAbs.primeFactors := (Finset.mem_sdiff.mp hq).2
    have hqprime : q.Prime := (Finset.mem_filter.mp hqmem).2
    refine ⟨hqprime, ?_⟩
    intro hqeq
    exact hqnotP (hqeq ▸ Finset.mem_insert_self 2 k.natAbs.primeFactors)
  -- every `q ∈ T` is `d2`-invariant: it does not divide `k`
  have hgood : ∀ q ∈ primeSetUpTo yB \ insert 2 k.natAbs.primeFactors,
      D2InvAtPrime k q := by
    intro q hq
    have hqnotP : q ∉ insert 2 k.natAbs.primeFactors := (Finset.mem_sdiff.mp hq).2
    have hqprime := (hT q hq).1
    have hq2 := (hT q hq).2
    have hqk : ¬ q ∣ k.natAbs := by
      intro hd
      exact hqnotP (Finset.mem_insert.mpr (Or.inr
        (Nat.Prime.mem_primeFactors hqprime hd hnk)))
    intro m n hm hn h1 h2
    exact d2InvAtPrime_of_not_dvd (m := m) (n := n) hk hqprime hq2 hqk hm hn h1 h2
  -- split the cutoff set and factor the sum
  have hdecomp : deltaSumOver k (primeSetUpTo yB) =
      deltaSumOver k (insert 2 k.natAbs.primeFactors) *
        ∏ q ∈ primeSetUpTo yB \ insert 2 k.natAbs.primeFactors, localFactor q := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hsub]
    exact deltaSumOver_union_prod Finset.disjoint_sdiff hP hT hgood
  have hprod : 0 < ∏ q ∈ primeSetUpTo yB \ insert 2 k.natAbs.primeFactors,
      localFactor q :=
    Finset.prod_pos (fun q hq => (localFactor_spec (hT q hq).1 (hT q hq).2).2.2)
  rw [hdecomp, mul_pos_iff_of_pos_right hprod]

/-- **Finite-base reduction.** For `k ≠ 0`, `DeltaBasePosFour k` holds iff
the alternating sum over the finite prime set `{2} ∪ primeFactors k.natAbs`
is positive. -/
theorem deltaBasePosFour_iff {k : ℤ} (hk : k ≠ 0) :
    DeltaBasePosFour k ↔
      0 < deltaSumOver k (insert 2 k.natAbs.primeFactors) := by
  constructor
  · rintro ⟨yB, hyB, hpos⟩
    exact (deltaSumOver_primeSetUpTo_pos_iff hk hyB).mp hpos
  · intro hpos
    exact ⟨max 2 k.natAbs, le_rfl,
      (deltaSumOver_primeSetUpTo_pos_iff hk le_rfl).mpr hpos⟩

end ProofGen.Erdos479
