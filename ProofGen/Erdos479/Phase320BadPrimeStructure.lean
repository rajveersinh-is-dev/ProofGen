module

public import ProofGen.Erdos479.Phase279BadSetDensity
public import ProofGen.Erdos479.Phase139AbcBypass
public import ProofGen.Erdos479.Phase252SignedThreshold

/-!
# Erdős Problem 479: Phase 320 — structure of the bad primes at `k = 4`

## Scope

Two structural facts about the bad set
`B_X = {p ∈ admLeFour 4 X : 1 ≤ mainTermFour 4 p}` (Phase 257):

1. **A lower bound for `ω_p` on bad primes.**  On `B_X` one has `m_p ≥ 1`,
   i.e. `φ(ord_p(4)) ≤ ω_p` (Phase 279).  Since `φ(d) > 0` for `d = ord_p(4) > 0`
   and `d ≤ 2 φ(d)^2` (Phase 139), this gives
   `ord_p(4) ≤ 2 ω_p^2`.  This bounds `ω_p` *below* on the bad set; it says
   nothing about how many bad primes there are.
2. **The order `ord_p(4)` alone does not determine membership in `B_X`.**
   Both `p = 11` and `p = 31` have `ord_p(4) = 5`, yet `m_11 = 1/2 < 1`
   while `m_31 = 5/4 ≥ 1` (Phase 252).  Hence any criterion of the form
   "`p` is bad iff `ord_p(4)` lies in some set" is refuted.

Neither result bounds the size of the bad set, and nothing here claims an
infinitude of `A(k)`: Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **`ω_p` dominates `ord_p(4)` on bad primes.**  For `p ∈ B_X`,
`ord_p(4) ≤ 2 · ω_p^2`: from `φ(ord_p(4)) ≤ ω_p` (badness, Phase 279) and
`d ≤ 2 φ(d)^2` (Phase 139) with `d = ord_p(4) > 0`. -/
theorem ordFour_le_two_mul_omegaFour_sq_of_bad {X p : ℕ}
    (hp : p ∈ badSetFour257 X) :
    ordFour p ≤ 2 * (omegaFour (4 : ℤ) p) ^ 2 := by
  obtain ⟨hpX, _hm⟩ := mem_badSetFour257.mp hp
  have hadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hadm
  -- `ord_p(4) ≤ 2 φ(ord_p(4))^2`
  have htot : ordFour p ≤ 2 * (Nat.totient (ordFour p)) ^ 2 :=
    le_two_mul_totient_sq hdpos
  -- `φ(ord_p(4)) ≤ ω_p` on the bad set
  have hφω : Nat.totient (ordFour p) ≤ omegaFour (4 : ℤ) p := by
    exact_mod_cast totient_ordFour_le_omegaFour_of_bad hp
  calc ordFour p ≤ 2 * (Nat.totient (ordFour p)) ^ 2 := htot
    _ ≤ 2 * (omegaFour (4 : ℤ) p) ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hφω 2)

/-- **The order does not determine badness.**  `ord_11(4) = ord_31(4) = 5`,
but `m_11 = 1/2 < 1 ≤ 5/4 = m_31`, so no predicate of `ord_p(4)` alone can
decide whether `p` lies in the bad set. -/
theorem not_ordFour_determines_bad :
    ¬ ∀ p q : ℕ, ordFour p = ordFour q →
      (1 ≤ mainTermFour (4 : ℤ) p ↔ 1 ≤ mainTermFour (4 : ℤ) q) := by
  intro h
  have hord : ordFour 11 = ordFour 31 := by
    rw [ordFour_eleven252, ordFour_thirtyOne252]
  have hiff := h 11 31 hord
  rw [mainTermFour_four_eleven252, mainTermFour_four_thirtyOne252] at hiff
  norm_num at hiff

end ProofGen.Erdos479
