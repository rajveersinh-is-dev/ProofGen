module

public import ProofGen.Erdos479.Phase257BadSetBudget
public import ProofGen.Erdos479.Phase252SignedThreshold

/-!
# Erdős Problem 479: Phase 308 — the exact bad-set census at `73`

## Scope

This file pins the exact bad set of `badSetFour257` (`Phase257BadSetBudget.lean`)
at `X = 73`:

`badSetFour257 73 = {3, 5, 13, 17, 31, 43, 73}`,

where `badSetFour257 X = {p ∈ admLeFour 4 X : 1 ≤ mainTermFour 4 p}`.

The proof is bookkeeping on top of the already-proved finite check
`signedFourFiniteCheck252_proved` (`Phase252SignedThreshold.lean`): on the
admissible primes `p ≤ 73` the threshold `mainTermFour 4 p < 1` fails exactly on
the explicit set `SignedFourBadUpTo73252 = {3, 5, 13, 17, 31, 43, 73}`.  At
`k = 4` admissibility is exactly primality with `2 < p`
(`mem_admissibleFourPrimes_four237`), and `admLeFour 4 X` is admissibility
together with `p ≤ X` (`mem_admLeFour_iff`).

## What this does NOT say

This is a finite census up to `73` only: it does **not** prove that the bad set
is finite, nor that `SignedFourThreshold251` holds eventually, nor any
equidistribution statement.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Every element of the explicit list `{3, 5, 13, 17, 31, 43, 73}` is an
admissible prime at most `73` (at `k = 4`, admissibility is `p` prime and
`2 < p`). -/
private theorem mem_badList_seventyThree {p : ℕ}
    (hp : p ∈ ({3, 5, 13, 17, 31, 43, 73} : Finset ℕ)) :
    p ≤ 73 ∧ p ∈ admissibleFourPrimes (4 : ℤ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩⟩

/-- **The bad-set census at `73`**: the admissible primes `p ≤ 73` whose main
term is at least `1` are exactly `{3, 5, 13, 17, 31, 43, 73}`.

Both directions are driven by the finite check `signedFourFiniteCheck252_proved`,
which identifies the failure set of `SignedFourThreshold251` (`m_p < 1`) on
admissible `p ≤ 73`; `1 ≤ m_p` is the negation of `m_p < 1` for real `m_p`. -/
theorem badSetFour257_seventyThree :
    badSetFour257 73 = {3, 5, 13, 17, 31, 43, 73} := by
  ext p
  rw [mem_badSetFour257]
  constructor
  · -- An admissible `p ≤ 73` with `1 ≤ m_p` lies on the explicit failure list.
    rintro ⟨hpadm, hmain⟩
    obtain ⟨hp73, hadm⟩ := mem_admLeFour_iff.mp hpadm
    have hnot : ¬ SignedFourThreshold251 p :=
      fun h => (not_le.mpr (h hadm)) hmain
    have hmem := (signedFourFiniteCheck252_proved p hp73 hadm).mp hnot
    simpa only [SignedFourBadUpTo73252] using hmem
  · -- Every element of the list is admissible, `≤ 73`, and off the threshold.
    intro hp
    obtain ⟨hp73, hadm⟩ := mem_badList_seventyThree hp
    have hnot : ¬ SignedFourThreshold251 p :=
      (signedFourFiniteCheck252_proved p hp73 hadm).mpr
        (by simpa only [SignedFourBadUpTo73252] using hp)
    have hmnot : ¬ mainTermFour (4 : ℤ) p < 1 := fun hlt => hnot fun _ => hlt
    exact ⟨mem_admLeFour_iff.mpr ⟨hp73, hadm⟩, not_lt.mp hmnot⟩

end ProofGen.Erdos479
