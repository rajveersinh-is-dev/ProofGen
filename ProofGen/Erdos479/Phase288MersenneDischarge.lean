module

public import ProofGen.Erdos479.Phase249Mersenne
public import ProofGen.Erdos479.Phase286MersenneMargin

/-!
# Erdős Problem 479: Phase 288 — discharging the Mersenne consumers

`MersenneMaxPrimeFacHyp` is no longer an open input: it is a theorem
(`mersenneMaxPrimeFacHyp_proved`, Phase 286).  Consequently every downstream
consumer of the Mersenne barrier is now unconditional:

* `mersenneAdmHyp_proved`          : `MersenneAdmHyp i` for every `i`;
* `PPowHypTwo_two_pow_proved`      : `PPowHypTwo ((2 : ℤ) ^ i)` for every `i`;
* `PPowHypTwoTwoPowOdd_proved`     : `PPowHypTwoTwoPowOdd`.

## Honest scope

The docstrings of the source declarations in Phases 240 and 249 still describe
the Mersenne barrier as an open hypothesis ("not proved in this tree", "open").
Those descriptions are **stale**: the barrier was proved in Phase 286.  What
remains open is Erdős 479 itself and the analytic inputs of the terminal chain
(prime ideal theorem / abc-type hypotheses), none of which are touched here.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **Admissible Mersenne bound, unconditional.**  For every `i`,
`MersenneAdmHyp i` holds, i.e. every admissible prime `p` eventually satisfies
`p < P(2 ^ (p - i) - 1)`.  Immediate from the proved barrier
`mersenneMaxPrimeFacHyp_proved` via
`mersenneAdmHyp_of_mersenneMaxPrimeFacHyp`. -/
theorem mersenneAdmHyp_proved (i : ℕ) : MersenneAdmHyp i :=
  mersenneAdmHyp_of_mersenneMaxPrimeFacHyp mersenneMaxPrimeFacHyp_proved i

/-- **The base-2 family `k = 2 ^ i`, unconditional.**  For every `i`,
`PPowHypTwo ((2 : ℤ) ^ i)` holds.  Immediate from `mersenneAdmHyp_proved`
via `PPowHypTwo_two_pow_of_mersenneAdmHyp`. -/
theorem PPowHypTwo_two_pow_proved (i : ℕ) : PPowHypTwo ((2 : ℤ) ^ i) :=
  PPowHypTwo_two_pow_of_mersenneAdmHyp (mersenneAdmHyp_proved i)

/-- **The odd-exponent subfamily, unconditional.**  `PPowHypTwoTwoPowOdd`
holds.  Immediate from the proved barrier `mersenneMaxPrimeFacHyp_proved` via
`PPowHypTwoTwoPowOdd_of_MersenneMaxPrimeFacHyp`. -/
theorem PPowHypTwoTwoPowOdd_proved : PPowHypTwoTwoPowOdd :=
  PPowHypTwoTwoPowOdd_of_MersenneMaxPrimeFacHyp mersenneMaxPrimeFacHyp_proved

end ProofGen.Erdos479
