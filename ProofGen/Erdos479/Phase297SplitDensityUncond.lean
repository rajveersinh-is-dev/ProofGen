module

public import ProofGen.Erdos479.Phase45Isolation
public import ProofGen.Erdos479.Phase220SmallL

/-!
# Erdős Problem 479: Phase 297 — unconditional split-prime density

Phase 45's isolation theorem `tendsto_split_density`
(`Phase45Isolation.lean:836`) proves, for a Galois number field `K`
satisfying the prime ideal theorem `PrimeIdealTheoremHyp K`, that the
completely split primes have density `1/[K:ℚ]` among all primes:
`#{p ≤ X split} / π(X) → 1/[K:ℚ]`.

Phase 220's `primeIdealTheoremHyp_all220` (`Phase220SmallL.lean:151`)
proves `PrimeIdealTheoremHyp K` for **every** number field `K`
(pointwise, with no uniformity and no rate). Feeding it into Phase 45
discharges the PIT hypothesis, making the split-density statement
unconditional for every Galois number field.

**This is only a density statement.** It gives the proportion of split
primes, NOT infinitude of any set `A k`: Erdős 479 remains OPEN.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Filter
open scoped Topology

/-- **Unconditional split-prime density**: Phase 45's
`tendsto_split_density` with its `PrimeIdealTheoremHyp K` hypothesis
discharged by Phase 220's `primeIdealTheoremHyp_all220`. For every Galois
number field `K`, `#{p ≤ X completely split} / π(X) → 1/[K:ℚ]`. -/
theorem tendsto_split_density_uncond (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] :
    Tendsto (fun X : ℕ => ((splitPrimesLe K X).card : ℝ) /
      (Nat.primeCounting X : ℝ)) atTop
      (𝓝 (1 / (Module.finrank ℚ K : ℝ))) :=
  tendsto_split_density K (primeIdealTheoremHyp_all220 K)

end ProofGen.Erdos479
