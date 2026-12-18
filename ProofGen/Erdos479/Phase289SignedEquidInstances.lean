module

public import ProofGen.Erdos479.Phase237SignedEquid

/-!
# Erdős Problem 479: Phase 289 — Known instances of `SignedEquidHypFour`

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The sharp signed-equidistribution wall is
`SignedEquidHypFour k` (Phase 22: eventually `(1/2)·mainFour k X ≤
nuSumFour k X`), equivalently the `c = 1/2` case of the weak form
`WeakSignedEquidFour168 k c` (Phase 168).  This module records the only
currently known instances:

- `k = 0`: the admissible set is empty, so both sums vanish and the wall
  holds for every constant (`weakSigned168_zero237`);
- `k = 1`: the admissible set is `{3}` with `ν = main = 1`
  (`weakSigned168_one237`);
- `k = -1`: the admissible set is `{5}` with `ν = main = 1`
  (`weakSigned168_negOne237`).

The last two give every constant `c ≤ 1`, hence in particular `c = 1/2`.
These are the only known instances: no `k` with `A k` infinite is known to
satisfy the wall, and Erdős 479 remains OPEN.

Note: the `k = -1` instance is *not* usable downstream when `k` must be
even (`Even k`), e.g. in
`solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_signedEquidFour`.
That chain also requires `k ≠ 0` and `mainFour k → ∞`, and here
`mainFour k` is bounded for every `k ∈ {0, 1, -1}` (`0` at `k = 0`, `1`
eventually at `k = ±1`), so none of the three instances feeds it.  They are
recorded as the decidable instances of the wall itself.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **Instance `k = 0`:** `SignedEquidHypFour 0` (the sharp `c = 1/2` case of
the wall), from `weakSigned168_zero237` at `c = 1/2`. -/
theorem signedEquidHypFour_zero : SignedEquidHypFour 0 :=
  (signedEquidHypFour_iff_weakHalf168 0).mpr (weakSigned168_zero237 (1 / 2))

/-- **Instance `k = 1`:** `SignedEquidHypFour 1`, from `weakSigned168_one237`
at `c = 1/2 ≤ 1`. -/
theorem signedEquidHypFour_one : SignedEquidHypFour 1 :=
  (signedEquidHypFour_iff_weakHalf168 1).mpr
    (weakSigned168_one237 (by norm_num : (1 / 2 : ℝ) ≤ 1))

/-- **Instance `k = -1`:** `SignedEquidHypFour (-1)`, from
`weakSigned168_negOne237` at `c = 1/2 ≤ 1`.  Not usable when `k` must be even. -/
theorem signedEquidHypFour_negOne : SignedEquidHypFour (-1) :=
  (signedEquidHypFour_iff_weakHalf168 (-1)).mpr
    (weakSigned168_negOne237 (by norm_num : (1 / 2 : ℝ) ≤ 1))

end ProofGen.Erdos479
