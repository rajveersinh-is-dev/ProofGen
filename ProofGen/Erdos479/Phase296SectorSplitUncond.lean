module

public import ProofGen.Erdos479.Phase76Capstone
public import ProofGen.Erdos479.Phase220SmallL

/-!
# Erdős Problem 479: Phase 296 — unconditional sector split at `k = 6, 10`

Phase 76 proved the sector-split inputs

- `sectorSplitHypFour_six_of_forall_primeIdealTheoremHyp_KMN`, and
- `sectorSplitHypFour_ten_of_forall_primeIdealTheoremHyp_KMN`

under the sole hypothesis `∀`-PIT: `PrimeIdealTheoremHyp K` for every
Kummer field `KMN m n k` (`m, n ≠ 0`). Phase 220 removed that
hypothesis: `primeIdealTheoremHyp_all220` proves `PrimeIdealTheoremHyp K`
for **every** number field `K` (pointwise, with no uniformity and no
rate). Feeding it through `numberField_KMN` (Phase 53) makes the
sector-split statements at `k = 6` and `k = 10` unconditional.

**These are only sector-split facts.** They do NOT give infinitude of
`A 6` or `A 10`: the per-prime Chebotarev upper bound `UBPerPrimeHypFour`,
`abc`, the error-term little-`o` input, and the signed/Kummer inputs all
remain open. Erdős 479 remains OPEN; no unconditional infinitude is
claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **Unconditional `SectorSplitHypFour 6`**: Phase 76's `k = 6`
sector split with its `∀`-PIT hypothesis discharged by Phase 220's
`primeIdealTheoremHyp_all220` (via `numberField_KMN`). -/
theorem sectorSplitHypFour_six_uncond : SectorSplitHypFour (6 : ℤ) :=
  sectorSplitHypFour_six_of_forall_primeIdealTheoremHyp_KMN
    (fun m n hm hn =>
      @primeIdealTheoremHyp_all220 (KMN m n (6 : ℤ)) _
        (numberField_KMN hm hn (by norm_num)))

/-- **Unconditional `SectorSplitHypFour 10`**: Phase 76's `k = 10`
sector split with its `∀`-PIT hypothesis discharged by Phase 220's
`primeIdealTheoremHyp_all220` (via `numberField_KMN`). -/
theorem sectorSplitHypFour_ten_uncond : SectorSplitHypFour (10 : ℤ) :=
  sectorSplitHypFour_ten_of_forall_primeIdealTheoremHyp_KMN
    (fun m n hm hn =>
      @primeIdealTheoremHyp_all220 (KMN m n (10 : ℤ)) _
        (numberField_KMN hm hn (by norm_num)))

end ProofGen.Erdos479
