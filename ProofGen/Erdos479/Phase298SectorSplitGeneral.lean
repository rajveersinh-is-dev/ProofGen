module

public import ProofGen.Erdos479.Phase75Delta
public import ProofGen.Erdos479.Phase220SmallL

/-!
# Erdős Problem 479: Phase 298 — general unconditional sector split

Phase 75 proved `sectorSplitHypFour_of_deltaBasePosFour`
(`Phase75Delta.lean:1963`): `SectorSplitHypFour k` from `k ≠ 0`,
`HrAll k`, `DeltaBasePosFour k`, and the `∀`-PIT hypothesis

```
∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
  @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk).
```

Phase 296 (`Phase296SectorSplitUncond.lean`) discharged that PIT input at
`k = 6` and `k = 10` using `primeIdealTheoremHyp_all220`
(`Phase220SmallL.lean:151`), which proves `PrimeIdealTheoremHyp K` for
**every** number field `K` (pointwise, no uniformity, no rate).

This phase performs the same discharge for a general `k : ℤ`: it
generalizes Phase 296 from `k = 6, 10` to **every** `k` that comes with
proofs of `HrAll k` and `DeltaBasePosFour k`.

**Scope.** This is only a sector-split fact. It does NOT prove
`HrAll k` or `DeltaBasePosFour k` for any new `k`, it does NOT prove
infinitude of `A k`, and the per-prime Chebotarev upper bound, `abc`, the
error-term little-`o` input and the signed/Kummer inputs all remain open.
Erdős 479 remains OPEN; no unconditional infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **General unconditional sector split**: Phase 75's
`sectorSplitHypFour_of_deltaBasePosFour` with its `∀`-PIT hypothesis
discharged by Phase 220's `primeIdealTheoremHyp_all220` (via
`numberField_KMN`). Valid for every `k` with `HrAll k` and
`DeltaBasePosFour k`. -/
theorem sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond {k : ℤ}
    (hk : k ≠ 0) (hHr : HrAll k) (hDelta : DeltaBasePosFour k) :
    SectorSplitHypFour k :=
  sectorSplitHypFour_of_deltaBasePosFour hk hHr
    (fun m n hm hn =>
      @primeIdealTheoremHyp_all220 (KMN m n k) _ (numberField_KMN hm hn hk))
    hDelta

end ProofGen.Erdos479
