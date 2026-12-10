module

public import ProofGen.Erdos479.Phase92SignedCapstone
public import ProofGen.Erdos479.Phase82MoreK
public import ProofGen.Erdos479.Phase90IdealCounting

/-!
# Erdős Problem 479: Phase 93 — HTAD-signed capstones for k = 18, 36, -6, 30

This file mirrors Phase 92's signed (HT-AD) capstones at `k = 6, 10`
for the four further values treated in Phase 82 (`k = 18, 36, -6, 30`),
replacing the absolute-error clause `errSumFour k = o(mainFour k)`
of the Phase 82 err-route capstones by the strictly weaker signed
hypothesis `HTADFour k` (Phase 23):

`HTADFour k := Asymptotics.IsLittleO Filter.atTop
  (fun X => nuSumFour k X - mainFour k X) (mainFour k)`,

i.e. signed cancellation of `ν_p - main_p` across primes (absolute
error ⟹ signed by Phase 23 `HTADFour_of_isLittleO_err`, not conversely;
the err route is heuristically obstructed per Phase 91/92).

Assembly per capstone:

`idealCountingHyp_KMN` (Phase 90, proved for all `k ≠ 0`, including
negative `k`)
⟹ `∀`-PIT (Phase 80 bridge
`forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp`)
⟹ `SectorSplitHypFour k` (Phase 82
`sectorSplitHypFour_<k>_of_forall_primeIdealTheoremHyp_KMN`)
⟹ `SectorChebAvgHypFour k` (Phase 80 definition, paired with
`UBAveragedHypFour k`)
⟹ `SectorDensityHypFour k`
(Phase 80 `SectorDensityHypFour_of_SectorChebAvgHypFour`, needs
`k ≠ 1`, `k ≠ -1`)
⟹ `Filter.Tendsto (sumInvPrimeFour k) atTop atTop`
(Phase 40 `tendsto_sumInvPrimeFour_of_SectorDensityHypFour`)
⟹ `(solutionSet k).Infinite` (Phase 23 HT-AD bridge
`solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour`,
consuming `Even k`, `k ≠ 0`, `AbcConjecture`, `HTADFour k`)
⟹ `(A k).Infinite` via `solutionSet_eq_A`.

Remaining hypotheses in each capstone are exactly
`UBAveragedHypFour k`, `AbcConjecture`, and `HTADFour k` — all open.
Ideal counting is discharged unconditionally by Phase 90.  Conditional
only; Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Generic signed-route assembly (Phase 92 chain, arbitrary `k`).**
From `SectorSplitHypFour k` (supplied per-`k` by Phase 82 under `∀`-PIT),
`UBAveragedHypFour k`, `AbcConjecture`, and the **open signed
hypothesis** `HTADFour k` (`νSumFour - mainFour = o(mainFour)`,
Phase 23), together with `k ≠ 1`, `k ≠ -1` (for sector density,
Phase 80), `k ≠ 0` and `Even k` (for the Phase 23 HT-AD bridge),
conclude `(A k).Infinite` via sector density (Phase 80), reciprocal
divergence (Phase 40), the Phase 23 bridge, and `solutionSet_eq_A`.
All named hypotheses are open where so labelled in the corollaries. -/
theorem A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit {k : ℤ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
    (hsplit : SectorSplitHypFour k)
    (hUBAvg : UBAveragedHypFour k)
    (habc : AbcConjecture)
    (hhtad : HTADFour k) :
    (A k).Infinite := by
  have hden : SectorDensityHypFour k :=
    SectorDensityHypFour_of_SectorChebAvgHypFour hk1 hkm1 ⟨hsplit, hUBAvg⟩
  have htend : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hsol : (solutionSet k).Infinite :=
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour
      hkeven hk0 habc htend hhtad
  rw [← solutionSet_eq_A hk1]
  exact hsol

/-- **Conditional capstone at `k = 18`, signed route**:
`(A 18).Infinite` under exactly three named, open hypotheses:
`UBAveragedHypFour 18` (Phase 80, averaged intermediate Chebotarev
upper bound); `AbcConjecture`; and `HTADFour 18`, the **open signed
hypothesis** `νSumFour - mainFour = o(mainFour)` (Phase 23,
cancellation across primes allowed).  Mirrors Phase 92 at `k = 6, 10`
with `SectorSplitHypFour 18` from Phase 82 (HrAll route) and ideal
counting discharged by Phase 90 (`idealCountingHyp_KMN`, `k ≠ 0`).
The Phase 82 err-route variant
`A_eighteen_infinite_of_idealCountingHyp_UBAvg_abc` (absolute error
`errSumFour 18 = o(mainFour 18)`) remains as a
strictly-stronger-hypothesis variant, since absolute ⟹ signed
(`HTADFour_of_isLittleO_err`, Phase 23).  Conditional only. -/
theorem A_eighteen_infinite_of_UBAvg_abc_HTAD
    (hUBAvg : UBAveragedHypFour (18 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (18 : ℤ)) :
    (A (18 : ℤ)).Infinite := by
  have hcount := idealCountingHyp_KMN (k := (18 : ℤ)) (by norm_num)
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (18 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp (by norm_num) hcount
  have hsplit : SectorSplitHypFour (18 : ℤ) :=
    sectorSplitHypFour_eighteen_of_forall_primeIdealTheoremHyp_KMN hPIT
  exact A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit
    (by norm_num) (by norm_num) (by norm_num) ⟨9, by norm_num⟩
    hsplit hUBAvg habc hhtad

/-- **Conditional capstone at `k = 36`, signed route**:
`(A 36).Infinite` under exactly three named, open hypotheses:
`UBAveragedHypFour 36` (Phase 80, averaged intermediate Chebotarev
upper bound); `AbcConjecture`; and `HTADFour 36`, the **open signed
hypothesis** `νSumFour - mainFour = o(mainFour)` (Phase 23,
cancellation across primes allowed).  Mirrors the `k = 18` chain with
`SectorSplitHypFour 36` from Phase 82 (HrAll route) and ideal counting
discharged by Phase 90.  The Phase 82 err-route variant
`A_thirtysix_infinite_of_idealCountingHyp_UBAvg_abc` remains as a
strictly-stronger-hypothesis variant (absolute ⟹ signed, Phase 23).
Conditional only. -/
theorem A_thirtysix_infinite_of_UBAvg_abc_HTAD
    (hUBAvg : UBAveragedHypFour (36 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (36 : ℤ)) :
    (A (36 : ℤ)).Infinite := by
  have hcount := idealCountingHyp_KMN (k := (36 : ℤ)) (by norm_num)
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (36 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp (by norm_num) hcount
  have hsplit : SectorSplitHypFour (36 : ℤ) :=
    sectorSplitHypFour_thirtysix_of_forall_primeIdealTheoremHyp_KMN hPIT
  exact A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit
    (by norm_num) (by norm_num) (by norm_num) ⟨18, by norm_num⟩
    hsplit hUBAvg habc hhtad

/-- **Conditional capstone at `k = -6`, signed route**:
`(A -6).Infinite` under exactly three named, open hypotheses:
`UBAveragedHypFour -6` (Phase 80, averaged intermediate Chebotarev
upper bound); `AbcConjecture`; and `HTADFour -6`, the **open signed
hypothesis** `νSumFour - mainFour = o(mainFour)` (Phase 23,
cancellation across primes allowed).  Mirrors the `k = 18` chain with
`SectorSplitHypFour -6` from Phase 82 and ideal counting discharged by
Phase 90 (`idealCountingHyp_KMN`, generic `k ≠ 0`, hence applicable at
negative `k`; `KMN m n (-6)` is formed exactly as in Phase 82).  The
Phase 82 err-route variant
`A_neg_six_infinite_of_idealCountingHyp_UBAvg_abc` remains as a
strictly-stronger-hypothesis variant (absolute ⟹ signed, Phase 23).
Conditional only. -/
theorem A_neg_six_infinite_of_UBAvg_abc_HTAD
    (hUBAvg : UBAveragedHypFour (-6 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-6 : ℤ)) :
    (A (-6 : ℤ)).Infinite := by
  have hcount := idealCountingHyp_KMN (k := (-6 : ℤ)) (by norm_num)
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (-6 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp (by norm_num) hcount
  have hsplit : SectorSplitHypFour (-6 : ℤ) :=
    sectorSplitHypFour_neg_six_of_forall_primeIdealTheoremHyp_KMN hPIT
  exact A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit
    (by norm_num) (by norm_num) (by norm_num) ⟨-3, by norm_num⟩
    hsplit hUBAvg habc hhtad

/-- **Conditional capstone at `k = 30`, signed route**:
`(A 30).Infinite` under exactly three named, open hypotheses:
`UBAveragedHypFour 30` (Phase 80, averaged intermediate Chebotarev
upper bound); `AbcConjecture`; and `HTADFour 30`, the **open signed
hypothesis** `νSumFour - mainFour = o(mainFour)` (Phase 23,
cancellation across primes allowed).  Mirrors the `k = 18` chain with
`SectorSplitHypFour 30` from Phase 82 and ideal counting discharged by
Phase 90.  The Phase 82 err-route variant
`A_thirty_infinite_of_idealCountingHyp_UBAvg_abc` remains as a
strictly-stronger-hypothesis variant (absolute ⟹ signed, Phase 23).
Conditional only. -/
theorem A_thirty_infinite_of_UBAvg_abc_HTAD
    (hUBAvg : UBAveragedHypFour (30 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (30 : ℤ)) :
    (A (30 : ℤ)).Infinite := by
  have hcount := idealCountingHyp_KMN (k := (30 : ℤ)) (by norm_num)
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (30 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp (by norm_num) hcount
  have hsplit : SectorSplitHypFour (30 : ℤ) :=
    sectorSplitHypFour_thirty_of_forall_primeIdealTheoremHyp_KMN hPIT
  exact A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit
    (by norm_num) (by norm_num) (by norm_num) ⟨15, by norm_num⟩
    hsplit hUBAvg habc hhtad

end ProofGen.Erdos479
