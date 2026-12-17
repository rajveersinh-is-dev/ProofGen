module

public import ProofGen.Erdos479.Phase90IdealCounting
public import ProofGen.Erdos479.Phase23HTAD
public import ProofGen.Erdos479.Phase80AvgUB

/-!
# Erdős Problem 479: Phase 92 — signed (HT-AD) capstones

Phase 91 (scout, verified) records that the absolute error clause
`errSumFour k = o(mainFour k)` is heuristically false and is not
derivable from `SectorDensityHypFour k` + `UBAveragedHypFour k`:
`errFour k p` involves the prime divisors `q` of `4^p - k` and the
Dirichlet character sums `T_p(χ)` modulo `d_p = ord_p(4)`, which are
definitionally disjoint from `badFour` / sector membership.
The per-prime Parseval barrier
(`sqrt_mainTermFour_sub_sq_le_errFour`, Phase 21:
`err_p ≥ √(main_p (1 - main_p))` under `ω_p ≤ φ(d_p)`) is sharp as a
lower bound on the absolute error, whereas signed cancellation
across primes is exactly what the project's recorded repair
`HTADFour` (Phase 23) encodes:

`HTADFour k := Asymptotics.IsLittleO Filter.atTop
  (fun X => nuSumFour k X - mainFour k X) (mainFour k)`

i.e. `Σ_{p ≤ X} (ν_p - main_p) = o(Main(X))`, allowing cancellation
across `p` (and across the varying moduli `d_p`).  Phase 23 proves
`HTADFour_of_isLittleO_err` (absolute error ⟹ HT-AD, via the summed
two-sided bound `|νSum - main| ≤ errSum`), so the error route is a
strictly stronger hypothesis than the signed one.

This file rewires the capstones to the signed route, mirroring the
Phase 90 bonus-capstone assembly (`A_six/ten_infinite_of_UBAvg_abc`,
counting discharged) with `herr` replaced by `HTADFour`:

`idealCountingHyp_KMN` (Phase 90, proved)
⟹ `∀`-PIT (Phase 80 bridge
`forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp`)
⟹ `SectorSplitHypFour k` (Phase 76, `k = 6, 10`)
⟹ `SectorChebAvgHypFour k` (Phase 80 definition, paired with
`UBAveragedHypFour k`)
⟹ `SectorDensityHypFour k`
(Phase 80 `SectorDensityHypFour_of_SectorChebAvgHypFour`)
⟹ `Filter.Tendsto (sumInvPrimeFour k) atTop atTop`
(Phase 40 `tendsto_sumInvPrimeFour_of_SectorDensityHypFour`)
⟹ `(solutionSet k).Infinite` (Phase 23
`solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour`,
consuming `AbcConjecture` and `HTADFour k`)
⟹ `(A k).Infinite` via `solutionSet_eq_A`.

Remaining hypotheses in each capstone are exactly
`UBAveragedHypFour k`, `AbcConjecture`, and `HTADFour k` — all open.
The Phase 90 err-route capstones remain available as
strictly-stronger-hypothesis variants (`errSumFour = o(mainFour)`
⟹ `HTADFour` by Phase 23, but not conversely).

The final lemma is an obstruction documentation result: on the
`j = 2` sector, the summed absolute error dominates the summed
Parseval lower bound term-by-term, under the explicit per-prime
hypothesis `ω_p ≤ φ(d_p)` on the sector.  It does **not** disprove
the averaged (signed) clause: the `ω_p ≤ φ(d_p)` hypothesis is an
assumption, not proved on the sector, and the exceptional-weight
issue (primes with large `main_p`, where `√(main (1-main))` is not
large relative to `main`) remains; signed cancellation across
primes is precisely what this lower bound on the absolute error
does not obstruct.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Conditional capstone at `k = 6`, signed route**:
`(A 6).Infinite` under exactly three named, open hypotheses:

1. `hUBAvg` — `UBAveragedHypFour 6`: the averaged intermediate
   Chebotarev upper bound (Phase 80); unproved;
2. `habc` — `AbcConjecture`; unproved;
3. `hhtad` — `HTADFour 6`: the **open signed-equidistribution
   hypothesis** `νSumFour − mainFour = o(mainFour)` (Phase 23),
   i.e. averaged first-moment cancellation across primes/moduli;
   unproved.  It is strictly weaker than the Phase 90 error clause
   `errSumFour 6 = o(mainFour 6)` (absolute ⟹ signed by Phase 23
   `HTADFour_of_isLittleO_err`); the err-route capstone
   `A_six_infinite_of_UBAvg_abc` (Phase 90) remains as a
   strictly-stronger-hypothesis variant.

Ideal counting is discharged unconditionally by Phase 90
(`idealCountingHyp_KMN`), whence `∀`-PIT (Phase 80 bridge),
`SectorSplitHypFour 6` (Phase 76), sector density (Phase 80),
reciprocal divergence (Phase 40), and the Phase 23 HT-AD bridge
to `(solutionSet 6).Infinite`, transported by `solutionSet_eq_A`.
Conditional only; Erdős 479 remains open. -/
theorem A_six_infinite_of_UBAvg_abc_HTAD
    (hUBAvg : UBAveragedHypFour (6 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (6 : ℤ)) :
    (A (6 : ℤ)).Infinite := by
  have hcount := idealCountingHyp_KMN (k := (6 : ℤ)) (by norm_num)
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (6 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp (by norm_num) hcount
  have hsplit : SectorSplitHypFour (6 : ℤ) :=
    sectorSplitHypFour_six_of_forall_primeIdealTheoremHyp_KMN hPIT
  have hden : SectorDensityHypFour (6 : ℤ) :=
    SectorDensityHypFour_of_SectorChebAvgHypFour (by norm_num) (by norm_num)
      ⟨hsplit, hUBAvg⟩
  have htend : Filter.Tendsto (sumInvPrimeFour (6 : ℤ)) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hsol : (solutionSet (6 : ℤ)).Infinite :=
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour
      ⟨3, by norm_num⟩ (by norm_num) habc htend hhtad
  rw [← solutionSet_eq_A (by norm_num : (6 : ℤ) ≠ 1)]
  exact hsol

/-- **Conditional capstone at `k = 10`, signed route**:
`(A 10).Infinite` under exactly three named, open hypotheses:
`UBAveragedHypFour 10` (Phase 80, averaged intermediate
Chebotarev upper bound); `AbcConjecture`; and `HTADFour 10`, the
**open signed-equidistribution hypothesis**
`νSumFour − mainFour = o(mainFour)` (Phase 23, cancellation across
primes allowed).  Mirrors the `k = 6` chain with ideal counting
discharged by Phase 90 and `SectorSplitHypFour 10` from Phase 76.
The Phase 90 err-route variant `A_ten_infinite_of_UBAvg_abc`
(with `errSumFour 10 = o(mainFour 10)`, absolute error) remains as
a strictly-stronger-hypothesis variant, since absolute ⟹ signed
(`HTADFour_of_isLittleO_err`, Phase 23).  Conditional only. -/
theorem A_ten_infinite_of_UBAvg_abc_HTAD
    (hUBAvg : UBAveragedHypFour (10 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (10 : ℤ)) :
    (A (10 : ℤ)).Infinite := by
  have hcount := idealCountingHyp_KMN (k := (10 : ℤ)) (by norm_num)
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (10 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp (by norm_num) hcount
  have hsplit : SectorSplitHypFour (10 : ℤ) :=
    sectorSplitHypFour_ten_of_forall_primeIdealTheoremHyp_KMN hPIT
  have hden : SectorDensityHypFour (10 : ℤ) :=
    SectorDensityHypFour_of_SectorChebAvgHypFour (by norm_num) (by norm_num)
      ⟨hsplit, hUBAvg⟩
  have htend : Filter.Tendsto (sumInvPrimeFour (10 : ℤ)) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hsol : (solutionSet (10 : ℤ)).Infinite :=
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour
      ⟨5, by norm_num⟩ (by norm_num) habc htend hhtad
  rw [← solutionSet_eq_A (by norm_num : (10 : ℤ) ≠ 1)]
  exact hsol

/-- **Sector summed Parseval lower bound (obstruction documentation).**
Under the per-prime hypothesis `ω_p ≤ φ(d_p)` (`omegaFour k p ≤
Nat.totient (ordFour p)`) at every prime of the `j = 2` sector
`sectorLeFour k X` (Phase 40: `(Finset.Icc 0 X).filter
(sectorTwoFour k)`), the summed absolute error dominates the summed
Parseval lower bound term-by-term:
`Σ_{p ∈ sector} √(main_p (1 - main_p)) ≤ Σ_{p ∈ sector} err_p`,
by `Finset.sum_le_sum` applied to Phase 21
`sqrt_mainTermFour_sub_sq_le_errFour` at each sector prime
(sector primes are admissible via
`sectorLeFour_subset_admLeFour`, Phase 40).

This is a machine-checked obstruction to `err = o(main)` read off
the sector subsequence alone.  It does **not** disprove the
averaged clause: (i) the hypothesis `ω_p ≤ φ(d_p)` on the sector is
assumed here, not proved; (ii) the exceptional-weight issue
remains — at primes with `main_p` bounded away from `0`, the bound
`√(main_p (1 - main_p))` need not dominate `main_p`, and signed
cancellation across primes (`HTADFour`) is not obstructed by a
lower bound on the summed *absolute* error.  Honest labelling:
obstruction to the err route on the sector, not a disproof of
HT-AD. -/
theorem sum_sector_errFour_ge_sqrt {k : ℤ} {X : ℕ}
    (hω : ∀ p ∈ sectorLeFour k X,
      omegaFour k p ≤ Nat.totient (ordFour p)) :
    (∑ p ∈ sectorLeFour k X,
        Real.sqrt (mainTermFour k p * (1 - mainTermFour k p))) ≤
      ∑ p ∈ sectorLeFour k X, errFour k p := by
  apply Finset.sum_le_sum
  intro p hp
  have hpAdm : p ∈ admLeFour k X := sectorLeFour_subset_admLeFour k X hp
  have hpAdm' : p ∈ admissibleFourPrimes k := (mem_admLeFour_iff.mp hpAdm).2
  exact sqrt_mainTermFour_sub_sq_le_errFour hpAdm' (hω p hp)

end ProofGen.Erdos479
