module

public import ProofGen.Erdos479.Phase76Capstone
public import ProofGen.Erdos479.Phase79Continuation
public import ProofGen.Erdos479.Phase43Split
public import ProofGen.Erdos479.Phase42LargeTail

/-!
# Erdős Problem 479: Phase 80 — averaged UB rewiring

Phase 41 consumes the per-prime upper bound
`UBPerPrimeHypFour k` (bad counts `≪ π(X)/ℓ²` at every prime level
`y₀ < ℓ ≤ √X · log X`) only through the *summed* estimate
`Σ_{y₀<ℓ≤√X·log X} badFour k X ℓ ≤ (δ/4) · π(X)` (Phase 41,
`SectorDensityHypFour_of_SectorUBHypFour`; Phase 40 §4.5 notes the
weaker averaged form suffices).  The per-prime form is not derivable
from the qualitative `∀`-PIT hypothesis (fixed-field uniformity
only).  This file therefore:

1. defines the averaged hypothesis `UBAveragedHypFour k`
   (`∀ ε > 0, ∃ y₀ ≥ 1, ∃ X₀, ∀ X ≥ X₀,
   Σ_{y₀<ℓ≤√X·log X} badFour k X ℓ ≤ ε · π(X)`), in exactly the
   `Finset.filter` shape produced by `finPass_card_le`
   (Phase 41) — the sum over `(Finset.Icc (y₀+1) X).filter
   (fun ℓ => ℓ.Prime ∧ (ℓ:ℝ) ≤ √X · log X)`;
2. proves the sum is monotone in the cutoff `y₀` (enlarging the
   cutoff shrinks the sum), so witnesses can be enlarged to exceed
   the `SectorSplitHypFour` threshold;
3. proves pointwise ⟹ averaged (`UBAveragedHypFour_of_UBPerPrimeHypFour`,
   via `Σ 1/ℓ² ≤ 1/y₀`, Phase 41 `sum_inv_sq_le`), so the averaged
   hypothesis is genuinely weaker in that direction;
4. proves sector density from `SectorSplitHypFour` + averaged UB
   (`SectorDensityHypFour_of_SectorSplitHypFour_UBAvg`), mirroring
   Phase 41/43 with only the bad-sum step replaced, and the large
   tail discharged unconditionally (Phase 42, `k ∉ {1, -1}`);
5. re-capstones at `k = 6, 10` with the `∀`-PIT hypothesis replaced
   by the Phase 79 ideal-counting hypothesis (per field
   `KMN m n k`, `∃ θ < 1, IdealCountingHyp … θ`) and the per-prime
   UB replaced by the averaged UB.  The remaining hypotheses
   (`IdealCountingHyp` with `θ < 1`, `UBAveragedHypFour`,
   `AbcConjecture`, error `IsLittleO`) are named and open; no
   unconditional infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Averaged upper-bound hypothesis**: for every `ε > 0` there is a
cutoff `y₀ ≥ 1` such that eventually the summed bad count over prime
levels `y₀ < ℓ ≤ √X · log X` is at most `ε · π(X)`.  The sum is in
exactly the filtered-`Icc` shape of `finPass_card_le` (Phase 41). -/
def UBAveragedHypFour (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y₀ X₀ : ℕ, 1 ≤ y₀ ∧ ∀ X ≥ X₀,
    (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
      (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badFour k X ℓ : ℝ)) ≤
      ε * (Nat.primeCounting X : ℝ)

/-- The averaged bad sum shrinks when the cutoff `y₀` grows: the
filtered range for a larger cutoff is a subset of that for a smaller
one.  This is the monotonicity that lets averaged witnesses be
enlarged (e.g. above the `SectorSplitHypFour` threshold). -/
theorem badFourSum_le_of_le {k : ℤ} {X y₀ y₀' : ℕ} (h : y₀ ≤ y₀') :
    (∑ ℓ ∈ (Finset.Icc (y₀' + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badFour k X ℓ : ℝ)) ≤
      ∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badFour k X ℓ : ℝ) := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ℓ hℓ
    obtain ⟨hℓIcc, hℓprime, hℓZ⟩ := Finset.mem_filter.mp hℓ
    have hℓ1 : y₀' + 1 ≤ ℓ := (Finset.mem_Icc.mp hℓIcc).1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hℓIcc).2⟩, hℓprime, hℓZ⟩
  · intro ℓ _ _
    exact Nat.cast_nonneg _

/-- An averaged-UB witness at cutoff `y₀` remains a witness at any
larger cutoff `y₀'` (same `ε` and `X₀`), since the sum shrinks
(`badFourSum_le_of_le`). -/
theorem UBAveragedHypFour_witness_mono {k : ℤ} {ε : ℝ} {y₀ y₀' X₀ : ℕ}
    (h : y₀ ≤ y₀')
    (hw : ∀ X ≥ X₀,
      (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
          (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badFour k X ℓ : ℝ)) ≤
        ε * (Nat.primeCounting X : ℝ)) :
    ∀ X ≥ X₀,
      (∑ ℓ ∈ (Finset.Icc (y₀' + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
          (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badFour k X ℓ : ℝ)) ≤
        ε * (Nat.primeCounting X : ℝ) :=
  fun X hX => le_trans (badFourSum_le_of_le h) (hw X hX)

/-- **Pointwise ⟹ averaged**: the per-prime bound
`badFour k X ℓ ≤ C · π(X)/ℓ²` (`UBPerPrimeHypFour`, Phase 41) implies
the averaged bound, by summing and using `Σ_{ℓ>y₀} 1/ℓ² ≤ 1/y₀`
(Phase 41 `sum_inv_sq_le`), with the cutoff enlarged so
`C/y₀ ≤ ε`.  Hence the averaged hypothesis is the weaker input. -/
theorem UBAveragedHypFour_of_UBPerPrimeHypFour {k : ℤ}
    (h : UBPerPrimeHypFour k) : UBAveragedHypFour k := by
  classical
  obtain ⟨C, hC, y₀u, X₀u, hy₀u, hUB⟩ := h
  intro ε hε
  set y₀ : ℕ := max y₀u (⌈C / ε⌉₊ + 1) with hy₀def
  have hy₀1 : 1 ≤ y₀ := le_trans hy₀u (le_max_left _ _)
  have hy₀u_le : y₀u ≤ y₀ := le_max_left _ _
  have hy₀pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have hCε : C / (y₀ : ℝ) ≤ ε := by
    have hgt : (C / ε) < (y₀ : ℝ) := by
      have h1 : (C / ε) ≤ (⌈C / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈C / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) := by
        rw [hy₀def]
        exact_mod_cast le_max_right y₀u _
      have h3 : (C / ε) < ((⌈C / ε⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1]
      linarith [h2, h3]
    have hlt : C / (y₀ : ℝ) < ε := by
      rw [div_lt_iff₀ hy₀pos]
      have h4 : C < (y₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
      nlinarith [h4]
    exact hlt.le
  refine ⟨y₀, X₀u, hy₀1, fun X hX => ?_⟩
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hle1 : (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badFour k X ℓ : ℝ)) ≤
      ∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X),
        C * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) ^ 2 := by
    apply Finset.sum_le_sum
    intro ℓ hℓ
    obtain ⟨hℓIcc, hℓprime, hℓZ⟩ := Finset.mem_filter.mp hℓ
    exact hUB X hX ℓ hℓprime
      (lt_of_le_of_lt hy₀u_le (Finset.mem_Icc.mp hℓIcc).1) hℓZ
  refine le_trans hle1 ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun ℓ _ _ => by positivity)) ?_
  have heq : ∀ ℓ : ℕ, C * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) ^ 2 =
      (C * (Nat.primeCounting X : ℝ)) * ((1 : ℝ) / (ℓ : ℝ) ^ 2) := by
    intro ℓ
    rw [div_eq_mul_inv, one_div]
  rw [Finset.sum_congr rfl (fun ℓ _ => heq ℓ), ← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_inv_sq_le hy₀1)
    (mul_nonneg hC.le hπnn)) ?_
  have heq2 : C * (Nat.primeCounting X : ℝ) * (1 / (y₀ : ℝ)) =
      (C / (y₀ : ℝ)) * (Nat.primeCounting X : ℝ) := by ring
  rw [heq2]
  exact mul_le_mul_of_nonneg_right hCε hπnn

/-- **Sector density from split densities + averaged UB** (large tail
discharged unconditionally for `k ∉ {1, -1}`, Phase 42).  Mirrors
Phase 41 `SectorDensityHypFour_of_SectorUBHypFour` /
Phase 43 `SectorDensityHypFour_of_SectorChebUBHypFour`: the FinPass
lower bound at the split threshold (Phase 43
`finPass_lower_bound_of_SectorSplitHypFour`, giving `(δ/2)π(X)`),
the averaged bound at `ε = δ/8` (bad-sum budget), and the large tail
at `δ/8` combine via `finPass_card_le` (Phase 41) to
`(δ/4)π(X) ≤` sector count.  The cutoff is `max y₀s y₀a`; the bad sum
there is bounded by the averaged witness at `y₀a` via monotonicity
(`badFourSum_le_of_le`). -/
theorem SectorDensityHypFour_of_SectorSplitHypFour_UBAvg {k : ℤ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hsplit : SectorSplitHypFour k) (havg : UBAveragedHypFour k) :
    SectorDensityHypFour k := by
  classical
  obtain ⟨δ, hδ, y₀s, hy₀s, hfinLB⟩ :=
    finPass_lower_bound_of_SectorSplitHypFour hsplit
  obtain ⟨y₀a, X₀a, _hy₀a1, havgX⟩ := havg (δ / 8) (by linarith)
  set y₀ : ℕ := max y₀s y₀a with hy₀def
  have hy₀s_le : y₀s ≤ y₀ := le_max_left _ _
  have hy₀a_le : y₀a ≤ y₀ := le_max_right _ _
  obtain ⟨X₀fin, hfin⟩ := hfinLB y₀ hy₀s_le
  obtain ⟨X₂, hX₂⟩ := (LargeTailHypFour_of_ne hk1 hkm1) (δ / 8) (by linarith)
  refine ⟨δ / 4, by linarith, max X₀fin (max X₀a X₂), fun X hX => ?_⟩
  have hXfin : X ≥ X₀fin := le_trans (le_max_left _ _) hX
  have hXa : X ≥ X₀a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX2 : X ≥ X₂ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hFinX := hfin X hXfin
  have hLargeX := hX₂ X hX2
  have hbadsum : (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badFour k X ℓ : ℝ)) ≤
      (δ / 8) * (Nat.primeCounting X : ℝ) :=
    le_trans (badFourSum_le_of_le hy₀a_le) (havgX X hXa)
  have hbound := finPass_card_le k X y₀
  linarith [hFinX, hbadsum, hLargeX, hbound]

/-- **Averaged Chebotarev package**: split densities + averaged UB. -/
def SectorChebAvgHypFour (k : ℤ) : Prop :=
  SectorSplitHypFour k ∧ UBAveragedHypFour k

/-- **Sector density from the averaged Chebotarev package** (large
tail discharged for `k ∉ {1, -1}`, Phase 42). -/
theorem SectorDensityHypFour_of_SectorChebAvgHypFour {k : ℤ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (h : SectorChebAvgHypFour k) :
    SectorDensityHypFour k :=
  SectorDensityHypFour_of_SectorSplitHypFour_UBAvg hk1 hkm1 h.1 h.2

/-- **Counting ⟹ `∀`-PIT for KMN fields** (generic `k ≠ 0`): from the
per-field Phase 79 ideal-counting hypothesis (`∃ θ < 1,
IdealCountingHyp (KMN m n k) θ`, in the exact
`@IdealCountingHyp … (numberField_KMN hm hn hk) θ` binder form of
Phase 79 `primeIdealTheoremHyp_KMN_of_idealCountingHyp`) to the
`∀`-PIT form consumed by Phases 74–76. -/
theorem forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hcount : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0), ∃ θ : ℝ, θ < 1 ∧
      @IdealCountingHyp (KMN m n k₀) _ (numberField_KMN hm hn hk₀) θ) :
    ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k₀) _ (numberField_KMN hm hn hk₀) := by
  intro m n hm hn
  obtain ⟨θ, hθ, hθhyp⟩ := hcount m n hm hn
  exact primeIdealTheoremHyp_KMN_of_idealCountingHyp hm hn hk₀ hθ hθhyp

/-- **Conditional capstone at `k = 6`** (Phase 80 form):
`(A 6).Infinite` under exactly four named, unproved hypotheses:

1. `hcount` — per-field ideal counting with error exponent `θ < 1`
   for every `KMN m n 6` (`m, n ≠ 0`), in the Phase 79 binder form;
   unproved (Mathlib has only the `θ = 1` main term);
2. `hUBAvg` — `UBAveragedHypFour 6`: the averaged intermediate
   Chebotarev upper bound; unproved (strictly weaker in direction
   than the per-prime `UBPerPrimeHypFour 6` of Phase 76, by
   `UBAveragedHypFour_of_UBPerPrimeHypFour`);
3. `habc` — `AbcConjecture`; unproved;
4. `herr` — `errSumFour 6 = o(mainFour 6)` at `atTop`; unproved.

Route: Phase 79 counting ⟹ `∀`-PIT ⟹ `SectorSplitHypFour 6`
(Phase 76) ⟹ Phase 80 sector density ⟹ Phase 40 divergence ⟹
Phase 21 infinitude.  Conditional only; Erdős 479 remains open. -/
theorem A_six_infinite_of_idealCountingHyp_UBAvg_abc
    (hcount : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0), ∃ θ : ℝ, θ < 1 ∧
      @IdealCountingHyp (KMN m n (6 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) θ)
    (hUBAvg : UBAveragedHypFour (6 : ℤ))
    (habc : AbcConjecture)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour (6 : ℤ)) (mainFour (6 : ℤ))) :
    (A (6 : ℤ)).Infinite := by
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
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour
      ⟨3, by norm_num⟩ (by norm_num) habc htend herr
  rw [← solutionSet_eq_A (by norm_num : (6 : ℤ) ≠ 1)]
  exact hsol

/-- **Conditional capstone at `k = 10`** (Phase 80 form, bonus):
`(A 10).Infinite` under exactly four named, unproved hypotheses:
per-field `IdealCountingHyp` (`θ < 1`) for every `KMN m n 10`
(Phase 79 binder form); `UBAveragedHypFour 10`; `AbcConjecture`;
`errSumFour 10 = o(mainFour 10)`.  Same proved chain as at `k = 6`
with `SectorSplitHypFour 10` from Phase 76; strictly weaker
hypotheses than the Phase 76 capstone.  Conditional only. -/
theorem A_ten_infinite_of_idealCountingHyp_UBAvg_abc
    (hcount : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0), ∃ θ : ℝ, θ < 1 ∧
      @IdealCountingHyp (KMN m n (10 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) θ)
    (hUBAvg : UBAveragedHypFour (10 : ℤ))
    (habc : AbcConjecture)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour (10 : ℤ)) (mainFour (10 : ℤ))) :
    (A (10 : ℤ)).Infinite := by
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
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour
      ⟨5, by norm_num⟩ (by norm_num) habc htend herr
  rw [← solutionSet_eq_A (by norm_num : (10 : ℤ) ≠ 1)]
  exact hsol

end ProofGen.Erdos479
