module

public import ProofGen.Erdos479.Phase240K2MNSplit
public import ProofGen.Erdos479.Phase240K2MNArith
public import ProofGen.Erdos479.Phase219SectorSplit
public import ProofGen.Erdos479.Phase74SectorDensity
public import ProofGen.Erdos479.Phase90IdealCounting

/-!
# Erdős Problem 479: Phase 240 (density) — FinPass and the sector split at base 2

Base-2 port of the density/FinPass argument of Phases 41–43/74–75 along the
tower `K2MN m n k = ℚ(ζ_l, 2^{1/m}, k^{1/n})` (`l = lcm m n`, Phase 239),
using the splitting characterisation `splitCompletely_K2MN_iff_level240`
(Phase 240) and the degree formula `finrank_K2MN_eq_arithTwo240` (Phase 240).

## What is done

1. `K2MN` is a number field (`numberField_K2MN`) and Galois over `ℚ`
   (`isGalois_K2MN`).
2. `PrimeIdealTheoremHyp (K2MN m n k)` is **proved** for every `m, n ≠ 0`
   (`forall_primeIdealTheoremHyp_K2MN_proved240`): Phase 90 ideal counting
   (`idealCountingHyp_proved`, every number field) through Phase 79
   continuation.  No analytic hypothesis remains here.
3. The level density: `levelCountTwo k X m n ~ π(X)/[K2MN m n k : ℚ]`
   (`tendsto_levelCountTwo_div_primeCounting`), uniformly on finite
   ranges (`sectorDensityUniform_ratio_of_forall_primeIdealTheoremHyp_K2MN`).
4. The base-2 FinPass inclusion–exclusion identity
   (`finPassCard_eq_sum_split_two`) and the sector lower bound
   (`finPass_lower_bound_of_SectorSplitHypTwo`), both unconditional from
   the density clauses.
5. `SectorSplitHypTwo` (the base-2 analogue of `SectorSplitHypFour`) from
   the density components and the δ-clause `DeltaBasePosTwo`.

## Naming note on `DeltaBasePosTwo`

The δ-clause at base 2 is the third component of `SectorSplitHypTwo`: the
alternating sum over prime subsets of the density
`finC2 m n = 1/[K2MN m n k]`.  `DeltaBasePosTwo` is exactly that δ-clause
(the analogue of `DeltaPosFour`, Phase 75).  The finite-base-to-δ
factorisation of Phase 75 (`DeltaBasePosFour → DeltaTailHypFour →
DeltaPosFour`) additionally needs `d2arithTwo`-invariance at odd primes
`q ∤ k`, which is not proved here; it is the named `Prop`
`D2InvAtPrimeTwo` below, and the conditional step is kept.

No infinitude claim is made: Erdős 479 is **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-! ## 1. Instances for `K2MN`: number field and Galois over `ℚ` -/

/-- `K2MN m n k` is finite-dimensional over `ℚ` (integral generators). -/
theorem finiteDimensional_K2MN {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    FiniteDimensional ℚ (K2MN m n k) := by
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  exact IntermediateField.finiteDimensional_adjoin (fun x hx => by
    simp only [K2MN, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact (isIntegral_zetaC hl).pow 2
    · rw [twoC_eq_alphaC]
      exact isIntegral_alphaC hm
    · rw [kC_eq_betaC_sq]
      exact (isIntegral_betaC hn hk).pow 2)

/-- `K2MN m n k` is a number field. -/
theorem numberField_K2MN {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    NumberField (K2MN m n k) := by
  haveI := finiteDimensional_K2MN hm hn hk
  exact NumberField.of_module_finite ℚ _

/-- **`K2MN m n k` is Galois over `ℚ`**: it is the splitting field of
`X^l - 1`, `X^m - 2`, `X^n - k` (all roots are `ζ_l`-multiples of the
chosen ones), so `isGalois_of_splits` applies. -/
theorem isGalois_K2MN {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (K2MN m n k)] : IsGalois ℚ (K2MN m n k) := by
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hz_mem : zeta2C (Nat.lcm m n) ∈ K2MN m n k :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  have h2_mem : twoC m ∈ K2MN m n k :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  have hk_mem : kC n k ∈ K2MN m n k :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  refine isGalois_of_splits rfl (fun x hx => ?_)
  simp only [K2MN, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · -- `ζ_l`: `N = l`, `a = 1`
    refine ⟨(isIntegral_zetaC hl).pow 2, ?_⟩
    have hpow : (zeta2C (Nat.lcm m n)) ^ Nat.lcm m n = 1 := (zeta2C_prim hl).pow_eq_one
    exact splits_minpoly_radical (r := zeta2C (Nat.lcm m n)) (η := zeta2C (Nat.lcm m n))
      (N := Nat.lcm m n) hl (zeta2C_prim hl) 1 one_ne_zero (by rw [map_one]; exact hpow)
      hz_mem hz_mem
  · -- `2^{1/m}`: `N = m`, `a = 2`, `η = ζ_l^{l/m}`
    refine ⟨?_, ?_⟩
    · rw [twoC_eq_alphaC]
      exact isIntegral_alphaC hm
    exact splits_minpoly_radical (r := twoC m)
      (η := (zeta2C (Nat.lcm m n)) ^ (Nat.lcm m n / m)) (N := m) hm
      ((zeta2C_prim hl).pow (n := Nat.lcm m n) (a := Nat.lcm m n / m) (b := m)
        (Nat.pos_of_ne_zero hl)
        (Nat.div_mul_cancel (Nat.dvd_lcm_left m n)).symm)
      2 (by norm_num) (by rw [twoC_pow hm]; simp) h2_mem (pow_mem hz_mem _)
  · -- `k^{1/n}`: `N = n`, `a = k`, `η = ζ_l^{l/n}`
    refine ⟨?_, ?_⟩
    · rw [kC_eq_betaC_sq]
      exact (isIntegral_betaC hn hk).pow 2
    exact splits_minpoly_radical (r := kC n k)
      (η := (zeta2C (Nat.lcm m n)) ^ (Nat.lcm m n / n)) (N := n) hn
      ((zeta2C_prim hl).pow (n := Nat.lcm m n) (a := Nat.lcm m n / n) (b := n)
        (Nat.pos_of_ne_zero hl)
        (Nat.div_mul_cancel (Nat.dvd_lcm_right m n)).symm)
      (k : ℚ) (by exact_mod_cast hk) (by rw [kC_pow hn hk]; simp) hk_mem (pow_mem hz_mem _)

/-! ## 2. PIT for `K2MN` is a theorem (Phase 90 counting + Phase 79) -/

/-- **PIT for `K2MN m n k`, proved**: Phase 90 ideal counting for every
number field, through Phase 79 continuation. -/
theorem primeIdealTheoremHyp_K2MN_of_idealCounting {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) :
    @PrimeIdealTheoremHyp (K2MN m n k) _ (numberField_K2MN hm hn hk) := by
  haveI := finiteDimensional_K2MN hm hn hk
  have hd : (0 : ℝ) < (Module.finrank ℚ (K2MN m n k) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hθ : 1 - (Module.finrank ℚ (K2MN m n k) : ℝ)⁻¹ < 1 := by
    have hpos : 0 < (Module.finrank ℚ (K2MN m n k) : ℝ)⁻¹ := inv_pos.mpr hd
    linarith
  exact @primeIdealTheoremHyp_of_idealCountingHyp (K2MN m n k) _
    (numberField_K2MN hm hn hk) (1 - (Module.finrank ℚ (K2MN m n k) : ℝ)⁻¹) hθ
    (@idealCountingHyp_proved (K2MN m n k) _ (numberField_K2MN hm hn hk))

/-- The `∀ m n` PIT form consumed by the density argument, proved. -/
theorem forall_primeIdealTheoremHyp_K2MN_proved240 {k : ℤ} (hk : k ≠ 0) :
    ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (K2MN m n k) _ (numberField_K2MN hm hn hk) :=
  fun m n hm hn => primeIdealTheoremHyp_K2MN_of_idealCounting hm hn hk

/-! ## 3. Split density and level density for `K2MN` -/

/-- Split-prime density for `K2MN` from PIT (Phase 45 isolation, Galois). -/
theorem tendsto_split_density_K2MN {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) [NumberField (K2MN m n k)]
    (hPIT : PrimeIdealTheoremHyp (K2MN m n k)) :
    Filter.Tendsto (fun X : ℕ => ((splitPrimesLe (K2MN m n k) X).card : ℝ) /
      (Nat.primeCounting X : ℝ)) Filter.atTop
      (𝓝 (1 / (Module.finrank ℚ (K2MN m n k) : ℝ))) :=
  @tendsto_split_density (K2MN m n k) _ _ (isGalois_K2MN hm hn hk) hPIT

/-- Level counts `M_{m,n}(X)` at base 2: primes `p ≤ X` (`p ≥ 3`) with
`m, n ∣ p-1` and `2^{(p-1)/m} ≡ k^{(p-1)/n} ≡ 1 (mod p)`. -/
noncomputable def levelCountTwo (k : ℤ) (X m n : ℕ) : ℕ :=
  ((Finset.Icc 3 X).filter (fun p => p.Prime ∧ m ∣ p - 1 ∧ n ∣ p - 1 ∧
    (2 : ZMod p) ^ ((p - 1) / m) = 1 ∧
    (k : ZMod p) ^ ((p - 1) / n) = 1)).card

/-- The norm over `ℤ` of a nonzero ring-of-integers element is nonzero
(reused from Phase 74's argument). -/
theorem algebraNorm_ringOfIntegers_ne_zero_240 {F : Type*} [Field F] [NumberField F]
    {d : 𝓞 F} (hd : d ≠ 0) : Algebra.norm ℤ d ≠ 0 := by
  intro h0
  have hloc := Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := F) d
  rw [h0, map_zero] at hloc
  have hdF : (d : F) ≠ 0 := by exact_mod_cast hd
  have hmap : algebraMap (𝓞 F) F d = (d : F) := rfl
  rw [hmap] at hloc
  have h1 : Algebra.norm ℚ ((d : F) * (d : F)⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hdF]
    exact map_one _
  rw [map_mul, hloc, zero_mul] at h1
  exact zero_ne_one h1

/-- Counting bridge at base 2: `levelCountTwo` and the completely-split
prime count in `K2MN` differ by a constant independent of `X`
(Phase 240 splitting characterisation + finite exceptional set). -/
theorem exists_abs_levelCountTwo_sub_split_card_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) [NumberField (Fcyc2 m n k)] [NumberField (Falpha2 m n k)]
    [NumberField (K2MN m n k)] :
    ∃ C : ℕ, ∀ X : ℕ,
      |(levelCountTwo k X m n : ℤ) -
        ((splitPrimesLe (K2MN m n k) X).card : ℤ)| ≤ (C : ℤ) := by
  obtain ⟨dα, dβ, hdα0, hdβ0, hiff⟩ := splitCompletely_K2MN_iff_level240 hm hn hk
  set E : Finset ℕ := (2 * Nat.lcm m n).primeFactors ∪ k.natAbs.primeFactors ∪
    (Algebra.norm ℤ dα).natAbs.primeFactors ∪
    (Algebra.norm ℤ dβ).natAbs.primeFactors ∪
    (NumberField.discr (K2MN m n k)).natAbs.primeFactors with hEdef
  have hlcm : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have h2lcm : (2 * Nat.lcm m n) ≠ 0 := mul_ne_zero (by norm_num) hlcm
  have hkabs : k.natAbs ≠ 0 := fun h => hk (Int.natAbs_eq_zero.mp h)
  have hα0 : (Algebra.norm ℤ dα).natAbs ≠ 0 :=
    fun h => algebraNorm_ringOfIntegers_ne_zero_240 hdα0 (Int.natAbs_eq_zero.mp h)
  have hβ0 : (Algebra.norm ℤ dβ).natAbs ≠ 0 :=
    fun h => algebraNorm_ringOfIntegers_ne_zero_240 hdβ0 (Int.natAbs_eq_zero.mp h)
  have hdiscrabs : (NumberField.discr (K2MN m n k)).natAbs ≠ 0 :=
    fun h => NumberField.discr_ne_zero (K2MN m n k) (Int.natAbs_eq_zero.mp h)
  have h2E : (2 : ℕ) ∈ E := by
    have h2mem : (2 : ℕ) ∈ (2 * Nat.lcm m n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 _, h2lcm⟩
    simp only [hEdef, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl h2mem)))
  have hiffp : ∀ {p : ℕ} (hp : p.Prime), p ∉ E →
      (splitCompletely (K2MN m n k) p ↔ levelPred2 m n k p) := by
    intro p hp hpE
    simp only [hEdef, Finset.mem_union, not_or] at hpE
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hpE
    refine hiff hp
      (fun hd => h1 (Nat.mem_primeFactors.mpr ⟨hp, hd, h2lcm⟩))
      (fun hd => h2 (Nat.mem_primeFactors.mpr ⟨hp, hd, hkabs⟩))
      (fun hd => h3 (Nat.mem_primeFactors.mpr ⟨hp, hd, hα0⟩))
      (fun hd => h4 (Nat.mem_primeFactors.mpr ⟨hp, hd, hβ0⟩))
      (fun hd => h5 (Nat.mem_primeFactors.mpr ⟨hp, by
        have h := Int.natAbs_dvd_natAbs.mpr hd
        simpa using h, hdiscrabs⟩))
  refine ⟨E.card, fun X => ?_⟩
  set A : Finset ℕ := (Finset.Icc 3 X).filter (fun p => p.Prime ∧ m ∣ p - 1 ∧
    n ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / m) = 1 ∧
    (k : ZMod p) ^ ((p - 1) / n) = 1) with hAdef
  set B : Finset ℕ := splitPrimesLe (K2MN m n k) X with hBdef
  have hAcard : levelCountTwo k X m n = A.card := by
    unfold levelCountTwo
    rw [← hAdef]
  have hsubA : A ⊆ B ∪ E := by
    intro p hpA
    simp only [hAdef, Finset.mem_filter, Finset.mem_Icc] at hpA
    obtain ⟨⟨hp3, hpX⟩, hprime, hm2, hn2, h2pow, hkpow⟩ := hpA
    by_cases hpE : p ∈ E
    · exact Finset.mem_union.mpr (Or.inr hpE)
    · apply Finset.mem_union.mpr
      left
      rw [hBdef]
      unfold splitPrimesLe
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, hpX⟩, hprime, ?_⟩
      have hlevel : levelPred2 m n k p := ⟨hprime, hm2, hn2, h2pow, hkpow⟩
      exact (hiffp hprime hpE).mpr hlevel
  have hsubB : B ⊆ A ∪ E := by
    intro p hpB
    rw [hBdef] at hpB
    unfold splitPrimesLe at hpB
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hpB
    obtain ⟨⟨hp0, hpX⟩, hprime, hsplit⟩ := hpB
    by_cases hpE : p ∈ E
    · exact Finset.mem_union.mpr (Or.inr hpE)
    · apply Finset.mem_union.mpr
      left
      rw [hAdef]
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hpne2 : p ≠ 2 := by
        intro h
        apply hpE
        rw [h]
        exact h2E
      have hp3 : 3 ≤ p := by
        have h2le := hprime.two_le
        omega
      exact ⟨⟨hp3, hpX⟩, (hiffp hprime hpE).mp hsplit⟩
  have hAleA : A.card ≤ B.card + E.card :=
    le_trans (Finset.card_le_card hsubA) (Finset.card_union_le B E)
  have hBleA : B.card ≤ A.card + E.card :=
    le_trans (Finset.card_le_card hsubB) (Finset.card_union_le A E)
  rw [hAcard]
  have h1z : (A.card : ℤ) ≤ (B.card : ℤ) + (E.card : ℤ) := by exact_mod_cast hAleA
  have h2z : (B.card : ℤ) ≤ (A.card : ℤ) + (E.card : ℤ) := by exact_mod_cast hBleA
  rw [abs_le]
  constructor <;> linarith

/-- Level-count ratio limit at base 2: `levelCountTwo k X m n / π(X)`
tends to `1/[K2MN m n k : ℚ]` under PIT for `K2MN m n k`. -/
theorem tendsto_levelCountTwo_div_primeCounting {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) [NumberField (Fcyc2 m n k)] [NumberField (Falpha2 m n k)]
    [NumberField (K2MN m n k)] (hPIT : PrimeIdealTheoremHyp (K2MN m n k)) :
    Filter.Tendsto (fun X : ℕ => (levelCountTwo k X m n : ℝ) /
      (Nat.primeCounting X : ℝ)) Filter.atTop
      (𝓝 (1 / (Module.finrank ℚ (K2MN m n k) : ℝ))) := by
  obtain ⟨C, hC⟩ := exists_abs_levelCountTwo_sub_split_card_le hm hn hk
  have hsplit := tendsto_split_density_K2MN hm hn hk hPIT
  have hπtop : Filter.Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ))
      Filter.atTop Filter.atTop := by
    simpa [Function.comp_def] using
      tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have hCπ : Filter.Tendsto (fun X : ℕ => (C : ℝ) / (Nat.primeCounting X : ℝ))
      Filter.atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hπtop).const_mul (C : ℝ)
    simpa [div_eq_mul_inv] using h
  have hπpos : ∀ᶠ X : ℕ in Filter.atTop, (0 : ℝ) < (Nat.primeCounting X : ℝ) :=
    (hπtop.eventually_ge_atTop 1).mono fun X hX => lt_of_lt_of_le zero_lt_one hX
  have hdiffbound : ∀ᶠ X : ℕ in Filter.atTop,
      |(levelCountTwo k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
        ((splitPrimesLe (K2MN m n k) X).card : ℝ) / (Nat.primeCounting X : ℝ)| ≤
        (C : ℝ) / (Nat.primeCounting X : ℝ) := by
    filter_upwards [hπpos] with X hπX
    have hbridgeR : |(levelCountTwo k X m n : ℝ) -
        ((splitPrimesLe (K2MN m n k) X).card : ℝ)| ≤ (C : ℝ) := by
      have h := hC X
      exact_mod_cast h
    have heq : |(levelCountTwo k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
          ((splitPrimesLe (K2MN m n k) X).card : ℝ) / (Nat.primeCounting X : ℝ)| =
        |(levelCountTwo k X m n : ℝ) -
            ((splitPrimesLe (K2MN m n k) X).card : ℝ)| /
            (Nat.primeCounting X : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hπX]
    rw [heq]
    exact (div_le_div_iff_of_pos_right hπX).mpr hbridgeR
  have hdiff : Filter.Tendsto (fun X : ℕ =>
      (levelCountTwo k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
        ((splitPrimesLe (K2MN m n k) X).card : ℝ) / (Nat.primeCounting X : ℝ))
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun X : ℕ => -((C : ℝ) / (Nat.primeCounting X : ℝ)))
      (h := fun X : ℕ => (C : ℝ) / (Nat.primeCounting X : ℝ)) ?_ hCπ ?_ ?_
    · simpa using hCπ.neg
    · filter_upwards [hdiffbound] with X hX
      exact (abs_le.mp hX).1
    · filter_upwards [hdiffbound] with X hX
      exact (abs_le.mp hX).2
  rw [show (fun X : ℕ => (levelCountTwo k X m n : ℝ) / (Nat.primeCounting X : ℝ)) =
      (fun X : ℕ => ((splitPrimesLe (K2MN m n k) X).card : ℝ) /
          (Nat.primeCounting X : ℝ) +
        ((levelCountTwo k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
          ((splitPrimesLe (K2MN m n k) X).card : ℝ) /
            (Nat.primeCounting X : ℝ))) from
    funext fun X => by ring]
  simpa using hsplit.add hdiff

/-- Level count at `m = 0` vanishes. -/
theorem levelCountTwo_eq_zero_of_m_eq_zero {k : ℤ} {X n : ℕ} :
    levelCountTwo k X 0 n = 0 := by
  unfold levelCountTwo
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro p hp hcond
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp).1
  have hz : p - 1 = 0 := Nat.eq_zero_of_zero_dvd hcond.2.1
  omega

/-- Level count at `n = 0` vanishes. -/
theorem levelCountTwo_eq_zero_of_n_eq_zero {k : ℤ} {X m : ℕ} :
    levelCountTwo k X m 0 = 0 := by
  unfold levelCountTwo
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro p hp hcond
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp).1
  have hz : p - 1 = 0 := Nat.eq_zero_of_zero_dvd hcond.2.2.1
  omega

set_option linter.style.haveILetI false in
/-- Uniform ratio form over `m, n ≤ M` at base 2 (finite maximum of
field-dependent thresholds). -/
theorem sectorDensityUniform_ratio_of_forall_primeIdealTheoremHyp_K2MN {k : ℤ} (hk : k ≠ 0)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (K2MN m n k) _ (numberField_K2MN hm hn hk))
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M, m ≠ 0 → n ≠ 0 →
      |(levelCountTwo k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
        1 / (Module.finrank ℚ (K2MN m n k) : ℝ)| ≤ ε := by
  set S : Finset (ℕ × ℕ) := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M) with hSdef
  have hev : ∀ᶠ X : ℕ in Filter.atTop, ∀ mn ∈ S,
      |(levelCountTwo k X mn.1 mn.2 : ℝ) / (Nat.primeCounting X : ℝ) -
        1 / (Module.finrank ℚ (K2MN mn.1 mn.2 k) : ℝ)| ≤ ε := by
    rw [Finset.eventually_all]
    rintro ⟨m, n⟩ hmn
    simp only [hSdef, Finset.mem_product, Finset.mem_Icc] at hmn
    obtain ⟨⟨hm1, -⟩, ⟨hn1, -⟩⟩ := hmn
    have hm : m ≠ 0 := by omega
    have hn : n ≠ 0 := by omega
    letI : NumberField (K2MN m n k) := numberField_K2MN hm hn hk
    letI : NumberField (Fcyc2 m n k) := numberField_fcyc2 hm hn k
    letI : NumberField (Falpha2 m n k) := numberField_falpha2 hm hn hk
    have hPITmn : PrimeIdealTheoremHyp (K2MN m n k) := hPIT m n hm hn
    have hlim := tendsto_levelCountTwo_div_primeCounting hm hn hk hPITmn
    have hball := hlim.eventually (Metric.ball_mem_nhds
      (1 / (Module.finrank ℚ (K2MN m n k) : ℝ)) hε)
    filter_upwards [hball] with X hX
    have hdist : dist ((levelCountTwo k X m n : ℝ) / (Nat.primeCounting X : ℝ))
        (1 / (Module.finrank ℚ (K2MN m n k) : ℝ)) < ε := Metric.mem_ball.mp hX
    rw [Real.dist_eq] at hdist
    exact hdist.le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun X hX m hmM n hnM hm0 hn0 => ?_⟩
  have hmem : (m, n) ∈ S := by
    simp only [hSdef, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by omega, hmM⟩, ⟨by omega, hnM⟩⟩
  exact hX₀ X hX (m, n) hmem

/-- Density `c(m,n) = 1/[K2MN m n k : ℚ]` for `m,n ≠ 0`, zero on the axes. -/
noncomputable def finC2 (k : ℤ) (m n : ℕ) : ℝ :=
  if m = 0 ∨ n = 0 then 0
  else 1 / (Module.finrank ℚ (K2MN m n k) : ℝ)

theorem finC2_apply_of_ne_zero {k : ℤ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    finC2 k m n = 1 / (Module.finrank ℚ (K2MN m n k) : ℝ) := by
  unfold finC2
  rw [ite_eq_right (by simp [hm, hn])]

/-- Density clauses 1–2 at base 2, for the explicit density `finC2`. -/
theorem finC2_density_components {k : ℤ} (hk : k ≠ 0)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (K2MN m n k) _ (numberField_K2MN hm hn hk)) :
    (∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ finC2 k m n) ∧
    (∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M,
      |(levelCountTwo k X m n : ℝ) - finC2 k m n * (Nat.primeCounting X : ℝ)| ≤
        ε * (Nat.primeCounting X : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro m n hm1 hn1
    rw [finC2_apply_of_ne_zero (by omega) (by omega)]
    positivity
  · intro M ε hε
    obtain ⟨X₀, hX₀⟩ :=
      sectorDensityUniform_ratio_of_forall_primeIdealTheoremHyp_K2MN hk hPIT M hε
    refine ⟨max X₀ 2, fun X hX m hmM n hnM => ?_⟩
    have hX₀le : X₀ ≤ X := le_trans (le_max_left X₀ 2) hX
    have hX2 : 2 ≤ X := le_trans (le_max_right X₀ 2) hX
    have hπpos : (0 : ℝ) < (Nat.primeCounting X : ℝ) := by
      have h1 : 0 < Nat.primeCounting X := by
        have h2 : Nat.primeCounting 2 = 1 := by decide
        have h3 := Nat.monotone_primeCounting hX2
        omega
      exact_mod_cast h1
    have hπne : (Nat.primeCounting X : ℝ) ≠ 0 := ne_of_gt hπpos
    by_cases hz : m = 0 ∨ n = 0
    · have hlevel : levelCountTwo k X m n = 0 := by
        rcases hz with rfl | rfl
        · exact levelCountTwo_eq_zero_of_m_eq_zero
        · exact levelCountTwo_eq_zero_of_n_eq_zero
      have hfin0 : finC2 k m n = 0 := by
        unfold finC2
        rw [ite_eq_left hz]
      simp [hlevel, hfin0, mul_nonneg hε.le hπpos.le]
    · have hm0 : m ≠ 0 := fun h => hz (Or.inl h)
      have hn0 : n ≠ 0 := fun h => hz (Or.inr h)
      have hratio := hX₀ X hX₀le m hmM n hnM hm0 hn0
      rw [finC2_apply_of_ne_zero hm0 hn0]
      have hfac : (levelCountTwo k X m n : ℝ) -
            (1 / (Module.finrank ℚ (K2MN m n k) : ℝ)) *
              (Nat.primeCounting X : ℝ) =
          (Nat.primeCounting X : ℝ) *
            ((levelCountTwo k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
              1 / (Module.finrank ℚ (K2MN m n k) : ℝ)) := by
        field_simp
      rw [hfac, abs_mul, abs_of_pos hπpos]
      have hle := mul_le_mul_of_nonneg_left hratio hπpos.le
      rwa [mul_comm (Nat.primeCounting X : ℝ) ε] at hle

/-- Density clauses (1–2) of `SectorSplitHypTwo`. -/
def SectorSplitDensityTwo (k : ℤ) : Prop :=
  ∃ c : ℕ → ℕ → ℝ, (∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ c m n) ∧
  (∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M,
    |(levelCountTwo k X m n : ℝ) - c m n * (Nat.primeCounting X : ℝ)| ≤
      ε * (Nat.primeCounting X : ℝ))

/-- Density clauses (1–2) at base 2 hold with `c = finC2`. -/
theorem sectorSplitDensityTwo_finC2 {k : ℤ} (hk : k ≠ 0)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (K2MN m n k) _ (numberField_K2MN hm hn hk)) :
    SectorSplitDensityTwo k :=
  ⟨finC2 k, finC2_density_components hk hPIT⟩

/-! ## 4. The base-2 FinPass set and its inclusion–exclusion identity -/

/-- Finite pass set at base 2: primes `p ≤ X` with `2^{p-1} ≡ k^{p-1} ≡ 1`
and no bad small prime level `ℓ ≤ y₀` (`ℓ ∣ p-1` and
`2^{(p-1)/ℓ} ≡ 1`, resp. `k^{(p-1)/ℓ} ≡ 1`). -/
noncomputable def finPassTwo (k : ℤ) (X y₀ : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧
    (2 : ZMod p) ^ (p - 1) = 1 ∧ (k : ZMod p) ^ (p - 1) = 1 ∧
    ∀ ℓ : ℕ, ℓ ≤ y₀ → ℓ.Prime →
      ¬ (ℓ ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / ℓ) = 1) ∧
      ¬ (ℓ ∣ p - 1 ∧ (k : ZMod p) ^ ((p - 1) / ℓ) = 1))

/-- Per-prime FinPass indicator at base 2 as finite inclusion–exclusion sum. -/
theorem finPass_indicator_eq_two {k : ℤ} {X y₀ p : ℕ} (hp3 : 3 ≤ p) (hpX : p ≤ X) :
    (if p ∈ finPassTwo k X y₀ then (1 : ℤ) else 0) =
    ∑ S4 ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
      (-1 : ℤ) ^ (S4.card + Sk.card) *
      (if p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ p - 1 ∧ (∏ ℓ ∈ Sk, ℓ) ∣ p - 1 ∧
        (2 : ZMod p) ^ ((p - 1) / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
        (k : ZMod p) ^ ((p - 1) / (∏ ℓ ∈ Sk, ℓ)) = 1 then (1 : ℤ) else 0) := by
  classical
  set t : ℕ := p - 1 with htdef
  have ht1 : 1 ≤ t := by omega
  by_cases hprime : p.Prime
  · by_cases hbase : (2 : ZMod p) ^ t = 1 ∧ (k : ZMod p) ^ t = 1
    · obtain ⟨h4t, hkt⟩ := hbase
      have hmem : p ∈ finPassTwo k X y₀ ↔
          ∀ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime),
            ¬ (ℓ ∣ t ∧ (2 : ZMod p) ^ (t / ℓ) = 1) ∧
            ¬ (ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1) := by
        constructor
        · intro h
          obtain ⟨-, -, -, -, hsmall⟩ := Finset.mem_filter.mp h
          intro ℓ hℓP
          obtain ⟨hℓIcc, hℓprime⟩ := Finset.mem_filter.mp hℓP
          obtain ⟨hℓ2, hℓy⟩ := Finset.mem_Icc.mp hℓIcc
          exact hsmall ℓ hℓy hℓprime
        · intro hsmall
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpX⟩, hprime,
            h4t, hkt, ?_⟩
          intro ℓ hℓy hℓprime
          exact hsmall ℓ (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hℓprime.two_le, hℓy⟩, hℓprime⟩)
      -- indicator of membership = product form
      have hprod_eq : (if p ∈ finPassTwo k X y₀ then (1 : ℤ) else 0) =
          (∏ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime),
            (1 - (if ℓ ∣ t ∧ (2 : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0))) *
          (∏ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime),
            (1 - (if ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0))) := by
        by_cases hall : ∀ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime),
            ¬ (ℓ ∣ t ∧ (2 : ZMod p) ^ (t / ℓ) = 1) ∧
            ¬ (ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1)
        · rw [if_pos (hmem.mpr hall)]
          rw [Finset.prod_eq_one (fun ℓ hℓ => by
            rw [if_neg (hall ℓ hℓ).1]; simp),
            Finset.prod_eq_one (fun ℓ hℓ => by
            rw [if_neg (hall ℓ hℓ).2]; simp)]
          simp
        · rw [if_neg (fun h => hall (hmem.mp h))]
          push Not at hall
          obtain ⟨ℓ, hℓS, hbad⟩ := hall
          by_cases hA : ℓ ∣ t ∧ (2 : ZMod p) ^ (t / ℓ) = 1
          · have h0 : (∏ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime),
                (1 - (if ℓ ∣ t ∧ (2 : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0))) = 0 := by
              apply Finset.prod_eq_zero hℓS
              rw [if_pos hA]
              simp
            rw [h0]
            simp
          · have h0 : (∏ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime),
                (1 - (if ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0))) = 0 := by
              apply Finset.prod_eq_zero hℓS
              rw [if_pos (hbad (fun hℓt h4eq => hA ⟨hℓt, h4eq⟩))]
              simp
            rw [h0]
            simp
      rw [hprod_eq, prod_one_sub_eq_sum_powerset, prod_one_sub_eq_sum_powerset,
        Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro S4 hS4
      apply Finset.sum_congr rfl
      intro Sk hSk
      have hS4sub : S4 ⊆ ((Finset.Icc 2 y₀).filter Nat.Prime) := Finset.mem_powerset.mp hS4
      have hSksub : Sk ⊆ ((Finset.Icc 2 y₀).filter Nat.Prime) := Finset.mem_powerset.mp hSk
      have hprimeS4 : ∀ ℓ ∈ S4, ℓ.Prime :=
        fun ℓ hℓ => (Finset.mem_filter.mp (hS4sub hℓ)).2
      have hprimeSk : ∀ ℓ ∈ Sk, ℓ.Prime :=
        fun ℓ hℓ => (Finset.mem_filter.mp (hSksub hℓ)).2
      have hprod4 : (∏ ℓ ∈ S4,
          (if ℓ ∣ t ∧ (2 : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0)) =
          if (∏ ℓ ∈ S4, ℓ) ∣ t ∧ (2 : ZMod p) ^ (t / (∏ ℓ ∈ S4, ℓ)) = 1 then
            (1 : ℤ) else 0 := by
        by_cases hallR : (∏ ℓ ∈ S4, ℓ) ∣ t ∧ (2 : ZMod p) ^ (t / (∏ ℓ ∈ S4, ℓ)) = 1
        · rw [if_pos hallR]
          exact Finset.prod_eq_one (fun ℓ hℓ =>
            if_pos ((radCondEquiv (2 : ZMod p) h4t hprimeS4).mpr hallR ℓ hℓ))
        · rw [if_neg hallR]
          have hna : ¬ ∀ ℓ ∈ S4, ℓ ∣ t ∧ (2 : ZMod p) ^ (t / ℓ) = 1 :=
            fun hall => hallR ((radCondEquiv (2 : ZMod p) h4t hprimeS4).mp hall)
          push Not at hna
          obtain ⟨ℓ, hℓS, hℓbad⟩ := hna
          exact Finset.prod_eq_zero hℓS (if_neg (fun h => hℓbad h.1 h.2))
      have hprodk : (∏ ℓ ∈ Sk,
          (if ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0)) =
          if (∏ ℓ ∈ Sk, ℓ) ∣ t ∧ (k : ZMod p) ^ (t / (∏ ℓ ∈ Sk, ℓ)) = 1 then
            (1 : ℤ) else 0 := by
        by_cases hallR : (∏ ℓ ∈ Sk, ℓ) ∣ t ∧ (k : ZMod p) ^ (t / (∏ ℓ ∈ Sk, ℓ)) = 1
        · rw [if_pos hallR]
          exact Finset.prod_eq_one (fun ℓ hℓ =>
            if_pos ((radCondEquiv (k : ZMod p) hkt hprimeSk).mpr hallR ℓ hℓ))
        · rw [if_neg hallR]
          have hna : ¬ ∀ ℓ ∈ Sk, ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1 :=
            fun hall => hallR ((radCondEquiv (k : ZMod p) hkt hprimeSk).mp hall)
          push Not at hna
          obtain ⟨ℓ, hℓS, hℓbad⟩ := hna
          exact Finset.prod_eq_zero hℓS (if_neg (fun h => hℓbad h.1 h.2))
      rw [hprod4, hprodk, pow_add]
      by_cases hA : (∏ ℓ ∈ S4, ℓ) ∣ t ∧ (2 : ZMod p) ^ (t / (∏ ℓ ∈ S4, ℓ)) = 1 <;>
        by_cases hB : (∏ ℓ ∈ Sk, ℓ) ∣ t ∧ (k : ZMod p) ^ (t / (∏ ℓ ∈ Sk, ℓ)) = 1 <;>
        simp only [hprime, hA, hB, if_true, if_false, true_and, and_true, false_and,
          and_false, mul_one, mul_zero, zero_mul] <;> try ring <;>
          rw [if_neg (fun h => by
            rcases h with ⟨h1, h2, h3, h4⟩
            tauto)] <;> ring
    · have hmem : p ∉ finPassTwo k X y₀ := by
        intro h
        exact hbase ⟨(Finset.mem_filter.mp h).2.2.1, (Finset.mem_filter.mp h).2.2.2.1⟩
      rw [if_neg hmem]
      symm
      apply Finset.sum_eq_zero
      intro S4 _
      apply Finset.sum_eq_zero
      intro Sk _
      have hkey : ∀ (g : ZMod p) (m : ℕ), m ∣ t → g ^ (t / m) = 1 → g ^ t = 1 := by
        intro g m hm hg
        rw [← Nat.div_mul_cancel hm, pow_mul, hg, one_pow]
      have hcondfalse : ¬ (p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ t ∧ (∏ ℓ ∈ Sk, ℓ) ∣ t ∧
          (2 : ZMod p) ^ (t / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
          (k : ZMod p) ^ (t / (∏ ℓ ∈ Sk, ℓ)) = 1) := by
        intro h
        exact hbase ⟨hkey (2 : ZMod p) _ h.2.1 h.2.2.2.1,
          hkey (k : ZMod p) _ h.2.2.1 h.2.2.2.2⟩
      simp [hcondfalse]
  · have hmem : p ∉ finPassTwo k X y₀ :=
      fun h => hprime (Finset.mem_filter.mp h).2.1
    rw [if_neg hmem]
    symm
    apply Finset.sum_eq_zero
    intro S4 _
    apply Finset.sum_eq_zero
    intro Sk _
    simp [hprime]

/-- **FinPass finite inclusion–exclusion identity at base 2 (unconditional).** -/
theorem finPassCard_eq_sum_split_two {k : ℤ} (X y₀ : ℕ) :
    ((finPassTwo k X y₀).card : ℤ) =
    ∑ S4 ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
      (-1 : ℤ) ^ (S4.card + Sk.card) *
      (levelCountTwo k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℤ) := by
  classical
  have hcard : ((finPassTwo k X y₀).card : ℤ) =
      ∑ p ∈ Finset.Icc 3 X, (if p ∈ finPassTwo k X y₀ then (1 : ℤ) else 0) := by
    unfold finPassTwo
    have h := congrArg (Nat.cast (R := ℤ))
      (Finset.card_filter (s := Finset.Icc 3 X)
        (p := fun p => p.Prime ∧ (2 : ZMod p) ^ (p - 1) = 1 ∧
          (k : ZMod p) ^ (p - 1) = 1 ∧
          ∀ ℓ ≤ y₀, ℓ.Prime →
            ¬ (ℓ ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / ℓ) = 1) ∧
            ¬ (ℓ ∣ p - 1 ∧ (k : ZMod p) ^ ((p - 1) / ℓ) = 1)))
    push_cast at h
    rw [h]
    apply Finset.sum_congr rfl
    intro p hpIcc
    simp only [Finset.mem_filter, hpIcc, true_and]
  rw [hcard]
  have hstep : ∀ p ∈ Finset.Icc 3 X,
      (if p ∈ finPassTwo k X y₀ then (1 : ℤ) else 0) =
      ∑ S4 ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
      ∑ Sk ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
        (-1 : ℤ) ^ (S4.card + Sk.card) *
        (if p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ p - 1 ∧ (∏ ℓ ∈ Sk, ℓ) ∣ p - 1 ∧
          (2 : ZMod p) ^ ((p - 1) / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
          (k : ZMod p) ^ ((p - 1) / (∏ ℓ ∈ Sk, ℓ)) = 1 then (1 : ℤ) else 0) := by
    intro p hp
    obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hp
    exact finPass_indicator_eq_two hp3 hpX
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S4 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Sk _
  have hlevel : (levelCountTwo k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℤ) =
      ∑ p ∈ Finset.Icc 3 X,
        (if p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ p - 1 ∧ (∏ ℓ ∈ Sk, ℓ) ∣ p - 1 ∧
          (2 : ZMod p) ^ ((p - 1) / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
          (k : ZMod p) ^ ((p - 1) / (∏ ℓ ∈ Sk, ℓ)) = 1 then (1 : ℤ) else 0) := by
    unfold levelCountTwo
    have h := congrArg (Nat.cast (R := ℤ))
      (Finset.card_filter (s := Finset.Icc 3 X)
        (p := fun p => p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ p - 1 ∧
          (∏ ℓ ∈ Sk, ℓ) ∣ p - 1 ∧
          (2 : ZMod p) ^ ((p - 1) / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
          (k : ZMod p) ^ ((p - 1) / (∏ ℓ ∈ Sk, ℓ)) = 1))
    push_cast at h
    exact h
  rw [hlevel, Finset.mul_sum]

/-- **Sector split hypothesis at base 2** (`SectorSplitHypTwo`, the exact
analogue of `SectorSplitHypFour`, `Phase43Split.lean:368`): positive
densities `c_{m,n}` uniform on finite ranges, and the alternating FinPass
sum bounded below by `δ > 0` at all large cutoffs. -/
def SectorSplitHypTwo (k : ℤ) : Prop :=
  ∃ c : ℕ → ℕ → ℝ, (∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ c m n) ∧
  (∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M,
    |(levelCountTwo k X m n : ℝ) - c m n * (Nat.primeCounting X : ℝ)| ≤
      ε * (Nat.primeCounting X : ℝ)) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, δ ≤
    ∑ S4 ∈ ((Finset.Icc 2 y₁).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y₁).filter Nat.Prime).powerset,
      (-1 : ℝ) ^ (S4.card + Sk.card) * c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ))

/-- **Split densities ⟹ FinPass lower bound** at every large cutoff
(base-2 port of `finPass_lower_bound_of_SectorSplitHypFour`). -/
theorem finPass_lower_bound_of_SectorSplitHypTwo {k : ℤ}
    (h : SectorSplitHypTwo k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (δ / 2) * (Nat.primeCounting X : ℝ) ≤
        ((finPassTwo k X y₁).card : ℝ) := by
  classical
  obtain ⟨c, hcpos, hlim, δ, hδ, y₀s, hy₀s, hδsum⟩ := h
  refine ⟨δ, hδ, y₀s, hy₀s, fun y₁ hy₁ => ?_⟩
  set Pset : Finset ℕ := (Finset.Icc 2 y₁).filter Nat.Prime with hPdef
  set M : ℕ := ∏ ℓ ∈ Pset, ℓ with hMdef
  have hMpos : 0 < M := Finset.prod_pos (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2.pos)
  have hradle : ∀ S ∈ Pset.powerset, ∏ ℓ ∈ S, ℓ ≤ M := by
    intro S hS
    have hdvd : (∏ ℓ ∈ S, ℓ) ∣ M :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hS)
    exact Nat.le_of_dvd hMpos hdvd
  obtain ⟨X₀, hX₀⟩ := hlim M (δ / (2 * (2 : ℝ) ^ (2 * Pset.card))) (by positivity)
  refine ⟨X₀, fun X hX => ?_⟩
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hidR : ((finPassTwo k X y₁).card : ℝ) =
      ∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) *
          (levelCountTwo k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) := by
    have h2 := congrArg (Int.cast (R := ℝ)) (finPassCard_eq_sum_split_two (k := k) X y₁)
    push_cast at h2
    exact h2
  have hsplit : ((finPassTwo k X y₁).card : ℝ) =
      (∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) *
          (c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ))) +
      (∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) *
          ((levelCountTwo k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) -
            c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ))) := by
    rw [hidR, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S4 _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Sk _
    ring
  have hmain : (∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) *
          (c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ))) =
      (∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) * c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)) *
        (Nat.primeCounting X : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S4 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro Sk _
    ring
  have herr : |(∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) *
          ((levelCountTwo k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) -
            c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ)))| ≤
      (δ / 2) * (Nat.primeCounting X : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc (∑ S4 ∈ Pset.powerset, |∑ Sk ∈ Pset.powerset,
          (-1 : ℝ) ^ (S4.card + Sk.card) *
            ((levelCountTwo k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) -
              c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ))|)
        ≤ ∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
            (δ / (2 * (2 : ℝ) ^ (2 * Pset.card))) * (Nat.primeCounting X : ℝ) := by
          apply Finset.sum_le_sum
          intro S4 hS4
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          apply Finset.sum_le_sum
          intro Sk hSk
          have h1 := hX₀ X hX (∏ ℓ ∈ S4, ℓ) (hradle S4 hS4)
            (∏ ℓ ∈ Sk, ℓ) (hradle Sk hSk)
          have h2 : |(-1 : ℝ) ^ (S4.card + Sk.card) *
              ((levelCountTwo k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) -
                c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ))| =
              |(levelCountTwo k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) -
                c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ)| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [h2]
          exact h1
      _ = (δ / 2) * (Nat.primeCounting X : ℝ) := by
          have hne : ((2 : ℝ) ^ (2 * Pset.card)) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hpow2 : (2 : ℝ) ^ Pset.card * (2 : ℝ) ^ Pset.card =
              (2 : ℝ) ^ (2 * Pset.card) := by
            rw [← pow_add]
            congr 1
            ring
          simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
          push_cast
          rw [← mul_assoc, hpow2]
          field_simp
  have hδle := hδsum y₁ hy₁
  have hge : δ * (Nat.primeCounting X : ℝ) ≤
      (∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) * c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)) *
        (Nat.primeCounting X : ℝ) :=
    mul_le_mul_of_nonneg_right hδle hπnn
  have herr2 := (abs_le.mp herr).1
  rw [hsplit, hmain]
  linarith [hge, herr2]

/-! ## 5. The δ-clause at base 2: arithmetic density, local factors, base positivity -/

/-- Arithmetic density at base 2: the Phase 240 form of
`1/[K2MN m n k : ℚ]`,
`1/(φ(l)·l_odd·gcd_odd·d2arithTwo m n k)`, zero on the axes. -/
noncomputable def arithC2 (k : ℤ) (m n : ℕ) : ℝ :=
  if m = 0 ∨ n = 0 then 0
  else 1 / (((Nat.lcm m n).totient *
      (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
      d2arithTwo m n k : ℕ) : ℝ)

theorem arithC2_apply_of_ne_zero {k : ℤ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    arithC2 k m n = 1 / (((Nat.lcm m n).totient *
      (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
      d2arithTwo m n k : ℕ) : ℝ) := by
  unfold arithC2
  rw [ite_eq_right (by simp [hm, hn])]

/-- **`finC2 = arithC2` on positive squarefree pairs** under `hk ≠ 0`
and universal `hr`: the Phase 240 degree formula
`finrank_K2MN_eq_arithTwo240` transported to reals. -/
theorem finC2_eq_arithC2_of_sqf {k : ℤ} (hk : k ≠ 0) (hrk : HrAll k)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) :
    finC2 k m n = arithC2 k m n := by
  rw [finC2_apply_of_ne_zero hm hn, arithC2_apply_of_ne_zero hm hn]
  letI : NumberField (Fcyc2 m n k) := numberField_fcyc2 hm hn k
  letI : NumberField (K2MN m n k) := numberField_K2MN hm hn hk
  have hfr := finrank_K2MN_eq_arithTwo240 hm hn hm_sq hn_sq hk
    (hr_of_HrAll hrk m n)
  have hAB : (Nat.lcm m n).totient * oddPart (Nat.lcm m n) * oddPart (Nat.gcd m n) *
        d2arithTwo m n k =
      (Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) * d2arithTwo m n k := by
    simp only [oddPart, oddPartN]
    ring
  rw [hfr, hAB]

/-- The alternating sum over a finite set `P` of primes at base 2, with
the arithmetic density `arithC2`. -/
noncomputable def deltaSumOverTwo (k : ℤ) (P : Finset ℕ) : ℝ :=
  ∑ S4 ∈ P.powerset, ∑ Sk ∈ P.powerset,
    (-1 : ℝ) ^ (S4.card + Sk.card) *
      arithC2 k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)

/-- **`d2arithTwo`-invariance at a prime** (base-2 analogue of
`D2InvAtPrime`): `d2arithTwo` does not change when `m` and/or `n` is
multiplied by `r`. -/
def D2InvAtPrimeTwo (k : ℤ) (r : ℕ) : Prop :=
  ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → ¬ r ∣ m → ¬ r ∣ n →
    d2arithTwo (r * m) n k = d2arithTwo m n k ∧
    d2arithTwo m (r * n) k = d2arithTwo m n k ∧
    d2arithTwo (r * m) (r * n) k = d2arithTwo m n k

/-- `D ∣ r * L ↔ D ∣ L` for a prime `r ∤ D`. -/
theorem dvd_mul_prime_iff240 {D r L : ℕ} (hr : r.Prime) (h : ¬ r ∣ D) :
    D ∣ r * L ↔ D ∣ L := by
  have hcop : Nat.Coprime D r := ((Nat.Prime.coprime_iff_not_dvd hr).mpr h).symm
  rw [mul_comm]
  exact hcop.dvd_mul_right

/-- `d2arithTwo` depends only on the five predicates appearing in it. -/
theorem d2arithTwo_eq_of_iff {m n m' n' : ℕ} {k : ℤ}
    (h2m : 2 ∣ m ↔ 2 ∣ m') (h2n : 2 ∣ n ↔ 2 ∣ n')
    (h8 : 8 ∣ Nat.lcm m n ↔ 8 ∣ Nat.lcm m' n')
    (hD : (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n ↔
      (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m' n')
    (hD2 : (quadDisc (sqfInt (2 * k))).natAbs ∣ Nat.lcm m n ↔
      (quadDisc (sqfInt (2 * k))).natAbs ∣ Nat.lcm m' n') :
    d2arithTwo m n k = d2arithTwo m' n' k := by
  unfold d2arithTwo
  simp only [h2m, h2n, h8, hD, hD2]

/-- `d2arithTwo`-invariance at an odd prime `r ∤ k`. -/
theorem d2InvAtPrimeTwo_of_not_dvd {k : ℤ} {r : ℕ} (hk : k ≠ 0) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrk : ¬ r ∣ k.natAbs) : D2InvAtPrimeTwo k r := by
  have hr8 : ¬ r ∣ 8 := by
    intro hd
    have hd' : r ∣ 2 ^ 3 := by simpa using hd
    have h2 : r ∣ 2 := hr.dvd_of_dvd_pow hd'
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  have hr2k : ¬ r ∣ (2 * k).natAbs := by
    rw [Int.natAbs_mul]
    have h2abs : (2 : ℤ).natAbs = 2 := rfl
    rw [h2abs]
    intro hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    · exact hrk h
  have hDk : ¬ r ∣ (quadDisc (sqfInt k)).natAbs :=
    not_prime_dvd_quadDisc_sqfInt hr hr2 hk hrk
  have hD2k : ¬ r ∣ (quadDisc (sqfInt (2 * k))).natAbs :=
    not_prime_dvd_quadDisc_sqfInt hr hr2 (mul_ne_zero two_ne_zero hk) hr2k
  intro m n hm hn h1 h2
  have hr2' : ¬ r ∣ 2 := fun hd =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  have h2m : 2 ∣ r * m ↔ 2 ∣ m := dvd_mul_prime_iff240 hr hr2'
  have h2n : 2 ∣ r * n ↔ 2 ∣ n := dvd_mul_prime_iff240 hr hr2'
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hlL : Nat.lcm (r * m) n = r * Nat.lcm m n := lcm_prime_mul_left_eq hr h1 h2
  have hlR : Nat.lcm m (r * n) = r * Nat.lcm m n := lcm_prime_mul_right_eq hr h1 h2
  have hlB : Nat.lcm (r * m) (r * n) = r * Nat.lcm m n := lcm_prime_mul_both_eq hr h1 h2
  refine ⟨?_, ?_, ?_⟩
  · refine d2arithTwo_eq_of_iff h2m Iff.rfl ?_ ?_ ?_
    · rw [hlL]
      exact dvd_mul_prime_iff240 hr hr8
    · rw [hlL]
      exact dvd_mul_prime_iff240 hr hDk
    · rw [hlL]
      exact dvd_mul_prime_iff240 hr hD2k
  · refine d2arithTwo_eq_of_iff Iff.rfl h2n ?_ ?_ ?_
    · rw [hlR]
      exact dvd_mul_prime_iff240 hr hr8
    · rw [hlR]
      exact dvd_mul_prime_iff240 hr hDk
    · rw [hlR]
      exact dvd_mul_prime_iff240 hr hD2k
  · refine d2arithTwo_eq_of_iff h2m h2n ?_ ?_ ?_
    · rw [hlB]
      exact dvd_mul_prime_iff240 hr hr8
    · rw [hlB]
      exact dvd_mul_prime_iff240 hr hDk
    · rw [hlB]
      exact dvd_mul_prime_iff240 hr hD2k

/-- `φ(r·l) = φ(l)·(r-1)` for an odd prime `r ∤ l` (base-2 analogue of
`totient_two_mul_prime`). -/
theorem totient_mul_prime240 {r l : ℕ} (hr : r.Prime) (hrl : ¬ r ∣ l) :
    (r * l).totient = l.totient * (r - 1) := by
  have hcop : Nat.Coprime r l := (Nat.Prime.coprime_iff_not_dvd hr).mpr hrl
  rw [Nat.totient_mul hcop, Nat.totient_prime hr, mul_comm]

theorem arithDenom2_mul_left_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arithTwo (r * m) n k = d2arithTwo m n k) :
    (Nat.lcm (r * m) n).totient *
        (oddPartN (Nat.lcm (r * m) n) * oddPartN (Nat.gcd (r * m) n)) *
        d2arithTwo (r * m) n k =
      ((Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
        d2arithTwo m n k) * ((r - 1) * r) := by
  have hlcm0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  rw [lcm_prime_mul_left_eq hr h1 h2, gcd_prime_mul_left_cancel hr h2, hd2,
    totient_mul_prime240 hr (prime_not_dvd_lcm_of_not_dvd hr h1 h2),
    oddPartN_mul_prime hr hr2 hlcm0]
  ring

theorem arithDenom2_mul_right_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arithTwo m (r * n) k = d2arithTwo m n k) :
    (Nat.lcm m (r * n)).totient *
        (oddPartN (Nat.lcm m (r * n)) * oddPartN (Nat.gcd m (r * n))) *
        d2arithTwo m (r * n) k =
      ((Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
        d2arithTwo m n k) * ((r - 1) * r) := by
  have hlcm0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  rw [lcm_prime_mul_right_eq hr h1 h2, gcd_prime_mul_right_cancel hr h1, hd2,
    totient_mul_prime240 hr (prime_not_dvd_lcm_of_not_dvd hr h1 h2),
    oddPartN_mul_prime hr hr2 hlcm0]
  ring

theorem arithDenom2_mul_both_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arithTwo (r * m) (r * n) k = d2arithTwo m n k) :
    (Nat.lcm (r * m) (r * n)).totient *
        (oddPartN (Nat.lcm (r * m) (r * n)) *
          oddPartN (Nat.gcd (r * m) (r * n))) *
        d2arithTwo (r * m) (r * n) k =
      ((Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
        d2arithTwo m n k) * ((r - 1) * r * r) := by
  have hlcm0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hgcd0 : Nat.gcd m n ≠ 0 := by simp [Nat.gcd_eq_zero_iff, hm, hn]
  rw [lcm_prime_mul_both_eq hr h1 h2, Nat.gcd_mul_left, hd2,
    totient_mul_prime240 hr (prime_not_dvd_lcm_of_not_dvd hr h1 h2),
    oddPartN_mul_prime hr hr2 hlcm0,
    oddPartN_mul_prime hr hr2 hgcd0]
  ring

theorem arithC2_mul_left_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arithTwo (r * m) n k = d2arithTwo m n k) :
    arithC2 k (r * m) n =
      arithC2 k m n * (1 / (((r : ℝ) - 1) * (r : ℝ))) := by
  have hr1 : 1 ≤ r := hr.one_lt.le
  have e1 := arithC2_apply_of_ne_zero (k := k) (m := r * m) (n := n)
    (mul_ne_zero hr.ne_zero hm) hn
  have e2 := arithC2_apply_of_ne_zero (k := k) (m := m) (n := n) hm hn
  rw [e1, e2, arithDenom2_mul_left_prime hr hr2 hm hn h1 h2 hd2]
  simp only [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one, one_div, mul_inv]

theorem arithC2_mul_right_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arithTwo m (r * n) k = d2arithTwo m n k) :
    arithC2 k m (r * n) =
      arithC2 k m n * (1 / (((r : ℝ) - 1) * (r : ℝ))) := by
  have hr1 : 1 ≤ r := hr.one_lt.le
  rw [arithC2_apply_of_ne_zero hm (mul_ne_zero hr.ne_zero hn),
    arithC2_apply_of_ne_zero hm hn,
    arithDenom2_mul_right_prime hr hr2 hm hn h1 h2 hd2]
  simp only [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one, one_div, mul_inv]

theorem arithC2_mul_both_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arithTwo (r * m) (r * n) k = d2arithTwo m n k) :
    arithC2 k (r * m) (r * n) =
      arithC2 k m n * (1 / (((r : ℝ) - 1) * (r : ℝ) ^ 2)) := by
  have hr1 : 1 ≤ r := hr.one_lt.le
  have hcast : (((r - 1) * r * r : ℕ) : ℝ) = ((r : ℝ) - 1) * (r : ℝ) ^ 2 := by
    simp only [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
    ring
  rw [arithC2_apply_of_ne_zero (mul_ne_zero hr.ne_zero hm)
      (mul_ne_zero hr.ne_zero hn), arithC2_apply_of_ne_zero hm hn,
    arithDenom2_mul_both_prime hr hr2 hm hn h1 h2 hd2]
  simp only [Nat.cast_mul, hcast, one_div, mul_inv]

/-- **Insertion step at base 2.** Adjoining one good odd prime `r`
multiplies the alternating sum by the local factor `L_r`. -/
theorem deltaSumOverTwo_insert_prime {k : ℤ} {r : ℕ} {P : Finset ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ∉ P)
    (hP : ∀ p ∈ P, p.Prime) (hD2 : D2InvAtPrimeTwo k r) :
    deltaSumOverTwo k (insert r P) = localFactor r * deltaSumOverTwo k P := by
  classical
  have hprod_ne : ∀ S ∈ P.powerset, (∏ ℓ ∈ S, ℓ) ≠ 0 :=
    fun S hS => prod_ne_zero_of_prime
      (fun p hp => hP p ((Finset.mem_powerset.mp hS) hp))
  have hprod_ndvd : ∀ S ∈ P.powerset, ¬ r ∣ ∏ ℓ ∈ S, ℓ := by
    intro S hS
    apply prime_not_dvd_prod_of_forall_ne hr
    · intro p hp
      exact hP p ((Finset.mem_powerset.mp hS) hp)
    · intro p hp hpr
      subst hpr
      exact hrP ((Finset.mem_powerset.mp hS) hp)
  have key : ∀ S4 ∈ P.powerset, ∀ Sk ∈ P.powerset,
      ((-1 : ℝ) ^ (S4.card + Sk.card) *
        arithC2 k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) +
      (-1 : ℝ) ^ (S4.card + (insert r Sk).card) *
        arithC2 k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ insert r Sk, ℓ)) +
      ((-1 : ℝ) ^ ((insert r S4).card + Sk.card) *
        arithC2 k (∏ ℓ ∈ insert r S4, ℓ) (∏ ℓ ∈ Sk, ℓ) +
      (-1 : ℝ) ^ ((insert r S4).card + (insert r Sk).card) *
        arithC2 k (∏ ℓ ∈ insert r S4, ℓ) (∏ ℓ ∈ insert r Sk, ℓ)) =
      localFactor r * ((-1 : ℝ) ^ (S4.card + Sk.card) *
        arithC2 k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)) := by
    intro S4 hS4 Sk hSk
    have hr4 : r ∉ S4 := fun h => hrP ((Finset.mem_powerset.mp hS4) h)
    have hrk : r ∉ Sk := fun h => hrP ((Finset.mem_powerset.mp hSk) h)
    have hm4 := hprod_ne S4 hS4
    have hmk := hprod_ne Sk hSk
    have hnd4 := hprod_ndvd S4 hS4
    have hndk := hprod_ndvd Sk hSk
    obtain ⟨e1, e2, e3⟩ := hD2 hm4 hmk hnd4 hndk
    rw [Finset.prod_insert hr4, Finset.prod_insert hrk,
      Finset.card_insert_of_notMem hr4, Finset.card_insert_of_notMem hrk,
      arithC2_mul_left_prime hr hr2 hm4 hmk hnd4 hndk e1,
      arithC2_mul_right_prime hr hr2 hm4 hmk hnd4 hndk e2,
      arithC2_mul_both_prime hr hr2 hm4 hmk hnd4 hndk e3]
    have hs4 : (-1 : ℝ) ^ ((S4.card + 1) + Sk.card) =
        -(-1 : ℝ) ^ (S4.card + Sk.card) := by
      rw [show (S4.card + 1) + Sk.card = (S4.card + Sk.card) + 1 by ring,
        pow_succ]
      simp
    have hsk : (-1 : ℝ) ^ (S4.card + (Sk.card + 1)) =
        -(-1 : ℝ) ^ (S4.card + Sk.card) := by
      rw [show S4.card + (Sk.card + 1) = (S4.card + Sk.card) + 1 by ring,
        pow_succ]
      simp
    have hs2 : (-1 : ℝ) ^ ((S4.card + 1) + (Sk.card + 1)) =
        (-1 : ℝ) ^ (S4.card + Sk.card) := by
      rw [show (S4.card + 1) + (Sk.card + 1) = (S4.card + Sk.card) + 2 by ring,
        pow_add]
      norm_num
    rw [hs4, hsk, hs2]
    unfold localFactor
    ring
  unfold deltaSumOverTwo
  simp only [Finset.sum_powerset_insert hrP]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S4 hS4
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Sk hSk
  exact key S4 hS4 Sk hSk

/-- **Product form over a finset of good primes** at base 2. -/
theorem deltaSumOverTwo_union_prod {k : ℤ} {P T : Finset ℕ}
    (hdisj : Disjoint P T) (hP : ∀ p ∈ P, p.Prime)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) (hgood : ∀ q ∈ T, D2InvAtPrimeTwo k q) :
    deltaSumOverTwo k (P ∪ T) =
      deltaSumOverTwo k P * ∏ q ∈ T, localFactor q := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert q T hqT ih =>
    have hqP : q ∉ P := by
      intro hqmem
      exact Finset.disjoint_left.mp hdisj hqmem (Finset.mem_insert_self q T)
    have hdisjT : Disjoint P T :=
      hdisj.mono_right (Finset.subset_insert q T)
    have hTprime : ∀ p ∈ T, p.Prime :=
      fun p hp => (hT p (Finset.mem_insert_of_mem hp)).1
    have hT2 : ∀ p ∈ T, p.Prime ∧ p ≠ 2 :=
      fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hgoodT : ∀ p ∈ T, D2InvAtPrimeTwo k p :=
      fun p hp => hgood p (Finset.mem_insert_of_mem hp)
    have hqprime : q.Prime := (hT q (Finset.mem_insert_self q T)).1
    have hq2 : q ≠ 2 := (hT q (Finset.mem_insert_self q T)).2
    have hqgood : D2InvAtPrimeTwo k q := hgood q (Finset.mem_insert_self q T)
    have hunion : P ∪ insert q T = insert q (P ∪ T) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have hprimeUT : ∀ p ∈ P ∪ T, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hP p hp
      · exact hTprime p hp
    have hqUT : q ∉ P ∪ T := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hqP, hqT⟩
    rw [hunion, deltaSumOverTwo_insert_prime hqprime hq2 hqUT hprimeUT hqgood,
      ih hdisjT hT2 hgoodT, Finset.prod_insert hqT]
    ring

/-- The δ-clause sum with `finC2` equals the arithmetic alternating sum. -/
theorem finDeltaSumTwo_eq_deltaSumOverTwo {k : ℤ} (hk : k ≠ 0) (hrk : HrAll k)
    (y : ℕ) :
    (∑ S4 ∈ (primeSetUpTo y).powerset, ∑ Sk ∈ (primeSetUpTo y).powerset,
      (-1 : ℝ) ^ (S4.card + Sk.card) *
        finC2 k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)) =
      deltaSumOverTwo k (primeSetUpTo y) := by
  unfold deltaSumOverTwo
  apply Finset.sum_congr rfl
  intro S4 hS4
  apply Finset.sum_congr rfl
  intro Sk hSk
  have hprime4 : ∀ p ∈ S4, p.Prime := by
    intro p hp
    have hpP := (Finset.mem_powerset.mp hS4) hp
    simp only [primeSetUpTo, Finset.mem_filter] at hpP
    exact hpP.2
  have hprimek : ∀ p ∈ Sk, p.Prime := by
    intro p hp
    have hpP := (Finset.mem_powerset.mp hSk) hp
    simp only [primeSetUpTo, Finset.mem_filter] at hpP
    exact hpP.2
  rw [finC2_eq_arithC2_of_sqf hk hrk (prod_ne_zero_of_prime hprime4)
    (prod_ne_zero_of_prime hprimek) (squarefree_prod_of_prime hprime4)
    (squarefree_prod_of_prime hprimek)]

/-- **The δ-positivity clause at base 2** for the density `finC2`:
exactly the third component of `SectorSplitHypTwo`. -/
def DeltaPosTwo (k : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, δ ≤
    ∑ S4 ∈ (primeSetUpTo y₁).powerset,
    ∑ Sk ∈ (primeSetUpTo y₁).powerset,
      (-1 : ℝ) ^ (S4.card + Sk.card) * finC2 k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)

/-- **Named tail/base hypothesis at base 2** (the exact analogue of
`DeltaTailHypFour`): some finite base sum at `yB ≥ 2` is positive, and
every prime `q > yB` is `d2arithTwo`-invariant. -/
def DeltaTailHypTwo (k : ℤ) : Prop :=
  ∃ yB : ℕ, 2 ≤ yB ∧ 0 < deltaSumOverTwo k (primeSetUpTo yB) ∧
    ∀ q : ℕ, q.Prime → yB < q → D2InvAtPrimeTwo k q

/-- **Named finite-base hypothesis at base 2** (the exact analogue of
`DeltaBasePosFour`): positivity of one finite alternating sum at some
cutoff `yB ≥ max 2 k.natAbs`. -/
def DeltaBasePosTwo (k : ℤ) : Prop :=
  ∃ yB : ℕ, max 2 k.natAbs ≤ yB ∧ 0 < deltaSumOverTwo k (primeSetUpTo yB)

theorem deltaTailHypTwo_of_deltaBasePosTwo {k : ℤ} (hk : k ≠ 0)
    (h : DeltaBasePosTwo k) : DeltaTailHypTwo k := by
  obtain ⟨yB, hyBmax, hbase⟩ := h
  have hyB2 : 2 ≤ yB := le_trans (le_max_left 2 k.natAbs) hyBmax
  refine ⟨yB, hyB2, hbase, fun q hq hqgt => ?_⟩
  have hq2 : q ≠ 2 := by omega
  have hqk : ¬ q ∣ k.natAbs := by
    intro hd
    have hpos : 0 < k.natAbs :=
      Nat.pos_of_ne_zero (fun hh => hk (Int.natAbs_eq_zero.mp hh))
    have hle := Nat.le_of_dvd hpos hd
    have hky : k.natAbs ≤ yB := le_trans (le_max_right 2 k.natAbs) hyBmax
    omega
  intro m n hm hn h1 h2
  exact d2InvAtPrimeTwo_of_not_dvd hk hq hq2 hqk hm hn h1 h2

/-- **δ-positivity from the named tail hypothesis at base 2**: factor
off primes `> yB` (local factors `L_q ∈ (0,1)` with summable defects),
take the uniform constant `δ(Y)/2` at a threshold `Y ≥ max yB 6`. -/
theorem deltaPosTwo_of_deltaTailHypTwo {k : ℤ} (hk : k ≠ 0)
    (hrk : HrAll k) (hTail : DeltaTailHypTwo k) :
    DeltaPosTwo k := by
  classical
  obtain ⟨yB, hyB2, hbase, hgood⟩ := hTail
  set Y := max yB 6 with hYdef
  have hYb : yB ≤ Y := le_max_left yB 6
  have hY6 : 6 ≤ Y := le_max_right yB 6
  have hsplitY : deltaSumOverTwo k (primeSetUpTo Y) =
      deltaSumOverTwo k (primeSetUpTo yB) *
        ∏ q ∈ primesBetween yB Y, localFactor q := by
    rw [primeSetUpTo_eq_union hYb]
    apply deltaSumOverTwo_union_prod disjoint_primeSetUpTo_primesBetween
    · intro p hp
      simp only [primeSetUpTo, Finset.mem_filter] at hp
      exact hp.2
    · intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact ⟨hqprime, by omega⟩
    · intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact hgood q hqprime hqgt
  have hYpos : 0 < deltaSumOverTwo k (primeSetUpTo Y) := by
    rw [hsplitY]
    apply mul_pos hbase
    apply Finset.prod_pos
    intro q hq
    obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
    have hq2 : q ≠ 2 := by omega
    exact (localFactor_spec hqprime hq2).2.2
  refine ⟨deltaSumOverTwo k (primeSetUpTo Y) / 2, div_pos hYpos (by norm_num),
    Y, by omega, fun y1 hy1 => ?_⟩
  rw [finDeltaSumTwo_eq_deltaSumOverTwo hk hrk y1]
  have hsplit : deltaSumOverTwo k (primeSetUpTo y1) =
      deltaSumOverTwo k (primeSetUpTo Y) *
        ∏ q ∈ primesBetween Y y1, localFactor q := by
    rw [primeSetUpTo_eq_union hy1]
    apply deltaSumOverTwo_union_prod disjoint_primeSetUpTo_primesBetween
    · intro p hp
      simp only [primeSetUpTo, Finset.mem_filter] at hp
      exact hp.2
    · intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact ⟨hqprime, by omega⟩
    · intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact hgood q hqprime (by omega)
  have hprodge := prod_localFactor_ge_half hY6 hy1
  calc deltaSumOverTwo k (primeSetUpTo Y) / 2
      = deltaSumOverTwo k (primeSetUpTo Y) * (1 / 2) := by ring
    _ ≤ deltaSumOverTwo k (primeSetUpTo Y) *
          ∏ q ∈ primesBetween Y y1, localFactor q :=
        mul_le_mul_of_nonneg_left hprodge hYpos.le
    _ = deltaSumOverTwo k (primeSetUpTo y1) := hsplit.symm

/-- **Assembly: `SectorSplitHypTwo`** from `k ≠ 0`, universal `hr`,
`∀`-PIT for the fields `K2MN` and the named tail hypothesis. -/
theorem sectorSplitHypTwo_of_deltaTailHypTwo {k : ℤ} (hk : k ≠ 0)
    (hrk : HrAll k)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (K2MN m n k) _ (numberField_K2MN hm hn hk))
    (hTail : DeltaTailHypTwo k) :
    SectorSplitHypTwo k := by
  obtain ⟨hpos, hlim⟩ := finC2_density_components hk hPIT
  obtain ⟨δ, hδ, y₀s, hy₀s, hδsum⟩ := deltaPosTwo_of_deltaTailHypTwo hk hrk hTail
  exact ⟨finC2 k, hpos, hlim, δ, hδ, y₀s, hy₀s, hδsum⟩

/-- **Headline (base form): `SectorSplitHypTwo` from the named
finite-base hypothesis alone** (plus `k ≠ 0` and `HrAll`); the
`∀`-PIT input is discharged by Phase 90 counting
(`forall_primeIdealTheoremHyp_K2MN_proved240`). -/
theorem sectorSplitHypTwo_of_finiteLevel240 {k : ℤ} (hk : k ≠ 0)
    (hrk : HrAll k) (hbase : DeltaBasePosTwo k) :
    SectorSplitHypTwo k :=
  sectorSplitHypTwo_of_deltaTailHypTwo hk hrk (forall_primeIdealTheoremHyp_K2MN_proved240 hk)
    (deltaTailHypTwo_of_deltaBasePosTwo hk hbase)

/-- Headline base form with the one-prime `hr` hypothesis `HrOne`. -/
theorem sectorSplitHypTwo_of_hrOne_finiteLevel240 {k : ℤ} (hk : k ≠ 0)
    (hrk : HrOne k) (hbase : DeltaBasePosTwo k) :
    SectorSplitHypTwo k :=
  sectorSplitHypTwo_of_finiteLevel240 hk (HrAll_of_HrOne hrk) hbase

end ProofGen.Erdos479
