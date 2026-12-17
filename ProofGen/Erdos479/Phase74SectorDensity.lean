module

public import ProofGen.Erdos479.Phase73ArithComplete
public import ProofGen.Erdos479.Phase45Isolation
public import ProofGen.Erdos479.Phase60Assembly
public import ProofGen.Erdos479.Phase41UB
public import ProofGen.Erdos479.Phase43Split

/-!
# Erdős Problem 479: Phase 74 — Sector split density under ∀-PIT

Density clauses 1–2 of `SectorSplitHypFour` (Phase 43) under the
hypothesis that the prime ideal theorem holds for every field
`K_{m,n}`: completely split primes in `K_{m,n}` have density
`1/[K_{m,n}:ℚ]` (Phase 45 isolation), the level counts differ from
the split counts by a bounded exceptional set (Phase 60 assembly),
and the uniformity over `m, n ≤ M` is finite uniformity. The
`δ`-clause (clause 3 of `SectorSplitHypFour`) is Phase 75, not here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- (1) Split-prime density for `K_{m,n}` from PIT: Phase 45 isolation
applied with the Galois property of `K_{m,n}` (Phase 53). -/
theorem tendsto_split_density_KMN {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) [NumberField (KMN m n k)]
    (hPIT : PrimeIdealTheoremHyp (KMN m n k)) :
    Filter.Tendsto (fun X : ℕ => ((splitPrimesLe (KMN m n k) X).card : ℝ) /
      (Nat.primeCounting X : ℝ)) Filter.atTop
      (𝓝 (1 / (Module.finrank ℚ (KMN m n k) : ℝ))) := by
  exact @tendsto_split_density (KMN m n k) _ _ (isGalois_KMN hm hn hk) hPIT

/-- The norm over `ℤ` of a nonzero ring-of-integers element is nonzero:
base-change to the norm over `ℚ` of the corresponding field element,
which is a product inverse argument in a field. -/
theorem algebraNorm_ringOfIntegers_ne_zero {F : Type*} [Field F] [NumberField F]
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

/-- (2) Counting bridge: `levelCountFour` and the completely-split
prime count in `K_{m,n}` differ by a constant independent of `X`.
Outside the finitely many exceptional primes dividing
`2·lcm(m,n)`, `k`, the two conductor norms, or the discriminant, the
Phase 60 assembly identifies splitting with the level predicate;
the remaining primes are absorbed by the finite exceptional set. -/
theorem exists_abs_levelCountFour_sub_split_card_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) [NumberField (Fcyc m n k)] [NumberField (Falpha m n k)]
    [NumberField (KMN m n k)] :
    ∃ C : ℕ, ∀ X : ℕ,
      |(levelCountFour k X m n : ℤ) -
        ((splitPrimesLe (KMN m n k) X).card : ℤ)| ≤ (C : ℤ) := by
  obtain ⟨dα, dβ, hdα0, hdβ0, hiff⟩ := splitCompletely_KMN_iff_level hm hn hk
  set E : Finset ℕ := (2 * Nat.lcm m n).primeFactors ∪ k.natAbs.primeFactors ∪
    (Algebra.norm ℤ dα).natAbs.primeFactors ∪
    (Algebra.norm ℤ dβ).natAbs.primeFactors ∪
    (NumberField.discr (KMN m n k)).natAbs.primeFactors with hEdef
  have hlcm : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have h2lcm : (2 * Nat.lcm m n) ≠ 0 := mul_ne_zero (by norm_num) hlcm
  have hkabs : k.natAbs ≠ 0 := fun h => hk (Int.natAbs_eq_zero.mp h)
  have hα0 : (Algebra.norm ℤ dα).natAbs ≠ 0 :=
    fun h => algebraNorm_ringOfIntegers_ne_zero hdα0 (Int.natAbs_eq_zero.mp h)
  have hβ0 : (Algebra.norm ℤ dβ).natAbs ≠ 0 :=
    fun h => algebraNorm_ringOfIntegers_ne_zero hdβ0 (Int.natAbs_eq_zero.mp h)
  have hdiscrabs : (NumberField.discr (KMN m n k)).natAbs ≠ 0 :=
    fun h => NumberField.discr_ne_zero (KMN m n k) (Int.natAbs_eq_zero.mp h)
  have h2E : (2 : ℕ) ∈ E := by
    have h2mem : (2 : ℕ) ∈ (2 * Nat.lcm m n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 _, h2lcm⟩
    simp only [hEdef, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl h2mem)))
  have hiffp : ∀ {p : ℕ} (hp : p.Prime), p ∉ E →
      (splitCompletely (KMN m n k) p ↔ levelPred m n k p) := by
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
  set A : Finset ℕ := (Finset.Icc 3 X).filter (fun p => p.Prime ∧ m ∣ (p - 1) / 2 ∧
    n ∣ (p - 1) / 2 ∧ (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
    (k : ZMod p) ^ (((p - 1) / 2) / n) = 1) with hAdef
  set B : Finset ℕ := splitPrimesLe (KMN m n k) X with hBdef
  have hAcard : levelCountFour k X m n = A.card := by
    unfold levelCountFour
    rw [← hAdef]
  have hsubA : A ⊆ B ∪ E := by
    intro p hpA
    simp only [hAdef, Finset.mem_filter, Finset.mem_Icc] at hpA
    obtain ⟨⟨hp3, hpX⟩, hprime, hm2, hn2, h4pow, hkpow⟩ := hpA
    by_cases hpE : p ∈ E
    · exact Finset.mem_union.mpr (Or.inr hpE)
    · apply Finset.mem_union.mpr
      left
      rw [hBdef]
      unfold splitPrimesLe
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, hpX⟩, hprime, ?_⟩
      have hlevel : levelPred m n k p := by
        unfold levelPred
        exact ⟨hprime, hm2, hn2, h4pow, hkpow⟩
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

/-- (3) Ratio limit: the level count divided by `π(X)` tends to
`1/[K_{m,n}:ℚ]`. Squeeze: the bridge error is `O(1/π(X)) → 0`. -/
theorem tendsto_levelCountFour_div_primeCounting {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) [NumberField (Fcyc m n k)] [NumberField (Falpha m n k)]
    [NumberField (KMN m n k)] (hPIT : PrimeIdealTheoremHyp (KMN m n k)) :
    Filter.Tendsto (fun X : ℕ => (levelCountFour k X m n : ℝ) /
      (Nat.primeCounting X : ℝ)) Filter.atTop
      (𝓝 (1 / (Module.finrank ℚ (KMN m n k) : ℝ))) := by
  obtain ⟨C, hC⟩ := exists_abs_levelCountFour_sub_split_card_le hm hn hk
  have hsplit := tendsto_split_density_KMN hm hn hk hPIT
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
      |(levelCountFour k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
        ((splitPrimesLe (KMN m n k) X).card : ℝ) / (Nat.primeCounting X : ℝ)| ≤
        (C : ℝ) / (Nat.primeCounting X : ℝ) := by
    filter_upwards [hπpos] with X hπX
    have hbridgeR : |(levelCountFour k X m n : ℝ) -
        ((splitPrimesLe (KMN m n k) X).card : ℝ)| ≤ (C : ℝ) := by
      have h := hC X
      exact_mod_cast h
    have heq : |(levelCountFour k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
          ((splitPrimesLe (KMN m n k) X).card : ℝ) / (Nat.primeCounting X : ℝ)| =
        |(levelCountFour k X m n : ℝ) -
            ((splitPrimesLe (KMN m n k) X).card : ℝ)| /
            (Nat.primeCounting X : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hπX]
    rw [heq]
    exact (div_le_div_iff_of_pos_right hπX).mpr hbridgeR
  have hdiff : Filter.Tendsto (fun X : ℕ =>
      (levelCountFour k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
        ((splitPrimesLe (KMN m n k) X).card : ℝ) / (Nat.primeCounting X : ℝ))
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun X : ℕ => -((C : ℝ) / (Nat.primeCounting X : ℝ)))
      (h := fun X : ℕ => (C : ℝ) / (Nat.primeCounting X : ℝ)) ?_ hCπ ?_ ?_
    · simpa using hCπ.neg
    · filter_upwards [hdiffbound] with X hX
      exact (abs_le.mp hX).1
    · filter_upwards [hdiffbound] with X hX
      exact (abs_le.mp hX).2
  rw [show (fun X : ℕ => (levelCountFour k X m n : ℝ) / (Nat.primeCounting X : ℝ)) =
      (fun X : ℕ => ((splitPrimesLe (KMN m n k) X).card : ℝ) /
          (Nat.primeCounting X : ℝ) +
        ((levelCountFour k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
          ((splitPrimesLe (KMN m n k) X).card : ℝ) /
            (Nat.primeCounting X : ℝ))) from
    funext fun X => by ring]
  simpa using hsplit.add hdiff

/-- Level count at `m = 0` vanishes: `0 ∣ (p−1)/2` fails for primes `p ≥ 3`. -/
theorem levelCountFour_eq_zero_of_m_eq_zero {k : ℤ} {X n : ℕ} :
    levelCountFour k X 0 n = 0 := by
  unfold levelCountFour
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro p hp hcond
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp).1
  have hz : (p - 1) / 2 = 0 := Nat.eq_zero_of_zero_dvd hcond.2.1
  omega

/-- Level count at `n = 0` vanishes: `0 ∣ (p−1)/2` fails for primes `p ≥ 3`. -/
theorem levelCountFour_eq_zero_of_n_eq_zero {k : ℤ} {X m : ℕ} :
    levelCountFour k X m 0 = 0 := by
  unfold levelCountFour
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro p hp hcond
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp).1
  have hz : (p - 1) / 2 = 0 := Nat.eq_zero_of_zero_dvd hcond.2.2.1
  omega

set_option linter.style.haveILetI false in
/-- (4) Uniform ratio form over `m, n ≤ M`: finitely many pairs, so the
individual ratio limits (3) share a common threshold. -/
theorem sectorDensityUniform_ratio_of_forall_primeIdealTheoremHyp_KMN {k : ℤ} (hk : k ≠ 0)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk))
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M, m ≠ 0 → n ≠ 0 →
      |(levelCountFour k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
        1 / (Module.finrank ℚ (KMN m n k) : ℝ)| ≤ ε := by
  set S : Finset (ℕ × ℕ) := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M) with hSdef
  have hev : ∀ᶠ X : ℕ in Filter.atTop, ∀ mn ∈ S,
      |(levelCountFour k X mn.1 mn.2 : ℝ) / (Nat.primeCounting X : ℝ) -
        1 / (Module.finrank ℚ (KMN mn.1 mn.2 k) : ℝ)| ≤ ε := by
    rw [Finset.eventually_all]
    rintro ⟨m, n⟩ hmn
    simp only [hSdef, Finset.mem_product, Finset.mem_Icc] at hmn
    obtain ⟨⟨hm1, -⟩, ⟨hn1, -⟩⟩ := hmn
    have hm : m ≠ 0 := by omega
    have hn : n ≠ 0 := by omega
    letI : NumberField (KMN m n k) := numberField_KMN hm hn hk
    letI : NumberField (Fcyc m n k) := numberField_fcyc hm hn k
    letI : NumberField (Falpha m n k) := numberField_falpha hm hn hk
    have hPITmn : PrimeIdealTheoremHyp (KMN m n k) := hPIT m n hm hn
    have hlim := tendsto_levelCountFour_div_primeCounting hm hn hk hPITmn
    have hball := hlim.eventually (Metric.ball_mem_nhds
      (1 / (Module.finrank ℚ (KMN m n k) : ℝ)) hε)
    filter_upwards [hball] with X hX
    have hdist : dist ((levelCountFour k X m n : ℝ) / (Nat.primeCounting X : ℝ))
        (1 / (Module.finrank ℚ (KMN m n k) : ℝ)) < ε := Metric.mem_ball.mp hX
    rw [Real.dist_eq] at hdist
    exact hdist.le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun X hX m hmM n hnM hm0 hn0 => ?_⟩
  have hmem : (m, n) ∈ S := by
    simp only [hSdef, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by omega, hmM⟩, ⟨by omega, hnM⟩⟩
  exact hX₀ X hX (m, n) hmem

/-- **Sector split density (clauses 1–2 of `SectorSplitHypFour`)**:
positive densities `c_{m,n}`, uniform on finite ranges. Exactly the
first two components of `SectorSplitHypFour` (Phase 43); the
`δ`-clause is separate (Phase 75). -/
def SectorSplitDensityFour (k : ℤ) : Prop :=
  ∃ c : ℕ → ℕ → ℝ, (∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ c m n) ∧
  (∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M,
    |(levelCountFour k X m n : ℝ) - c m n * (Nat.primeCounting X : ℝ)| ≤
      ε * (Nat.primeCounting X : ℝ))

/-- (5) **Headline**: under `∀`-PIT for the fields `K_{m,n}`, the
density clauses of `SectorSplitHypFour` hold, with
`c(m,n) = 1/[K_{m,n}:ℚ]` for `m,n ≠ 0` and `c = 0` on the axes
(where the level count vanishes). -/
theorem sectorDensityUniform_of_forall_primeIdealTheoremHyp_KMN {k : ℤ} (hk : k ≠ 0)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk)) :
    SectorSplitDensityFour k := by
  refine ⟨fun m n => if m = 0 ∨ n = 0 then 0
    else 1 / (Module.finrank ℚ (KMN m n k) : ℝ), ?_, ?_⟩
  · intro m n hm1 hn1
    dsimp only
    rw [ite_eq_right (by omega : ¬(m = 0 ∨ n = 0))]
    positivity
  · intro M ε hε
    obtain ⟨X₀, hX₀⟩ :=
      sectorDensityUniform_ratio_of_forall_primeIdealTheoremHyp_KMN hk hPIT M hε
    refine ⟨max X₀ 2, fun X hX m hmM n hnM => ?_⟩
    dsimp only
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
    · have hlevel : levelCountFour k X m n = 0 := by
        rcases hz with rfl | rfl
        · exact levelCountFour_eq_zero_of_m_eq_zero
        · exact levelCountFour_eq_zero_of_n_eq_zero
      simp [hlevel, hz, mul_nonneg hε.le hπpos.le]
    · have hm0 : m ≠ 0 := fun h => hz (Or.inl h)
      have hn0 : n ≠ 0 := fun h => hz (Or.inr h)
      have hratio := hX₀ X hX₀le m hmM n hnM hm0 hn0
      rw [ite_eq_right hz]
      have hfac : (levelCountFour k X m n : ℝ) -
            (1 / (Module.finrank ℚ (KMN m n k) : ℝ)) *
              (Nat.primeCounting X : ℝ) =
          (Nat.primeCounting X : ℝ) *
            ((levelCountFour k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
              1 / (Module.finrank ℚ (KMN m n k) : ℝ)) := by
        field_simp
      rw [hfac, abs_mul, abs_of_pos hπpos]
      have hle := mul_le_mul_of_nonneg_left hratio hπpos.le
      rwa [mul_comm (Nat.primeCounting X : ℝ) ε] at hle

end ProofGen.Erdos479

