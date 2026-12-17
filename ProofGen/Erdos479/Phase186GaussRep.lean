module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.PSeries

/-!
# Erdős Problem 479: Phase 186 — Gauss representation of `digamma`

## Goal and outcome

Goal: the discrete Gauss (Weierstrass) representation
`ψ(z) = -γ + ∑' n, (1/(n+1) - 1/(n+z))` for every `z` avoiding the poles `0, -1, -2, …`.

Outcome: **tier A, fully proved** (`digamma_eq_neg_eulerMascheroni_add_tsum`, and the packaged
form `digamma_eq_gaussSeries`). No hypothesis remains.

## Route

* `GammaSeq s n = n^s n! / ∏_{j≤n} (s+j)` (`Mathlib/…/Gamma/Beta.lean:230`) tends pointwise to
  `Γ` (`GammaSeq_tendsto_Gamma`, Beta.lean:335).
* Taking logarithms `Lₙ(z) = log Γₙ(z) = z log n + log n! - ∑_{j≤n} log(z+j)` turns the
  pointwise convergence into the explicit series
  `Lₙ(z) = z (log n - Hₙ) - log z + ∑_{k<n} (z/(k+1) - log(1 + z/(k+1)))`
  (`gammaLogSeq_eq`).
* Its derivative is `Bₙ(z) = log n - ∑_{j≤n} 1/(z+j)`, which converges locally uniformly on
  `re z > 0` to `F(z) = -γ + ∑' n, (1/(n+1) - 1/(n+z))` (`tendsto_digammaPartial`).
* `hasDerivAt_of_tendsto_locally_uniformly_on'` gives `L' = F` on `re z > 0`
  (`hasDerivAt_gaussLog`), while `exp ∘ L = Γ` (`exp_gaussLog_eq_Gamma`) gives `L' = Γ'/Γ = ψ`
  there (`digamma_eq_gaussSeries_of_re_pos`). The recurrence `ψ(z+1) = ψ(z) + 1/z` (Mathlib:
  `digamma_apply_add_one`) together with `F(z+1) = F(z) + 1/z` (`gaussSeries_add_one`)
  extends the identity to every `z` avoiding the poles.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset
open scoped Topology

noncomputable section

/-! ## Part 1: the harmonic numbers as complex partial sums -/

/-- The harmonic number `Hₙ = ∑_{j<n} 1/(j+1)`, cast to `ℂ`. -/
lemma harmonic_cast_eq_sum_range (n : ℕ) :
    ((harmonic n : ℚ) : ℂ) = ∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹ := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]
    push_cast
    ring

/-- `log n - Hₙ → -γ` in `ℂ` (from `Real.tendsto_harmonic_sub_log`). -/
lemma tendsto_log_sub_harmonic_complex :
    Tendsto (fun n : ℕ => Complex.log (n : ℂ) - ((harmonic n : ℚ) : ℂ)) atTop
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
  have h := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => ((harmonic n : ℚ) : ℂ) - ((Real.log n : ℝ) : ℂ))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℝ) : ℂ)) := by
    have hc := Complex.ofRealCLM.continuous.tendsto Real.eulerMascheroniConstant
    refine (hc.comp h).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply, map_sub]
    simp
  have h3 : Tendsto (fun n : ℕ => ((Real.log n : ℝ) : ℂ) - ((harmonic n : ℚ) : ℂ))
      atTop (𝓝 (-((Real.eulerMascheroniConstant : ℝ) : ℂ))) := by
    have := h2.neg
    simpa [neg_sub] using this
  refine h3.congr' ?_
  filter_upwards with n
  rw [Complex.natCast_log]

/-! ## Part 2: the Gauss series `-γ + ∑' n, (1/(n+1) - 1/(n+z))` -/

/-- The `n`-th term `1/(n+1) - 1/(n+z)` of the Gauss series for `digamma`. -/
noncomputable def gaussTerm (z : ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + z)⁻¹

/-- The Gauss series `-γ + ∑' n, (1/(n+1) - 1/(n+z))`, the candidate for `digamma z`. -/
noncomputable def gaussSeries (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) + ∑' n : ℕ, gaussTerm z n

/-- Away from the poles, `1/(n+1) - 1/(n+z) = (z-1)/((n+1)(n+z))`. -/
lemma gaussTerm_eq (z : ℂ) (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) (n : ℕ) :
    gaussTerm z n = (z - 1) * ((((n : ℂ) + 1) * ((n : ℂ) + z))⁻¹) := by
  have h1 : (n : ℂ) + 1 ≠ 0 := by
    have h : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast at h ⊢
    exact h
  have h2 : (n : ℂ) + z ≠ 0 := fun h => hz n (by linear_combination h)
  unfold gaussTerm
  rw [mul_inv]
  field_simp
  ring

/-- Norm bound for the Gauss term: `‖1/(n+1) - 1/(n+z)‖ ≤ 8‖z-1‖/(n+1)²` for `n ≥ 2‖z‖`,
`n ≥ 1`. -/
lemma norm_gaussTerm_le (z : ℂ) (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) {n : ℕ}
    (hn : 2 * ‖z‖ ≤ (n : ℝ)) (hn1 : 1 ≤ n) :
    ‖gaussTerm z n‖ ≤ 8 * ‖z - 1‖ * (1 / ((n : ℝ) + 1) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnorm1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    have h : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_natCast]
    push_cast
    ring
  have hnormz : (n : ℝ) / 2 ≤ ‖(n : ℂ) + z‖ := by
    have h : (n : ℝ) ≤ ‖(n : ℂ) + z‖ + ‖z‖ := by
      calc (n : ℝ) = ‖(n : ℂ)‖ := by rw [Complex.norm_natCast]
        _ = ‖((n : ℂ) + z) - z‖ := by ring_nf
        _ ≤ ‖(n : ℂ) + z‖ + ‖z‖ := norm_sub_le _ _
    linarith
  have hnormzpos : (0 : ℝ) < ‖(n : ℂ) + z‖ := by
    have : (0 : ℝ) < (n : ℝ) / 2 := by linarith
    linarith
  have hden : ((n : ℝ) + 1) * ((n : ℝ) / 2) ≤ ((n : ℝ) + 1) * ‖(n : ℂ) + z‖ :=
    mul_le_mul_of_nonneg_left hnormz (by positivity)
  have hdenpos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) / 2) := by positivity
  have hdenpos' : (0 : ℝ) < ((n : ℝ) + 1) * ‖(n : ℂ) + z‖ := by positivity
  have hstep : (((n : ℝ) + 1) * ‖(n : ℂ) + z‖)⁻¹ ≤ (((n : ℝ) + 1) * ((n : ℝ) / 2))⁻¹ :=
    (inv_le_inv₀ hdenpos' hdenpos).mpr hden
  have hfinal : (((n : ℝ) + 1) * ((n : ℝ) / 2))⁻¹ ≤ 8 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have h2 : (2 : ℝ) / ((n : ℝ) + 1) / (n : ℝ) ≤ 8 / ((n : ℝ) + 1) ^ 2 := by
      have h1 : (0:ℝ) < (n : ℝ) + 1 := by linarith
      have h3 : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      field_simp
      nlinarith
    have heq : (((n : ℝ) + 1) * ((n : ℝ) / 2))⁻¹ = 2 / ((n : ℝ) + 1) / (n : ℝ) := by
      field_simp
    rw [heq, mul_one_div]
    exact h2
  calc ‖gaussTerm z n‖
      = ‖z - 1‖ * (((n : ℝ) + 1) * ‖(n : ℂ) + z‖)⁻¹ := by
        rw [gaussTerm_eq z hz n, norm_mul, norm_inv, norm_mul, hnorm1]
    _ ≤ ‖z - 1‖ * (((n : ℝ) + 1) * ((n : ℝ) / 2))⁻¹ :=
        mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
    _ ≤ ‖z - 1‖ * (8 * (1 / ((n : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hfinal (norm_nonneg _)
    _ = 8 * ‖z - 1‖ * (1 / ((n : ℝ) + 1) ^ 2) := by ring

/-- The Gauss series is summable away from the poles. -/
lemma summable_gaussTerm (z : ℂ) (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Summable (gaussTerm z) := by
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ => 8 * ‖z - 1‖ * (1 / ((n : ℝ) + 1) ^ 2)) ?_ ?_
  · have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
        ((Real.summable_one_div_nat_pow).mpr (by norm_num : 1 < 2))
      simpa [Nat.cast_add, Nat.cast_one] using this
    exact h.mul_left _
  · filter_upwards [eventually_ge_atTop ⌈2 * ‖z‖⌉₊, eventually_ge_atTop 1] with n hn hn1
    refine norm_gaussTerm_le z hz ?_ hn1
    exact (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ) |>.mpr hn)

/-! ## Part 3: local uniform convergence on the right half-plane -/

/-- On a compact subset of the right half-plane, `Re` is bounded below by a positive
constant and `‖·‖` is bounded above. -/
lemma exists_compact_bounds {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {z : ℂ | 0 < z.re}) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, δ ≤ z.re ∧ ‖z‖ ≤ R := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 0, le_rfl, by simp⟩
  · obtain ⟨z₀, hz₀K, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
    obtain ⟨z₁, hz₁K, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨z₀.re, hKU hz₀K, ‖z₁‖, norm_nonneg _, fun z hz => ⟨hmin hz, hmax hz⟩⟩

/-- `∑ (n+1)⁻²` is summable, with an arbitrary constant factor. -/
lemma summable_const_one_div_sq (C : ℝ) :
    Summable (fun n : ℕ => C * (1 / ((n : ℝ) + 1) ^ 2)) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
      ((Real.summable_one_div_nat_pow).mpr (by norm_num : 1 < 2))
    simpa [Nat.cast_add, Nat.cast_one] using this
  exact h.mul_left C

/-- The Gauss series is summable locally uniformly on the right half-plane. -/
lemma summableLocallyUniformlyOn_gaussTerm :
    SummableLocallyUniformlyOn (fun n z => gaussTerm z n) {z : ℂ | 0 < z.re} := by
  apply SummableLocallyUniformlyOn.of_locally_bounded_eventually
    (isOpen_lt continuous_const Complex.continuous_re)
  intro K hKU hK
  obtain ⟨δ, hδ, R, hR, hKR⟩ := exists_compact_bounds hK hKU
  refine ⟨fun n : ℕ => 8 * (R + 1) * (1 / ((n : ℝ) + 1) ^ 2),
    summable_const_one_div_sq _, ?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop ⌈2 * R⌉₊, eventually_ge_atTop 1] with n hn hn1
  intro z hz
  have hzR := hKR z hz
  have hz32 : 2 * ‖z‖ ≤ (n : ℝ) := by
    have h2R : (2 * R : ℝ) ≤ n := by
      have := (Nat.le_ceil (2 * R)).trans (Nat.cast_le (α := ℝ) |>.mpr hn)
      linarith [hR]
    linarith [hzR.2]
  have hznopole : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [hzR.1]
  have hbound := norm_gaussTerm_le z hznopole hz32 hn1
  refine hbound.trans ?_
  have hz1 : ‖z - 1‖ ≤ R + 1 := by
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ + 1 := by simp
      _ ≤ R + 1 := by linarith [hzR.2]
  have hnn : (0 : ℝ) ≤ 8 * (1 / ((n : ℝ) + 1) ^ 2) := by positivity
  calc 8 * ‖z - 1‖ * (1 / ((n : ℝ) + 1) ^ 2)
      = (8 * (1 / ((n : ℝ) + 1) ^ 2)) * ‖z - 1‖ := by ring
    _ ≤ (8 * (1 / ((n : ℝ) + 1) ^ 2)) * (R + 1) := by
        apply mul_le_mul_of_nonneg_left hz1 (by positivity)
    _ = 8 * (R + 1) * (1 / ((n : ℝ) + 1) ^ 2) := by ring

/-- The Gauss series converges locally uniformly on the right half-plane. -/
lemma hasSumLocallyUniformlyOn_gaussTerm :
    HasSumLocallyUniformlyOn (fun n z => gaussTerm z n) (fun z => ∑' n, gaussTerm z n)
      {z : ℂ | 0 < z.re} :=
  summableLocallyUniformlyOn_gaussTerm.hasSumLocallyUniformlyOn

/-- The partial sums of the Gauss series converge locally uniformly on the right half-plane. -/
lemma tendstoLocallyUniformlyOn_sum_range_gaussTerm :
    TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N, gaussTerm z n)
      (fun z => ∑' n, gaussTerm z n) atTop {z : ℂ | 0 < z.re} :=
  hasSumLocallyUniformlyOn_gaussTerm.tendstoLocallyUniformlyOn_finsetRange

/-- `Bₙ(z) = log n - ∑_{j≤n} 1/(z+j)`, the logarithmic derivative of `GammaSeq · n`. -/
noncomputable def digammaPartial (n : ℕ) (z : ℂ) : ℂ :=
  Complex.log n - ∑ j ∈ Finset.range (n + 1), ((j : ℂ) + z)⁻¹

/-- Splitting `Bₙ` into the harmonic deficit and the Gauss partial sum. -/
lemma digammaPartial_eq (n : ℕ) (z : ℂ) :
    digammaPartial n z
      = (Complex.log n - ((harmonic (n + 1) : ℚ) : ℂ))
        + ∑ k ∈ Finset.range (n + 1), gaussTerm z k := by
  unfold digammaPartial gaussTerm
  rw [harmonic_cast_eq_sum_range, Finset.sum_sub_distrib]
  ring

/-- Shifting the index of a locally uniformly convergent sequence. -/
lemma TendstoLocallyUniformlyOn.comp_atTop {α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ℕ → α → β} {f : α → β} {s : Set α}
    (h : TendstoLocallyUniformlyOn F f atTop s) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    TendstoLocallyUniformlyOn (fun n => F (φ n)) f atTop s := by
  intro u hu x hx
  obtain ⟨t, ht, hN⟩ := h u hu x hx
  exact ⟨t, ht, hφ.eventually hN⟩

/-- `Bₙ` converges locally uniformly on the right half-plane to the Gauss series. -/
lemma tendsto_digammaPartial :
    TendstoLocallyUniformlyOn (fun n => digammaPartial n) gaussSeries atTop
      {z : ℂ | 0 < z.re} := by
  have h1 : Tendsto (fun n : ℕ => Complex.log (n : ℂ) - ((harmonic (n + 1) : ℚ) : ℂ)) atTop
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have hbase := tendsto_log_sub_harmonic_complex
    have hsucc : Tendsto (fun n : ℕ => ((harmonic (n + 1) : ℚ) : ℂ) - ((harmonic n : ℚ) : ℂ))
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ => ((harmonic (n + 1) : ℚ) : ℂ) - ((harmonic n : ℚ) : ℂ))
          = fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) := by
        funext n
        rw [harmonic_succ]
        push_cast
        ring
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have := hbase.sub hsucc
    rw [show (fun n : ℕ => (Complex.log n - ((harmonic n : ℚ) : ℂ))
          - (((harmonic (n + 1) : ℚ) : ℂ) - ((harmonic n : ℚ) : ℂ)))
        = fun n : ℕ => Complex.log n - ((harmonic (n + 1) : ℚ) : ℂ) from by
      funext n; ring] at this
    simpa using this
  have h2 : TendstoLocallyUniformlyOn (fun n z => ∑ k ∈ Finset.range (n + 1), gaussTerm z k)
      (fun z => ∑' n, gaussTerm z n) atTop {z : ℂ | 0 < z.re} :=
    TendstoLocallyUniformlyOn.comp_atTop tendstoLocallyUniformlyOn_sum_range_gaussTerm
      (tendsto_add_atTop_nat 1)
  have h3 : TendstoLocallyUniformlyOn
      (fun (n : ℕ) z => (Complex.log n - ((harmonic (n + 1) : ℚ) : ℂ))
        + ∑ k ∈ Finset.range (n + 1), gaussTerm z k)
      (fun z => -(Real.eulerMascheroniConstant : ℂ) + ∑' n, gaussTerm z n) atTop
      {z : ℂ | 0 < z.re} := by
    have hconst : TendstoLocallyUniformlyOn
        (fun (n : ℕ) (_ : ℂ) => Complex.log n - ((harmonic (n + 1) : ℚ) : ℂ))
        (fun _ => -(Real.eulerMascheroniConstant : ℂ)) atTop {z : ℂ | 0 < z.re} := by
      intro u hu x hx
      rw [Metric.mem_uniformity_dist] at hu
      obtain ⟨ε, hε, hu'⟩ := hu
      refine ⟨Set.univ, univ_mem, ?_⟩
      filter_upwards [Metric.tendsto_nhds.mp h1 ε hε] with n hn y _
      exact hu' (by simpa [dist_comm] using hn)
    exact hconst.add h2
  refine (h3.congr ?_).congr_right ?_
  · intro n z hz
    exact (digammaPartial_eq n z).symm
  · intro z hz
    rfl

/-! ## Part 4: the logarithm of the Gamma limit formula -/

/-- `Lₙ(z) = log Γₙ(z) = z log n + log n! - ∑_{j≤n} log(z+j)` (principal branches). -/
noncomputable def gammaLogSeq (n : ℕ) (z : ℂ) : ℂ :=
  z * Complex.log (n : ℂ) + Complex.log ((Nat.factorial n : ℕ) : ℂ)
    - ∑ j ∈ Finset.range (n + 1), Complex.log (z + j)

/-- The `k`-th term of the limit series for `Lₙ`: `z/(k+1) - log(1 + z/(k+1))`. -/
noncomputable def gaussLogTerm (z : ℂ) (k : ℕ) : ℂ :=
  z / ((k : ℂ) + 1) - Complex.log (1 + z / ((k : ℂ) + 1))

/-- The pointwise limit of `Lₙ` on the right half-plane. -/
noncomputable def gaussLog (z : ℂ) : ℂ :=
  -z * (Real.eulerMascheroniConstant : ℂ) - Complex.log z + ∑' k : ℕ, gaussLogTerm z k

/-- `log n! = ∑_{j<n} log (j+1)`. -/
lemma log_factorial_eq_sum_range (n : ℕ) :
    Complex.log ((Nat.factorial n : ℕ) : ℂ)
      = ∑ j ∈ Finset.range n, Complex.log ((j : ℂ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Finset.sum_range_succ, ← ih]
    have hcast : ((n + 1 : ℕ) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    rw [Complex.log_ofReal_mul (by positivity : (0:ℝ) < (n : ℝ) + 1)
      (by exact_mod_cast Nat.factorial_ne_zero n)]
    rw [Complex.ofReal_log (by positivity : (0:ℝ) ≤ (n : ℝ) + 1)]
    push_cast
    ring

/-- `log (z + j) = log j + log (1 + z/j)` for `j ≥ 1`, `z` not a pole. -/
lemma log_nat_add_eq (z : ℂ) (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) {j : ℕ} (hj : 1 ≤ j) :
    Complex.log (z + j) = Complex.log (j : ℂ) + Complex.log (1 + z / (j : ℂ)) := by
  have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
  have h1 : 1 + z / (j : ℂ) ≠ 0 := by
    intro h
    have hzj : z = -(j : ℂ) := by
      field_simp at h
      linear_combination h
    exact hz j hzj
  have hmul : ((j : ℝ) : ℂ) * (1 + z / (j : ℂ)) = z + j := by
    push_cast
    field_simp
    ring
  have hlog := Complex.log_ofReal_mul (r := (j : ℝ)) (by exact_mod_cast hj)
    (x := 1 + z / (j : ℂ)) h1
  rw [hmul] at hlog
  rw [hlog, Complex.natCast_log]

/-- Norm bound for the log-series term: for `k+1 ≥ 2‖z‖`,
`‖z/(k+1) - log(1 + z/(k+1))‖ ≤ ‖z‖²/(k+1)²`. -/
lemma norm_gaussLogTerm_le (z : ℂ) {k : ℕ} (hk : 2 * ‖z‖ ≤ (k : ℝ) + 1) :
    ‖gaussLogTerm z k‖ ≤ ‖z‖ ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnorm : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    have h : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_natCast]
    push_cast
    ring
  have hdiv : ‖z / ((k : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [norm_div, hnorm, div_le_iff₀ hkpos]
    linarith
  have h := Complex.norm_log_one_add_sub_self_le
    (z := z / ((k : ℂ) + 1)) (by linarith : ‖z / ((k : ℂ) + 1)‖ < 1)
  have hneg : gaussLogTerm z k
      = -(Complex.log (1 + z / ((k : ℂ) + 1)) - z / ((k : ℂ) + 1)) := by
    unfold gaussLogTerm
    ring
  rw [hneg, norm_neg]
  refine h.trans ?_
  have hle : (1 - ‖z / ((k : ℂ) + 1)‖)⁻¹ ≤ 2 := by
    have ha : (0:ℝ) < 1 - ‖z / ((k : ℂ) + 1)‖ := by linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 - ‖z / ((k : ℂ) + 1)‖ := by linarith
    have := (inv_le_inv₀ ha (by norm_num : (0:ℝ) < 1 / 2)).mpr h2
    simpa using this
  have hnormdiv : ‖z / ((k : ℂ) + 1)‖ ^ 2 = ‖z‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
    rw [norm_div, hnorm, div_pow]
  rw [hnormdiv]
  have hnn : (0:ℝ) ≤ ‖z‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by positivity
  calc ‖z‖ ^ 2 / ((k : ℝ) + 1) ^ 2 * (1 - ‖z / ((k : ℂ) + 1)‖)⁻¹ / 2
      ≤ ‖z‖ ^ 2 / ((k : ℝ) + 1) ^ 2 * 2 / 2 := by
        gcongr
    _ = ‖z‖ ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by ring

/-- The log-series is summable for every `z`. -/
lemma summable_gaussLogTerm (z : ℂ) : Summable (gaussLogTerm z) := by
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun k : ℕ => ‖z‖ ^ 2 * (1 / ((k : ℝ) + 1) ^ 2))
    (summable_const_one_div_sq _) ?_
  filter_upwards [eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with k hk
  refine norm_gaussLogTerm_le z ?_
  have h : (2 * ‖z‖ : ℝ) ≤ k := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ) |>.mpr hk)
  linarith

/-- The key rewriting of `Lₙ` as the harmonic deficit plus the log-series partial sum. -/
lemma gammaLogSeq_eq (n : ℕ) (z : ℂ) (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    gammaLogSeq n z
      = z * (Complex.log n - ((harmonic n : ℚ) : ℂ)) - Complex.log z
        + ∑ k ∈ Finset.range n, gaussLogTerm z k := by
  have hlog : ∑ k ∈ Finset.range n, Complex.log (z + ((k : ℂ) + 1))
      = (∑ k ∈ Finset.range n, Complex.log ((k : ℂ) + 1))
        + ∑ k ∈ Finset.range n, Complex.log (1 + z / ((k : ℂ) + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have h := log_nat_add_eq z hz (j := k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using h
  unfold gammaLogSeq
  rw [log_factorial_eq_sum_range, Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rw [hlog, harmonic_cast_eq_sum_range, mul_sub, Finset.mul_sum]
  unfold gaussLogTerm
  rw [Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv]
  ring

/-- Pointwise convergence of `Lₙ` on the right half-plane. -/
lemma tendsto_gammaLogSeq (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun n => gammaLogSeq n z) atTop (𝓝 (gaussLog z)) := by
  have hznopole : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    linarith
  have h1 : Tendsto (fun n : ℕ => z * (Complex.log n - ((harmonic n : ℚ) : ℂ))) atTop
      (𝓝 (-z * (Real.eulerMascheroniConstant : ℂ))) := by
    have h := tendsto_log_sub_harmonic_complex.const_mul z
    rwa [show z * -(Real.eulerMascheroniConstant : ℂ)
        = -z * (Real.eulerMascheroniConstant : ℂ) by ring] at h
  have h2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gaussLogTerm z k) atTop
      (𝓝 (∑' k : ℕ, gaussLogTerm z k)) :=
    (summable_gaussLogTerm z).hasSum.tendsto_sum_nat
  have h3 : Tendsto (fun n : ℕ => z * (Complex.log n - ((harmonic n : ℚ) : ℂ))
      - Complex.log z + ∑ k ∈ Finset.range n, gaussLogTerm z k) atTop
      (𝓝 (-z * (Real.eulerMascheroniConstant : ℂ) - Complex.log z
        + ∑' k : ℕ, gaussLogTerm z k)) :=
    (h1.sub tendsto_const_nhds).add h2
  refine h3.congr' ?_
  filter_upwards with n
  exact (gammaLogSeq_eq n z hznopole).symm

/-- `exp ∘ Lₙ = Γₙ` for `n ≥ 1`. -/
lemma exp_gammaLogSeq (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.exp (gammaLogSeq n z) = Complex.GammaSeq z n := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hprod : ∀ j ∈ Finset.range (n + 1), z + j ≠ 0 := by
    intro j hj h
    exact hz j (by linear_combination h)
  have h1 : Complex.exp (z * Complex.log (n : ℂ)) = (n : ℂ) ^ z := by
    rw [Complex.cpow_def_of_ne_zero hn0, mul_comm]
  have h2 : Complex.exp (Complex.log ((Nat.factorial n : ℕ) : ℂ))
      = ((Nat.factorial n : ℕ) : ℂ) :=
    Complex.exp_log (by exact_mod_cast Nat.factorial_ne_zero n)
  have h3 : Complex.exp (∑ j ∈ Finset.range (n + 1), Complex.log (z + j))
      = ∏ j ∈ Finset.range (n + 1), (z + j) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun j hj => Complex.exp_log (hprod j hj)
  rw [gammaLogSeq, Complex.exp_sub, Complex.exp_add, h1, h2, h3, Complex.GammaSeq]

/-- `Lₙ` has derivative `Bₙ = digammaPartial n` on the right half-plane. -/
lemma hasDerivAt_gammaLogSeq (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (gammaLogSeq n) (digammaPartial n z) z := by
  have hmem : ∀ j : ℕ, z + j ∈ Complex.slitPlane := by
    intro j
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : (z + (j : ℂ)).re = z.re + (j : ℝ) := by simp
    rw [hre]
    have : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have h1 : HasDerivAt (fun w : ℂ => w * Complex.log (n : ℂ)) (Complex.log (n : ℂ)) z := by
    simpa using (hasDerivAt_id z).mul_const (Complex.log (n : ℂ))
  have h2 : HasDerivAt (fun w : ℂ => ∑ j ∈ Finset.range (n + 1), Complex.log (w + j))
      (∑ j ∈ Finset.range (n + 1), (z + j)⁻¹) z := by
    apply HasDerivAt.fun_sum
    intro j hj
    have h := (Complex.hasDerivAt_log (hmem j)).comp z ((hasDerivAt_id z).add_const (j : ℂ))
    convert h using 1
    · ext y
      simp
    · simp
  have h := (h1.add_const (Complex.log ((Nat.factorial n : ℕ) : ℂ))).sub h2
  convert h using 1
  · ext w
    simp [gammaLogSeq]
  · simp [digammaPartial, add_comm]

/-- `Lₙ` is differentiable on the right half-plane. -/
lemma differentiableOn_gammaLogSeq (n : ℕ) :
    DifferentiableOn ℂ (gammaLogSeq n) {z : ℂ | 0 < z.re} :=
  fun _ hz => (hasDerivAt_gammaLogSeq n hz).differentiableAt.differentiableWithinAt

/-- The derivative of `Lₙ` is `Bₙ`. -/
lemma deriv_gammaLogSeq (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    deriv (gammaLogSeq n) z = digammaPartial n z :=
  (hasDerivAt_gammaLogSeq n hz).deriv

/-! ## Part 5: `L' = F` and `exp ∘ L = Γ`, hence `ψ = F` -/

/-- On the right half-plane, `exp (gaussLog z) = Γ z`. -/
lemma exp_gaussLog_eq_Gamma {z : ℂ} (hz : 0 < z.re) :
    Complex.exp (gaussLog z) = Complex.Gamma z := by
  have hznopole : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    linarith
  have h1 : Tendsto (fun n => Complex.exp (gammaLogSeq n z)) atTop
      (𝓝 (Complex.exp (gaussLog z))) :=
    (Complex.continuous_exp.tendsto (gaussLog z)).comp (tendsto_gammaLogSeq z hz)
  have h2 : Tendsto (fun n => Complex.exp (gammaLogSeq n z)) atTop (𝓝 (Complex.Gamma z)) := by
    refine (Complex.GammaSeq_tendsto_Gamma z).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (exp_gammaLogSeq n hn z hznopole).symm
  exact tendsto_nhds_unique h1 h2

/-- The derivative of `gaussLog` is the Gauss series on the right half-plane. -/
theorem hasDerivAt_gaussLog {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt gaussLog (gaussSeries z) z := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hderiv : TendstoLocallyUniformlyOn (deriv ∘ fun n => gammaLogSeq n) gaussSeries atTop
      {z : ℂ | 0 < z.re} := by
    refine tendsto_digammaPartial.congr ?_
    intro n w hw
    exact (deriv_gammaLogSeq n hw).symm
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun z => gammaLogSeq n z)
      {z : ℂ | 0 < z.re} :=
    Eventually.of_forall fun n => differentiableOn_gammaLogSeq n
  have hpoint : ∀ w ∈ {z : ℂ | 0 < z.re},
      Tendsto (fun n => gammaLogSeq n w) atTop (𝓝 (gaussLog w)) :=
    fun w hw => tendsto_gammaLogSeq w hw
  exact hasDerivAt_of_tendsto_locally_uniformly_on' hU hderiv hdiff hpoint hz

/-- `ψ = Γ'/Γ` agrees with the Gauss series on the right half-plane. -/
theorem digamma_eq_gaussSeries_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z = gaussSeries z := by
  have hznopole : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    linarith
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hderiv := hasDerivAt_gaussLog hz
  have hcongr : (fun w => Complex.exp (gaussLog w)) =ᶠ[𝓝 z] Complex.Gamma := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact exp_gaussLog_eq_Gamma hw
  have h1 : HasDerivAt Complex.Gamma (Complex.exp (gaussLog z) * gaussSeries z) z :=
    hderiv.cexp.congr_of_eventuallyEq hcongr.symm
  have h2 : HasDerivAt Complex.Gamma (deriv Complex.Gamma z) z :=
    (Complex.differentiableAt_Gamma z hznopole).hasDerivAt
  have hEq : Complex.exp (gaussLog z) * gaussSeries z = deriv Complex.Gamma z :=
    h1.unique h2
  have hΓ0 : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hznopole
  rw [Complex.digamma_def, logDeriv_apply, ← hEq, exp_gaussLog_eq_Gamma hz]
  field_simp

/-- Recurrence of the Gauss series: `F(z+1) = F(z) + 1/z`. -/
lemma gaussSeries_add_one (z : ℂ) (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    gaussSeries (z + 1) = gaussSeries z + z⁻¹ := by
  have hz1 : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) := by
    intro m h
    exact hz (m + 1) (by push_cast at h ⊢; linear_combination h)
  have hsum1 : Summable (gaussTerm z) := summable_gaussTerm z hz
  have hsum2 : Summable (gaussTerm (z + 1)) := summable_gaussTerm (z + 1) hz1
  have hterm : ∀ n : ℕ, gaussTerm z n - gaussTerm (z + 1) n
      = ((n : ℂ) + z + 1)⁻¹ - ((n : ℂ) + z)⁻¹ := by
    intro n
    unfold gaussTerm
    ring
  have hpart : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (((n : ℂ) + z + 1)⁻¹ - ((n : ℂ) + z)⁻¹)
        = ((N : ℂ) + z)⁻¹ - z⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hlim : Tendsto (fun N : ℕ => ((N : ℂ) + z)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hfun : (fun N : ℕ => ‖((N : ℂ) + z)⁻¹‖) = fun N : ℕ => (‖(N : ℂ) + z‖)⁻¹ := by
      funext N
      rw [norm_inv]
    rw [hfun]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun N => ?_)
      (tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_natCast_atTop_atTop))
    calc (N : ℝ) - ‖z‖ = ‖(N : ℂ)‖ - ‖z‖ := by rw [Complex.norm_natCast]
      _ ≤ ‖(N : ℂ) + z‖ := by
        have h := norm_sub_le ((N : ℂ) + z) z
        rw [add_sub_cancel_right] at h
        linarith
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (gaussTerm z n - gaussTerm (z + 1) n)) atTop (𝓝 (-z⁻¹)) := by
    simp_rw [hterm, hpart]
    simpa using hlim.sub_const (z⁻¹)
  have hdiff : (∑' n, gaussTerm z n) - (∑' n, gaussTerm (z + 1) n) = -z⁻¹ := by
    rw [← Summable.tsum_sub hsum1 hsum2]
    exact tendsto_nhds_unique (hsum1.sub hsum2).hasSum.tendsto_sum_nat htend
  unfold gaussSeries
  rw [show (∑' n, gaussTerm (z + 1) n) = (∑' n, gaussTerm z n) + z⁻¹ by
    linear_combination -hdiff]
  ring

/-- Iterated recurrence of the Gauss series:
`F(z+N) = F(z) + ∑_{k<N} 1/(z+k)`. -/
lemma gaussSeries_add_nat (z : ℂ) (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) (N : ℕ) :
    gaussSeries (z + N) = gaussSeries z + ∑ k ∈ Finset.range N, (z + k)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN' : ∀ m : ℕ, z + N ≠ -(m : ℂ) := by
      intro m h
      exact hz (m + N) (by push_cast at h ⊢; linear_combination h)
    rw [show z + ((N + 1 : ℕ) : ℂ) = (z + N) + 1 by push_cast; ring,
      gaussSeries_add_one (z + N) hN', ih, Finset.sum_range_succ]
    ring

/-- **Gauss representation of `digamma`**: for every `z` avoiding the poles `0, -1, -2, …`,
`ψ(z) = -γ + ∑' n, (1/(n+1) - 1/(n+z))`. -/
theorem digamma_eq_gaussSeries (z : ℂ) (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.digamma z = gaussSeries z := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < (z + N).re := by
    refine ⟨⌈-z.re⌉₊ + 1, ?_⟩
    have h1 : -z.re ≤ (⌈-z.re⌉₊ : ℝ) := Nat.le_ceil _
    rw [Complex.add_re, Complex.natCast_re]
    push_cast
    linarith
  have hrec_psi : Complex.digamma (z + N)
      = Complex.digamma z + ∑ k ∈ Finset.range N, (z + k)⁻¹ :=
    Complex.digamma_apply_add_nat hz N
  have hrec_F : gaussSeries (z + N)
      = gaussSeries z + ∑ k ∈ Finset.range N, (z + k)⁻¹ :=
    gaussSeries_add_nat z hz N
  have hmain : Complex.digamma (z + N) = gaussSeries (z + N) :=
    digamma_eq_gaussSeries_of_re_pos hN
  have hsum : Complex.digamma z + ∑ k ∈ Finset.range N, (z + k)⁻¹
      = gaussSeries z + ∑ k ∈ Finset.range N, (z + k)⁻¹ := by
    rw [← hrec_psi, ← hrec_F]
    exact hmain
  exact add_right_cancel hsum

/-- **Gauss representation of `digamma`, explicit form**:
`ψ(z) = -γ + ∑_{n≥0} (1/(n+1) - 1/(n+z))` for every `z ∉ {0, -1, -2, …}`. -/
theorem digamma_eq_neg_eulerMascheroni_add_tsum (z : ℂ) (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.digamma z
      = -(Real.eulerMascheroniConstant : ℂ)
        + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - ((n : ℂ) + z)⁻¹) := by
  rw [digamma_eq_gaussSeries z hz, gaussSeries]
  simp only [gaussTerm]

end

end ProofGen.Erdos479

