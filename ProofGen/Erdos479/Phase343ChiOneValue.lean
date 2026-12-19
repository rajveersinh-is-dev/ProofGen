module

public import ProofGen.Erdos479.Phase226HeckeRate
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Erdős Problem 479: Phase 343 — a logarithmic value bound for `L(s, χ₃)` at `Re s = 1`

**Scope (read first).** This file proves one *value bound*: there is an explicit
constant `C > 0` with `‖L(1 + it, χ₃)‖ ≤ C · log(|t| + 2)` for all `|t| ≥ 1`,
where `χ₃ = chi3Dir226` is the quadratic character mod 3. It is the `L(χ₃)`
analogue of the ζ bound `norm_riemannZeta_le_of_mem_one_le`
(`Phase153MiddleStrip.lean`), which is what the χ-interpolation exponent
(`Phase156Interp01`) consumes for ζ but not for `L(χ₃)`.

It does **not** prove `ChiNarrowStripLower251` by itself and gives **no**
infinitude statement. Erdős 479 remains **OPEN**.

**Route.** `χ₃` has modulus `3` and period `3` with values `0, 1, -1`, so its
prefix sums `∑_{k < N} χ₃(k)` are bounded by `1` (`chiPrefix_norm_le_one`).
Abel summation (`tendsto_sum_mul_atTop_nhds_one_sub_integral`,
`Mathlib.NumberTheory.AbelSummation`) on the tail `∑_{j ≥ N} χ₃(j) j^{-s}` then
gives the tail bound `‖·‖ ≤ 2‖s‖/Re(s) · N^{-Re(s)}` for `Re s > 1`
(`norm_tail_chi3_le`), while the head `∑_{j < N}` is bounded by a harmonic sum.
Splitting at `N = ⌊|t|⌋ + 3` yields the logarithmic bound on `1 < Re s ≤ 2`
(`norm_LFunction_chi3_le_log`), and continuity of the entire function
`L(·, χ₃)` transfers it to `Re s = 1` (`exists_norm_LFunction_chi3_one_le_log`).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory Filter
open scoped Topology

/-! ## 1. The character `χ₃` as a sequence on `ℕ` and its bounded prefix sums -/

/-- The quadratic character mod `3` viewed as a sequence on `ℕ`. -/
noncomputable def chi3N : ℕ → ℂ := fun n => chi3Dir226 (n : ZMod 3)

/-- `χ₃(0) = 0`. -/
theorem chi3N_zero : chi3N 0 = 0 := by
  simp [chi3N, chi3Dir226_zero]

/-- `χ₃(1) = 1`. -/
theorem chi3N_one : chi3N 1 = 1 := by
  simp [chi3N, chi3Dir226_one]

/-- `χ₃(2) = -1`. -/
theorem chi3N_two : chi3N 2 = -1 := by
  simp [chi3N, chi3Dir226_two]

/-- `χ₃` has period `3`. -/
theorem chi3N_add_three (n : ℕ) : chi3N (n + 3) = chi3N n := by
  simp only [chi3N]
  congr 1
  push_cast
  rw [show (3 : ZMod 3) = 0 by decide]
  ring

/-- Every block of three consecutive values of `χ₃` sums to `0`. -/
theorem chi3N_block (n : ℕ) : chi3N n + chi3N (n + 1) + chi3N (n + 2) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 3 with h | h
    · interval_cases n
      · rw [chi3N_zero, chi3N_one, chi3N_two]; ring
      · have h3 : chi3N 3 = 0 := by
          have := chi3N_add_three 0
          rw [chi3N_zero] at this
          simpa using this
        rw [chi3N_one, chi3N_two, h3]; ring
      · have h3 : chi3N 3 = 0 := by
          have := chi3N_add_three 0
          rw [chi3N_zero] at this
          simpa using this
        have h4 : chi3N 4 = 1 := by
          have := chi3N_add_three 1
          rw [chi3N_one] at this
          simpa using this
        rw [chi3N_two, h3, h4]; ring
    · have e1 : chi3N n = chi3N (n - 3) := by
        rw [← chi3N_add_three (n - 3), Nat.sub_add_cancel h]
      have e2 : chi3N (n + 1) = chi3N (n - 3 + 1) := by
        rw [← chi3N_add_three (n - 3 + 1)]
        congr 1
        omega
      have e3 : chi3N (n + 2) = chi3N (n - 3 + 2) := by
        rw [← chi3N_add_three (n - 3 + 2)]
        congr 1
        omega
      rw [e1, e2, e3]
      exact ih (n - 3) (by omega)

/-- Prefix sums `∑_{k < N} χ₃(k)`. -/
noncomputable def chiPrefix (N : ℕ) : ℂ := ∑ k ∈ Finset.range N, chi3N k

/-- The prefix sums are `3`-periodic. -/
theorem chiPrefix_add_three (N : ℕ) : chiPrefix (N + 3) = chiPrefix N := by
  unfold chiPrefix
  rw [show N + 3 = N + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  rw [show ((∑ k ∈ range N, chi3N k) + chi3N N) + chi3N (N + 1) + chi3N (N + 2)
      = (∑ k ∈ range N, chi3N k) + (chi3N N + chi3N (N + 1) + chi3N (N + 2)) from by ring,
    chi3N_block, add_zero]

/-- **Bounded prefix sums:** `‖∑_{k < N} χ₃(k)‖ ≤ 1`. -/
theorem chiPrefix_norm_le_one (N : ℕ) : ‖chiPrefix N‖ ≤ 1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases lt_or_ge N 3 with h | h
    · interval_cases N
      · simp [chiPrefix]
      · simp [chiPrefix, chi3N_zero]
      · simp [chiPrefix, Finset.sum_range_succ, chi3N_zero, chi3N_one]
    · have h3 : chiPrefix N = chiPrefix (N - 3) := by
        rw [← chiPrefix_add_three (N - 3), Nat.sub_add_cancel h]
      rw [h3]
      exact ih (N - 3) (by omega)

/-- Shift identity for intervals: `∑_{k ≤ m} χ₃(N + k) = chiPrefix (N+m+1) - chiPrefix N`. -/
theorem sum_Icc_chi3N_shift (N m : ℕ) :
    (∑ k ∈ Finset.Icc 0 m, chi3N (N + k)) = chiPrefix (N + m + 1) - chiPrefix N := by
  have h := Finset.sum_range_add (f := chi3N) N (m + 1)
  rw [show N + (m + 1) = N + m + 1 by ring] at h
  have hI : (∑ k ∈ Finset.range (m + 1), chi3N (N + k))
      = ∑ k ∈ Finset.Icc 0 m, chi3N (N + k) := by
    rw [Finset.range_eq_Ico, Finset.Ico_add_one_right_eq_Icc]
  rw [hI] at h
  unfold chiPrefix
  rw [h, add_sub_cancel_left]

/-- **Bounded shifted partial sums:** `‖∑_{k ≤ m} χ₃(N + k)‖ ≤ 2`. -/
theorem norm_sum_Icc_chi3N_shift_le_two (N m : ℕ) :
    ‖∑ k ∈ Finset.Icc 0 m, chi3N (N + k)‖ ≤ 2 := by
  rw [sum_Icc_chi3N_shift]
  refine (norm_sub_le _ _).trans ?_
  have h1 := chiPrefix_norm_le_one (N + m + 1)
  have h2 := chiPrefix_norm_le_one N
  linarith

/-! ## 2. Tail bound for the `χ₃` Dirichlet series by Abel summation -/

/-- The tail `∑_{j ≥ N} χ₃(j) j^{-s}` for `Re s > 1` is bounded by
`2‖s‖/Re(s) · N^{-Re(s)}`: Abel summation against the bounded partial sums of `χ₃`. -/
theorem norm_tail_chi3_le {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑' i : ℕ, LSeries.term chi3N s (i + N)‖
      ≤ 2 * ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hσpos : 0 < s.re := by linarith
  let F : ℝ → ℂ := fun u => ((u + N : ℝ) : ℂ) ^ (-s)
  let C : ℕ → ℂ := fun k => chi3N (N + k)
  let A : ℕ → ℂ := fun m => ∑ k ∈ Finset.Icc 0 m, C k
  have hAbound : ∀ m, ‖A m‖ ≤ 2 := fun m => norm_sum_Icc_chi3N_shift_le_two N m
  have hpos : ∀ u : ℝ, 0 ≤ u → (0 : ℝ) < u + N := fun u hu => by linarith
  -- Differentiability of `F` on `[0,∞)`.
  have hFdiff : ∀ u ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ F u := by
    intro u hu
    exact DifferentiableAt.ofReal_cpow_const (c := -s) (by fun_prop) (by
      have := hpos u hu
      linarith)
  -- Explicit derivative.
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), deriv F u = -s * ((u + N : ℝ) : ℂ) ^ (-s - 1) := by
    intro u hu
    let f : ℝ → ℂ := fun z => (z : ℂ) ^ (-s)
    have hmain : deriv f (u + N) = -s * ((u + N : ℝ) : ℂ) ^ (-s - 1) :=
      Complex.deriv_ofReal_cpow_const (c := -s) (x := u + N) (by
        have hp := hpos u hu; linarith)
    change deriv (fun y : ℝ => f (y + N)) u = -s * ((u + N : ℝ) : ℂ) ^ (-s - 1)
    rw [deriv_comp_add_const]
    exact hmain
  -- Norm of the derivative.
  have hdtnorm : ∀ t : ℝ, 0 ≤ t → ‖deriv F t‖ ≤ ‖s‖ * (t + N) ^ (-s.re - 1) := by
    intro t ht
    rw [hderiv t ht, norm_mul, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < t + N)]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
  -- Local integrability of the derivative.
  have hFint : LocallyIntegrableOn (deriv F) (Set.Ici (0 : ℝ)) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    have hcont : ContinuousOn (fun u : ℝ => -s * ((u + N : ℝ) : ℂ) ^ (-s - 1))
        (Set.Ici 0) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.cpow_const ?_ ?_
      · fun_prop
      · intro u hu
        exact Complex.ofReal_mem_slitPlane.mpr (hpos u hu)
    exact hcont.congr (fun u hu => hderiv u hu)
  -- Domination of the integrand.
  have hgdom : (fun t : ℝ => deriv F t * A ⌊t⌋₊) =O[atTop]
      (fun t : ℝ => ((t ^ (-(s.re + 1)) : ℝ) : ℂ)) := by
    refine Asymptotics.IsBigO.of_bound (2 * ‖s‖) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : (0 : ℝ) < t := by linarith
    have hmono : (t + N) ^ (-s.re - 1) ≤ t ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
    have h1 : ‖deriv F t * A ⌊t⌋₊‖ ≤ 2 * ‖s‖ * t ^ (-(s.re + 1)) := by
      rw [norm_mul]
      have := hdtnorm t ht0.le
      have hA2 : ‖A ⌊t⌋₊‖ ≤ 2 := hAbound _
      have h2 : ‖deriv F t‖ * ‖A ⌊t⌋₊‖ ≤ (‖s‖ * (t + N) ^ (-s.re - 1)) * 2 := by
        gcongr
      have h3 : (‖s‖ * (t + N) ^ (-s.re - 1)) * 2 ≤ (‖s‖ * t ^ (-s.re - 1)) * 2 := by
        have := mul_le_mul_of_nonneg_left hmono (norm_nonneg s)
        linarith
      have h4 : (‖s‖ * t ^ (-s.re - 1)) * 2 = 2 * ‖s‖ * t ^ (-(s.re + 1)) := by
        rw [show -(s.re + 1) = -s.re - 1 by ring]; ring
      linarith
    have hgn : ‖(fun t : ℝ => ((t ^ (-(s.re + 1)) : ℝ) : ℂ)) t‖
        = t ^ (-(s.re + 1)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    rwa [hgn]
  -- Integrability of the dominating function at infinity.
  have hgint_real : IntegrableAtFilter (fun t : ℝ => t ^ (-(s.re + 1))) atTop :=
    ⟨Set.Ioi 1, Ioi_mem_atTop 1,
      integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) (by norm_num)⟩
  have hgint : IntegrableAtFilter (fun t : ℝ => ((t ^ (-(s.re + 1)) : ℝ) : ℂ)) atTop := by
    obtain ⟨u, hu, hint⟩ := hgint_real
    exact ⟨u, hu, Complex.ofRealCLM.integrable_comp hint⟩
  -- The boundary term tends to zero.
  have hlim : Tendsto (fun n : ℕ => F n * A n) atTop (𝓝 0) := by
    have hnormF : ∀ n : ℕ, ‖F n‖ = ((n : ℝ) + N) ^ (-s.re) := by
      intro n
      rw [show F n = (((n : ℝ) + N : ℝ) : ℂ) ^ (-s) from rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + N)]
      simp
    have htend : Tendsto (fun n : ℕ => ((n : ℝ) + N) ^ (-s.re)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hσpos).comp
        (tendsto_atTop_add_const_right atTop (N : ℝ) tendsto_natCast_atTop_atTop)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using htend.const_mul 2)
    rw [norm_mul, hnormF n]
    calc ((n : ℝ) + N) ^ (-s.re) * ‖A n‖ ≤ ((n : ℝ) + N) ^ (-s.re) * 2 := by
          gcongr
          exact hAbound n
      _ = 2 * ((n : ℝ) + N) ^ (-s.re) := by ring
  -- Abel summation in the limit.
  have habel := tendsto_sum_mul_atTop_nhds_one_sub_integral (c := C) (f := F)
    (g := fun t : ℝ => ((t ^ (-(s.re + 1)) : ℝ) : ℂ)) hFdiff hFint hlim hgdom hgint
  -- The shifted Dirichlet tail is the limit of the Abel sums.
  have hterm : ∀ k : ℕ, F k * C k = LSeries.term chi3N s (k + N) := by
    intro k
    have hk : k + N ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero hk]
    show ((k + N : ℝ) : ℂ) ^ (-s) * chi3N (N + k)
      = chi3N (k + N) / ((k + N : ℕ) : ℂ) ^ s
    have hcast : ((k + N : ℝ) : ℂ) = ((k + N : ℕ) : ℂ) := by push_cast; ring
    rw [hcast, Nat.add_comm N k, Complex.cpow_neg, div_eq_mul_inv, mul_comm]
  have hsummable : Summable (fun i : ℕ => LSeries.term chi3N s (i + N)) :=
    (summable_nat_add_iff N).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re chi3Dir226 hs)
  have htail : (∑' i : ℕ, LSeries.term chi3N s (i + N))
      = 0 - ∫ t in Set.Ioi (0 : ℝ), deriv F t * A ⌊t⌋₊ := by
    refine tendsto_nhds_unique hsummable.hasSum.tendsto_sum_nat ?_
    have hshift : Tendsto (fun n : ℕ => n - 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab => Nat.sub_le_sub_right hab 1)
        (fun b => ⟨b + 1, by omega⟩)
    refine (habel.comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hrange : Finset.range n = Finset.Icc 0 (n - 1) := by
      rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hn]
    rw [hrange]
    exact Finset.sum_congr rfl (fun k _ => hterm k)
  -- Bound the remaining integral.
  have hIbound : ‖∫ t in Set.Ioi (0 : ℝ), deriv F t * A ⌊t⌋₊‖
      ≤ 2 * ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by
    have h1 : ‖∫ t in Set.Ioi (0 : ℝ), deriv F t * A ⌊t⌋₊‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖deriv F t * A ⌊t⌋₊‖ :=
      norm_integral_le_integral_norm _
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ‖deriv F t * A ⌊t⌋₊‖
        ≤ 2 * ‖s‖ * (t + N) ^ (-s.re - 1) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [norm_mul]
      have := hdtnorm t ht0.le
      have hA2 : ‖A ⌊t⌋₊‖ ≤ 2 := hAbound _
      have h2 : ‖deriv F t‖ * ‖A ⌊t⌋₊‖ ≤ (‖s‖ * (t + N) ^ (-s.re - 1)) * 2 := by
        gcongr
      have h3 : (‖s‖ * (t + N) ^ (-s.re - 1)) * 2
          = 2 * ‖s‖ * (t + N) ^ (-s.re - 1) := by ring
      linarith
    have hint_maj : (∫ t in Set.Ioi (0 : ℝ), 2 * ‖s‖ * (t + N) ^ (-s.re - 1))
        = 2 * ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
      rw [integral_const_mul]
      congr 1
      have hshift : (∫ t in Set.Ioi (0 : ℝ), (t + N) ^ (-s.re - 1))
          = ∫ u in Set.Ioi (N : ℝ), u ^ (-s.re - 1) := by
        have key : ∀ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t => (t + N) ^ (-s.re - 1)) t
            = (Set.Ioi (N : ℝ)).indicator (fun u => u ^ (-s.re - 1)) (t + N) := by
          intro t
          have hmem : (t + N ∈ Set.Ioi (N : ℝ)) ↔ (t ∈ Set.Ioi (0 : ℝ)) := by
            simp only [Set.mem_Ioi]
            constructor <;> intro h <;> linarith
          by_cases h : t ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h)]
          · rw [Set.indicator_of_notMem h,
              Set.indicator_of_notMem (fun h' => h (hmem.mp h'))]
        calc ∫ t in Set.Ioi (0 : ℝ), (t + N) ^ (-s.re - 1)
            = ∫ t, (Set.Ioi (0 : ℝ)).indicator (fun t => (t + N) ^ (-s.re - 1)) t :=
              (integral_indicator measurableSet_Ioi).symm
          _ = ∫ t, (Set.Ioi (N : ℝ)).indicator (fun u => u ^ (-s.re - 1)) (t + N) := by
              simp_rw [key]
          _ = ∫ u, (Set.Ioi (N : ℝ)).indicator (fun u => u ^ (-s.re - 1)) u :=
              integral_add_right_eq_self _ (N : ℝ)
          _ = ∫ u in Set.Ioi (N : ℝ), u ^ (-s.re - 1) :=
              integral_indicator measurableSet_Ioi
      rw [hshift, integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) (by positivity)]
      rw [show -s.re - 1 + 1 = -s.re by ring]
      rw [show -((N : ℝ) ^ (-s.re)) / (-s.re) = (N : ℝ) ^ (-s.re) / s.re by ring]
    -- Integrability of the majorant.
    have hmaj_int : Integrable (fun t : ℝ => 2 * ‖s‖ * (t + N) ^ (-s.re - 1))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hcont : ContinuousOn (fun t : ℝ => 2 * ‖s‖ * (t + N) ^ (-s.re - 1))
          (Set.Ici (0 : ℝ)) := by
        refine continuousOn_const.mul ?_
        refine ContinuousOn.rpow_const (by fun_prop) ?_
        intro t ht
        exact Or.inl (by
          have h0 : (0 : ℝ) ≤ t := ht
          linarith [hpos t h0] : (t + N : ℝ) ≠ 0)
      have hloc : LocallyIntegrableOn (fun t : ℝ => 2 * ‖s‖ * (t + N) ^ (-s.re - 1))
          (Set.Ici (0 : ℝ)) := hcont.locallyIntegrableOn measurableSet_Ici
      have hbigO : (fun t : ℝ => 2 * ‖s‖ * (t + N) ^ (-s.re - 1)) =O[atTop]
          (fun t : ℝ => t ^ (-s.re - 1)) := by
        refine Asymptotics.IsBigO.of_bound (2 * ‖s‖) ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht0 : (0 : ℝ) < t := by linarith
        have hmono : (t + N) ^ (-s.re - 1) ≤ t ^ (-s.re - 1) :=
          Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (hpos t ht0.le) _),
          abs_of_pos (Real.rpow_pos_of_pos ht0 _),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖s‖)]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      have hgint : IntegrableAtFilter (fun t : ℝ => t ^ (-s.re - 1)) atTop :=
        ⟨Set.Ioi 1, Ioi_mem_atTop 1,
          integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) (by norm_num)⟩
      exact (integrableOn_Ici_iff_integrableOn_Ioi).mp
        (hloc.integrableOn_of_isBigO_atTop hbigO hgint)
    have h2 : (∫ t in Set.Ioi (0 : ℝ), ‖deriv F t * A ⌊t⌋₊‖)
        ≤ ∫ t in Set.Ioi (0 : ℝ), 2 * ‖s‖ * (t + N) ^ (-s.re - 1) := by
      refine integral_mono_of_nonneg (Eventually.of_forall (fun t => norm_nonneg _)) hmaj_int ?_
      exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall (fun t ht => hpt t ht))
    calc ‖∫ t in Set.Ioi (0 : ℝ), deriv F t * A ⌊t⌋₊‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖deriv F t * A ⌊t⌋₊‖ := h1
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), 2 * ‖s‖ * (t + N) ^ (-s.re - 1) := h2
      _ = 2 * ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := hint_maj
      _ = 2 * ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by ring
  rw [htail, show (0 : ℂ) - ∫ t in Set.Ioi (0 : ℝ), deriv F t * A ⌊t⌋₊
      = -(∫ t in Set.Ioi (0 : ℝ), deriv F t * A ⌊t⌋₊) by ring, norm_neg]
  exact hIbound

/-! ## 3. Head bound and the logarithmic value bound on `1 < Re s ≤ 2` -/

/-- `‖χ₃(n)‖ ≤ 1` for every `n` (the values lie in `{0, 1, -1}`). -/
theorem norm_chi3N_le_one (n : ℕ) : ‖chi3N n‖ ≤ 1 :=
  DirichletCharacter.norm_le_one chi3Dir226 _

/-- Term bound for `Re s ≥ 1`: `‖χ₃(n) · n^{-s}‖ ≤ n^{-1}` for `n ≥ 1`. -/
theorem norm_LSeries_term_chi3N_le {s : ℂ} (hs : 1 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖LSeries.term chi3N s n‖ ≤ (n : ℝ)⁻¹ := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnorm : ‖((n : ℕ) : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
    rw [show ((n : ℕ) : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hnR]
  rw [LSeries.term_of_ne_zero hn0, norm_div, hnorm]
  have hpos : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hnR _
  rw [div_le_iff₀ hpos]
  calc ‖chi3N n‖ ≤ 1 := norm_chi3N_le_one n
    _ = (n : ℝ)⁻¹ * (n : ℝ) := (inv_mul_cancel₀ hnR.ne').symm
    _ ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ s.re := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs

/-- Head bound: `‖∑_{n<N} χ₃(n) n^{-s}‖ ≤ 1 + log N` for `Re s ≥ 1`, `N ≥ 1`. -/
theorem norm_sum_range_term_chi3N_le {s : ℂ} (hs : 1 ≤ s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.range N, LSeries.term chi3N s n‖ ≤ 1 + Real.log N := by
  have hsum_le : ∑ n ∈ Finset.range N, ‖LSeries.term chi3N s n‖
      ≤ ∑ n ∈ Finset.range N, (n : ℝ)⁻¹ := by
    refine Finset.sum_le_sum (fun n _ => ?_)
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      rw [LSeries.term_zero, norm_zero]
      simp
    · exact norm_LSeries_term_chi3N_le hs hpos
  refine (norm_sum_le _ _).trans (hsum_le.trans ?_)
  have hrange : Finset.range N = Finset.Icc 0 (N - 1) := by
    rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hN]
  have hharm : ∑ n ∈ Finset.Icc 0 (N - 1), (n : ℝ)⁻¹ = harmonic (N - 1) := by
    rw [harmonic_eq_sum_Icc]
    have hins : Finset.Icc 0 (N - 1) = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp)]
    simp
  rw [hrange, hharm]
  rcases eq_or_lt_of_le hN with h | h
  · subst h
    simp
  · calc harmonic (N - 1) ≤ 1 + Real.log ((N - 1 : ℕ) : ℝ) := harmonic_le_one_add_log _
      _ ≤ 1 + Real.log (N : ℝ) := by
          have hlog : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
            refine Real.log_le_log (by exact_mod_cast (by omega : 0 < N - 1)) ?_
            exact_mod_cast Nat.sub_le N 1
          linarith

/-- **Logarithmic value bound on `1 < Re s ≤ 2`, `|Im s| ≥ 1`:**
`‖L(s, χ₃)‖ ≤ 8 log(|Im s| + 2)`, splitting the Dirichlet series at
`N = ⌊|Im s|⌋ + 3` into a harmonic head and an Abel tail. -/
theorem norm_LFunction_chi3_le_log {s : ℂ} (h1 : 1 < s.re) (h2 : s.re ≤ 2)
    (ht : 1 ≤ |s.im|) :
    ‖DirichletCharacter.LFunction chi3Dir226 s‖ ≤ 8 * Real.log (|s.im| + 2) := by
  let N : ℕ := ⌊|s.im|⌋₊ + 3
  have hN3 : 3 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNcast : (N : ℝ) = (⌊|s.im|⌋₊ : ℝ) + 3 := by
    rw [show N = ⌊|s.im|⌋₊ + 3 from rfl]
    push_cast
    ring
  have hNge : |s.im| + 2 ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one |s.im|
    rw [hNcast]
    linarith
  have hNle : (N : ℝ) ≤ 2 * (|s.im| + 2) := by
    have hfl := Nat.floor_le (show (0 : ℝ) ≤ |s.im| by linarith)
    rw [hNcast]
    nlinarith [abs_nonneg s.im]
  have hnorm_s : ‖s‖ ≤ (N : ℝ) := by
    have hsle : ‖s‖ ≤ 2 + |s.im| := by
      calc ‖s‖ = ‖((s.re : ℂ)) + Complex.I * ((s.im : ℝ) : ℂ)‖ := by
            rw [mul_comm Complex.I (((s.im : ℝ)) : ℂ), Complex.re_add_im]
        _ ≤ ‖((s.re : ℝ) : ℂ)‖ + ‖Complex.I * ((s.im : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |s.re| + |s.im| := by
            rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
        _ ≤ 2 + |s.im| := by
            have : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, h2⟩
            linarith
    linarith
  have hsummable : Summable (LSeries.term chi3N s) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re chi3Dir226 h1
  have hsplit : LSeries chi3N s
      = (∑ n ∈ Finset.range N, LSeries.term chi3N s n)
        + ∑' i : ℕ, LSeries.term chi3N s (i + N) := by
    rw [show LSeries chi3N s = ∑' n : ℕ, LSeries.term chi3N s n from rfl]
    exact (hsummable.sum_add_tsum_nat_add N).symm
  have htail : ‖∑' i : ℕ, LSeries.term chi3N s (i + N)‖ ≤ 2 := by
    refine (norm_tail_chi3_le h1 hN1).trans ?_
    have hNpow : (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
    have hNpowpos : (0 : ℝ) < (N : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos hNpos _
    have hdiv : 2 * ‖s‖ / s.re ≤ 2 * (N : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < s.re)]
      nlinarith [hnorm_s, norm_nonneg s]
    calc 2 * ‖s‖ / s.re * (N : ℝ) ^ (-s.re)
        ≤ 2 * (N : ℝ) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hdiv hNpowpos.le
      _ ≤ 2 * (N : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left hNpow (by positivity)
      _ = 2 := by
          rw [Real.rpow_neg_one, mul_assoc, mul_inv_cancel₀ hNpos.ne', mul_one]
  have hhead : ‖∑ n ∈ Finset.range N, LSeries.term chi3N s n‖ ≤ 1 + Real.log N :=
    norm_sum_range_term_chi3N_le h1.le hN1
  have hlogN : Real.log N ≤ Real.log (|s.im| + 2) + 1 := by
    have hmul : Real.log (2 * (|s.im| + 2)) = Real.log 2 + Real.log (|s.im| + 2) :=
      Real.log_mul (by norm_num) (by positivity)
    have hle : Real.log N ≤ Real.log (2 * (|s.im| + 2)) :=
      Real.log_le_log (by exact_mod_cast hN1) hNle
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (|s.im| + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_three
    linarith
  have hcombine : ‖DirichletCharacter.LFunction chi3Dir226 s‖ ≤ 3 + Real.log N := by
    rw [chi3Dir226_LFunction_eq_LSeries h1]
    change ‖LSeries chi3N s‖ ≤ 3 + Real.log N
    rw [hsplit]
    calc ‖(∑ n ∈ Finset.range N, LSeries.term chi3N s n)
          + ∑' i : ℕ, LSeries.term chi3N s (i + N)‖
        ≤ ‖∑ n ∈ Finset.range N, LSeries.term chi3N s n‖
          + ‖∑' i : ℕ, LSeries.term chi3N s (i + N)‖ := norm_add_le _ _
      _ ≤ (1 + Real.log N) + 2 := add_le_add hhead htail
      _ = 3 + Real.log N := by ring
  calc ‖DirichletCharacter.LFunction chi3Dir226 s‖ ≤ 3 + Real.log N := hcombine
    _ ≤ 3 + (Real.log (|s.im| + 2) + 1) := by linarith
    _ = 4 + Real.log (|s.im| + 2) := by ring
    _ ≤ 8 * Real.log (|s.im| + 2) := by nlinarith

/-! ## 4. Continuity transfer to `Re s = 1` -/

/-- **A logarithmic value bound at `Re s = 1`:** there is `C > 0` with
`‖L(1 + it, χ₃)‖ ≤ C log(|t| + 2)` for all `|t| ≥ 1`. Continuity of the entire
function `L(·, χ₃)` transfers the bound proved on `1 < Re s ≤ 2` to the line
`Re s = 1`. -/
theorem exists_norm_LFunction_chi3_one_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ |t| →
      ‖DirichletCharacter.LFunction chi3Dir226 ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * Real.log (|t| + 2) := by
  refine ⟨8, by norm_num, fun t ht => ?_⟩
  have hcontσ : ContinuousAt (fun σ : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I)) 1 :=
    (Complex.continuous_ofReal.add_const _).continuousAt
  have htend1 : Tendsto (fun σ : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I))
      (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
    have h := hcontσ.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using h
  have htend : Tendsto
      (fun σ : ℝ => DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I))
      (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction chi3Dir226 ((1 : ℂ) + (t : ℂ) * Complex.I))) :=
    (chi3Dir226_differentiable_LFunction.continuous.continuousAt).tendsto.comp htend1
  have htendnorm : Tendsto
      (fun σ : ℝ => ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      (𝓝[>] (1 : ℝ))
      (𝓝 ‖DirichletCharacter.LFunction chi3Dir226 ((1 : ℂ) + (t : ℂ) * Complex.I)‖) :=
    (continuous_norm.tendsto _).comp htend
  refine le_of_tendsto_of_tendsto htendnorm tendsto_const_nhds ?_
  have hm1 : Set.Ioi (1 : ℝ) ∈ 𝓝[>] (1 : ℝ) := self_mem_nhdsWithin
  have hm2 : Set.Iio (2 : ℝ) ∈ 𝓝[>] (1 : ℝ) :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num))
  have hmem : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) :=
    Filter.inter_mem hm1 hm2
  filter_upwards [hmem] with σ hσ
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have := norm_LFunction_chi3_le_log (s := (σ : ℂ) + (t : ℂ) * Complex.I)
    (by rw [hre]; exact hσ.1) (by rw [hre]; exact hσ.2.le) (by rw [him]; exact ht)
  simpa [hre, him] using this
