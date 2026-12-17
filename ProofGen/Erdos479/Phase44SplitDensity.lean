module

public import ProofGen.Erdos479.Phase43Split
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Erdős Problem 479: Phase 44 — Prime Ideal Theorem Route to Split Densities

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**Step 1 of the Dedekind-zeta route (proved).** For a fixed number field K:
- `primeIdealsLe K x`: prime ideals of norm ≤ x (finite via
  `Ring.HasFiniteQuotients.finite_absNorm_le`).
- `psiK K x`: von Mangoldt sum over prime ideals,
  `Σ_{𝔭} Σ_{e≥1, N𝔭^e≤x} log N𝔭`.
- `PrimeIdealTheoremHyp K`: `psiK K x ~ x` (the prime ideal theorem —
  **open**, requires Dedekind-zeta continuation/nonvanishing absent from Mathlib).
- Elementary consequences proved unconditionally: `psiK1 ≤ psiK`
  (e=1 part), prime-ideal counting `#{𝔭 ≤ y} ≤ psiK(y)/log 2`, and
  `psiK x ≤ 2x` eventually under PIT.

The isolation of split primes from ψ_K (giving c_{m,n}=1/[K_{m,n}:ℚ])
and the discharging of PIT via ζ_K are the remaining steps (Phase 44
audits scoped; ζ_K infrastructure in Mathlib is real-axis residue only).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- Nonzero prime ideals of norm ≤ x in K. -/
noncomputable def primeIdealsLe (x : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) x).toFinset.filter
    (fun I => I.IsPrime ∧ I ≠ ⊥)

theorem mem_primeIdealsLe {x : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ primeIdealsLe K x ↔ I.IsPrime ∧ I ≠ ⊥ ∧ Ideal.absNorm I ≤ x := by
  simp only [primeIdealsLe, Finset.mem_filter, Set.Finite.mem_toFinset,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h3, h1⟩
  · rintro ⟨h2, h3, h1⟩
    exact ⟨h1, h2, h3⟩

/-- Norm of a nonzero prime ideal is at least 2. -/
theorem absNorm_prime_ge_two {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥) :
    2 ≤ Ideal.absNorm 𝔭 := by
  have hne : (0 : 𝓞 K ⧸ 𝔭) ≠ 1 := by
    intro h01
    have hmem : (1 : 𝓞 K) ∈ 𝔭 := by
      have h10 : Ideal.Quotient.mk 𝔭 (1 : 𝓞 K) = 0 := by
        rw [map_one]
        exact h01.symm
      exact Ideal.Quotient.eq_zero_iff_mem.mp h10
    exact h𝔭.ne_top ((Ideal.eq_top_iff_one 𝔭).mpr hmem)
  haveI : Nontrivial (𝓞 K ⧸ 𝔭) := ⟨0, 1, hne⟩
  haveI : Finite (𝓞 K ⧸ 𝔭) := Ring.HasFiniteQuotients.finiteQuotient h𝔭0
  haveI : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite _
  rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- ψ_K(x): von Mangoldt sum over prime ideals of K. -/
noncomputable def psiK (x : ℕ) : ℝ :=
  ∑ 𝔭 ∈ primeIdealsLe K x,
    ∑ e ∈ Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x),
      Real.log (Ideal.absNorm 𝔭)

/-- ψ_K e=1 part: Σ_{𝔭} log N𝔭. -/
noncomputable def psiK1 (x : ℕ) : ℝ :=
  ∑ 𝔭 ∈ primeIdealsLe K x, Real.log (Ideal.absNorm 𝔭)

/-- **Prime ideal theorem hypothesis for K**: ψ_K(x) ~ x. -/
def PrimeIdealTheoremHyp (K : Type*) [Field K] [NumberField K] : Prop :=
  Filter.Tendsto (fun x : ℕ => psiK K x / (x : ℝ)) Filter.atTop (nhds 1)

theorem psiK1_le_psiK (x : ℕ) : psiK1 K x ≤ psiK K x := by
  unfold psiK1 psiK
  apply Finset.sum_le_sum
  intro 𝔭 h𝔭
  obtain ⟨hprime, hnebot, hnormle⟩ := (mem_primeIdealsLe K).mp h𝔭
  have hN2 : 2 ≤ Ideal.absNorm 𝔭 := absNorm_prime_ge_two K hprime hnebot
  have h1mem : 1 ∈ Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x) := by
    simp only [Finset.mem_Icc]
    exact ⟨le_refl 1, Nat.log_pos hN2 hnormle⟩
  have hnn : ∀ e ∈ Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x),
      (0 : ℝ) ≤ Real.log (Ideal.absNorm 𝔭) := by
    intro e _
    exact Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) hN2))
  exact Finset.single_le_sum hnn h1mem

/-- #{prime ideals ≤ y} ≤ ψ_K(y)/log 2. -/
theorem card_primeIdealsLe_le (y : ℕ) :
    ((primeIdealsLe K y).card : ℝ) * Real.log 2 ≤ psiK K y := by
  refine le_trans ?_ (psiK1_le_psiK K y)
  unfold psiK1
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro 𝔭 h𝔭
  obtain ⟨hprime, hnebot, -⟩ := (mem_primeIdealsLe K).mp h𝔭
  have hN2 : 2 ≤ Ideal.absNorm 𝔭 := absNorm_prime_ge_two K hprime hnebot
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hN2)

/-- Under PIT, ψ_K(x) ≤ 2x eventually. -/
theorem psiK_le_two_mul_of_PIT (h : PrimeIdealTheoremHyp K) :
    ∀ᶠ x : ℕ in Filter.atTop, psiK K x ≤ 2 * (x : ℝ) := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h) 1 (by norm_num)
  have hev : ∀ᶠ x : ℕ in Filter.atTop, dist (psiK K x / (x : ℝ)) 1 < 1 :=
    Filter.eventually_atTop.mpr ⟨N, hN⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with x hx hx1
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  rw [Real.dist_eq] at hx
  have h2 : psiK K x / (x : ℝ) < 1 + 1 := by
    have := (abs_lt.mp hx).2
    linarith
  have hnn : (0 : ℝ) ≤ psiK K x := by
    unfold psiK
    apply Finset.sum_nonneg
    intro 𝔭 h𝔭
    apply Finset.sum_nonneg
    intro e _
    obtain ⟨hprime, hnebot, -⟩ := (mem_primeIdealsLe K).mp h𝔭
    exact Real.log_nonneg (by
      exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2)
        (absNorm_prime_ge_two K hprime hnebot)))
  have := (div_lt_iff₀ hxpos).mp h2
  linarith [this, hnn]

/-- Prime-power tail bound: `psiK x ≤ psiK1 x + (log₂ x)·psiK(√x)`. -/
theorem psiK_le_psiK1_add (x : ℕ) :
    psiK K x ≤ psiK1 K x + (Nat.log 2 x : ℝ) * psiK K (Nat.sqrt x) := by
  classical
  have hterm : ∀ 𝔭 ∈ primeIdealsLe K x,
      (∑ e ∈ Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x),
        Real.log (Ideal.absNorm 𝔭)) ≤
      Real.log (Ideal.absNorm 𝔭) +
        (if Ideal.absNorm 𝔭 ≤ Nat.sqrt x then
          (Nat.log 2 x : ℝ) * Real.log (Ideal.absNorm 𝔭) else 0) := by
    intro 𝔭 h𝔭
    obtain ⟨hprime, hnebot, hnormle⟩ := (mem_primeIdealsLe K).mp h𝔭
    have hN2 : 2 ≤ Ideal.absNorm 𝔭 := absNorm_prime_ge_two K hprime hnebot
    have hlognn : (0 : ℝ) ≤ Real.log (Ideal.absNorm 𝔭) :=
      Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) hN2))
    by_cases hNle : Ideal.absNorm 𝔭 ≤ Nat.sqrt x
    · rw [if_pos hNle]
      have hlogle : Nat.log (Ideal.absNorm 𝔭) x ≤ Nat.log 2 x := by
        apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
        refine le_trans (Nat.pow_le_pow_left hN2 _) ?_
        exact Nat.pow_log_le_self _ (by omega : x ≠ 0)
      have hsum_eq : (∑ e ∈ Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x),
          Real.log (Ideal.absNorm 𝔭)) =
          (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp [nsmul_eq_mul]
      rw [hsum_eq]
      have hcast : (Nat.log (Ideal.absNorm 𝔭) x : ℝ) ≤ (Nat.log 2 x : ℝ) + 1 := by
        have h1 : (Nat.log (Ideal.absNorm 𝔭) x : ℝ) ≤ (Nat.log 2 x : ℝ) := by
          exact_mod_cast hlogle
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcast hlognn
      linarith [hmul]
    · rw [if_neg hNle, add_zero]
      have hlog1 : Nat.log (Ideal.absNorm 𝔭) x = 1 := by
        have hge1 : 1 ≤ Nat.log (Ideal.absNorm 𝔭) x := Nat.log_pos hN2 hnormle
        have hlt2 : Nat.log (Ideal.absNorm 𝔭) x < 2 := by
          rw [Nat.log_lt_iff_lt_pow (show 1 < Ideal.absNorm 𝔭 by omega) (by omega : x ≠ 0)]
          have hN2le : x < Ideal.absNorm 𝔭 ^ 2 := by
            have h1 : Nat.sqrt x < Ideal.absNorm 𝔭 := by omega
            have h2 : x < Ideal.absNorm 𝔭 ^ 2 := Nat.sqrt_lt'.mp h1
            exact h2
          exact hN2le
        omega
      rw [hlog1]
      simp
  have hsubset : (primeIdealsLe K x).filter (fun 𝔭 => Ideal.absNorm 𝔭 ≤ Nat.sqrt x) ⊆
      primeIdealsLe K (Nat.sqrt x) := by
    intro 𝔭 h𝔭
    obtain ⟨hmem, hNle⟩ := Finset.mem_filter.mp h𝔭
    obtain ⟨hprime, hnebot, -⟩ := (mem_primeIdealsLe K).mp hmem
    exact (mem_primeIdealsLe K).mpr ⟨hprime, hnebot, hNle⟩
  calc psiK K x ≤ ∑ 𝔭 ∈ primeIdealsLe K x,
        (Real.log (Ideal.absNorm 𝔭) +
          (if Ideal.absNorm 𝔭 ≤ Nat.sqrt x then
            (Nat.log 2 x : ℝ) * Real.log (Ideal.absNorm 𝔭) else 0)) :=
      Finset.sum_le_sum hterm
    _ = psiK1 K x + ∑ 𝔭 ∈ primeIdealsLe K x,
          (if Ideal.absNorm 𝔭 ≤ Nat.sqrt x then
            (Nat.log 2 x : ℝ) * Real.log (Ideal.absNorm 𝔭) else 0) := by
        unfold psiK1
        rw [Finset.sum_add_distrib]
    _ ≤ psiK1 K x + (Nat.log 2 x : ℝ) * psiK K (Nat.sqrt x) := by
        have hsum_eq : (∑ 𝔭 ∈ primeIdealsLe K x,
            (if Ideal.absNorm 𝔭 ≤ Nat.sqrt x then
              (Nat.log 2 x : ℝ) * Real.log (Ideal.absNorm 𝔭) else 0)) =
            (Nat.log 2 x : ℝ) *
              ∑ 𝔭 ∈ (primeIdealsLe K x).filter (fun 𝔭 => Ideal.absNorm 𝔭 ≤ Nat.sqrt x),
                Real.log (Ideal.absNorm 𝔭) := by
          rw [Finset.mul_sum]
          exact (Finset.sum_filter _ _).symm
        rw [hsum_eq]
        have hle : (∑ 𝔭 ∈ (primeIdealsLe K x).filter
              (fun 𝔭 => Ideal.absNorm 𝔭 ≤ Nat.sqrt x),
              Real.log (Ideal.absNorm 𝔭)) ≤ psiK K (Nat.sqrt x) := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_) ?_
          · intro 𝔭 h𝔭 _
            obtain ⟨hprime, hnebot, -⟩ := (mem_primeIdealsLe K).mp h𝔭
            exact Real.log_nonneg (by
              exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2)
                (absNorm_prime_ge_two K hprime hnebot)))
          · exact psiK1_le_psiK K (Nat.sqrt x)
        have hnn2 : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left hle hnn2
        linarith [this]

end ProofGen.Erdos479
