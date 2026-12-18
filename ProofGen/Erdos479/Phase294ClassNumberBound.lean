module

public import ProofGen.Erdos479.Phase292DedekindZetaCompare
public import ProofGen.Erdos479.Phase223UniformDedekind
public import ProofGen.Erdos479.Phase46Euler

/-!
# Erdős Problem 479: Phase 294 — a degree/discriminant-explicit class-number bound

Phase 223 reduced the class number to a count of small-norm ideals
(`classNumber_le_card_ideals_norm_le_minkowski223`,
`Phase223UniformDedekind.lean:381`) and flagged the missing analytic input
`ζ_K(2) ≤ 2^{d_K}` (`Phase223UniformDedekind.lean:56`).  Phase 292 supplied it
(`norm_dedekindZeta_two_le_two_pow`,
`Phase292DedekindZetaCompare.lean:307`).  This file closes the loop:

* `natCard_absNorm_le_eq_idealSummatory223`: the cardinality of nonzero ideals
  of norm `≤ x` is `idealSummatory K x` (the real summatory ideal-count, i.e.
  `Σ_{1 ≤ n ≤ x} #{I : N I = n}`).
* `idealSummatory_le_sq_mul_zeta_two223`: for `B ≥ 1`,
  `A(B) ≤ B² · ‖ζ_K(2)‖`, from `A(B) = Σ_{n≤B} a_n ≤ Σ_{n≤B} a_n (B/n)²
  = B² Σ_{n≤B} a_n/n² ≤ B² Σ'_n a_n/n² ≤ B² ‖ζ_K(2)‖`.
* `classNumber_le_zeta_two_pow223`:
  `h_K ≤ (4^{d_K} √|discr K|)² · 2^{d_K}` at the Minkowski norm bound
  `B = 4^{d_K} √|discr K|`.

The resulting bound is **exponential** in the degree `d_K` and the
discriminant: it is degree/discriminant-explicit, not polynomial.  It closes
the `ζ_K(2)` gap at `Phase223UniformDedekind.lean:56`, but it does **not**
move the uniform split control: the regulator `R_K` and the Phase 89 tube
constant remain unbounded, so `κ_ℓ, C_ℓ ≤ ℓ^P` is still out of reach.
Erdős 479 itself remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology nonZeroDivisors
open Ideal

set_option linter.style.haveILetI false

variable (K : Type*) [Field K] [NumberField K]

/-! ## 1. Cardinality of small-norm ideals as a summatory count -/

/-- The number of nonzero ideals of norm `≤ x` is the summatory ideal-count
`idealSummatory K x` (for `x ≥ 0`).  This is the `hnorm` step of Phase 90's
`idealSummatory_eq_sum_class`, isolated. -/
theorem natCard_absNorm_le_eq_idealSummatory223 {x : ℝ} (hx : 0 ≤ x) :
    (Nat.card {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) = idealSummatory K x := by
  have hfinI : Finite {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := by
    have h := Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) ⌊x⌋₊
    have h' : Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ ⌊x⌋₊} := h
    exact Finite.of_equiv _
      (Equiv.subtypeEquivRight fun I => Nat.le_floor_iff hx)
  haveI : Fintype {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} :=
    @Fintype.ofFinite _ hfinI
  have hmaps : ∀ I : {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x},
      absNorm (I.1 : Ideal (𝓞 K)) ∈ Finset.Icc 1 ⌊x⌋₊ := by
    intro I
    refine Finset.mem_Icc.mpr ⟨absNorm_pos_of_nonZeroDivisors I.1, ?_⟩
    exact (Nat.le_floor_iff hx).mpr I.2
  have hnorm : (Nat.card {I : (Ideal (𝓞 K))⁰ //
        (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, idealCountReal K n := by
    rw [natCard_eq_sum_fiber (f := fun I : {I : (Ideal (𝓞 K))⁰ //
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} => absNorm (I.1 : Ideal (𝓞 K)))
      (t := Finset.Icc 1 ⌊x⌋₊) hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnle : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
    have e : {I : {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} //
          absNorm (I.1 : Ideal (𝓞 K)) = n}
        ≃ {I : Ideal (𝓞 K) // absNorm I = n} := {
      toFun := fun I => ⟨I.1.1.1, I.2⟩
      invFun := fun I => ⟨⟨⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 => by
        have hn0 : n = 0 := by
          rw [← I.2, h0]
          exact map_zero _
        omega)⟩, by
        show (absNorm I.1 : ℝ) ≤ x
        rw [I.2]
        exact (Nat.le_floor_iff hx).mp hnle⟩, I.2⟩
      left_inv := fun I => rfl
      right_inv := fun I => rfl }
    have h := Nat.card_congr e
    unfold idealCountReal
    exact_mod_cast h
  rw [hnorm]
  rfl

/-! ## 2. The summatory count against `ζ_K(2)` -/

/-- `A(B) = Σ_{n ≤ B} a_n ≤ B² ‖ζ_K(2)‖` for `B ≥ 1`, where `a_n` is the
number of ideals of norm `n`. -/
theorem idealSummatory_le_sq_mul_zeta_two223 {B : ℝ} (hB : 1 ≤ B) :
    idealSummatory K B ≤ B ^ 2 * ‖NumberField.dedekindZeta K (2 : ℂ)‖ := by
  set f : ℕ → ℂ :=
    (fun n => if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-(2 : ℂ)))
    with hfdef
  have hf_norm : Summable (fun n => ‖f n‖) := by
    simpa only [hfdef] using summable_norm_idealCount_term K (s := (2 : ℂ)) (by norm_num)
  have hf_summable : Summable f := hf_norm.of_norm
  have hcount_nonneg : ∀ n, 0 ≤ idealCountReal K n := by
    intro n
    unfold idealCountReal
    positivity
  -- `h n = (f n).re` is `a_n / n²` for `n ≥ 1` and `0` at `n = 0`.
  have hre : ∀ n : ℕ,
      (f n).re = if n = 0 then 0 else idealCountReal K n / (n : ℝ) ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [hfdef]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hfn : f n = idealCount K n * (n : ℂ) ^ (-(2 : ℂ)) := by
        rw [hfdef]
        simp only [hn, ite_false]
      rw [hfn]
      have hpow : (n : ℂ) ^ (-(2 : ℂ)) = (((n : ℝ) ^ 2)⁻¹ : ℝ) := by
        rw [show (-(2 : ℂ)) = -(((2 : ℕ) : ℂ)) by norm_num, Complex.cpow_neg,
          Complex.cpow_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
          ← Complex.ofReal_inv]
      rw [hpow, show idealCount K n = ((idealCountReal K n : ℝ) : ℂ) from
          idealCount_eq_ofReal K n, ← Complex.ofReal_mul, Complex.ofReal_re,
        div_eq_mul_inv, ite_eq_right hn]
  have hh_nonneg : ∀ n, 0 ≤ (f n).re := by
    intro n
    rw [hre n]
    split_ifs with hn
    · norm_num
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact div_nonneg (hcount_nonneg n) (pow_pos hnpos 2).le
  have hh_summable : Summable (fun n => (f n).re) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (f := fun n => ‖f n‖) (g := fun n => ‖(f n).re‖)
      (fun n => norm_nonneg _) (fun n => by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm (f n)) hf_norm
  have hζ_eq : NumberField.dedekindZeta K (2 : ℂ) = ∑' n, f n := by
    rw [dedekindZeta_eq_tsum K]
  have hsum_le : (∑' n, (f n).re) ≤ ‖NumberField.dedekindZeta K (2 : ℂ)‖ := by
    rw [hζ_eq]
    calc ∑' n, (f n).re = (∑' n, f n).re := (Complex.re_tsum hf_summable).symm
      _ ≤ ‖∑' n, f n‖ := Complex.re_le_norm _
  calc idealSummatory K B
      = ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, idealCountReal K n := rfl
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, B ^ 2 * (f n).re := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnle : n ≤ ⌊B⌋₊ := (Finset.mem_Icc.mp hn).2
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
        have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        have hnleB : (n : ℝ) ≤ B :=
          (by exact_mod_cast hnle : (n : ℝ) ≤ (⌊B⌋₊ : ℝ)).trans (Nat.floor_le (le_trans zero_le_one hB))
        have hB2 : (n : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hnpos.le hnleB 2
        have ha : 0 ≤ idealCountReal K n := hcount_nonneg n
        rw [hre n, ite_eq_right (by omega : ¬ n = 0)]
        have h1 : (1 : ℝ) ≤ B ^ 2 / (n : ℝ) ^ 2 := by
          rw [one_le_div hn2]
          exact hB2
        calc idealCountReal K n = idealCountReal K n * 1 := (mul_one _).symm
          _ ≤ idealCountReal K n * (B ^ 2 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 ha
          _ = B ^ 2 * (idealCountReal K n / (n : ℝ) ^ 2) := by
              field_simp
    _ = B ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, (f n).re := (Finset.mul_sum _ _ _).symm
    _ ≤ B ^ 2 * ∑' n, (f n).re := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hh_summable.sum_le_tsum _ (fun n _ => hh_nonneg n)
    _ ≤ B ^ 2 * ‖NumberField.dedekindZeta K (2 : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-! ## 3. Class number bound -/

/-- **Class-number bound (Phase 294):**
`h_K ≤ (4^{d_K} √|discr K|)² · 2^{d_K}`. -/
theorem classNumber_le_zeta_two_pow223 :
    (NumberField.classNumber K : ℝ) ≤
      ((4 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)|) ^ 2 *
        (2 : ℝ) ^ Module.finrank ℚ K := by
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr K : ℝ)| := by
    rw [Real.one_le_sqrt, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ Module.finrank ℚ K := one_le_pow₀ (by norm_num)
  have hB1 : 1 ≤ (4 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)| :=
    one_le_mul_of_one_le_of_one_le h4 hsqrt1
  have hB0 : 0 ≤ (4 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)| :=
    le_trans zero_le_one hB1
  calc (NumberField.classNumber K : ℝ)
      ≤ (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤
          (4 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)|} : ℝ) := by
        exact_mod_cast classNumber_le_card_ideals_norm_le_minkowski223 K
    _ = idealSummatory K
          ((4 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)|) :=
        natCard_absNorm_le_eq_idealSummatory223 K hB0
    _ ≤ ((4 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)|) ^ 2 *
          ‖NumberField.dedekindZeta K (2 : ℂ)‖ :=
        idealSummatory_le_sq_mul_zeta_two223 K hB1
    _ ≤ ((4 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)|) ^ 2 *
          (2 : ℝ) ^ Module.finrank ℚ K :=
        mul_le_mul_of_nonneg_left (norm_dedekindZeta_two_le_two_pow K) (by positivity)

end ProofGen.Erdos479
