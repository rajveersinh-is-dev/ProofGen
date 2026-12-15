module

public import ProofGen.Erdos479.Phase238VaughanTaoForm
public import ProofGen.Erdos479.Phase135BrunTitchmarsh
public import ProofGen.Erdos479.Phase132SharpSieve
public import ProofGen.Erdos479.Phase183APDevSmall

/-!
# Erdős Problem 479: Phase 239 — the Type-I piece at the consumed parameters

## Motivation

`research/wave6/WALL_A_apdev.md`, reduction A4.  The AP-deviation wall is fed by
`tyIIPieceL2Hyp238` through `psiMeanSqHyp166_of_typeI_typeII238`
(`Phase238VaughanTaoForm.lean:522`).  That theorem consumes `TypeIPieceL2Hyp238 K₁ A`,
a predicate quantified over **all** truncation parameters `u, v`
(`Phase238VaughanTaoForm.lean:505`), but the Vaughan split actually used is
`primMeanSq166_psi_le_three166 Q 1 1 X`, i.e. only `u = v = 1`.

At `u = v = 1` the two Type-I arithmetic functions degenerate:
`vaughanTypeI1 1 = ArithmeticFunction.log` (because `μ_{≤1}` is the convolution unit)
and `vaughanTypeI2 1 1 = 0` (because `Λ_{≤1} = 0`).  The remaining Type-I piece is
therefore the logarithmic weight, whose character sums are controlled by
Pólya–Vinogradov, itself a short consequence of the fixed-modulus Fourier inversion
`norm_sum_char_eq` (`Phase132SharpSieve.lean:1218`) and the geometric-sum bound
`norm_sum_exp2pi_le` (`Phase132SharpSieve.lean:239`).

## What is proved here

1. **§1** the two degenerations `vaughanTypeI1 1 = log`, `vaughanTypeI2 1 1 = 0`;
2. **§2** the harmonic bookkeeping on `ZMod` (`sum_zmod_val239`,
   `sum_inv_min_val_le239`);
3. **§3** Pólya–Vinogradov `exists_norm_sum_chi_le239` and the logarithmic-weight
   bound `exists_norm_sum_log_mul_chi_le239`;
4. **§4** the Type-I mean square at `u = v = 1` with an explicit constant
   (`TypeIPieceL2AtOneHyp239`, proved as `typeIPieceL2AtOne239`);
5. **§5** the chain `TypeIIPieceL2Hyp238 K 2 → BVLevelSum183 (√K') primT219`.

## Deviation from the literal brief (reported, not silently changed)

The full predicate `TypeIPieceL2Hyp238 K A` cannot be proved here: its `u = X` clause is
literally `PsiMeanSqHyp166 K A` (since `vaughanTypeI1 X n = Λ n` for `n ≤ X`), i.e. the
open Bombieri–Vinogradov input itself.  This file proves the exactly-consumed `u = v = 1`
instance instead, named `TypeIPieceL2AtOneHyp239`, and reruns the Phase 238 chain with it.

Erdős 479 remains open.  No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped ArithmeticFunction

/-! ## 1. The Type-I pieces at `u = v = 1` -/

/-- At `u = 1` the truncated Möbius function is the convolution unit. -/
theorem truncAF_one_moebius_eq_one239 : truncAF 1 moebiusR = (1 : ArithmeticFunction ℝ) := by
  ext n
  rw [truncAF_apply]
  rcases n with _ | n
  · simp [moebiusR]
  · rcases n with _ | n
    · simp [moebiusR]
    · rw [ite_eq_right (by omega)]
      simp

/-- `Λ_{≤1} = 0`: the truncated von Mangoldt function at `1` vanishes. -/
theorem truncAF_one_vonMangoldt_eq_zero239 :
    truncAF 1 ArithmeticFunction.vonMangoldt = 0 := by
  ext n
  rw [truncAF_apply]
  rcases n with _ | n
  · simp
  · rcases n with _ | n
    · simp
    · rw [ite_eq_right (by omega)]
      simp

/-- **The first Type-I piece at `u = 1` is the logarithm.** -/
theorem vaughanTypeI1_one239 : vaughanTypeI1 1 = ArithmeticFunction.log := by
  unfold vaughanTypeI1
  rw [truncAF_one_moebius_eq_one239, one_mul]

/-- **The second Type-I piece at `u = v = 1` vanishes.** -/
theorem vaughanTypeI2_one239 : vaughanTypeI2 1 1 = 0 := by
  unfold vaughanTypeI2
  rw [truncAF_one_vonMangoldt_eq_zero239, mul_zero, zero_mul]

/-- The two degenerations together, as in the plan. -/
theorem vaughanTypeI_one239 :
    vaughanTypeI1 1 = ArithmeticFunction.log ∧ vaughanTypeI2 1 1 = 0 :=
  ⟨vaughanTypeI1_one239, vaughanTypeI2_one239⟩

/-! ## 2. Harmonic bookkeeping on `ZMod`

The Pólya–Vinogradov step needs `∑_{k ≠ 0} 1/d(k) ≲ log q` where
`d(k) = min k.val (q − k.val)` is the circular distance of `k` to `0`. -/

/-- Reindexing a sum over `ZMod q` by the representative `k.val ∈ [0, q)`. -/
theorem sum_zmod_val239 {q : ℕ} [NeZero q] (F : ℕ → ℝ) :
    (∑ k : ZMod q, F k.val) = ∑ j ∈ Finset.range q, F j := by
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_range.mpr (ZMod.val_lt k)
  · intro a _ b _ hab
    exact ZMod.val_injective q hab
  · intro j hj
    exact ⟨(j : ZMod q), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
  · intro k _
    rfl

/-- The `ℚ`-valued harmonic number, cast to `ℝ`, as a range sum. -/
theorem harmonic_eq_sum_range239 (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ))⁻¹ := by
  rw [harmonic]
  push_cast
  rfl

/-- `∑_{j<q} 1/(j+1) = H_q`. -/
theorem sum_range_succ_inv_eq_harmonic239 (q : ℕ) :
    (∑ j ∈ Finset.range q, (((j + 1 : ℕ) : ℝ))⁻¹) = (harmonic q : ℝ) :=
  (harmonic_eq_sum_range239 q).symm

/-- `∑_{j<q} 1/j = H_{q−1}` (the `j = 0` term is `0`). -/
theorem sum_range_inv_eq_harmonic239 {q : ℕ} (hq : 1 ≤ q) :
    (∑ j ∈ Finset.range q, ((j : ℝ))⁻¹) = (harmonic (q - 1) : ℝ) := by
  conv_lhs => rw [show q = (q - 1) + 1 by omega]
  rw [Finset.sum_range_succ', Nat.cast_zero, inv_zero, add_zero]
  exact sum_range_succ_inv_eq_harmonic239 (q - 1)

/-- `∑_{j<q} 1/(q−j) = H_q` (the `j = 0` term is `1/q`, the reflected range). -/
theorem sum_range_sub_inv_eq_harmonic239 (q : ℕ) :
    (∑ j ∈ Finset.range q, (((q - j : ℕ) : ℝ))⁻¹) = (harmonic q : ℝ) := by
  rw [← sum_range_succ_inv_eq_harmonic239 q]
  rw [← Finset.sum_range_reflect (fun i => (((i + 1 : ℕ) : ℝ))⁻¹) q]
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j < q := Finset.mem_range.mp hj
  have h : q - 1 - j + 1 = q - j := by omega
  rw [h]

/-- **Harmonic bound for the circular distance:**
`∑_{k : ZMod q} 1/min(k, q−k) ≤ 2(1 + log q)` for `q ≥ 2`. -/
theorem sum_inv_min_val_le239 {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∑ k : ZMod q, ((min k.val (q - k.val) : ℕ) : ℝ)⁻¹) ≤ 2 * (1 + Real.log q) := by
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hpt : ∀ k : ZMod q, ((min k.val (q - k.val) : ℕ) : ℝ)⁻¹
      ≤ (((k.val : ℕ) : ℝ))⁻¹ + (((q - k.val : ℕ) : ℝ))⁻¹ := by
    intro k
    rcases le_total k.val (q - k.val) with hle | hle
    · rw [min_eq_left hle]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hle]
      exact le_add_of_nonneg_left (by positivity)
  calc (∑ k : ZMod q, ((min k.val (q - k.val) : ℕ) : ℝ)⁻¹)
      ≤ ∑ k : ZMod q, (((k.val : ℕ) : ℝ)⁻¹ + (((q - k.val : ℕ) : ℝ))⁻¹) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = (∑ k : ZMod q, (((k.val : ℕ) : ℝ))⁻¹)
          + ∑ k : ZMod q, (((q - k.val : ℕ) : ℝ))⁻¹ := Finset.sum_add_distrib
    _ = (∑ j ∈ Finset.range q, ((j : ℝ))⁻¹)
          + ∑ j ∈ Finset.range q, (((q - j : ℕ) : ℝ))⁻¹ := by
        rw [sum_zmod_val239 (fun j => ((j : ℝ))⁻¹),
          sum_zmod_val239 (fun j => (((q - j : ℕ) : ℝ))⁻¹)]
    _ = (harmonic (q - 1) : ℝ) + (harmonic q : ℝ) := by
        rw [sum_range_inv_eq_harmonic239 hq1, sum_range_sub_inv_eq_harmonic239 q]
    _ ≤ (1 + Real.log ((q - 1 : ℕ) : ℝ)) + (1 + Real.log q) := by
        have h1 : (harmonic (q - 1) : ℝ) ≤ 1 + Real.log ((q - 1 : ℕ) : ℝ) :=
          harmonic_le_one_add_log (q - 1)
        have h2 : (harmonic q : ℝ) ≤ 1 + Real.log q := harmonic_le_one_add_log q
        linarith
    _ ≤ 2 * (1 + Real.log q) := by
        have hlog : Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log q := by
          apply Real.log_le_log
          · have : 1 ≤ q - 1 := by omega
            exact_mod_cast this
          · exact_mod_cast Nat.sub_le q 1
        linarith

/-! ## 3. Pólya–Vinogradov from the fixed-modulus Fourier inversion -/

/-- The additive Fourier transform of the constant sequence `1` is the geometric sum
`∑_{n≤N} e^{2πin·(k/q)}`. -/
theorem additiveFourier_one_apply239 {q : ℕ} (N : ℕ) (k : ZMod q) :
    additiveFourier N (fun _ => (1 : ℂ)) k
      = ∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * ((k.val : ℝ) / (q : ℝ))) := by
  unfold additiveFourier
  exact Finset.sum_congr rfl fun n _ => by rw [one_mul]

/-- **Geometric bound at a nonzero frequency:**
`‖∑_{n≤N} e^{2πin·k/q}‖ ≤ q/(2·min k (q−k))` for `k ≠ 0` in `ZMod q`. -/
theorem norm_additiveFourier_one_le239 {q : ℕ} [NeZero q] (N : ℕ) {k : ZMod q}
    (hk : k ≠ 0) :
    ‖additiveFourier N (fun _ => (1 : ℂ)) k‖
      ≤ (q : ℝ) / (2 * ((min k.val (q - k.val) : ℕ) : ℝ)) := by
  have hq : 0 < q := NeZero.pos q
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hval : k.val ≠ 0 := fun h => hk ((ZMod.val_eq_zero k).mp h)
  have hvalR : ((k.val : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hval
  have hval_lt : k.val < q := ZMod.val_lt k
  rw [additiveFourier_one_apply239]
  rcases le_total (2 * k.val) q with hle | hge
  · -- first half: `θ = k/q`, `|θ| ≤ 1/2`
    have hmin : min k.val (q - k.val) = k.val := by omega
    have hhalf : |((k.val : ℝ) / (q : ℝ))| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hqR]
      have h2 : ((2 * k.val : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
      push_cast at h2
      linarith
    have hne : ((k.val : ℝ) / (q : ℝ)) ≠ 0 := div_ne_zero hvalR hqR.ne'
    refine (norm_sum_exp2pi_le hne hhalf N).trans ?_
    rw [hmin, abs_of_nonneg (by positivity)]
    field_simp
    norm_num
  · -- second half: `θ = k/q − 1`, `|θ| ≤ 1/2`
    have hmin : min k.val (q - k.val) = q - k.val := by omega
    have hqkpos : 0 < q - k.val := by omega
    have hqkR : (((q - k.val : ℕ)) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.pos_iff_ne_zero.mp hqkpos
    have hhalf : |((k.val : ℝ) / (q : ℝ) - 1)| ≤ 1 / 2 := by
      have h1 : ((k.val : ℝ) / (q : ℝ) - 1) ≤ 0 := by
        rw [sub_nonpos, div_le_one hqR]
        exact_mod_cast hval_lt.le
      rw [abs_of_nonpos h1, neg_sub]
      have hqk : ((q - k.val : ℕ) : ℝ) = (q : ℝ) - k.val := by rw [Nat.cast_sub hval_lt.le]
      rw [show (1 : ℝ) - (k.val : ℝ) / (q : ℝ) = ((q - k.val : ℕ) : ℝ) / (q : ℝ) by
        rw [hqk]
        field_simp]
      rw [div_le_iff₀ hqR]
      have h2 : ((q - k.val : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
        rw [hqk]
        have hcast : ((q : ℕ) : ℝ) ≤ ((2 * k.val : ℕ) : ℝ) := by exact_mod_cast hge
        push_cast at hcast
        linarith
      linarith
    have hne : ((k.val : ℝ) / (q : ℝ) - 1) ≠ 0 := by
      intro h
      have : ((k.val : ℝ)) = (q : ℝ) := by
        field_simp at h
        linarith
      have : k.val = q := by exact_mod_cast this
      omega
    have hcongr : ∀ n : ℕ, exp2pi ((n : ℝ) * ((k.val : ℝ) / (q : ℝ)))
        = exp2pi ((n : ℝ) * (((k.val : ℝ) / (q : ℝ)) - 1)) := by
      intro n
      have harg : (n : ℝ) * ((k.val : ℝ) / (q : ℝ))
          = (n : ℝ) * (((k.val : ℝ) / (q : ℝ)) - 1) + (n : ℤ) := by
        push_cast
        ring
      rw [harg, exp2pi_period_int]
    rw [Finset.sum_congr rfl fun n _ => hcongr n]
    refine (norm_sum_exp2pi_le hne hhalf N).trans ?_
    have hnonpos : ((k.val : ℝ) / (q : ℝ) - 1) ≤ 0 := by
      rw [sub_nonpos, div_le_one hqR]
      exact_mod_cast hval_lt.le
    rw [hmin, abs_of_nonpos hnonpos, neg_sub]
    have heq : (1 : ℝ) - (k.val : ℝ) / (q : ℝ) = ((q - k.val : ℕ) : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub hval_lt.le, eq_div_iff hqR.ne', sub_mul, one_mul,
        div_mul_cancel₀ _ hqR.ne']
    rw [heq]
    field_simp
    norm_num

/-- **The Fourier side of the Pólya–Vinogradov bound:**
`‖∑_k χ⁻¹(−k)·Â(k)‖ ≤ q(1 + log q)`, where `Â` is the additive Fourier
transform of the constant sequence `1`.  At `k = 0` the character factor
vanishes (`χ(0) = 0`, needing `Nontrivial (ZMod q)`); at `k ≠ 0` the geometric
bound `norm_additiveFourier_one_le239`, `‖χ‖ ≤ 1` and the harmonic mass
`sum_inv_min_val_le239` apply. -/
theorem norm_sum_chi_mul_additiveFourier_le239 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (N : ℕ) :
    ‖∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N (fun _ => (1 : ℂ)) k‖
      ≤ (q : ℝ) * (1 + Real.log q) := by
  haveI : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hpt : ∀ k : ZMod q,
      ‖χ⁻¹ (-k) * additiveFourier N (fun _ => (1 : ℂ)) k‖
        ≤ ((min k.val (q - k.val) : ℕ) : ℝ)⁻¹ * ((q : ℝ) / 2) := by
    intro k
    rw [norm_mul]
    by_cases hk : k = 0
    · subst hk
      rw [neg_zero, MulChar.map_zero, norm_zero, zero_mul]
      simp [ZMod.val_zero]
    · have hkval : k.val ≠ 0 := fun h => hk ((ZMod.val_eq_zero k).mp h)
      have hval_lt : k.val < q := ZMod.val_lt k
      have hminpos : 0 < min k.val (q - k.val) := by omega
      have hminR : (0 : ℝ) < ((min k.val (q - k.val) : ℕ) : ℝ) := by exact_mod_cast hminpos
      have hχ1 : ‖χ⁻¹ (-k)‖ ≤ 1 := DirichletCharacter.norm_le_one (χ := χ⁻¹) (-k)
      have hAF : ‖additiveFourier N (fun _ => (1 : ℂ)) k‖
          ≤ (q : ℝ) / (2 * ((min k.val (q - k.val) : ℕ) : ℝ)) :=
        norm_additiveFourier_one_le239 N hk
      calc ‖χ⁻¹ (-k)‖ * ‖additiveFourier N (fun _ => (1 : ℂ)) k‖
          ≤ 1 * ((q : ℝ) / (2 * ((min k.val (q - k.val) : ℕ) : ℝ))) :=
            mul_le_mul hχ1 hAF (norm_nonneg _) zero_le_one
        _ = ((min k.val (q - k.val) : ℕ) : ℝ)⁻¹ * ((q : ℝ) / 2) := by
            field_simp
  calc ‖∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N (fun _ => (1 : ℂ)) k‖
      ≤ ∑ k : ZMod q, ‖χ⁻¹ (-k) * additiveFourier N (fun _ => (1 : ℂ)) k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k : ZMod q, ((min k.val (q - k.val) : ℕ) : ℝ)⁻¹ * ((q : ℝ) / 2) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = (∑ k : ZMod q, ((min k.val (q - k.val) : ℕ) : ℝ)⁻¹) * ((q : ℝ) / 2) := by
        rw [Finset.sum_mul]
    _ ≤ (2 * (1 + Real.log q)) * ((q : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (sum_inv_min_val_le239 hq) (by positivity)
    _ = (q : ℝ) * (1 + Real.log q) := by ring

/-- **Pólya–Vinogradov, per character:** for a primitive character `χ` mod
`q ≥ 2`, `‖∑_{n≤N} χ(n)‖ ≤ √q·(1 + log q)`.  This is the Fourier inversion
`norm_sum_char_eq` combined with the Fourier-side bound
`norm_sum_chi_mul_additiveFourier_le239`. -/
theorem norm_sum_chi_le239 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)‖ ≤ Real.sqrt q * (1 + Real.log q) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hkey := norm_sum_char_eq hχ N (fun _ => (1 : ℂ))
  simp only [one_mul] at hkey
  have hinner := norm_sum_chi_mul_additiveFourier_le239 hq (χ := χ) N
  have hsq : ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)‖ ^ 2
      ≤ (Real.sqrt q * (1 + Real.log q)) ^ 2 := by
    rw [hkey]
    calc (1 / (q : ℝ))
          * ‖∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N (fun _ => (1 : ℂ)) k‖ ^ 2
        ≤ (1 / (q : ℝ)) * ((q : ℝ) * (1 + Real.log q)) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) hinner 2
      _ = (Real.sqrt q * (1 + Real.log q)) ^ 2 := by
          conv_rhs => rw [mul_pow, Real.sq_sqrt hqR.le]
          field_simp
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq

/-- **Pólya–Vinogradov, uniform form:** a single constant
`C = √q(1 + log q)` bounds every partial sum `∑_{n≤M} χ(n)`, `M` arbitrary. -/
theorem exists_norm_sum_chi_le239 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q)‖ ≤ C := by
  refine ⟨Real.sqrt q * (1 + Real.log q), ?_, fun M => norm_sum_chi_le239 hq hχ M⟩
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)

/-! ## 3b. Logarithmic weights by summation by parts -/

/-- Reindexing `∑_{n ∈ Icc 1 N}` as `∑_{i < N}` with `n = i + 1`. -/
theorem sum_Icc_one_eq_sum_range239 {M : Type*} [AddCommMonoid M] (F : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, F n = ∑ i ∈ Finset.range N, F (i + 1) := by
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hb1 := (Finset.mem_Icc.mp hb).1
    omega
  · intro j hj
    exact ⟨j + 1, Finset.mem_Icc.mpr
      ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by simp⟩
  · intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    show F n = F (n - 1 + 1)
    rw [Nat.sub_add_cancel hn1]

/-- **Logarithmic-weight character sum (summation by parts):** if `C` bounds
every partial sum `∑_{n≤M} χ(n)` for `M ≤ N`, then
`‖∑_{n≤N} log n · χ(n)‖ ≤ 2 log N · C`.

Proof: `Finset.sum_range_by_parts'` with `f i = χ(i+1)` (ring side) and
`g i = log(i+1)` (module side) writes the weighted sum as
`B_N·log N − ∑_{i<N−1} B_{i+1}·(log(i+2) − log(i+1))`, where
`B_m = ∑_{j<m} χ(j+1)`; each `‖B_m‖ ≤ C`, and
`∑_{i<N−1}(log(i+2) − log(i+1)) = log N` telescopes (`Finset.sum_range_sub`). -/
theorem norm_sum_log_mul_chi_of_bound239 {q : ℕ} {χ : DirichletCharacter ℂ q} (N : ℕ)
    {C : ℝ} (hC : ∀ M ≤ N, ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q)‖ ≤ C) :
    ‖∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * χ (n : ZMod q)‖
      ≤ 2 * Real.log N * C := by
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (Nat.zero_le N))
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hparts := Finset.sum_range_by_parts'
    (f := fun i : ℕ => χ ((i + 1 : ℕ) : ZMod q))
    (g := fun i : ℕ => ((Real.log ((i + 1 : ℕ)) : ℝ) : ℂ)) N
  simp only [smul_eq_mul] at hparts
  rw [Nat.sub_add_cancel hN] at hparts
  have hreindex : ∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * χ (n : ZMod q)
      = ∑ i ∈ Finset.range N, χ ((i + 1 : ℕ) : ZMod q) * ((Real.log ((i + 1 : ℕ)) : ℝ) : ℂ) := by
    rw [sum_Icc_one_eq_sum_range239]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hreindex, hparts]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(∑ i ∈ Finset.range N, χ ((i + 1 : ℕ) : ZMod q))
      * ((Real.log N : ℝ) : ℂ)‖ ≤ C * Real.log N := by
    rw [norm_mul]
    have hsum : ‖∑ i ∈ Finset.range N, χ ((i + 1 : ℕ) : ZMod q)‖ ≤ C := by
      rw [← sum_Icc_one_eq_sum_range239 (fun n => χ (n : ZMod q)) N]
      exact hC N le_rfl
    have hgnorm : ‖((Real.log N : ℝ) : ℂ)‖ = Real.log N := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogN]
    rw [hgnorm]
    exact mul_le_mul hsum le_rfl hlogN hC0
  have h2 : ‖∑ i ∈ Finset.range (N - 1),
      (∑ j ∈ Finset.range (i + 1), χ ((j + 1 : ℕ) : ZMod q))
        * (((Real.log ((i + 1 + 1 : ℕ)) : ℝ) : ℂ) - ((Real.log ((i + 1 : ℕ)) : ℝ) : ℂ))‖
      ≤ C * Real.log N := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (N - 1),
        ‖(∑ j ∈ Finset.range (i + 1), χ ((j + 1 : ℕ) : ZMod q))
          * (((Real.log ((i + 1 + 1 : ℕ)) : ℝ) : ℂ)
            - ((Real.log ((i + 1 : ℕ)) : ℝ) : ℂ))‖
        ≤ C * (Real.log ((i + 1 + 1 : ℕ)) - Real.log ((i + 1 : ℕ))) := by
      intro i hi
      have hiN : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
      have hsum : ‖∑ j ∈ Finset.range (i + 1), χ ((j + 1 : ℕ) : ZMod q)‖ ≤ C := by
        rw [← sum_Icc_one_eq_sum_range239 (fun n => χ (n : ZMod q)) (i + 1)]
        exact hC (i + 1) hiN
      have hmono : Real.log ((i + 1 : ℕ) : ℝ) ≤ Real.log ((i + 1 + 1 : ℕ) : ℝ) := by
        apply Real.log_le_log (by positivity)
        push_cast
        linarith
      have hdiff : ‖((Real.log ((i + 1 + 1 : ℕ)) : ℝ) : ℂ)
            - ((Real.log ((i + 1 : ℕ)) : ℝ) : ℂ)‖
          = Real.log ((i + 1 + 1 : ℕ)) - Real.log ((i + 1 : ℕ)) := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        exact sub_nonneg.mpr hmono
      rw [norm_mul, hdiff]
      exact mul_le_mul hsum le_rfl (sub_nonneg.mpr hmono) hC0
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have htelesc : ∑ i ∈ Finset.range (N - 1),
        (Real.log ((i + 1 + 1 : ℕ)) - Real.log ((i + 1 : ℕ))) = Real.log N := by
      have h := Finset.sum_range_sub (fun i : ℕ => Real.log ((i + 1 : ℕ))) (N - 1)
      rw [Nat.sub_add_cancel hN] at h
      simpa using h
    rw [htelesc]
  linarith [add_le_add h1 h2]

/-- **Logarithmic-weight Pólya–Vinogradov:** for a primitive `χ` mod `q ≥ 2`,
`‖∑_{n≤N} log n·χ(n)‖ ≤ 2 log N·√q(1 + log q)`. -/
theorem norm_sum_log_mul_chi_le239 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * χ (n : ZMod q)‖
      ≤ 2 * Real.log N * (Real.sqrt q * (1 + Real.log q)) :=
  norm_sum_log_mul_chi_of_bound239 N fun M _ => norm_sum_chi_le239 hq hχ M

/-! ## 4. The Type-I mean square at `u = v = 1` -/

/-- The Type-I piece at `u = v = 1` (named predicate): the log-weighted piece
(`vaughanTypeI1 1 = log`) and the vanishing second piece satisfy the mean-square
bound at the Vaughan scale `vaughanScale238`. -/
def TypeIPieceL2AtOneHyp239 (K : ℝ) (A : ℕ) : Prop :=
  (∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
      primMeanSq166 Q X (fun n => vaughanTypeI1 1 n) ≤ K * vaughanScale238 X Q A)
  ∧ (∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
      primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n) ≤ K * vaughanScale238 X Q A)

/-- **Mean square from per-character bounds:** if every primitive `χ` mod `q`,
`2 ≤ q ≤ Q`, satisfies `‖psiChiOf log X χ‖ ≤ 2 log X·√q(1 + log q)`, then
`primMeanSq166 Q X log ≤ 4 log²X·Q²(1 + log Q)²`.

Uses `#\{χ primitive mod q\} ≤ φ(q)`, `q/φ(q)·φ(q) = q` and `∑_{q≤Q} q ≤ Q²`. -/
theorem primMeanSq166_log_le_of_char_bound239 {Q X : ℕ} (hQ : 1 ≤ Q) (hX : 2 ≤ X)
    (hchar : ∀ q ∈ Finset.Icc 2 Q, ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ‖psiChiOf (fun n => ArithmeticFunction.log n) X χ‖
        ≤ 2 * Real.log X * (Real.sqrt q * (1 + Real.log q))) :
    primMeanSq166 Q X (fun n => ArithmeticFunction.log n)
      ≤ 4 * (Real.log X) ^ 2 * (Q : ℝ) ^ 2 * (1 + Real.log Q) ^ 2 := by
  unfold primMeanSq166
  have hterm : ∀ q ∈ Finset.Icc 2 Q,
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖psiChiOf (fun n => ArithmeticFunction.log n) X χ‖ ^ 2 / (q.totient : ℝ)
      ≤ (2 * Real.log X) ^ 2 * ((q : ℝ) * (1 + Real.log q) ^ 2) := by
    intro q hqmem
    obtain ⟨hq2, hqQ⟩ := Finset.mem_Icc.mp hqmem
    have hqpos : 0 < q := by omega
    haveI : NeZero q := ⟨hqpos.ne'⟩
    have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
    have hcard : ((Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℝ) ≤ (q.totient : ℝ) := by
      have h1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card
          ≤ Fintype.card (DirichletCharacter ℂ q) := by
        calc _ ≤ Finset.univ.card := Finset.card_filter_le _ _
          _ = Fintype.card (DirichletCharacter ℂ q) := Finset.card_univ
      have h2 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        rw [Fintype.card_eq_nat_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      exact_mod_cast h1.trans_eq h2
    set T := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) with hT
    have h1 : ∑ χ ∈ T,
        ‖psiChiOf (fun n => ArithmeticFunction.log n) X χ‖ ^ 2 / (q.totient : ℝ)
        ≤ ∑ χ ∈ T,
          (2 * Real.log X * (Real.sqrt q * (1 + Real.log q))) ^ 2 / (q.totient : ℝ) := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      rw [hT] at hχ
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hchar q hqmem χ (Finset.mem_filter.mp hχ).2) 2)
        hφpos.le
    have h2 : ∑ χ ∈ T,
        (2 * Real.log X * (Real.sqrt q * (1 + Real.log q))) ^ 2 / (q.totient : ℝ)
        = (T.card : ℝ) *
          ((2 * Real.log X * (Real.sqrt q * (1 + Real.log q))) ^ 2 / (q.totient : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (T.card : ℝ) *
        ((2 * Real.log X * (Real.sqrt q * (1 + Real.log q))) ^ 2 / (q.totient : ℝ))
        ≤ (2 * Real.log X) ^ 2 * ((q : ℝ) * (1 + Real.log q) ^ 2) := by
      have hCnn : (0 : ℝ) ≤
          (2 * Real.log X * (Real.sqrt q * (1 + Real.log q))) ^ 2 / (q.totient : ℝ) := by
        have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
        have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
        have : (0 : ℝ) ≤ 2 * Real.log X * (Real.sqrt q * (1 + Real.log q)) := by positivity
        exact div_nonneg (pow_nonneg this 2) hφpos.le
      refine (mul_le_mul_of_nonneg_right hcard hCnn).trans (le_of_eq ?_)
      have hsq : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
      rw [mul_div_cancel₀ _ hφpos.ne']
      calc (2 * Real.log X * (Real.sqrt q * (1 + Real.log q))) ^ 2
          = (2 * Real.log X) ^ 2 * ((Real.sqrt q) ^ 2 * (1 + Real.log q) ^ 2) := by ring
        _ = (2 * Real.log X) ^ 2 * ((q : ℝ) * (1 + Real.log q) ^ 2) := by rw [hsq]
    exact h1.trans (h2.trans_le h3)
  have houter : ∀ q ∈ Finset.Icc 2 Q, (q : ℝ) * (1 + Real.log q) ^ 2
      ≤ (Q : ℝ) * (1 + Real.log Q) ^ 2 := by
    intro q hqmem
    obtain ⟨hq2, hqQ⟩ := Finset.mem_Icc.mp hqmem
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqQ' : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have hlog : Real.log q ≤ Real.log Q := Real.log_le_log hqpos hqQ'
    have h1 : 0 ≤ 1 + Real.log q := by
      have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
      linarith
    have h2 : 1 + Real.log q ≤ 1 + Real.log Q := by linarith
    exact mul_le_mul hqQ' (pow_le_pow_left₀ h1 h2 2) (by positivity) (by positivity)
  calc ∑ q ∈ Finset.Icc 2 Q,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖psiChiOf (fun n => ArithmeticFunction.log n) X χ‖ ^ 2 / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 2 Q, (2 * Real.log X) ^ 2 * ((q : ℝ) * (1 + Real.log q) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (2 * Real.log X) ^ 2
          * ∑ q ∈ Finset.Icc 2 Q, ((q : ℝ) * (1 + Real.log q) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * Real.log X) ^ 2
          * ∑ q ∈ Finset.Icc 2 Q, ((Q : ℝ) * (1 + Real.log Q) ^ 2) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum houter) (by positivity)
    _ = (2 * Real.log X) ^ 2 * ((Finset.Icc 2 Q).card : ℝ)
          * ((Q : ℝ) * (1 + Real.log Q) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (2 * Real.log X) ^ 2 * (Q : ℝ) * ((Q : ℝ) * (1 + Real.log Q) ^ 2) := by
        have hcard : ((Finset.Icc 2 Q).card : ℝ) ≤ (Q : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : Q + 1 - 2 ≤ Q)
        have h0 : (0 : ℝ) ≤ (2 * Real.log X) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard h0) (by positivity)
    _ = 4 * (Real.log X) ^ 2 * (Q : ℝ) ^ 2 * (1 + Real.log Q) ^ 2 := by ring

/-- **The numeric core of the Type-I-at-one bound** (`A = 2`): on the BV range
`Q ≤ √X/(log X)³` with `X ≥ 2`,
`4 log²X·Q²(1 + log Q)² ≤ 1024·X²/Q/(log X)⁴`. -/
theorem typeIAtOne_numeric239 {Q X : ℕ} (hQ : 1 ≤ Q) (hX : 2 ≤ X)
    (hrange : (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) :
    4 * (Real.log (X : ℝ)) ^ 2 * (Q : ℝ) ^ 2 * (1 + Real.log (Q : ℝ)) ^ 2
      ≤ 1024 * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ 4 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have htpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have ht_nonneg : 0 ≤ Real.log (X : ℝ) := htpos.le
  have hlt_nonneg : 0 ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hQ)
  -- Q³·(log X)⁹ ≤ X·√X
  have hQ3 : (Q : ℝ) ^ 3 * (Real.log X) ^ 9 ≤ (X : ℝ) * Real.sqrt (X : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (Q:ℝ)) hrange 3
    have hcube : (Real.sqrt (X : ℝ) / (Real.log X) ^ 3) ^ 3
        = (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log X) ^ 9 := by
      have hsqX : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) := Real.sq_sqrt (by positivity)
      have hsqrt3 : (Real.sqrt (X : ℝ)) ^ 3 = (X : ℝ) * Real.sqrt (X : ℝ) := by
        rw [pow_succ, hsqX]
      rw [div_pow, hsqrt3, ← pow_mul]
    rw [hcube] at h
    have ht9 : (0:ℝ) < (Real.log X) ^ 9 := by positivity
    calc (Q : ℝ) ^ 3 * (Real.log X) ^ 9
        ≤ ((X : ℝ) * Real.sqrt X / (Real.log X) ^ 9) * (Real.log X) ^ 9 :=
          mul_le_mul_of_nonneg_right h ht9.le
      _ = (X : ℝ) * Real.sqrt X := by rw [div_mul_cancel₀ _ ht9.ne']
  -- main inequality, multiplied by Q·(log X)⁴
  have hmain : 4 * (Real.log X) ^ 6 * (Q : ℝ) ^ 3 * (1 + Real.log Q) ^ 2
      ≤ 1024 * (X : ℝ) ^ 2 := by
    rcases eq_or_lt_of_le hX with hX2 | hX3
    · -- X = 2
      have ht2 : Real.log (X : ℝ) ≤ 1 := by
        rw [show (X : ℝ) = 2 by exact_mod_cast hX2.symm]
        have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        linarith
      have hlog2 : (2/3 : ℝ) < Real.log 2 := by
        have h := Real.log_two_gt_d9
        linarith
      have hQ3' : (Q : ℝ) ^ 3 * (2/3:ℝ) ^ 9 ≤ 2 * Real.sqrt 2 := by
        have ht9 : (2/3:ℝ) ^ 9 ≤ (Real.log X) ^ 9 := by
          rw [show (X : ℝ) = 2 by exact_mod_cast hX2.symm]
          exact pow_le_pow_left₀ (by norm_num) hlog2.le 9
        calc (Q : ℝ) ^ 3 * (2/3:ℝ) ^ 9 ≤ (Q : ℝ) ^ 3 * (Real.log X) ^ 9 :=
              mul_le_mul_of_nonneg_left ht9 (by positivity)
          _ ≤ (X : ℝ) * Real.sqrt X := hQ3
          _ = 2 * Real.sqrt 2 := by rw [show (X : ℝ) = 2 by exact_mod_cast hX2.symm]
      have hQ3lt : (Q : ℝ) ^ 3 < 116 := by
        have hsqrt2 : Real.sqrt 2 < 3/2 := by
          rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 3/2)]
          norm_num
        nlinarith [hQ3']
      have hQ4 : Q ≤ 4 := by
        by_contra h
        have h5 : (5:ℝ) ≤ (Q : ℝ) := by
          have : 5 ≤ Q := by omega
          exact_mod_cast this
        have h125 : (125:ℝ) ≤ (Q : ℝ) ^ 3 := by
          calc (125:ℝ) = 5 ^ 3 := by norm_num
            _ ≤ (Q : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h5 3
        nlinarith [hQ3lt, h125]
      have hQ4' : (Q : ℝ) ≤ 4 := by exact_mod_cast hQ4
      have hlt9 : (1 + Real.log (Q : ℝ)) ^ 2 ≤ 9 := by
        have hlt2 : Real.log (Q : ℝ) ≤ 2 := by
          refine (Real.log_le_log (by positivity) hQ4').trans ?_
          rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          have h2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
            linarith
          push_cast
          linarith
        have h0 : 0 ≤ 1 + Real.log (Q : ℝ) := by linarith
        nlinarith
      have hX2' : (X : ℝ) = 2 := by exact_mod_cast hX2.symm
      have ht6 : (Real.log X) ^ 6 ≤ 1 := by
        calc (Real.log X) ^ 6 ≤ 1 ^ 6 := pow_le_pow_left₀ ht_nonneg ht2 6
          _ = 1 := one_pow 6
      have hQ3le : (Q : ℝ) ^ 3 ≤ 64 := by
        have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (Q:ℝ)) hQ4' 3
        have h4 : (4:ℝ) ^ 3 = 64 := by norm_num
        rwa [h4] at h
      calc 4 * (Real.log X) ^ 6 * (Q : ℝ) ^ 3 * (1 + Real.log Q) ^ 2
          ≤ 4 * 1 * 64 * 9 := by
            apply mul_le_mul
            · apply mul_le_mul
              · nlinarith [ht6]
              · exact hQ3le
              · positivity
              · norm_num
            · exact hlt9
            · positivity
            · norm_num
        _ ≤ 1024 * (X : ℝ) ^ 2 := by rw [hX2']; norm_num
    · -- X ≥ 3
      have hX3' : (3:ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
      have ht1 : 1 ≤ Real.log X := by
        have h3 : 1 ≤ Real.log 3 := by
          have h : (1:ℝ) < Real.log 3 :=
            (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)).mpr Real.exp_one_lt_three
          exact h.le
        exact h3.trans (Real.log_le_log (by norm_num) hX3')
      have ht3 : 1 ≤ (Real.log X) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ht1 3
        simpa using h
      have hQle_sqrt : (Q : ℝ) ≤ Real.sqrt X := by
        calc (Q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ 3 := hrange
          _ ≤ Real.sqrt X := by
              rw [div_le_iff₀ (by positivity : (0:ℝ) < (Real.log X) ^ 3)]
              simpa using mul_le_mul_of_nonneg_left ht3 (Real.sqrt_nonneg (X:ℝ))
      have hlogQ : Real.log (Q : ℝ) ≤ Real.log X / 2 := by
        have h := Real.log_le_log (by positivity : (0:ℝ) < (Q:ℝ)) hQle_sqrt
        calc Real.log (Q : ℝ) ≤ Real.log (Real.sqrt X) := h
          _ = Real.log X / 2 := Real.log_sqrt (by positivity)
      have h1lt : 1 + Real.log (Q : ℝ) ≤ 2 * Real.log X := by nlinarith
      have h1lt2 : (1 + Real.log (Q : ℝ)) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
        have h0 : 0 ≤ 1 + Real.log (Q : ℝ) := by linarith
        have := pow_le_pow_left₀ h0 h1lt 2
        nlinarith
      have hQ3div : (Q : ℝ) ^ 3 ≤ (X : ℝ) * Real.sqrt X / (Real.log X) ^ 9 := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < (Real.log X) ^ 9)]
        exact hQ3
      calc 4 * (Real.log X) ^ 6 * (Q : ℝ) ^ 3 * (1 + Real.log Q) ^ 2
          ≤ 4 * (Real.log X) ^ 6 * ((X : ℝ) * Real.sqrt X / (Real.log X) ^ 9)
              * (1 + Real.log Q) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hQ3div (by positivity)
        _ ≤ 4 * (Real.log X) ^ 6 * ((X : ℝ) * Real.sqrt X / (Real.log X) ^ 9)
              * (4 * (Real.log X) ^ 2) := by
            apply mul_le_mul_of_nonneg_left h1lt2
            positivity
        _ = 16 * (X : ℝ) * Real.sqrt X / Real.log X := by
            field_simp
            ring
        _ ≤ 16 * (X : ℝ) * Real.sqrt X :=
            div_le_self (by positivity) ht1
        _ ≤ 1024 * (X : ℝ) ^ 2 := by
            have hsqrt_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
              nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ X), Real.sqrt_nonneg (X:ℝ),
                Real.one_le_sqrt.mpr (by linarith : (1:ℝ) ≤ (X:ℝ))]
            have h16 : 16 * (X : ℝ) * Real.sqrt X ≤ 16 * (X : ℝ) * (X : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
            nlinarith [h16, sq_nonneg (X : ℝ)]
  -- conclude by multiplying with Q·(log X)⁴ > 0
  have hQt : (0 : ℝ) < (Q : ℝ) * (Real.log X) ^ 4 := by positivity
  have hleft : 4 * (Real.log X) ^ 2 * (Q : ℝ) ^ 2 * (1 + Real.log Q) ^ 2
        * ((Q : ℝ) * (Real.log X) ^ 4)
      = 4 * (Real.log X) ^ 6 * (Q : ℝ) ^ 3 * (1 + Real.log Q) ^ 2 := by ring
  have hright : 1024 * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log X) ^ 4
        * ((Q : ℝ) * (Real.log X) ^ 4) = 1024 * (X : ℝ) ^ 2 := by
    field_simp
  have hmul : 4 * (Real.log X) ^ 2 * (Q : ℝ) ^ 2 * (1 + Real.log Q) ^ 2
        * ((Q : ℝ) * (Real.log X) ^ 4)
      ≤ 1024 * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log X) ^ 4
        * ((Q : ℝ) * (Real.log X) ^ 4) := by
    rw [hleft, hright]
    exact hmain
  exact le_of_mul_le_mul_right hmul hQt

/-- **The Type-I mean square at `u = v = 1` with explicit constant**
(`A = 2`, `K = 1024`): `TypeIPieceL2AtOneHyp239 1024 2`.

The first piece is `log` (`vaughanTypeI1_one239`), bounded by the
logarithmic-weight Pólya–Vinogradov estimate (`norm_sum_log_mul_chi_le239`)
in mean square (`primMeanSq166_log_le_of_char_bound239`) and then by the
numeric core (`typeIAtOne_numeric239`).  The second piece vanishes
(`vaughanTypeI2_one239`). -/
theorem typeIPieceL2AtOne239 : TypeIPieceL2AtOneHyp239 1024 2 := by
  constructor
  · intro X Q hQ hX hrange
    have hlog : ∀ q ∈ Finset.Icc 2 Q, ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ‖psiChiOf (fun n => ArithmeticFunction.log n) X χ‖
          ≤ 2 * Real.log X * (Real.sqrt q * (1 + Real.log q)) := by
      intro q hqmem χ hχ
      haveI : NeZero q := ⟨by have := (Finset.mem_Icc.mp hqmem).1; omega⟩
      exact norm_sum_log_mul_chi_le239 (by have := (Finset.mem_Icc.mp hqmem).1; omega) hχ X
    have h1 := primMeanSq166_log_le_of_char_bound239 hQ hX hlog
    have h2 := typeIAtOne_numeric239 hQ hX (by simpa using hrange)
    have h3 : primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
        = primMeanSq166 Q X (fun n => ArithmeticFunction.log n) := by
      rw [vaughanTypeI1_one239]
    rw [h3, vaughanScale238]
    have h2' : 4 * (Real.log (X : ℝ)) ^ 2 * (Q : ℝ) ^ 2 * (1 + Real.log (Q : ℝ)) ^ 2
        ≤ 1024 * ((X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * 2)) := by
      have h4 : (2:ℕ) * 2 = 4 := rfl
      rw [h4]
      calc 4 * (Real.log (X : ℝ)) ^ 2 * (Q : ℝ) ^ 2 * (1 + Real.log (Q : ℝ)) ^ 2
          ≤ 1024 * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ 4 := h2
        _ = 1024 * ((X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ 4) := by ring
    exact h1.trans h2'
  · intro X Q hQ hX hrange
    have hzero : primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n) = 0 := by
      rw [vaughanTypeI2_one239]
      unfold primMeanSq166
      simp [psiChiOf]
    rw [hzero]
    unfold vaughanScale238
    positivity

/-! ## 5. The chain to the BV level sum

`PsiMeanSqHyp166` at `A = 2` is what `BVChi166`/`BVLevelSum183` consume
(`bvChi166_of_psiMeanSqHyp166`, `bvLevelSum183_primT219_of_psiMeanSqHyp166`).
Combining the `u = v = 1` Type-I mean square (`typeIPieceL2AtOne239`) with a
Type-II mean square `TypeIIPieceL2Hyp238 K 2` gives
`PsiMeanSqHyp166 (3(2·1024 + K)) 2` and hence
`BVLevelSum183 (√(3(2·1024 + K))) primT219`. -/

/-- **The chain with the Type-I piece at `u = v = 1`:** `TypeIPieceL2AtOneHyp239 K₁ A`
and `TypeIIPieceL2Hyp238 K₂ A` give `PsiMeanSqHyp166 (3(2K₁ + K₂)) A`, by the
three-piece Vaughan split `primMeanSq166_psi_le_three166` and
`‖a+b+c‖² ≤ 3(‖a‖² + ‖b‖² + ‖c‖²)` (same assembly as
`psiMeanSqHyp166_of_typeI_typeII238`). -/
theorem psiMeanSqHyp166_of_typeIAtOne_typeII239 {K₁ K₂ : ℝ} {A : ℕ}
    (hI : TypeIPieceL2AtOneHyp239 K₁ A) (hII : TypeIIPieceL2Hyp238 K₂ A) :
    PsiMeanSqHyp166 (3 * (2 * K₁ + K₂)) A := by
  intro X Q hQ hX hrange
  have hψ := primMeanSq166_psi_le_three166 Q 1 1 X
  have hI1 := hI.1 X Q hQ hX hrange
  have hI2 := hI.2 X Q hQ hX hrange
  have hII' := hII X Q 1 1 hQ hX hrange
  have h3 : primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
      ≤ K₁ * vaughanScale238 X Q A + K₁ * vaughanScale238 X Q A
        + K₂ * vaughanScale238 X Q A :=
    add_le_add (add_le_add hI1 hI2) hII'
  have h4 : 3 * (primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n))
      ≤ 3 * (K₁ * vaughanScale238 X Q A + K₁ * vaughanScale238 X Q A
        + K₂ * vaughanScale238 X Q A) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have h5 : primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ 3 * (K₁ * vaughanScale238 X Q A + K₁ * vaughanScale238 X Q A
        + K₂ * vaughanScale238 X Q A) := hψ.trans h4
  refine h5.trans ?_
  rw [vaughanScale238]
  exact le_of_eq (by ring)

/-- **BV level sum from the Type-II mean square:**
`TypeIIPieceL2Hyp238 K 2` gives `BVLevelSum183 (√(3(2·1024 + K))) primT219`,
via `typeIPieceL2AtOne239` (`K₁ = 1024`), the chain
`psiMeanSqHyp166_of_typeIAtOne_typeII239`, `bvChi166_of_psiMeanSqHyp166` and
`bvLevelSum183_primT219_of_psiMeanSqHyp166`.

The side condition `0 ≤ K` of the last chain is not assumed: it follows from
`TypeIIPieceL2Hyp238 K 2` at `X = 2`, `Q = 1`, where the mean square is the
empty sum `0` and the scale `vaughanScale238 2 1 2` is positive. -/
theorem bvLevelSum183_primT219_of_typeII239 {K : ℝ}
    (hII : TypeIIPieceL2Hyp238 K 2) :
    BVLevelSum183 (Real.sqrt (3 * (2 * 1024 + K))) primT219 := by
  have hK : 0 ≤ K := by
    have hrange : ((1:ℕ) : ℝ)
        ≤ Real.sqrt ((2:ℕ) : ℝ) / (Real.log ((2:ℕ) : ℝ)) ^ (2 + 1) := by
      have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2le : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        linarith
      have h1 : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      push_cast
      rw [le_div_iff₀ (by positivity)]
      change (1:ℝ) * (Real.log 2) ^ 3 ≤ Real.sqrt 2
      have hlog3 : (Real.log 2) ^ 3 ≤ 1 := by
        calc (Real.log 2) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hlog2pos.le hlog2le 3
          _ = 1 := one_pow 3
      linarith [hlog3, h1]
    have hle := hII 2 1 1 1 le_rfl (le_refl 2) hrange
    have hnonneg : 0 ≤ primMeanSq166 1 2 (fun n => vaughanTypeII 1 1 n) := by
      unfold primMeanSq166
      positivity
    have hscale : (0:ℝ) < vaughanScale238 2 1 2 := by
      unfold vaughanScale238
      positivity
    have hmul : 0 ≤ vaughanScale238 2 1 2 * K := by
      rw [mul_comm]
      exact hnonneg.trans hle
    exact nonneg_of_mul_nonneg_right hmul hscale
  exact bvLevelSum183_primT219_of_psiMeanSqHyp166 (by nlinarith)
    (psiMeanSqHyp166_of_typeIAtOne_typeII239 typeIPieceL2AtOne239 hII)

end ProofGen.Erdos479
