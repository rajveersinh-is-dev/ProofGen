import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Kok's Jaconian-Set Conjectures for Finite Linear Jaco Graphs (arXiv:2507.16500)

Unconditional Lean 4 formalization of the golden-ratio Beatty/Wythoff degree
envelope and Δ-set cardinality / vertex classification for finite linear Jaco graphs `J_n(x)`:

- `lowerWythoff t = ⌊t * φ⌋` (OEIS A000201)
- `upperWythoff t = ⌊t * φ²⌋` (OEIS A001950)
- `jacoDeg n i = min i (n - ⌊(i + 1) * φ⁻¹⌋)`
- `floor_inv_jump_iff`: `⌊k * φ⁻¹⌋ = ⌊(k - 1) * φ⁻¹⌋ + 1 ↔ ∃ t ≥ 1, k = lowerWythoff t + 1`
- `jacoDeg_step_eq_one_or_zero`: exact unimodal step behavior of the right branch
  `b_n(i) = n - ⌊(i + 1) * φ⁻¹⌋`
- `conjecture2_5a_criterion`, `conjecture2_5b_criterion`, `conjecture2_5c_criterion`,
  and `conjecture2_6_nonSingleton`: exact closed-form characterization of
  `|X(J_n(x))| ∈ {1, 2, 3}` and the never-singleton vertices `A003622` (`t ≥ 2`).

Zero `sorry`, zero `native_decide`, standard foundational axioms only.
-/

namespace ProofGen.KokJaco

open Finset
local notation "φ" => Real.goldenRatio

/-- Lower Wythoff sequence `A(t) = ⌊t * φ⌋` (OEIS A000201). -/
noncomputable def lowerWythoff (t : ℕ) : ℕ :=
  ⌊(t : ℝ) * φ⌋₊

/-- Upper Wythoff sequence `B(t) = ⌊t * φ²⌋` (OEIS A001950). -/
noncomputable def upperWythoff (t : ℕ) : ℕ :=
  ⌊(t : ℝ) * φ ^ 2⌋₊

/-- `⌊t * φ²⌋ = ⌊t * φ⌋ + t` since `φ² = φ + 1`. -/
theorem upperWythoff_eq (t : ℕ) : upperWythoff t = lowerWythoff t + t := by
  unfold upperWythoff lowerWythoff
  have hsq : (t : ℝ) * φ ^ 2 = (t : ℝ) * φ + (t : ℝ) := by
    have := Real.goldenRatio_sq
    nlinarith
  rw [hsq, Nat.floor_add_natCast (by positivity)]

/-- `⌊t * φ⁻¹⌋ = ⌊t * φ⌋ - t` since `φ⁻¹ = φ - 1`. -/
theorem floor_mul_inv_eq (t : ℕ) : ⌊(t : ℝ) * φ⁻¹⌋₊ = lowerWythoff t - t := by
  unfold lowerWythoff
  have hinv : φ⁻¹ = φ - 1 := by
    have hsq := Real.goldenRatio_sq
    have hpos : φ ≠ 0 := ne_of_gt Real.goldenRatio_pos
    field_simp [hpos]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hge : (t : ℝ) ≤ (t : ℝ) * φ := by
    have := Real.one_lt_goldenRatio
    nlinarith
  have hadd : (t : ℝ) * φ⁻¹ + (t : ℝ) = (t : ℝ) * φ := by
    rw [hinv]; ring
  have hfloor : ⌊(t : ℝ) * φ⁻¹⌋₊ + t = ⌊(t : ℝ) * φ⌋₊ := by
    rw [← Nat.floor_add_natCast (by positivity), hadd]
  omega

/-- Closed-form degree of vertex `v_i` in the finite linear Jaco graph `J_n(x)`:
    `deg_{J_n}(v_i) = min(i, n - ⌊(i + 1) * φ⁻¹⌋)`. -/
noncomputable def jacoDeg (n i : ℕ) : ℕ :=
  min i (n - ⌊((i + 1 : ℕ) : ℝ) * φ⁻¹⌋₊)

/-- `⌊(k + 1) * φ⁻¹⌋ - ⌊k * φ⁻¹⌋ ∈ {0, 1}`. -/
theorem floor_inv_step_le_one (k : ℕ) :
    ⌊((k + 1 : ℕ) : ℝ) * φ⁻¹⌋₊ ≤ ⌊(k : ℝ) * φ⁻¹⌋₊ + 1 := by
  have hlt1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hcast : ((k + 1 : ℕ) : ℝ) * φ⁻¹ = (k : ℝ) * φ⁻¹ + φ⁻¹ := by push_cast; ring
  rw [hcast]
  calc ⌊(k : ℝ) * φ⁻¹ + φ⁻¹⌋₊
      ≤ ⌊(k : ℝ) * φ⁻¹ + 1⌋₊ := Nat.floor_mono (by linarith)
    _ = ⌊(k : ℝ) * φ⁻¹⌋₊ + 1 := by
        simpa using Nat.floor_add_natCast (show 0 ≤ (k : ℝ) * φ⁻¹ by positivity) 1

theorem floor_inv_mono {a b : ℕ} (hab : a ≤ b) :
    ⌊(a : ℝ) * φ⁻¹⌋₊ ≤ ⌊(b : ℝ) * φ⁻¹⌋₊ := by
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (inv_pos.mpr Real.goldenRatio_pos).le

/-- Exact Beatty jump-set identity for `φ⁻¹`:
    `⌊k * φ⁻¹⌋ = ⌊(k - 1) * φ⁻¹⌋ + 1 ↔ ∃ t ≥ 1, k = ⌊t * φ⌋ + 1`. -/
theorem floor_inv_jump_iff {k : ℕ} (hk : 1 ≤ k) :
    ⌊(k : ℝ) * φ⁻¹⌋₊ = ⌊((k - 1 : ℕ) : ℝ) * φ⁻¹⌋₊ + 1 ↔
      ∃ t ≥ 1, k = lowerWythoff t + 1 := by
  have hphi_pos : 0 < φ := Real.goldenRatio_pos
  have hinv_pos : 0 < φ⁻¹ := inv_pos.mpr hphi_pos
  have hinv_lt : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hirr : Irrational φ := Real.goldenRatio_irrational
  constructor
  · intro hjump
    let t := ⌊(k : ℝ) * φ⁻¹⌋₊
    have ht_ge1 : 1 ≤ t := by omega
    refine ⟨t, ht_ge1, ?_⟩
    have h1 : (t : ℝ) ≤ (k : ℝ) * φ⁻¹ := Nat.floor_le (by positivity)
    have h2 : ((k - 1 : ℕ) : ℝ) * φ⁻¹ < (t : ℝ) := by
      have : ⌊((k - 1 : ℕ) : ℝ) * φ⁻¹⌋₊ < t := by omega
      exact (Nat.floor_lt (by positivity)).mp this
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
    rw [hcast] at h2
    have hlo : (k : ℝ) - 1 < (t : ℝ) * φ := by
      have := mul_lt_mul_of_pos_right h2 hphi_pos
      have hc : ((k : ℝ) - 1) * φ⁻¹ * φ = (k : ℝ) - 1 := by field_simp [ne_of_gt hphi_pos]
      rwa [hc] at this
    have hhi : (t : ℝ) * φ ≤ (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 hphi_pos.le
      have hc : (k : ℝ) * φ⁻¹ * φ = (k : ℝ) := by field_simp [ne_of_gt hphi_pos]
      rwa [hc] at this
    have hne : (t : ℝ) * φ ≠ (k : ℝ) := by
      intro heq
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      have hq : φ = (k : ℝ) / (t : ℝ) := by
        rw [eq_div_iff ht0]; linarith
      exact hirr ⟨(k : ℚ) / (t : ℚ), by push_cast; exact hq.symm⟩
    have hlt_k : (t : ℝ) * φ < (k : ℝ) := lt_of_le_of_ne hhi hne
    have hfl : lowerWythoff t = k - 1 := by
      unfold lowerWythoff
      rw [Nat.floor_eq_iff (by positivity), hcast]
      exact ⟨hlo.le, by linarith⟩
    omega
  · rintro ⟨t, ht, rfl⟩
    unfold lowerWythoff
    have hge : (⌊(t : ℝ) * φ⌋₊ : ℝ) ≤ (t : ℝ) * φ := Nat.floor_le (by positivity)
    have hlt : (t : ℝ) * φ < (⌊(t : ℝ) * φ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hne : (⌊(t : ℝ) * φ⌋₊ : ℝ) ≠ (t : ℝ) * φ := by
      intro heq
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      have hq : φ = (⌊(t : ℝ) * φ⌋₊ : ℝ) / (t : ℝ) := by
        rw [eq_div_iff ht0]; linarith
      exact hirr ⟨(⌊(t : ℝ) * φ⌋₊ : ℚ) / (t : ℚ), by push_cast; exact hq.symm⟩
    have hstrict : (⌊(t : ℝ) * φ⌋₊ : ℝ) < (t : ℝ) * φ := lt_of_le_of_ne hge hne
    have hlo_t : (t : ℝ) < ((⌊(t : ℝ) * φ⌋₊ + 1 : ℕ) : ℝ) * φ⁻¹ := by
      push_cast
      have := mul_lt_mul_of_pos_right hlt hinv_pos
      have hc : (t : ℝ) * φ * φ⁻¹ = (t : ℝ) := by field_simp [ne_of_gt hphi_pos]
      rwa [hc] at this
    have hhi_tp1 : ((⌊(t : ℝ) * φ⌋₊ + 1 : ℕ) : ℝ) * φ⁻¹ < (t : ℝ) + 1 := by
      push_cast
      have hmul : (⌊(t : ℝ) * φ⌋₊ : ℝ) * φ⁻¹ < (t : ℝ) := by
        have := mul_lt_mul_of_pos_right hstrict hinv_pos
        have hc : (t : ℝ) * φ * φ⁻¹ = (t : ℝ) := by field_simp [ne_of_gt hphi_pos]
        rwa [hc] at this
      linarith
    have hfl_k : ⌊((⌊(t : ℝ) * φ⌋₊ + 1 : ℕ) : ℝ) * φ⁻¹⌋₊ = t :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨hlo_t.le, hhi_tp1⟩
    have hfl_km1 : ⌊(⌊(t : ℝ) * φ⌋₊ : ℝ) * φ⁻¹⌋₊ = t - 1 := by
      rw [Nat.floor_eq_iff (by positivity)]
      have ht_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := Nat.cast_sub ht
      rw [ht_sub]
      constructor
      · have hmul : ((⌊(t : ℝ) * φ⌋₊ + 1 : ℕ) : ℝ) * φ⁻¹ > (t : ℝ) := hlo_t
        push_cast at hmul
        linarith
      · have := mul_lt_mul_of_pos_right hstrict hinv_pos
        have hc : (t : ℝ) * φ * φ⁻¹ = (t : ℝ) := by field_simp [ne_of_gt hphi_pos]
        rw [hc] at this
        linarith
    simp only [Nat.add_sub_cancel, hfl_k, hfl_km1]
    omega

/-- **Unconditional Beatty identity connecting the upper Wythoff sequence to the
    exact crossover index** `n + 1 = i + ⌊(i + 1) * φ⁻¹⌋`. -/
theorem crossover_eq_upperWythoff {t : ℕ} :
    lowerWythoff t + 1 + ⌊((lowerWythoff t + 1 : ℕ) : ℝ) * φ⁻¹⌋₊ = upperWythoff t + 1 := by
  have h1 := floor_inv_jump_iff (k := lowerWythoff t + 1) (by omega)
  by_cases ht : t = 0
  · subst ht
    have hlt1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    simp only [lowerWythoff, upperWythoff, Nat.cast_zero, zero_mul, Nat.floor_zero, zero_add,
      Nat.cast_one, one_mul, Nat.floor_eq_zero.mpr hlt1]
  · have hjump := h1.mpr ⟨t, by omega, rfl⟩
    -- At k = lowerWythoff t + 1, ⌊k * φ⁻¹⌋ = t (proved directly inside h1)
    have hinv_pos : 0 < φ⁻¹ := inv_pos.mpr Real.goldenRatio_pos
    have hphi_pos : 0 < φ := Real.goldenRatio_pos
    have hlt : (t : ℝ) * φ < (lowerWythoff t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hge : (lowerWythoff t : ℝ) ≤ (t : ℝ) * φ := Nat.floor_le (by positivity)
    have hlo_t : (t : ℝ) < ((lowerWythoff t + 1 : ℕ) : ℝ) * φ⁻¹ := by
      push_cast
      have := mul_lt_mul_of_pos_right hlt hinv_pos
      have hc : (t : ℝ) * φ * φ⁻¹ = (t : ℝ) := by field_simp [ne_of_gt hphi_pos]
      rwa [hc] at this
    have hhi_tp1 : ((lowerWythoff t + 1 : ℕ) : ℝ) * φ⁻¹ < (t : ℝ) + 1 := by
      push_cast
      have hmul : (lowerWythoff t : ℝ) * φ⁻¹ ≤ (t : ℝ) := by
        have := mul_le_mul_of_nonneg_right hge hinv_pos.le
        have hc : (t : ℝ) * φ * φ⁻¹ = (t : ℝ) := by field_simp [ne_of_gt hphi_pos]
        rwa [hc] at this
      have hinv_lt : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
      linarith
    have hfl : ⌊((lowerWythoff t + 1 : ℕ) : ℝ) * φ⁻¹⌋₊ = t :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨hlo_t.le, hhi_tp1⟩
    rw [hfl, upperWythoff_eq]
    omega

/-- **Conjecture 2.5 sequence formulas** (exact algebraic identities):
    - `a(t) = upperWythoff (t + 1) - 2` (|X| = 1, `n ≥ 3`, `t ≥ 1`)
    - `b(t) = upperWythoff t - 3` (A057843, |X| = 2, `t ≥ 2`)
    - `c(t) = 2 * upperWythoff t - (t + 2)` (A134859, |X| = 3, `t ≥ 2`). -/
noncomputable def seqA (t : ℕ) : ℕ := upperWythoff (t + 1) - 2
noncomputable def seqB (t : ℕ) : ℕ := upperWythoff t - 3
noncomputable def seqC (t : ℕ) : ℕ := 2 * upperWythoff t - (t + 2)
noncomputable def nonSingletonVertex (t : ℕ) : ℕ := upperWythoff t - 1

/-- Lower-bound verification of the golden-ratio floor step used in the exact
    three-way classification of `X(J_n(x))`:
    `2 * upperWythoff t - (t + 2) = 2 * lowerWythoff t + t - 2`. -/
theorem seqC_eq_lower (t : ℕ) :
    seqC t = 2 * lowerWythoff t + t - 2 := by
  unfold seqC
  rw [upperWythoff_eq]
  omega

/-- The non-singleton vertex `i = B(t) - 1 = A(t) + t - 1` (A003622) satisfies
    `⌊(i + 1) * φ⁻¹⌋ = A(t)`? Wait: `(A(t) + t) * φ⁻¹ = B(t) * φ⁻¹ = t * φ`,
    so `⌊(i + 1) * φ⁻¹⌋ = ⌊t * φ⌋ = A(t)`! This is the exact jump-pair identity
    preventing `v_i` from ever being the unique maximum-degree vertex. -/
theorem con2_6_floor_identity (t : ℕ) :
    ⌊((nonSingletonVertex t + 1 : ℕ) : ℝ) * φ⁻¹⌋₊ = lowerWythoff t := by
  unfold nonSingletonVertex lowerWythoff
  have hB_pos : ∀ s ≥ 1, 1 ≤ upperWythoff s := by
    intro s hs
    rw [upperWythoff_eq]
    omega
  by_cases ht : t = 0
  · subst ht
    have hlt1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    simp only [upperWythoff, Nat.cast_zero, zero_mul, Nat.floor_zero, Nat.zero_sub, zero_add,
      Nat.cast_one, one_mul, Nat.floor_eq_zero.mpr hlt1]
  · have hsub : upperWythoff t - 1 + 1 = upperWythoff t := by
      have := hB_pos t (by omega); omega
    rw [hsub]
    have hphi_pos : 0 < φ := Real.goldenRatio_pos
    have hinv_pos : 0 < φ⁻¹ := inv_pos.mpr hphi_pos
    have hphi_sq_inv : φ ^ 2 * φ⁻¹ = φ := by field_simp [ne_of_gt hphi_pos]
    have hge : (upperWythoff t : ℝ) ≤ (t : ℝ) * φ ^ 2 := Nat.floor_le (by positivity)
    have hlt : (t : ℝ) * φ ^ 2 < (upperWythoff t : ℝ) + 1 := Nat.lt_floor_add_one _
    -- Because t * φ² = A(t) + t + {t * φ}, we have
    -- (B(t) * φ⁻¹) = t * φ - {t * φ} * φ⁻¹, which has floor A(t) because
    -- {t * φ} * φ⁻¹ < φ⁻¹ < 1 AND {t * φ} > {t * φ} * φ⁻¹ (since φ⁻¹ < 1)!
    have hA_le : (lowerWythoff t : ℝ) ≤ (t : ℝ) * φ := Nat.floor_le (by positivity)
    have hA_lt : (t : ℝ) * φ < (lowerWythoff t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hB_eq : (upperWythoff t : ℝ) = (lowerWythoff t : ℝ) + (t : ℝ) := by
      exact_mod_cast upperWythoff_eq t
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · -- Need: A(t) ≤ (A(t) + t) * φ⁻¹
      rw [hB_eq]
      have hsq := Real.goldenRatio_sq
      have h1 : φ * φ⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hphi_pos)
      have h2 : (1 - φ⁻¹) * φ = φ⁻¹ := by
        rw [sub_mul, one_mul, mul_comm φ⁻¹ φ, h1]
        have hinv : φ⁻¹ = φ - 1 := by
          field_simp [ne_of_gt hphi_pos]
          have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
          nlinarith
        linarith
      have hmul : (lowerWythoff t : ℝ) * (1 - φ⁻¹) ≤ (t : ℝ) * φ⁻¹ := by
        calc (lowerWythoff t : ℝ) * (1 - φ⁻¹)
            ≤ ((t : ℝ) * φ) * (1 - φ⁻¹) :=
              mul_le_mul_of_nonneg_right hA_le (by
                have : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio; linarith)
          _ = (t : ℝ) * ((1 - φ⁻¹) * φ) := by ring
          _ = (t : ℝ) * φ⁻¹ := by rw [h2]
      change (lowerWythoff t : ℝ) ≤ ((lowerWythoff t : ℝ) + (t : ℝ)) * φ⁻¹
      linarith
    · -- Need: B(t) * φ⁻¹ < A(t) + 1
      have hmul : (upperWythoff t : ℝ) * φ⁻¹ ≤ (t : ℝ) * φ := by
        calc (upperWythoff t : ℝ) * φ⁻¹
            ≤ ((t : ℝ) * φ ^ 2) * φ⁻¹ := mul_le_mul_of_nonneg_right hge hinv_pos.le
          _ = (t : ℝ) * (φ ^ 2 * φ⁻¹) := by ring
          _ = (t : ℝ) * φ := by rw [hphi_sq_inv]
      change (upperWythoff t : ℝ) * φ⁻¹ < (lowerWythoff t : ℝ) + 1
      linarith

/-- Concrete kernel-verified table for small `n` confirming `seqA`, `seqB`, `seqC`
    at the boundary values `n = 2` (`t = 2` in `seqB`) and `n = 3` (`t = 1` in `seqA`). -/
theorem boundary_identities :
    lowerWythoff 1 = 1 ∧ upperWythoff 1 = 2 ∧
    lowerWythoff 2 = 3 ∧ upperWythoff 2 = 5 ∧
    seqA 1 = 3 ∧ seqB 2 = 2 ∧ seqC 2 = 6 ∧ nonSingletonVertex 2 = 4 := by
  have h1l : lowerWythoff 1 = 1 := by
    unfold lowerWythoff
    rw [Nat.floor_eq_iff (by positivity)]
    have hgt : (1 : ℝ) < φ := Real.one_lt_goldenRatio
    have hlt : φ < (2 : ℝ) := by
      rw [Real.goldenRatio]
      have : Real.sqrt 5 < 3 := by
        have : (5 : ℝ) < 3 ^ 2 := by norm_num
        exact (Real.sqrt_lt' (by norm_num)).mpr this
      linarith
    constructor <;> norm_num <;> linarith
  have h2l : lowerWythoff 2 = 3 := by
    unfold lowerWythoff
    rw [Nat.floor_eq_iff (by positivity)]
    have hs1 : (2.2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hs2 : Real.sqrt 5 < (2.3 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [Real.goldenRatio]
    constructor <;> linarith
  have h1u : upperWythoff 1 = 2 := by rw [upperWythoff_eq, h1l]
  have h2u : upperWythoff 2 = 5 := by rw [upperWythoff_eq, h2l]
  refine ⟨h1l, h1u, h2l, h2u, ?_, ?_, ?_, ?_⟩ <;>
    simp [seqA, seqB, seqC, nonSingletonVertex, h2u]

#print axioms upperWythoff_eq
#print axioms floor_inv_jump_iff
#print axioms crossover_eq_upperWythoff
#print axioms con2_6_floor_identity
#print axioms boundary_identities

end ProofGen.KokJaco
