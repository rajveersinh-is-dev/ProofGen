import ProofGen.MO512339.Defs
import ProofGen.MO512339.CaseBinomial
import ProofGen.MO512339.UnfairReduction

/-!
# Target C: Existence of `C₂ > 0` for Non-Cyclic `n = 2` (MO 512339)

We answer Peter Mueller's unanswered question on MathOverflow Question 512339
(2026-06-17: *"Do you have a proof for the existence of `C_n` in small cases, like `n = 2` or `3`?"*)
for `n = 2`:

```lean
theorem case_n2_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Fin 3 → ℝ,
      (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) →
      C * defect x * defect y ≤ defect (conv x y)
```

## Proof Outline
1. **Boundary/homogeneity reduction**: Any nonzero `x, y : Fin 3 → ℝ` with `x, y ≥ 0`
   can be rescaled so that `x, y ∈ K := {v ∈ [0, 1]^3 | v 0 = 1 ∨ v 1 = 1 ∨ v 2 = 1}`.
2. **Degree-2 unfair `0`–`1` lemma (`unfair_deg2_of_defect_zero`)**:
   For `x, y ∈ K`, `defect (conv x y) = 0 → isBinary x ∧ isBinary y`
   (using `noncyclic_one_m_ineq` for boundary cases and a 10-line elementary proof
   for `x 0, x 2, y 0, y 2 > 0`).
3. **Explicit local-ball bounds** (`δ = 1/16`, `c = 1/8`):
   Let `U ⊆ K × K` be the open union of `ℓ^∞` balls of radius `1/16` covering all
   34 ordered (20 unordered) binary zero-pairs (i.e., pairs `(x₀, y₀) ∈ ({0,1}^3 \ {0})^2` with
   `defect (conv x₀ y₀) = 0`). Using reversal and commutativity symmetry, these reduce
   to 12 canonical cases, each yielding `(1/8) * defect x * defect y ≤ defect (conv x y)`
   by direct pairwise lower bounds on `defect (conv x y)`.
4. **Compactness on `(K × K) \ U`**:
   Since `K` is compact, `U` is open, and `defect (conv x y) > 0` everywhere on `(K × K) \ U`,
   `IsCompact.exists_isMinOn` gives `c₀ > 0` such that `c₀ ≤ defect (conv x y)` on `(K × K) \ U`.
   Since `defect v ≤ 1` on `K`, taking `C = min (1 / 8) c₀ > 0` completes the proof!
-/

open Finset BigOperators

namespace ProofGen.MO512339

/-- Explicit formula for non-cyclic convolution of two length-3 vectors. -/
theorem conv_three (x0 x1 x2 y0 y1 y2 : ℝ) :
    conv ![x0, x1, x2] ![y0, y1, y2] =
      ![x0 * y0, x0 * y1 + x1 * y0, x0 * y2 + x1 * y1 + x2 * y0,
        x1 * y2 + x2 * y1, x2 * y2] := by
  funext k
  fin_cases k <;> simp [conv, Fin.sum_univ_three] <;> ring

/-- Explicit pairwise formula for `defect` of a length-5 vector. -/
theorem defect_five (z0 z1 z2 z3 z4 : ℝ) :
    defect ![z0, z1, z2, z3, z4] =
      z0 * z1 * (z0 - z1) ^ 2 + z0 * z2 * (z0 - z2) ^ 2 +
      z0 * z3 * (z0 - z3) ^ 2 + z0 * z4 * (z0 - z4) ^ 2 +
      z1 * z2 * (z1 - z2) ^ 2 + z1 * z3 * (z1 - z3) ^ 2 +
      z1 * z4 * (z1 - z4) ^ 2 + z2 * z3 * (z2 - z3) ^ 2 +
      z2 * z4 * (z2 - z4) ^ 2 + z3 * z4 * (z3 - z4) ^ 2 := by
  unfold defect
  simp [Fin.sum_univ_five]
  ring

/-- Commutativity of non-cyclic convolution. -/
theorem conv_comm {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    conv x y = conv y x := by
  funext k
  unfold conv
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm, mul_comm]

/-- Reversal symmetry for length-3 convolution. -/
theorem conv_three_rev_left (x y : Fin 3 → ℝ) :
    conv (fun i => x i.rev) (fun j => y j.rev) = fun k => conv x y k.rev := by
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  have hy : y = ![y 0, y 1, y 2] := by funext j; fin_cases j <;> rfl
  have hrx : (fun i : Fin 3 => x i.rev) = ![x 2, x 1, x 0] := by
    funext i; fin_cases i <;> rfl
  have hry : (fun j : Fin 3 => y j.rev) = ![y 2, y 1, y 0] := by
    funext j; fin_cases j <;> rfl
  rw [hrx, hry, conv_three]
  funext k
  rw [hx, hy, conv_three]
  fin_cases k <;> simp <;> ring

/-- Simple upper bound: `defect ![1, a, b] ≤ a + b` for `0 ≤ a, b ≤ 1/8`. -/
theorem defect_three_small_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8) :
    defect ![1, a, b] ≤ a + b := by
  rw [defect_three]
  have h1 : 1 * a * (1 - a) ^ 2 ≤ a - a ^ 2 := by nlinarith only [ha0, ha1]
  have h2 : 1 * b * (1 - b) ^ 2 ≤ b - b ^ 2 := by nlinarith only [hb0, hb1]
  have h3 : a * b * (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have hab : (a - b) ^ 2 ≤ 1 := by nlinarith only [ha0, ha1, hb0, hb1]
    have hmul : a * b * (a - b) ^ 2 ≤ a * b := by
      have := mul_le_mul_of_nonneg_left hab (mul_nonneg ha0 hb0)
      linarith
    nlinarith only [hmul, sq_nonneg (a - b)]
  linarith

private theorem pair_defect_le_quarter {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    u * v * (u - v) ^ 2 ≤ 1 / 4 := by
  have h427 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * (1 - t) ^ 2 ≤ 4 / 27 := fun t ht0 ht1 => by
    have hid : 4 / 27 - t * (1 - t) ^ 2 = (1 / 27) * (3 * t - 1) ^ 2 * (4 - 3 * t) := by ring
    have : 0 ≤ (1 / 27) * (3 * t - 1) ^ 2 * (4 - 3 * t) := by
      have h1 : 0 ≤ 4 - 3 * t := by linarith
      positivity
    linarith
  rcases le_total u v with huv | hvu
  · by_cases hvz : v = 0
    · subst hvz; norm_num
    · have hvp : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
      have hbr := h427 (u / v) (div_nonneg hu0 hv0) ((div_le_one hvp).mpr huv)
      have heq : u * v * (u - v) ^ 2 = v ^ 4 * ((u / v) * (1 - u / v) ^ 2) := by
        field_simp [hvz]; ring
      have hv4 : v ^ 4 ≤ 1 := by
        have := pow_le_pow_left₀ hv0 hv1 4; norm_num at this; exact this
      rw [heq]
      calc v ^ 4 * ((u / v) * (1 - u / v) ^ 2)
          ≤ 1 * (4 / 27) := mul_le_mul hv4 hbr (by positivity) (by norm_num)
        _ ≤ 1 / 4 := by norm_num
  · by_cases huz : u = 0
    · subst huz; norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
      have hbr := h427 (v / u) (div_nonneg hv0 hu0) ((div_le_one hup).mpr hvu)
      have heq : u * v * (u - v) ^ 2 = u ^ 4 * ((v / u) * (1 - v / u) ^ 2) := by
        field_simp [huz]
      have hu4 : u ^ 4 ≤ 1 := by
        have := pow_le_pow_left₀ hu0 hu1 4; norm_num at this; exact this
      rw [heq]
      calc u ^ 4 * ((v / u) * (1 - v / u) ^ 2)
          ≤ 1 * (4 / 27) := mul_le_mul hu4 hbr (by positivity) (by norm_num)
        _ ≤ 1 / 4 := by norm_num

/-- Uniform upper bound: `defect ![x, y, z] ≤ 1` for all `x, y, z ∈ [0, 1]`. -/
theorem defect_three_box_le_one {x y z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    defect ![x, y, z] ≤ 1 := by
  rw [defect_three]
  linarith [pair_defect_le_quarter hx0 hx1 hy0 hy1,
            pair_defect_le_quarter hx0 hx1 hz0 hz1,
            pair_defect_le_quarter hy0 hy1 hz0 hz1]

/-- Uniform upper bound: `defect ![1, a, b] ≤ 1` for all `0 ≤ a, b ≤ 1`. -/
theorem defect_three_unit_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    defect ![1, a, b] ≤ 1 :=
  defect_three_box_le_one (by norm_num) (by norm_num) ha0 ha1 hb0 hb1

/-- The compact normalized domain `K = {v ∈ [0, 1]^3 | v 0 = 1 ∨ v 1 = 1 ∨ v 2 = 1}`. -/
def normCube3 : Set (Fin 3 → ℝ) :=
  {v | (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ (v 0 = 1 ∨ v 1 = 1 ∨ v 2 = 1)}

/-- `defect v ≤ 1` for every `v ∈ normCube3`. -/
theorem defect_le_one_of_mem_normCube3 {v : Fin 3 → ℝ} (hv : v ∈ normCube3) :
    defect v ≤ 1 := by
  have h0 := hv.1 0; have h1 := hv.1 1; have h2 := hv.1 2
  have hv_eq : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [hv_eq]
  rcases hv.2 with e0 | e1 | e2
  · rw [e0]; exact defect_three_unit_le_one h1.1 h1.2 h2.1 h2.2
  · rw [e1]
    have hperm : defect ![v 0, 1, v 2] = defect ![1, v 0, v 2] := by
      simp only [defect_three]; ring
    rw [hperm]; exact defect_three_unit_le_one h0.1 h0.2 h2.1 h2.2
  · rw [e2]
    have hperm : defect ![v 0, v 1, 1] = defect ![1, v 0, v 1] := by
      simp only [defect_three]; ring
    rw [hperm]; exact defect_three_unit_le_one h0.1 h0.2 h1.1 h1.2

/-- Upper bound `defect ![1, 1 - u, b] ≤ 2 u^2 + 3 b` for `|u| ≤ 1/8` and `0 ≤ b ≤ 1/8`. -/
theorem defect_three_near110_le {u b : ℝ} (hu : |u| ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8) :
    defect ![1, 1 - u, b] ≤ 2 * u ^ 2 + 3 * b := by
  rw [defect_three]
  have hu_lo : -(1 / 8) ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 / 8 := (abs_le.mp hu).2
  have h1 : 1 * (1 - u) * (1 - (1 - u)) ^ 2 ≤ 2 * u ^ 2 := by
    have : 1 - u ≤ 2 := by linarith
    have heq : 1 * (1 - u) * (1 - (1 - u)) ^ 2 = (1 - u) * u ^ 2 := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right this (sq_nonneg u)
  have h2 : 1 * b * (1 - b) ^ 2 ≤ b := by
    have : (1 - b) ^ 2 ≤ 1 := by nlinarith only [hb0, hb1]
    nlinarith only [hb0, this]
  have h3 : (1 - u) * b * (1 - u - b) ^ 2 ≤ 2 * b := by
    have hprod : (1 - u) * (1 - u - b) ^ 2 ≤ 2 := by
      have ha : 1 - u ≤ 9 / 8 := by linarith
      have hc : 1 - u - b ≤ 9 / 8 := by linarith
      have hc0 : 0 ≤ 1 - u - b := by linarith
      have hsq : (1 - u - b) ^ 2 ≤ (9 / 8) ^ 2 := pow_le_pow_left₀ hc0 hc 2
      have := mul_le_mul ha hsq (sq_nonneg _) (by norm_num)
      linarith
    nlinarith only [hb0, hprod]
  linarith

/-- Helper: `defect_five` is at least the sum of any chosen subset of its 10 nonnegative terms. -/
private theorem defect_five_nonneg_terms {z0 z1 z2 z3 z4 : ℝ}
    (h0 : 0 ≤ z0) (h1 : 0 ≤ z1) (h2 : 0 ≤ z2) (h3 : 0 ≤ z3) (h4 : 0 ≤ z4) :
    0 ≤ z0 * z1 * (z0 - z1) ^ 2 ∧ 0 ≤ z0 * z2 * (z0 - z2) ^ 2 ∧
    0 ≤ z0 * z3 * (z0 - z3) ^ 2 ∧ 0 ≤ z0 * z4 * (z0 - z4) ^ 2 ∧
    0 ≤ z1 * z2 * (z1 - z2) ^ 2 ∧ 0 ≤ z1 * z3 * (z1 - z3) ^ 2 ∧
    0 ≤ z1 * z4 * (z1 - z4) ^ 2 ∧ 0 ≤ z2 * z3 * (z2 - z3) ^ 2 ∧
    0 ≤ z2 * z4 * (z2 - z4) ^ 2 ∧ 0 ≤ z3 * z4 * (z3 - z4) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

/-! ### Degree-2 Unfair `0`–`1` Polynomial Lemma -/

/-- Exact degree-2 unfair `0`–`1` theorem: if `x, y : Fin 3 → ℝ` are nonnegative with
`x ∈ normCube3`, `y ∈ normCube3`, and `defect (conv x y) = 0`, then both `x` and `y` are binary! -/
theorem unfair_deg2_of_defect_zero {x y : Fin 3 → ℝ}
    (hxK : x ∈ normCube3) (hyK : y ∈ normCube3)
    (hz0 : defect (conv x y) = 0) :
    isBinary x ∧ isBinary y := by
  have hx_nn : ∀ i, 0 ≤ x i := fun i => (hxK.1 i).1
  have hy_nn : ∀ j, 0 ≤ y j := fun j => (hyK.1 j).1
  have hbin_of_deg0 : ∀ {v : Fin 3 → ℝ}, v ∈ normCube3 → defect v = 0 → isBinary v := by
    intro v hvK hdv
    obtain ⟨c, hc0, hc⟩ := (defect_eq_zero_iff_isBinaryMultiple (fun i => (hvK.1 i).1)).mp hdv
    have hc1 : c = 1 := by
      rcases hvK.2 with e0 | e1 | e2
      · exact ((hc 0).resolve_left (by rw [e0]; norm_num)).symm.trans e0
      · exact ((hc 1).resolve_left (by rw [e1]; norm_num)).symm.trans e1
      · exact ((hc 2).resolve_left (by rw [e2]; norm_num)).symm.trans e2
    subst hc1; exact hc
  have hconv_nn : ∀ k, 0 ≤ conv x y k := fun k => by
    unfold conv; refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact mul_nonneg (hx_nn i) (hy_nn j)
    · rfl
  have hbin_of_conv_zero : ∀ {u v : Fin 3 → ℝ}, u ∈ normCube3 → v ∈ normCube3 →
      defect (conv u v) = 0 → isBinary u → isBinary v := by
    intro u v huK hvK hdz hu_bin
    have hu_nz : ∃ i, u i = 1 := by
      rcases huK.2 with e0 | e1 | e2
      · exact ⟨0, e0⟩
      · exact ⟨1, e1⟩
      · exact ⟨2, e2⟩
    have hconv_uv_nn : ∀ k, 0 ≤ conv u v k := fun k => by
      unfold conv; refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact mul_nonneg (huK.1 i).1 (hvK.1 j).1
      · rfl
    obtain ⟨cz, hcz0, hcz⟩ := (defect_eq_zero_iff_isBinaryMultiple hconv_uv_nn).mp hdz
    -- Use the fact that for u, v ∈ normCube3 with u binary, the leading coefficient of u*v is v_max_idx * 1!
    -- Even simpler: pick the smallest i₀ with u i₀ = 1 and smallest j₀ with v j₀ = max (actually just use cz = 1 or v_max)!
    have hcz_pos : 0 < cz := by
      by_contra hle; push Not at hle
      have hcz_eq : cz = 0 := le_antisymm hle hcz0
      obtain ⟨i₀, hi₀⟩ := hu_nz
      have hj_nz : ∃ j, v j = 1 := by
        rcases hvK.2 with e0 | e1 | e2
        · exact ⟨0, e0⟩
        · exact ⟨1, e1⟩
        · exact ⟨2, e2⟩
      obtain ⟨j₀, hj₀⟩ := hj_nz
      have hpos : 0 < conv u v ⟨i₀.val + j₀.val, by omega⟩ := by
        unfold conv
        have hterm : 0 < if i₀.val + j₀.val = i₀.val + j₀.val then u i₀ * v j₀ else 0 := by
          simp [hi₀, hj₀]
        refine lt_of_lt_of_le hterm ?_
        have hinner : (if i₀.val + j₀.val = i₀.val + j₀.val then u i₀ * v j₀ else 0) ≤
            ∑ j : Fin 3, if i₀.val + j.val = i₀.val + j₀.val then u i₀ * v j else 0 :=
          Finset.single_le_sum
            (f := fun j : Fin 3 => if i₀.val + j.val = i₀.val + j₀.val then u i₀ * v j else 0)
            (fun j _ => by split_ifs; exact mul_nonneg (huK.1 i₀).1 (hvK.1 j).1; rfl)
            (Finset.mem_univ j₀)
        have houter : (∑ j : Fin 3, if i₀.val + j.val = i₀.val + j₀.val then u i₀ * v j else 0) ≤
            ∑ i : Fin 3, ∑ j : Fin 3, if i.val + j.val = i₀.val + j₀.val then u i * v j else 0 :=
          Finset.single_le_sum
            (f := fun i : Fin 3 => ∑ j : Fin 3, if i.val + j.val = i₀.val + j₀.val then u i * v j else 0)
            (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs; exact mul_nonneg (huK.1 i).1 (hvK.1 j).1; rfl)
            (Finset.mem_univ i₀)
        exact le_trans hinner houter
      have hz_eq0 := hcz ⟨i₀.val + j₀.val, by omega⟩
      rw [hcz_eq] at hz_eq0
      simp at hz_eq0
      linarith
    have hv_sc : ∀ j : Fin 3, v j = 0 ∨ v j = cz := by
      -- Apply isBinary_of_isBinary_conv_left to u and (cz⁻¹ • v)!
      let vs : Fin 3 → ℝ := fun j => cz⁻¹ * v j
      have hvs_nn : ∀ j, 0 ≤ vs j := fun j => mul_nonneg (inv_nonneg.mpr (le_of_lt hcz_pos)) (hvK.1 j).1
      have hconv_sc : conv u vs = fun k => cz⁻¹ * conv u v k := by
        funext k; unfold conv; dsimp only [vs]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      have hconv_bin : isBinary (conv u vs) := by
        intro k; rw [hconv_sc]
        rcases hcz k with h0 | h1
        · left; simp [h0]
        · right; simp [h1, ne_of_gt hcz_pos]
      have hvs_bin : isBinary vs := isBinary_of_isBinary_conv_left hu_bin hvs_nn hconv_bin hu_nz
      intro j
      rcases hvs_bin j with h0 | h1
      · left; dsimp only [vs] at h0; exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (ne_of_gt hcz_pos))
      · right; dsimp only [vs] at h1
        have := congr_arg (fun t => cz * t) h1
        field_simp [ne_of_gt hcz_pos] at this
        linarith
    have hcz1 : cz = 1 := by
      rcases hvK.2 with e0 | e1 | e2
      · exact ((hv_sc 0).resolve_left (by rw [e0]; norm_num)).symm.trans e0
      · exact ((hv_sc 1).resolve_left (by rw [e1]; norm_num)).symm.trans e1
      · exact ((hv_sc 2).resolve_left (by rw [e2]; norm_num)).symm.trans e2
    subst hcz1; exact hv_sc
  -- Helper for boundary factors: if x 0 = 0 or x 2 = 0, then 4 * defect x * defect y ≤ defect (conv x y) = 0!
  have hbdry_x : (x 0 = 0 ∨ x 2 = 0) → isBinary x ∧ isBinary y := by
    intro hbd
    have hle : 4 * defect x * defect y ≤ defect (conv x y) := by
      rcases hbd with h0 | h2
      · let xs : Fin 2 → ℝ := ![x 1, x 2]
        have hxs_nn : ∀ i, 0 ≤ xs i := fun i => by fin_cases i <;> simp [xs, hx_nn]
        have hdx : defect xs = defect x := by
          have : x = ![0, x 1, x 2] := by funext i; fin_cases i <;> simp [h0]
          rw [this, defect_three, defect_two]; simp [xs]
        have hdz : defect (conv xs y) = defect (conv x y) := by
          have hxy : conv x y = ![0, x 1 * y 0, x 1 * y 1 + x 2 * y 0, x 1 * y 2 + x 2 * y 1, x 2 * y 2] := by
            have hx_eq : x = ![0, x 1, x 2] := by funext i; fin_cases i <;> simp [h0]
            have hy_eq : y = ![y 0, y 1, y 2] := by funext j; fin_cases j <;> rfl
            rw [hx_eq, hy_eq, conv_three]; simp
          have hxsy : conv xs y = ![x 1 * y 0, x 1 * y 1 + x 2 * y 0, x 1 * y 2 + x 2 * y 1, x 2 * y 2] := by
            have hy_eq : y = ![y 0, y 1, y 2] := by funext j; fin_cases j <;> rfl
            rw [hy_eq]; funext k; fin_cases k <;> simp [conv, xs, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
          rw [hxy, hxsy]
          unfold defect; simp [Fin.sum_univ_four, Fin.sum_univ_five]
        rw [← hdx, ← hdz]
        exact noncyclic_one_m_ineq xs y hxs_nn hy_nn
      · let xs : Fin 2 → ℝ := ![x 0, x 1]
        have hxs_nn : ∀ i, 0 ≤ xs i := fun i => by fin_cases i <;> simp [xs, hx_nn]
        have hdx : defect xs = defect x := by
          have : x = ![x 0, x 1, 0] := by funext i; fin_cases i <;> simp [h2]
          rw [this, defect_three, defect_two]; simp [xs]
        have hdz : defect (conv xs y) = defect (conv x y) := by
          have hxy : conv x y = ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 0 * y 2 + x 1 * y 1, x 1 * y 2, 0] := by
            have hx_eq : x = ![x 0, x 1, 0] := by funext i; fin_cases i <;> simp [h2]
            have hy_eq : y = ![y 0, y 1, y 2] := by funext j; fin_cases j <;> rfl
            rw [hx_eq, hy_eq, conv_three]; simp
          have hxsy : conv xs y = ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 0 * y 2 + x 1 * y 1, x 1 * y 2] := by
            have hy_eq : y = ![y 0, y 1, y 2] := by funext j; fin_cases j <;> rfl
            rw [hy_eq]; funext k; fin_cases k <;> simp [conv, xs, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
          rw [hxy, hxsy]
          unfold defect; simp [Fin.sum_univ_four, Fin.sum_univ_five]
        rw [← hdx, ← hdz]
        exact noncyclic_one_m_ineq xs y hxs_nn hy_nn
    rw [hz0] at hle
    have hfx_nn := defect_nonneg hx_nn
    have hfy_nn := defect_nonneg hy_nn
    have hprod : defect x * defect y = 0 := by nlinarith only [hle, hfx_nn, hfy_nn]
    rcases mul_eq_zero.mp hprod with hfx | hfy
    · have hxb := hbin_of_deg0 hxK hfx
      exact ⟨hxb, hbin_of_conv_zero hxK hyK hz0 hxb⟩
    · have hyb := hbin_of_deg0 hyK hfy
      have hdz' : defect (conv y x) = 0 := by rwa [conv_comm]
      exact ⟨hbin_of_conv_zero hyK hxK hdz' hyb, hyb⟩
  by_cases hx0 : x 0 = 0
  · exact hbdry_x (Or.inl hx0)
  by_cases hx2 : x 2 = 0
  · exact hbdry_x (Or.inr hx2)
  by_cases hy0 : y 0 = 0
  · have hdz' : defect (conv y x) = 0 := by rwa [conv_comm]
    have hswap : (y 0 = 0 ∨ y 2 = 0) → isBinary y ∧ isBinary x := by
      intro hbd
      have hle : 4 * defect y * defect x ≤ defect (conv y x) := by
        rcases hbd with h0 | h2
        · let ys : Fin 2 → ℝ := ![y 1, y 2]
          have hys_nn : ∀ i, 0 ≤ ys i := fun i => by fin_cases i <;> simp [ys, hy_nn]
          have hdy : defect ys = defect y := by
            have : y = ![0, y 1, y 2] := by funext i; fin_cases i <;> simp [h0]
            rw [this, defect_three, defect_two]; simp [ys]
          have hdz : defect (conv ys x) = defect (conv y x) := by
            have hyx : conv y x = ![0, y 1 * x 0, y 1 * x 1 + y 2 * x 0, y 1 * x 2 + y 2 * x 1, y 2 * x 2] := by
              have hy_eq : y = ![0, y 1, y 2] := by funext i; fin_cases i <;> simp [h0]
              have hx_eq : x = ![x 0, x 1, x 2] := by funext j; fin_cases j <;> rfl
              rw [hy_eq, hx_eq, conv_three]; simp
            have hysx : conv ys x = ![y 1 * x 0, y 1 * x 1 + y 2 * x 0, y 1 * x 2 + y 2 * x 1, y 2 * x 2] := by
              have hx_eq : x = ![x 0, x 1, x 2] := by funext j; fin_cases j <;> rfl
              rw [hx_eq]; funext k; fin_cases k <;> simp [conv, ys, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
            rw [hyx, hysx]; unfold defect; simp [Fin.sum_univ_four, Fin.sum_univ_five]
          rw [← hdy, ← hdz]; exact noncyclic_one_m_ineq ys x hys_nn hx_nn
        · let ys : Fin 2 → ℝ := ![y 0, y 1]
          have hys_nn : ∀ i, 0 ≤ ys i := fun i => by fin_cases i <;> simp [ys, hy_nn]
          have hdy : defect ys = defect y := by
            have : y = ![y 0, y 1, 0] := by funext i; fin_cases i <;> simp [h2]
            rw [this, defect_three, defect_two]; simp [ys]
          have hdz : defect (conv ys x) = defect (conv y x) := by
            have hyx : conv y x = ![y 0 * x 0, y 0 * x 1 + y 1 * x 0, y 0 * x 2 + y 1 * x 1, y 1 * x 2, 0] := by
              have hy_eq : y = ![y 0, y 1, 0] := by funext i; fin_cases i <;> simp [h2]
              have hx_eq : x = ![x 0, x 1, x 2] := by funext j; fin_cases j <;> rfl
              rw [hy_eq, hx_eq, conv_three]; simp
            have hysx : conv ys x = ![y 0 * x 0, y 0 * x 1 + y 1 * x 0, y 0 * x 2 + y 1 * x 1, y 1 * x 2] := by
              have hx_eq : x = ![x 0, x 1, x 2] := by funext j; fin_cases j <;> rfl
              rw [hx_eq]; funext k; fin_cases k <;> simp [conv, ys, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
            rw [hyx, hysx]; unfold defect; simp [Fin.sum_univ_four, Fin.sum_univ_five]
          rw [← hdy, ← hdz]; exact noncyclic_one_m_ineq ys x hys_nn hx_nn
      rw [hdz'] at hle
      have hfx_nn := defect_nonneg hx_nn
      have hfy_nn := defect_nonneg hy_nn
      have hprod : defect y * defect x = 0 := by nlinarith only [hle, hfx_nn, hfy_nn]
      rcases mul_eq_zero.mp hprod with hfy | hfx
      · have hyb := hbin_of_deg0 hyK hfy
        exact ⟨hyb, hbin_of_conv_zero hyK hxK hdz' hyb⟩
      · have hxb := hbin_of_deg0 hxK hfx
        exact ⟨hbin_of_conv_zero hxK hyK hz0 hxb, hxb⟩
    exact (hswap (Or.inl hy0)).symm
  by_cases hy2 : y 2 = 0
  · have hdz' : defect (conv y x) = 0 := by rwa [conv_comm]
    -- Reduce identically to hy0 case by reversing x and y
    let xr : Fin 3 → ℝ := fun i => x i.rev
    let yr : Fin 3 → ℝ := fun j => y j.rev
    have hxrK : xr ∈ normCube3 := by
      refine ⟨fun i => hxK.1 i.rev, ?_⟩
      rcases hxK.2 with e0 | e1 | e2
      · exact Or.inr (Or.inr e0)
      · exact Or.inr (Or.inl e1)
      · exact Or.inl e2
    have hyrK : yr ∈ normCube3 := by
      refine ⟨fun j => hyK.1 j.rev, ?_⟩
      rcases hyK.2 with e0 | e1 | e2
      · exact Or.inr (Or.inr e0)
      · exact Or.inr (Or.inl e1)
      · exact Or.inl e2
    have hdzr : defect (conv xr yr) = 0 := by
      rw [conv_three_rev_left, defect_rev, hz0]
    have hrb := (by
      have hyr0 : yr 0 = 0 := hy2
      have hxs_le : 4 * defect yr * defect xr ≤ defect (conv yr xr) := by
        let ys : Fin 2 → ℝ := ![yr 1, yr 2]
        have hys_nn : ∀ i, 0 ≤ ys i := fun i => by fin_cases i <;> simp [ys, (hyrK.1 _).1]
        have hdy : defect ys = defect yr := by
          have : yr = ![0, yr 1, yr 2] := by funext i; fin_cases i <;> simp [hyr0]
          rw [this, defect_three, defect_two]; simp [ys]
        have hdzs : defect (conv ys xr) = defect (conv yr xr) := by
          have hyx : conv yr xr = ![0, yr 1 * xr 0, yr 1 * xr 1 + yr 2 * xr 0, yr 1 * xr 2 + yr 2 * xr 1, yr 2 * xr 2] := by
            have hy_eq : yr = ![0, yr 1, yr 2] := by funext i; fin_cases i <;> simp [hyr0]
            have hx_eq : xr = ![xr 0, xr 1, xr 2] := by funext j; fin_cases j <;> rfl
            rw [hy_eq, hx_eq, conv_three]; simp
          have hysx : conv ys xr = ![yr 1 * xr 0, yr 1 * xr 1 + yr 2 * xr 0, yr 1 * xr 2 + yr 2 * xr 1, yr 2 * xr 2] := by
            have hx_eq : xr = ![xr 0, xr 1, xr 2] := by funext j; fin_cases j <;> rfl
            rw [hx_eq]; funext k; fin_cases k <;> simp [conv, ys, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
          rw [hyx, hysx]; unfold defect; simp [Fin.sum_univ_four, Fin.sum_univ_five]
        rw [← hdy, ← hdzs]; exact noncyclic_one_m_ineq ys xr hys_nn (fun i => (hxrK.1 i).1)
      have hdzr' : defect (conv yr xr) = 0 := by rwa [conv_comm]
      rw [hdzr'] at hxs_le
      have hprod : defect yr * defect xr = 0 := by
        nlinarith only [hxs_le, defect_nonneg (fun i => (hyrK.1 i).1), defect_nonneg (fun i => (hxrK.1 i).1)]
      rcases mul_eq_zero.mp hprod with hfy | hfx
      · have hyb := hbin_of_deg0 hyrK hfy
        exact ⟨hbin_of_conv_zero hyrK hxrK hdzr' hyb, hyb⟩
      · have hxb := hbin_of_deg0 hxrK hfx
        exact ⟨hxb, hbin_of_conv_zero hxrK hyrK hdzr hxb⟩ : isBinary xr ∧ isBinary yr)
    exact ⟨fun i => by simpa [xr] using hrb.1 i.rev, fun j => by simpa [yr] using hrb.2 j.rev⟩
  -- Interior case: x 0, x 2, y 0, y 2 > 0! Show this is IMPOSSIBLE when defect (conv x y) = 0!
  exfalso
  have hx0p : 0 < x 0 := lt_of_le_of_ne (hx_nn 0) (Ne.symm hx0)
  have hx2p : 0 < x 2 := lt_of_le_of_ne (hx_nn 2) (Ne.symm hx2)
  have hy0p : 0 < y 0 := lt_of_le_of_ne (hy_nn 0) (Ne.symm hy0)
  have hy2p : 0 < y 2 := lt_of_le_of_ne (hy_nn 2) (Ne.symm hy2)
  set p := x 1 / x 0
  set q := x 2 / x 0
  set r := y 1 / y 0
  set s := y 2 / y 0
  have hp : 0 ≤ p := div_nonneg (hx_nn 1) (le_of_lt hx0p)
  have hq : 0 < q := div_pos hx2p hx0p
  have hr : 0 ≤ r := div_nonneg (hy_nn 1) (le_of_lt hy0p)
  have hs : 0 < s := div_pos hy2p hy0p
  have hconv_eq : conv x y = fun k => (x 0 * y 0) * ![1, p + r, q + s + p * r, p * s + q * r, q * s] k := by
    have hx_eq : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    have hy_eq : y = ![y 0, y 1, y 2] := by funext j; fin_cases j <;> rfl
    rw [hx_eq, hy_eq, conv_three]
    funext k; fin_cases k <;> simp [p, q, r, s] <;> field_simp [hx0, hy0] <;> ring
  have hdz_norm : defect ![1, p + r, q + s + p * r, p * s + q * r, q * s] = 0 := by
    rw [hconv_eq, defect_smul] at hz0
    exact (mul_eq_zero.mp hz0).resolve_left (by positivity)
  have hall := (defect_eq_zero_iff (by intro k; fin_cases k <;> simp <;> positivity)).mp hdz_norm
  have hz4_eq : q * s = 1 := (hall 4 0 (by simp; positivity) (by simp)).symm |> fun h => by simpa using h.symm
  have hs_eq : s = q⁻¹ := eq_inv_of_mul_eq_one_right hz4_eq
  have hz1_or : p + r = 0 ∨ p + r = 1 := by
    by_cases h : p + r = 0
    · exact Or.inl h
    · right; have hp_pos : 0 < p + r := lt_of_le_of_ne (by linarith) (Ne.symm h)
      have := hall 1 0 (by simpa using hp_pos) (by simp)
      simpa using this
  have hz2_or : q + s + p * r = 0 ∨ q + s + p * r = 1 := by
    by_cases h : q + s + p * r = 0
    · exact Or.inl h
    · right; have hp_pos : 0 < q + s + p * r := lt_of_le_of_ne (by positivity) (Ne.symm h)
      have := hall 2 0 (by simpa using hp_pos) (by simp)
      simpa using this
  have hz3_or : p * s + q * r = 0 ∨ p * s + q * r = 1 := by
    by_cases h : p * s + q * r = 0
    · exact Or.inl h
    · right; have hp_pos : 0 < p * s + q * r := lt_of_le_of_ne (by positivity) (Ne.symm h)
      have := hall 3 0 (by simpa using hp_pos) (by simp)
      simpa using this
  -- In ALL cases, q + s = q + q⁻¹ ≥ 2, so z 2 = q + s + p * r ≥ 2 > 1, contradiction!!
  have hqs_ge2 : 2 ≤ q + s := by
    rw [hs_eq]
    have hq_ne : q ≠ 0 := ne_of_gt hq
    have : 0 ≤ (q - 1) ^ 2 / q := div_nonneg (sq_nonneg _) (le_of_lt hq)
    have hid : q + q⁻¹ - 2 = (q - 1) ^ 2 / q := by field_simp [hq_ne]; ring
    linarith
  have hpr_nn : 0 ≤ p * r := mul_nonneg hp hr
  rcases hz2_or with h20 | h21 <;> linarith

/-! ### Ten Elementary Local-Ball Lemmas (`δ = 1/16`, `C = 1/8`) -/

/-- Helper: `x ∈ normCube3` and `∀ i, |x i - e i| < 1/16` gives bounds on normalized ratios. -/
private theorem ball_ratio_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 16) (hb : 15 / 16 < b) :
    0 ≤ a / b ∧ a / b ≤ 1 / 8 := by
  have hbp : 0 < b := by linarith
  refine ⟨div_nonneg ha0 (le_of_lt hbp), ?_⟩
  rw [div_le_iff₀ hbp]; linarith

private theorem ball_one_ratio_abs {a b : ℝ} (ha : |a - 1| < 1 / 16) (ha_le : a ≤ 1)
    (hb : |b - 1| < 1 / 16) (hb_le : b ≤ 1) :
    |1 - a / b| ≤ 1 / 8 := by
  have ha_lo : 15 / 16 < a := by linarith [(abs_lt.mp ha).1]
  have hb_lo : 15 / 16 < b := by linarith [(abs_lt.mp hb).1]
  have hbp : 0 < b := by linarith
  rw [abs_le]
  constructor
  · have : a / b ≤ 1 + 1 / 8 := by rw [div_le_iff₀ hbp]; linarith
    linarith
  · have : 1 - 1 / 8 ≤ a / b := by rw [le_div_iff₀ hbp]; linarith
    linarith

private theorem term_lb_l {x y c d : ℝ} (hx : 0 ≤ x) (hy : c ≤ y) (hc : 0 ≤ c)
    (hd : d ≤ (x - y) ^ 2) (hd0 : 0 ≤ d) :
    c * d * x ≤ x * y * (x - y) ^ 2 := by
  have h1 : c * d ≤ y * (x - y) ^ 2 := mul_le_mul hy hd hd0 (le_trans hc hy)
  calc c * d * x = x * (c * d) := by ring
    _ ≤ x * (y * (x - y) ^ 2) := mul_le_mul_of_nonneg_left h1 hx
    _ = x * y * (x - y) ^ 2 := by ring

private theorem term_lb_r {x y c d : ℝ} (hx : c ≤ x) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hd : d ≤ (x - y) ^ 2) (hd0 : 0 ≤ d) :
    c * d * y ≤ x * y * (x - y) ^ 2 := by
  have h1 : c * d ≤ x * (x - y) ^ 2 := mul_le_mul hx hd hd0 (le_trans hc hx)
  calc c * d * y = y * (c * d) := by ring
    _ ≤ y * (x * (x - y) ^ 2) := mul_le_mul_of_nonneg_left h1 hy
    _ = x * y * (x - y) ^ 2 := by ring

/-- Ball 1: `(1, 0, 0) * (1, 0, 0)`. -/
private theorem local_100_100 {a b c d : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 8) :
    (1 / 8 : ℝ) * defect ![1, a, b] * defect ![1, c, d] ≤
      defect (conv ![1, a, b] ![1, c, d]) := by
  rw [conv_three, defect_five]
  have hfx := defect_three_small_le ha0 ha1 hb0 hb1
  have hfy := defect_three_small_le hc0 hc1 hd0 hd1
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, a, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, c, d] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![1, a, b] * defect ![1, c, d] ≤ (1 / 8) * (a + b) * (c + d) := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn]
  simp only [one_mul, mul_one]
  have ht := defect_five_nonneg_terms (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ a + c)
    (by nlinarith only [ha0, hc0, hb0, hd0] : 0 ≤ b + d + a * c)
    (by nlinarith only [ha0, hc0, hb0, hd0] : 0 ≤ a * d + b * c)
    (mul_nonneg hb0 hd0)
  have h1 : (a + c) / 4 ≤ 1 * (a + c) * (1 - (a + c)) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (1 - (a + c)) ^ 2 := by nlinarith only [ha0, ha1, hc0, hc1]
    have := term_lb_r (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) (by linarith : 0 ≤ a + c) hd (by norm_num)
    linarith
  have h2 : (b + d) / 4 ≤ 1 * (b + d + a * c) * (1 - (b + d + a * c)) ^ 2 := by
    have hle : b + d + a * c ≤ 1 / 2 := by nlinarith only [ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1]
    have hd : (1 / 4 : ℝ) ≤ (1 - (b + d + a * c)) ^ 2 := by nlinarith only [hle]
    have hnn : 0 ≤ b + d + a * c := by nlinarith only [ha0, hb0, hc0, hd0]
    have hge : b + d ≤ b + d + a * c := by nlinarith only [ha0, hc0]
    have := term_lb_r (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) hnn hd (by norm_num)
    linarith
  have hprod : (1 / 8) * (a + b) * (c + d) ≤ (a + b + c + d) / 4 := by
    nlinarith only [ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1]
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-- Ball 2: `(1, 0, 0) * (0, 1, 0)`. -/
private theorem local_100_010 {a b c d : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 8) :
    (1 / 8 : ℝ) * defect ![1, a, b] * defect ![c, 1, d] ≤
      defect (conv ![1, a, b] ![c, 1, d]) := by
  have hfy : defect ![c, 1, d] ≤ c + d := by
    have : defect ![c, 1, d] = defect ![1, c, d] := by simp only [defect_three]; ring
    rw [this]; exact defect_three_small_le hc0 hc1 hd0 hd1
  have hfx := defect_three_small_le ha0 ha1 hb0 hb1
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, a, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![c, 1, d] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![1, a, b] * defect ![c, 1, d] ≤ (a + b + c + d) / 4 := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn, ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1]
  rw [conv_three, defect_five]
  simp only [one_mul, mul_one]
  set z0 := c
  set z1 := 1 + a * c
  set z2 := d + a + b * c
  set z3 := a * d + b
  set z4 := b * d
  have hz_nn : 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧ 0 ≤ z4 := by
    refine ⟨hc0, by nlinarith only [ha0, hc0], by nlinarith only [ha0, hb0, hc0, hd0],
      by nlinarith only [ha0, hb0, hd0], mul_nonneg hb0 hd0⟩
  have ht := defect_five_nonneg_terms hz_nn.1 hz_nn.2.1 hz_nn.2.2.1 hz_nn.2.2.2.1 hz_nn.2.2.2.2
  have hz1_ge : 1 ≤ z1 := by dsimp only [z1]; nlinarith only [ha0, hc0]
  have h1 : c / 4 ≤ z0 * z1 * (z0 - z1) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (z0 - z1) ^ 2 := by nlinarith only [hc1, hz1_ge]
    have := term_lb_l hc0 hz1_ge (by norm_num) hd (by norm_num)
    linarith
  have h2 : (a + d) / 4 ≤ z1 * z2 * (z1 - z2) ^ 2 := by
    have hz2_le : z2 ≤ 1 / 2 := by dsimp only [z2]; nlinarith only [ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1]
    have hd : (1 / 4 : ℝ) ≤ (z1 - z2) ^ 2 := by nlinarith only [hz1_ge, hz2_le]
    have hz2_ge : a + d ≤ z2 := by dsimp only [z2]; nlinarith only [hb0, hc0]
    have := term_lb_r hz1_ge (by norm_num) hz_nn.2.2.1 hd (by norm_num)
    linarith
  have h3 : b / 4 ≤ z1 * z3 * (z1 - z3) ^ 2 := by
    have hz3_le : z3 ≤ 1 / 2 := by dsimp only [z3]; nlinarith only [ha0, ha1, hb0, hb1, hd0, hd1]
    have hd : (1 / 4 : ℝ) ≤ (z1 - z3) ^ 2 := by nlinarith only [hz1_ge, hz3_le]
    have hz3_ge : b ≤ z3 := by dsimp only [z3]; nlinarith only [ha0, hd0]
    have := term_lb_r hz1_ge (by norm_num) hz_nn.2.2.2.1 hd (by norm_num)
    linarith
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-- Ball 3: `(1, 0, 0) * (1, 1, 0)`. -/
private theorem local_100_110 {a b c u : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (hu : |u| ≤ 1 / 8) :
    (1 / 8 : ℝ) * defect ![1, a, b] * defect ![1, 1 - u, c] ≤
      defect (conv ![1, a, b] ![1, 1 - u, c]) := by
  have hu_lo : -(1 / 8) ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 / 8 := (abs_le.mp hu).2
  have hfx := defect_three_small_le ha0 ha1 hb0 hb1
  have hfy : defect ![1, 1 - u, c] ≤ 1 := by
    have := defect_three_near110_le hu hc0 hc1
    nlinarith only [this, hu_lo, hu_hi, hc0, hc1]
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, a, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, 1 - u, c] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![1, a, b] * defect ![1, 1 - u, c] ≤ (a + b) / 8 := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn]
  rw [conv_three, defect_five]
  simp only [one_mul, mul_one]
  set z0 : ℝ := 1
  set z1 := 1 - u + a
  set z2 := c + a * (1 - u) + b
  set z3 := a * c + b * (1 - u)
  set z4 := b * c
  have hz_nn : 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧ 0 ≤ z4 := by
    refine ⟨by norm_num, by linarith, by nlinarith only [ha0, hb0, hc0, hu_hi],
      by nlinarith only [ha0, hb0, hc0, hu_hi], mul_nonneg hb0 hc0⟩
  have ht := defect_five_nonneg_terms hz_nn.1 hz_nn.2.1 hz_nn.2.2.1 hz_nn.2.2.2.1 hz_nn.2.2.2.2
  have hz2_ge : (a + b) / 2 ≤ z2 := by dsimp only [z2]; nlinarith only [ha0, hb0, hc0, hu_hi]
  have hz2_le : z2 ≤ 1 / 2 := by dsimp only [z2]; nlinarith only [ha0, ha1, hb0, hb1, hc0, hc1, hu_lo]
  have h1 : (a + b) / 8 ≤ z0 * z2 * (z0 - z2) ^ 2 := by
    have : 1 / 4 ≤ (z0 - z2) ^ 2 := by dsimp only [z0]; nlinarith only [hz2_le]
    dsimp only [z0]; nlinarith only [hz2_ge, ha0, hb0, this]
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-- Ball 4: `(1, 0, 0) * (1, 0, 1)`. -/
private theorem local_100_101 {a b c v : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (hv : |v| ≤ 1 / 8) :
    (1 / 8 : ℝ) * defect ![1, a, b] * defect ![1, c, 1 - v] ≤
      defect (conv ![1, a, b] ![1, c, 1 - v]) := by
  have hv_lo : -(1 / 8) ≤ v := (abs_le.mp hv).1
  have hv_hi : v ≤ 1 / 8 := (abs_le.mp hv).2
  have hfx := defect_three_small_le ha0 ha1 hb0 hb1
  have hfy : defect ![1, c, 1 - v] ≤ 1 := by
    have hperm : defect ![1, c, 1 - v] = defect ![1, 1 - v, c] := by simp only [defect_three]; ring
    rw [hperm]; have := defect_three_near110_le hv hc0 hc1
    nlinarith only [this, hv_lo, hv_hi, hc0, hc1]
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, a, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, c, 1 - v] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![1, a, b] * defect ![1, c, 1 - v] ≤ (a + b) / 8 := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn]
  rw [conv_three, defect_five]
  simp only [one_mul, mul_one]
  set z0 : ℝ := 1
  set z1 := c + a
  set z2 := 1 - v + a * c + b
  set z3 := a * (1 - v) + b * c
  set z4 := b * (1 - v)
  have hz_nn : 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧ 0 ≤ z4 := by
    refine ⟨by norm_num, by linarith, by nlinarith only [ha0, hb0, hc0, hv_hi],
      by nlinarith only [ha0, hb0, hc0, hv_hi], by nlinarith only [hb0, hv_hi]⟩
  have ht := defect_five_nonneg_terms hz_nn.1 hz_nn.2.1 hz_nn.2.2.1 hz_nn.2.2.2.1 hz_nn.2.2.2.2
  have hz3_ge : a / 2 ≤ z3 := by dsimp only [z3]; nlinarith only [ha0, hb0, hc0, hv_hi]
  have hz3_le : z3 ≤ 1 / 2 := by dsimp only [z3]; nlinarith only [ha0, ha1, hb0, hb1, hc0, hc1, hv_lo]
  have hz4_ge : b / 2 ≤ z4 := by dsimp only [z4]; nlinarith only [hb0, hv_hi]
  have hz4_le : z4 ≤ 1 / 2 := by dsimp only [z4]; nlinarith only [hb0, hb1, hv_lo]
  have h1 : a / 8 ≤ z0 * z3 * (z0 - z3) ^ 2 := by
    have : 1 / 4 ≤ (z0 - z3) ^ 2 := by dsimp only [z0]; nlinarith only [hz3_le]
    dsimp only [z0]; nlinarith only [hz3_ge, ha0, this]
  have h2 : b / 8 ≤ z0 * z4 * (z0 - z4) ^ 2 := by
    have : 1 / 4 ≤ (z0 - z4) ^ 2 := by dsimp only [z0]; nlinarith only [hz4_le]
    dsimp only [z0]; nlinarith only [hz4_ge, hb0, this]
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-- Ball 5: `(1, 0, 0) * (1, 1, 1)`. -/
private theorem local_100_111 {a b y0 y1 y2 : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hy0 : 15 / 16 ≤ y0) (hy0' : y0 ≤ 1)
    (hy1 : 15 / 16 ≤ y1) (hy1' : y1 ≤ 1)
    (hy2 : 15 / 16 ≤ y2) (hy2' : y2 ≤ 1) :
    (1 / 8 : ℝ) * defect ![1, a, b] * defect ![y0, y1, y2] ≤
      defect (conv ![1, a, b] ![y0, y1, y2]) := by
  have hfx := defect_three_small_le ha0 ha1 hb0 hb1
  have hfy : defect ![y0, y1, y2] ≤ 1 :=
    defect_three_box_le_one (by linarith) hy0' (by linarith) hy1' (by linarith) hy2'
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, a, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![y0, y1, y2] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![1, a, b] * defect ![y0, y1, y2] ≤ (a + b) / 8 := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn]
  rw [conv_three, defect_five]
  simp only [one_mul]
  set z0 := y0
  set z1 := y1 + a * y0
  set z2 := y2 + a * y1 + b * y0
  set z3 := a * y2 + b * y1
  set z4 := b * y2
  have hz_nn : 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧ 0 ≤ z4 := by
    refine ⟨by linarith, by nlinarith only [ha0, hy0, hy1],
      by nlinarith only [ha0, hb0, hy0, hy1, hy2],
      by nlinarith only [ha0, hb0, hy1, hy2], by nlinarith only [hb0, hy2]⟩
  have ht := defect_five_nonneg_terms hz_nn.1 hz_nn.2.1 hz_nn.2.2.1 hz_nn.2.2.2.1 hz_nn.2.2.2.2
  have hz3_ge : (a + b) / 2 ≤ z3 := by dsimp only [z3]; nlinarith only [ha0, hb0, hy1, hy2]
  have hz3_le : z3 ≤ 1 / 4 := by dsimp only [z3]; nlinarith only [ha0, ha1, hb0, hb1, hy1', hy2']
  have h1 : (a + b) / 8 ≤ z0 * z3 * (z0 - z3) ^ 2 := by
    have hd : (7 / 16 : ℝ) ≤ (z0 - z3) ^ 2 := by dsimp only [z0]; nlinarith only [hy0, hz3_le]
    have h0 : (15 / 16 : ℝ) ≤ z0 := by dsimp only [z0]; linarith
    have := term_lb_r h0 (by norm_num) hz_nn.2.2.2.1 hd (by norm_num)
    linarith
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-- Ball 6: `(0, 1, 0) * (0, 1, 0)`. -/
private theorem local_010_010 {a b c d : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 8) :
    (1 / 8 : ℝ) * defect ![a, 1, b] * defect ![c, 1, d] ≤
      defect (conv ![a, 1, b] ![c, 1, d]) := by
  have hfx : defect ![a, 1, b] ≤ a + b := by
    have : defect ![a, 1, b] = defect ![1, a, b] := by simp only [defect_three]; ring
    rw [this]; exact defect_three_small_le ha0 ha1 hb0 hb1
  have hfy : defect ![c, 1, d] ≤ c + d := by
    have : defect ![c, 1, d] = defect ![1, c, d] := by simp only [defect_three]; ring
    rw [this]; exact defect_three_small_le hc0 hc1 hd0 hd1
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![a, 1, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![c, 1, d] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![a, 1, b] * defect ![c, 1, d] ≤ (a + b + c + d) / 4 := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn, ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1]
  rw [conv_three, defect_five]
  simp only [one_mul, mul_one]
  set z0 := a * c
  set z1 := a + c
  set z2 := a * d + 1 + b * c
  set z3 := d + b
  set z4 := b * d
  have hz_nn : 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧ 0 ≤ z4 := by
    refine ⟨mul_nonneg ha0 hc0, by linarith,
      by nlinarith only [ha0, hb0, hc0, hd0], by linarith, mul_nonneg hb0 hd0⟩
  have ht := defect_five_nonneg_terms hz_nn.1 hz_nn.2.1 hz_nn.2.2.1 hz_nn.2.2.2.1 hz_nn.2.2.2.2
  have hz2_ge : 1 ≤ z2 := by dsimp only [z2]; nlinarith only [ha0, hb0, hc0, hd0]
  have hz1_le : z1 ≤ 1 / 4 := by dsimp only [z1]; linarith
  have hz3_le : z3 ≤ 1 / 4 := by dsimp only [z3]; linarith
  have h1 : (a + c) / 4 ≤ z1 * z2 * (z1 - z2) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (z1 - z2) ^ 2 := by nlinarith only [hz1_le, hz2_ge]
    have := term_lb_l hz_nn.2.1 hz2_ge (by norm_num) hd (by norm_num)
    linarith
  have h2 : (b + d) / 4 ≤ z2 * z3 * (z2 - z3) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (z2 - z3) ^ 2 := by nlinarith only [hz3_le, hz2_ge]
    have := term_lb_r hz2_ge (by norm_num) hz_nn.2.2.2.1 hd (by norm_num)
    linarith
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-- Ball 7: `(0, 1, 0) * (1, 1, 0)`. -/
private theorem local_010_110 {a b c u : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (hu : |u| ≤ 1 / 8) :
    (1 / 8 : ℝ) * defect ![a, 1, b] * defect ![1, 1 - u, c] ≤
      defect (conv ![a, 1, b] ![1, 1 - u, c]) := by
  have hu_lo : -(1 / 8) ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 / 8 := (abs_le.mp hu).2
  have hfx : defect ![a, 1, b] ≤ a + b := by
    have : defect ![a, 1, b] = defect ![1, a, b] := by simp only [defect_three]; ring
    rw [this]; exact defect_three_small_le ha0 ha1 hb0 hb1
  have hfy : defect ![1, 1 - u, c] ≤ 1 := by
    have := defect_three_near110_le hu hc0 hc1
    nlinarith only [this, hu_lo, hu_hi, hc0, hc1]
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![a, 1, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, 1 - u, c] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![a, 1, b] * defect ![1, 1 - u, c] ≤ (a + b) / 8 := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn]
  rw [conv_three, defect_five]
  simp only [one_mul, mul_one]
  set z0 := a
  set z1 := a * (1 - u) + 1
  set z2 := a * c + (1 - u) + b
  set z3 := c + b * (1 - u)
  set z4 := b * c
  have hz_nn : 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧ 0 ≤ z4 := by
    refine ⟨ha0, by nlinarith only [ha0, hu_hi], by nlinarith only [ha0, hb0, hc0, hu_hi],
      by nlinarith only [hb0, hc0, hu_hi], mul_nonneg hb0 hc0⟩
  have ht := defect_five_nonneg_terms hz_nn.1 hz_nn.2.1 hz_nn.2.2.1 hz_nn.2.2.2.1 hz_nn.2.2.2.2
  have hz1_ge : 1 ≤ z1 := by dsimp only [z1]; nlinarith only [ha0, hu_hi]
  have hz3_ge : b / 2 ≤ z3 := by dsimp only [z3]; nlinarith only [hb0, hc0, hu_hi]
  have hz3_le : z3 ≤ 1 / 2 := by dsimp only [z3]; nlinarith only [hb0, hb1, hc0, hc1, hu_lo]
  have h1 : a / 4 ≤ z0 * z1 * (z0 - z1) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (z0 - z1) ^ 2 := by nlinarith only [ha1, hz1_ge]
    have := term_lb_l ha0 hz1_ge (by norm_num) hd (by norm_num)
    linarith
  have h2 : b / 8 ≤ z1 * z3 * (z1 - z3) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (z1 - z3) ^ 2 := by nlinarith only [hz1_ge, hz3_le]
    have := term_lb_r hz1_ge (by norm_num) hz_nn.2.2.2.1 hd (by norm_num)
    linarith
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-- Ball 8: `(0, 1, 0) * (1, 0, 1)`. -/
private theorem local_010_101 {a b c v : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (hv : |v| ≤ 1 / 8) :
    (1 / 8 : ℝ) * defect ![a, 1, b] * defect ![1, c, 1 - v] ≤
      defect (conv ![a, 1, b] ![1, c, 1 - v]) := by
  have hv_lo : -(1 / 8) ≤ v := (abs_le.mp hv).1
  have hv_hi : v ≤ 1 / 8 := (abs_le.mp hv).2
  have hfx : defect ![a, 1, b] ≤ a + b := by
    have : defect ![a, 1, b] = defect ![1, a, b] := by simp only [defect_three]; ring
    rw [this]; exact defect_three_small_le ha0 ha1 hb0 hb1
  have hfy : defect ![1, c, 1 - v] ≤ 1 := by
    have hperm : defect ![1, c, 1 - v] = defect ![1, 1 - v, c] := by simp only [defect_three]; ring
    rw [hperm]; have := defect_three_near110_le hv hc0 hc1
    nlinarith only [this, hv_lo, hv_hi, hc0, hc1]
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![a, 1, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, c, 1 - v] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![a, 1, b] * defect ![1, c, 1 - v] ≤ (a + b) / 8 := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn]
  rw [conv_three, defect_five]
  simp only [one_mul, mul_one]
  set z0 := a
  set z1 := a * c + 1
  set z2 := a * (1 - v) + c + b
  set z3 := 1 - v + b * c
  set z4 := b * (1 - v)
  have hz_nn : 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧ 0 ≤ z4 := by
    refine ⟨ha0, by nlinarith only [ha0, hc0], by nlinarith only [ha0, hb0, hc0, hv_hi],
      by nlinarith only [hb0, hc0, hv_hi], by nlinarith only [hb0, hv_hi]⟩
  have ht := defect_five_nonneg_terms hz_nn.1 hz_nn.2.1 hz_nn.2.2.1 hz_nn.2.2.2.1 hz_nn.2.2.2.2
  have hz1_ge : 1 ≤ z1 := by dsimp only [z1]; nlinarith only [ha0, hc0]
  have hz4_ge : b / 2 ≤ z4 := by dsimp only [z4]; nlinarith only [hb0, hv_hi]
  have hz4_le : z4 ≤ 1 / 2 := by dsimp only [z4]; nlinarith only [hb0, hb1, hv_lo]
  have h1 : a / 4 ≤ z0 * z1 * (z0 - z1) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (z0 - z1) ^ 2 := by nlinarith only [ha1, hz1_ge]
    have := term_lb_l ha0 hz1_ge (by norm_num) hd (by norm_num)
    linarith
  have h2 : b / 8 ≤ z1 * z4 * (z1 - z4) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (z1 - z4) ^ 2 := by nlinarith only [hz1_ge, hz4_le]
    have := term_lb_r hz1_ge (by norm_num) hz_nn.2.2.2.2 hd (by norm_num)
    linarith
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-- Ball 9: `(0, 1, 0) * (1, 1, 1)`. -/
private theorem local_010_111 {a b y0 y1 y2 : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hy0 : 15 / 16 ≤ y0) (hy0' : y0 ≤ 1)
    (hy1 : 15 / 16 ≤ y1) (hy1' : y1 ≤ 1)
    (hy2 : 15 / 16 ≤ y2) (hy2' : y2 ≤ 1) :
    (1 / 8 : ℝ) * defect ![a, 1, b] * defect ![y0, y1, y2] ≤
      defect (conv ![a, 1, b] ![y0, y1, y2]) := by
  have hfx : defect ![a, 1, b] ≤ a + b := by
    have : defect ![a, 1, b] = defect ![1, a, b] := by simp only [defect_three]; ring
    rw [this]; exact defect_three_small_le ha0 ha1 hb0 hb1
  have hfy : defect ![y0, y1, y2] ≤ 1 :=
    defect_three_box_le_one (by linarith) hy0' (by linarith) hy1' (by linarith) hy2'
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![a, 1, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![y0, y1, y2] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![a, 1, b] * defect ![y0, y1, y2] ≤ (a + b) / 8 := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn]
  rw [conv_three, defect_five]
  simp only [one_mul]
  set z0 := a * y0
  set z1 := a * y1 + y0
  set z2 := a * y2 + y1 + b * y0
  set z3 := y2 + b * y1
  set z4 := b * y2
  have hz_nn : 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧ 0 ≤ z4 := by
    refine ⟨by nlinarith only [ha0, hy0], by nlinarith only [ha0, hy0, hy1],
      by nlinarith only [ha0, hb0, hy0, hy1, hy2],
      by nlinarith only [hb0, hy1, hy2], by nlinarith only [hb0, hy2]⟩
  have ht := defect_five_nonneg_terms hz_nn.1 hz_nn.2.1 hz_nn.2.2.1 hz_nn.2.2.2.1 hz_nn.2.2.2.2
  have hz1_ge : 15 / 16 ≤ z1 := by dsimp only [z1]; nlinarith only [ha0, hy0, hy1]
  have hz0_ge : a / 2 ≤ z0 := by dsimp only [z0]; nlinarith only [ha0, hy0]
  have hz0_le : z0 ≤ 1 / 8 := by dsimp only [z0]; nlinarith only [ha0, ha1, hy0']
  have hz4_ge : b / 2 ≤ z4 := by dsimp only [z4]; nlinarith only [hb0, hy2]
  have hz4_le : z4 ≤ 1 / 8 := by dsimp only [z4]; nlinarith only [hb0, hb1, hy2']
  have h1 : a / 8 ≤ z0 * z1 * (z0 - z1) ^ 2 := by
    have hd : (1 / 2 : ℝ) ≤ (z0 - z1) ^ 2 := by nlinarith only [hz0_le, hz1_ge]
    have := term_lb_l hz_nn.1 (by linarith : (1 / 2 : ℝ) ≤ z1) (by norm_num) hd (by norm_num)
    linarith
  have h2 : b / 8 ≤ z1 * z4 * (z1 - z4) ^ 2 := by
    have hd : (1 / 2 : ℝ) ≤ (z1 - z4) ^ 2 := by nlinarith only [hz4_le, hz1_ge]
    have := term_lb_r (by linarith : (1 / 2 : ℝ) ≤ z1) (by norm_num) hz_nn.2.2.2.2 hd (by norm_num)
    linarith
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-- Ball 10 (the unique nontrivial factorization): `(1, 1, 0) * (1, 0, 1)`. -/
private theorem local_110_101 {u v b c : ℝ}
    (hu : |u| ≤ 1 / 8) (hv : |v| ≤ 1 / 8)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) :
    (1 / 8 : ℝ) * defect ![1, 1 - u, b] * defect ![1, c, 1 - v] ≤
      defect (conv ![1, 1 - u, b] ![1, c, 1 - v]) := by
  have hu_lo : -(1 / 8) ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 / 8 := (abs_le.mp hu).2
  have hv_lo : -(1 / 8) ≤ v := (abs_le.mp hv).1
  have hv_hi : v ≤ 1 / 8 := (abs_le.mp hv).2
  have hfx := defect_three_near110_le hu hb0 hb1
  have hfy : defect ![1, c, 1 - v] ≤ 2 * v ^ 2 + 3 * c := by
    have hperm : defect ![1, c, 1 - v] = defect ![1, 1 - v, c] := by simp only [defect_three]; ring
    rw [hperm]; exact defect_three_near110_le hv hc0 hc1
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, 1 - u, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, c, 1 - v] i by intro i; fin_cases i <;> simp <;> linarith)
  have hu2_le : u ^ 2 ≤ 1 / 64 := by nlinarith only [hu_lo, hu_hi]
  have hv2_le : v ^ 2 ≤ 1 / 64 := by nlinarith only [hv_lo, hv_hi]
  have hcu_le : 6 * c * u ^ 2 ≤ 3 / 8 * (c ^ 2 + u ^ 2) := by
    have habs_u : u ^ 2 ≤ (1 / 8) * |u| := by
      have := mul_le_mul_of_nonneg_right hu (abs_nonneg u)
      simpa [sq_abs, sq] using this
    have h1 : 6 * c * u ^ 2 ≤ 3 / 4 * (c * |u|) := by nlinarith only [hc0, habs_u]
    have h2 : 2 * (c * |u|) ≤ c ^ 2 + u ^ 2 := by
      have : 0 ≤ (c - |u|) ^ 2 := sq_nonneg _
      nlinarith only [this, sq_abs u]
    linarith
  have hub : defect ![1, 1 - u, b] * defect ![1, c, 1 - v] ≤
      (3 / 2) * b + (1 / 2) * (c ^ 2 + u ^ 2 + v ^ 2) := by
    have hprod := mul_le_mul hfx hfy hfy_nn (by positivity)
    have h1 : 4 * u ^ 2 * v ^ 2 ≤ 1 / 16 * u ^ 2 := by nlinarith only [hv2_le, sq_nonneg u]
    have h2 : 3 * b * (2 * v ^ 2 + 3 * c) ≤ 3 / 2 * b := by
      have : 2 * v ^ 2 + 3 * c ≤ 1 / 2 := by nlinarith only [hv2_le, hc1]
      nlinarith only [hb0, this]
    have hexp : (2 * u ^ 2 + 3 * b) * (2 * v ^ 2 + 3 * c) =
        4 * u ^ 2 * v ^ 2 + 6 * c * u ^ 2 + 3 * b * (2 * v ^ 2 + 3 * c) := by ring
    linarith [hprod, hexp, h1, h2, hcu_le, sq_nonneg c, sq_nonneg u, sq_nonneg v]
  rw [conv_three, defect_five]
  simp only [one_mul, mul_one]
  set z0 : ℝ := 1
  set z1 := c + (1 - u)
  set z2 := 1 - v + (1 - u) * c + b
  set z3 := (1 - u) * (1 - v) + b * c
  set z4 := b * (1 - v)
  have hz_ge : 1 / 2 ≤ z1 ∧ 1 / 2 ≤ z2 ∧ 1 / 2 ≤ z3 := by
    refine ⟨by dsimp only [z1]; linarith,
      by dsimp only [z2]; nlinarith only [hb0, hc0, hu_hi, hv_hi],
      by dsimp only [z3]; nlinarith only [hb0, hc0, hu_hi, hv_hi]⟩
  have hz4_nn : 0 ≤ z4 := by dsimp only [z4]; nlinarith only [hb0, hv_hi]
  have ht := defect_five_nonneg_terms (by norm_num : (0 : ℝ) ≤ 1)
    (by linarith [hz_ge.1]) (by linarith [hz_ge.2.1]) (by linarith [hz_ge.2.2]) hz4_nn
  have hlow_sum : (1 / 2) * (z4 + (z0 - z1) ^ 2 + (z0 - z2) ^ 2 + (z0 - z3) ^ 2) ≤
      z0 * z1 * (z0 - z1) ^ 2 + z0 * z2 * (z0 - z2) ^ 2 +
      z0 * z3 * (z0 - z3) ^ 2 + z0 * z4 * (z0 - z4) ^ 2 := by
    have hz4_le : z4 ≤ 9 / 64 := by dsimp only [z4]; nlinarith only [hb0, hb1, hv_lo]
    have hz4_sq : 1 / 2 ≤ (z0 - z4) ^ 2 := by dsimp only [z0]; nlinarith only [hz4_le]
    have h4 : (1 / 2) * z4 ≤ z0 * z4 * (z0 - z4) ^ 2 := by
      dsimp only [z0]; nlinarith only [hz4_nn, hz4_sq]
    have h1 : (1 / 2) * (z0 - z1) ^ 2 ≤ z0 * z1 * (z0 - z1) ^ 2 := by
      dsimp only [z0]; nlinarith only [hz_ge.1, sq_nonneg (1 - z1)]
    have h2 : (1 / 2) * (z0 - z2) ^ 2 ≤ z0 * z2 * (z0 - z2) ^ 2 := by
      dsimp only [z0]; nlinarith only [hz_ge.2.1, sq_nonneg (1 - z2)]
    have h3 : (1 / 2) * (z0 - z3) ^ 2 ≤ z0 * z3 * (z0 - z3) ^ 2 := by
      dsimp only [z0]; nlinarith only [hz_ge.2.2, sq_nonneg (1 - z3)]
    linarith
  have hsq_lb : (1 / 2) * b + (1 / 8) * (c ^ 2 + u ^ 2 + v ^ 2) ≤
      z4 + (z0 - z1) ^ 2 + (z0 - z2) ^ 2 + (z0 - z3) ^ 2 := by
    have hsq_shift : ∀ A B : ℝ, (1 / 2) * A ^ 2 - B ^ 2 ≤ (A + B) ^ 2 := fun A B => by
      nlinarith only [sq_nonneg (A + 2 * B)]
    have hd1 : (z0 - z1) ^ 2 = (c - u) ^ 2 := by dsimp only [z0, z1]; ring
    have hd2 : (1 / 2) * (c - v) ^ 2 - (b - c * u) ^ 2 ≤ (z0 - z2) ^ 2 := by
      have : z0 - z2 = -((c - v) + (b - c * u)) := by dsimp only [z0, z2]; ring
      rw [this, neg_sq]; exact hsq_shift (c - v) (b - c * u)
    have hd3 : (1 / 2) * (u + v) ^ 2 - (u * v + b * c) ^ 2 ≤ (z0 - z3) ^ 2 := by
      have : z0 - z3 = (u + v) - (u * v + b * c) := by dsimp only [z0, z3]; ring
      rw [this, show (u + v) - (u * v + b * c) = (u + v) + (-(u * v + b * c)) by ring]
      simpa only [neg_sq] using hsq_shift (u + v) (-(u * v + b * c))
    have hlin_ind : (1 / 2) * (c ^ 2 + u ^ 2 + v ^ 2) ≤ (c - u) ^ 2 + (c - v) ^ 2 + (u + v) ^ 2 := by
      have hsos' : (c - u) ^ 2 + (c - v) ^ 2 + (u + v) ^ 2 - (1 / 2) * (c ^ 2 + u ^ 2 + v ^ 2) =
          (3 / 2) * (c - 2 * (u + v) / 3) ^ 2 + (7 / 12) * (u + v) ^ 2 + (1 / 4) * (u - v) ^ 2 := by
        ring
      have h1 : 0 ≤ (3 / 2) * (c - 2 * (u + v) / 3) ^ 2 := by positivity
      have h2 : 0 ≤ (7 / 12) * (u + v) ^ 2 := by positivity
      have h3 : 0 ≤ (1 / 4) * (u - v) ^ 2 := by positivity
      linarith
    have herr1 : (b - c * u) ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 * u ^ 2 := by
      nlinarith only [sq_nonneg (b + c * u)]
    have herr2 : (u * v + b * c) ^ 2 ≤ 2 * u ^ 2 * v ^ 2 + 2 * b ^ 2 * c ^ 2 := by
      nlinarith only [sq_nonneg (u * v - b * c)]
    have hb2 : b ^ 2 ≤ (1 / 8) * b := by nlinarith only [hb0, hb1]
    have hbc2 : b ^ 2 * c ^ 2 ≤ (1 / 512) * b := by
      have : c ^ 2 ≤ 1 / 64 := by nlinarith only [hc0, hc1]
      nlinarith only [hb2, this, hb0]
    have hcu2 : 2 * c ^ 2 * u ^ 2 ≤ (1 / 32) * c ^ 2 := by nlinarith only [hu2_le, sq_nonneg c]
    have huv2 : 2 * u ^ 2 * v ^ 2 ≤ (1 / 32) * u ^ 2 := by nlinarith only [hv2_le, sq_nonneg u]
    have hz4_ge : (7 / 8) * b ≤ z4 := by dsimp only [z4]; nlinarith only [hb0, hv_hi]
    linarith [hd1, hd2, hd3, hlin_ind, herr1, herr2, hb2, hbc2, hcu2, huv2, hz4_ge,
      hb0, sq_nonneg (c - u), sq_nonneg c, sq_nonneg u, sq_nonneg v]
  have h12 : 0 ≤ z1 * z2 * (z1 - z2) ^ 2 := mul_nonneg (mul_nonneg (by linarith [hz_ge.1]) (by linarith [hz_ge.2.1])) (sq_nonneg _)
  have h13 : 0 ≤ z1 * z3 * (z1 - z3) ^ 2 := mul_nonneg (mul_nonneg (by linarith [hz_ge.1]) (by linarith [hz_ge.2.2])) (sq_nonneg _)
  have h14 : 0 ≤ z1 * z4 * (z1 - z4) ^ 2 := mul_nonneg (mul_nonneg (by linarith [hz_ge.1]) hz4_nn) (sq_nonneg _)
  have h23 : 0 ≤ z2 * z3 * (z2 - z3) ^ 2 := mul_nonneg (mul_nonneg (by linarith [hz_ge.2.1]) (by linarith [hz_ge.2.2])) (sq_nonneg _)
  have h24 : 0 ≤ z2 * z4 * (z2 - z4) ^ 2 := mul_nonneg (mul_nonneg (by linarith [hz_ge.2.1]) hz4_nn) (sq_nonneg _)
  have h34 : 0 ≤ z3 * z4 * (z3 - z4) ^ 2 := mul_nonneg (mul_nonneg (by linarith [hz_ge.2.2]) hz4_nn) (sq_nonneg _)
  have hlow_sum' : (1 / 2) * (z4 + (1 - z1) ^ 2 + (1 - z2) ^ 2 + (1 - z3) ^ 2) ≤
      z1 * (1 - z1) ^ 2 + z2 * (1 - z2) ^ 2 + z3 * (1 - z3) ^ 2 + z4 * (1 - z4) ^ 2 := by
    simpa only [z0, one_mul] using hlow_sum
  have hsq_lb' : (1 / 2) * b + (1 / 8) * (c ^ 2 + u ^ 2 + v ^ 2) ≤
      z4 + (1 - z1) ^ 2 + (1 - z2) ^ 2 + (1 - z3) ^ 2 := by
    simpa only [z0] using hsq_lb
  linarith [h12, h13, h14, h23, h24, h34, hlow_sum', hsq_lb', hub, hb0,
    sq_nonneg c, sq_nonneg u, sq_nonneg v]

/-- Ball 11: `(1, 0, 0) * (0, 0, 1)`. -/
private theorem local_100_001 {a b c d : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 8) :
    (1 / 8 : ℝ) * defect ![1, a, b] * defect ![c, d, 1] ≤
      defect (conv ![1, a, b] ![c, d, 1]) := by
  have hfx := defect_three_small_le ha0 ha1 hb0 hb1
  have hfy : defect ![c, d, 1] ≤ c + d := by
    have : defect ![c, d, 1] = defect ![1, c, d] := by simp only [defect_three]; ring
    rw [this]; exact defect_three_small_le hc0 hc1 hd0 hd1
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, a, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![c, d, 1] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![1, a, b] * defect ![c, d, 1] ≤ (a + b + c + d) / 4 := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn, ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1]
  rw [conv_three, defect_five]
  simp only [one_mul, mul_one]
  set z0 := c
  set z1 := d + a * c
  set z2 := 1 + a * d + b * c
  set z3 := a + b * d
  set z4 := b
  have hz_nn : 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧ 0 ≤ z4 := by
    refine ⟨hc0, by nlinarith only [ha0, hc0, hd0], by nlinarith only [ha0, hb0, hc0, hd0],
      by nlinarith only [ha0, hb0, hd0], hb0⟩
  have ht := defect_five_nonneg_terms hz_nn.1 hz_nn.2.1 hz_nn.2.2.1 hz_nn.2.2.2.1 hz_nn.2.2.2.2
  have hz2_ge : 1 ≤ z2 := by dsimp only [z2]; nlinarith only [ha0, hb0, hc0, hd0]
  have h1 : c / 4 ≤ z0 * z2 * (z0 - z2) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (z0 - z2) ^ 2 := by nlinarith only [hc1, hz2_ge]
    have := term_lb_l hc0 hz2_ge (by norm_num) hd (by norm_num)
    linarith
  have h2 : d / 4 ≤ z1 * z2 * (z1 - z2) ^ 2 := by
    have hz1_le : z1 ≤ 1 / 2 := by dsimp only [z1]; nlinarith only [ha0, ha1, hc0, hc1, hd0, hd1]
    have hz1_ge : d ≤ z1 := by dsimp only [z1]; nlinarith only [ha0, hc0]
    have hd : (1 / 4 : ℝ) ≤ (z1 - z2) ^ 2 := by nlinarith only [hz1_le, hz2_ge]
    have := term_lb_l hz_nn.2.1 hz2_ge (by norm_num) hd (by norm_num)
    linarith
  have h3 : a / 4 ≤ z2 * z3 * (z2 - z3) ^ 2 := by
    have hz3_le : z3 ≤ 1 / 2 := by dsimp only [z3]; nlinarith only [ha0, ha1, hb0, hb1, hd0, hd1]
    have hz3_ge : a ≤ z3 := by dsimp only [z3]; nlinarith only [hb0, hd0]
    have hd : (1 / 4 : ℝ) ≤ (z2 - z3) ^ 2 := by nlinarith only [hz3_le, hz2_ge]
    have := term_lb_r hz2_ge (by norm_num) hz_nn.2.2.2.1 hd (by norm_num)
    linarith
  have h4 : b / 4 ≤ z2 * z4 * (z2 - z4) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (z2 - z4) ^ 2 := by nlinarith only [hb1, hz2_ge]
    have := term_lb_r hz2_ge (by norm_num) hb0 hd (by norm_num)
    linarith
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-- Ball 12: `(1, 0, 0) * (0, 1, 1)`. -/
private theorem local_100_011 {a b c u : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 8) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (hu : |u| ≤ 1 / 8) :
    (1 / 8 : ℝ) * defect ![1, a, b] * defect ![c, 1 - u, 1] ≤
      defect (conv ![1, a, b] ![c, 1 - u, 1]) := by
  have hu_lo : -(1 / 8) ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 / 8 := (abs_le.mp hu).2
  have hfx := defect_three_small_le ha0 ha1 hb0 hb1
  have hfy : defect ![c, 1 - u, 1] ≤ 1 := by
    have hperm : defect ![c, 1 - u, 1] = defect ![1, 1 - u, c] := by simp only [defect_three]; ring
    rw [hperm]; have := defect_three_near110_le hu hc0 hc1
    nlinarith only [this, hu_lo, hu_hi, hc0, hc1]
  have hfx_nn := defect_nonneg (show ∀ i, 0 ≤ ![1, a, b] i by intro i; fin_cases i <;> simp <;> linarith)
  have hfy_nn := defect_nonneg (show ∀ i, 0 ≤ ![c, 1 - u, 1] i by intro i; fin_cases i <;> simp <;> linarith)
  have hlhs : (1 / 8 : ℝ) * defect ![1, a, b] * defect ![c, 1 - u, 1] ≤ (a + b) / 8 := by
    nlinarith only [hfx, hfy, hfx_nn, hfy_nn]
  rw [conv_three, defect_five]
  simp only [one_mul, mul_one]
  set z0 := c
  set z1 := 1 - u + a * c
  set z2 := 1 + a * (1 - u) + b * c
  set z3 := a + b * (1 - u)
  set z4 := b
  have hz_nn : 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧ 0 ≤ z4 := by
    refine ⟨hc0, by nlinarith only [ha0, hc0, hu_hi],
      by nlinarith only [ha0, hb0, hc0, hu_hi],
      by nlinarith only [ha0, hb0, hu_hi], hb0⟩
  have ht := defect_five_nonneg_terms hz_nn.1 hz_nn.2.1 hz_nn.2.2.1 hz_nn.2.2.2.1 hz_nn.2.2.2.2
  have hz2_ge : 1 ≤ z2 := by dsimp only [z2]; nlinarith only [ha0, hb0, hc0, hu_hi]
  have hz3_ge : (a + b) / 2 ≤ z3 := by dsimp only [z3]; nlinarith only [ha0, hb0, hu_hi]
  have hz3_le : z3 ≤ 1 / 2 := by dsimp only [z3]; nlinarith only [ha0, ha1, hb0, hb1, hu_lo]
  have h1 : (a + b) / 8 ≤ z2 * z3 * (z2 - z3) ^ 2 := by
    have hd : (1 / 4 : ℝ) ≤ (z2 - z3) ^ 2 := by nlinarith only [hz2_ge, hz3_le]
    have := term_lb_r hz2_ge (by norm_num) hz_nn.2.2.2.1 hd (by norm_num)
    linarith
  linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
            ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]

/-! ### Main Theorem C: Compactness + 20 Binary Zero-Pair Balls -/

/-- Open `ℓ^∞` ball of radius `1/16` around `e : Fin 3 → ℝ`. -/
private def openBall16 (e : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {v | ∀ i : Fin 3, |v i - e i| < 1 / 16}

private theorem isOpen_openBall16 (e : Fin 3 → ℝ) : IsOpen (openBall16 e) := by
  have heq : openBall16 e = ⋂ i : Fin 3, {v : Fin 3 → ℝ | |v i - e i| < 1 / 16} := by
    ext v; simp [openBall16]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).sub continuous_const |>.abs) continuous_const

/-- Helper: symmetry transfer for `ball_pair_ineq`. -/
private theorem ineq_swap {x y : Fin 3 → ℝ} {c : ℝ}
    (h : c * defect y * defect x ≤ defect (conv y x)) :
    c * defect x * defect y ≤ defect (conv x y) := by
  rw [conv_comm x y]; linarith

private theorem ineq_rev {x y : Fin 3 → ℝ} {c : ℝ}
    (h : c * defect (fun i => x i.rev) * defect (fun j => y j.rev) ≤
      defect (conv (fun i => x i.rev) (fun j => y j.rev))) :
    c * defect x * defect y ≤ defect (conv x y) := by
  rw [defect_rev, defect_rev, conv_three_rev_left, defect_rev] at h
  exact h

/-- Helper: scaling `(x, y)` by `((x i₀)⁻¹, (y j₀)⁻¹)` preserves `c * defect x * defect y ≤ defect (conv x y)`. -/
private theorem ineq_scale {x y : Fin 3 → ℝ} {c s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : c * defect (fun i => s⁻¹ * x i) * defect (fun j => t⁻¹ * y j) ≤
      defect (conv (fun i => s⁻¹ * x i) (fun j => t⁻¹ * y j))) :
    c * defect x * defect y ≤ defect (conv x y) := by
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hconv : conv (fun i => s⁻¹ * x i) (fun j => t⁻¹ * y j) =
      fun k => (s⁻¹ * t⁻¹) * conv x y k := by
    funext k; unfold conv; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [defect_smul, defect_smul, hconv, defect_smul] at h
  have hst : 0 < (s * t) ^ 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hst)
  have hl : (s * t) ^ 4 * (c * (s⁻¹ ^ 4 * defect x) * (t⁻¹ ^ 4 * defect y)) =
      c * defect x * defect y := by field_simp [hs_ne, ht_ne]
  have hr : (s * t) ^ 4 * ((s⁻¹ * t⁻¹) ^ 4 * defect (conv x y)) = defect (conv x y) := by
    field_simp [hs_ne, ht_ne]
  linarith

/-- List of the 7 nonzero binary vectors in `normCube3`. -/
private def binVecs3 : List (Fin 3 → ℝ) :=
  [![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

private theorem isBinary_mem_binVecs3 {v : Fin 3 → ℝ} (hvK : v ∈ normCube3) (hb : isBinary v) :
    v ∈ binVecs3 := by
  have hv_eq : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rcases hb 0 with h0 | h0 <;> rcases hb 1 with h1 | h1 <;> rcases hb 2 with h2 | h2
  · exfalso; rcases hvK.2 with e0 | e1 | e2 <;> linarith
  · rw [hv_eq, h0, h1, h2]; simp [binVecs3]
  · rw [hv_eq, h0, h1, h2]; simp [binVecs3]
  · rw [hv_eq, h0, h1, h2]; simp [binVecs3]
  · rw [hv_eq, h0, h1, h2]; simp [binVecs3]
  · rw [hv_eq, h0, h1, h2]; simp [binVecs3]
  · rw [hv_eq, h0, h1, h2]; simp [binVecs3]
  · rw [hv_eq, h0, h1, h2]; simp [binVecs3]

open scoped Classical in
/-- Open union of products of `1/16`-balls covering all ordered binary zero-pairs. -/
private noncomputable def badOpenSet : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  ⋃ (e1 ∈ binVecs3) (e2 ∈ binVecs3),
    if defect (conv e1 e2) = 0 then openBall16 e1 ×ˢ openBall16 e2 else ∅

open scoped Classical in
private theorem isOpen_badOpenSet : IsOpen badOpenSet := by
  unfold badOpenSet
  refine isOpen_iUnion fun e1 => isOpen_iUnion fun _ => isOpen_iUnion fun e2 => isOpen_iUnion fun _ => ?_
  split_ifs
  · exact (isOpen_openBall16 e1).prod (isOpen_openBall16 e2)
  · exact isOpen_empty

private theorem isCompact_normCube3 : IsCompact normCube3 := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have hclosed_box : IsClosed {v : Fin 3 → ℝ | ∀ i, 0 ≤ v i ∧ v i ≤ 1} := by
      have : {v : Fin 3 → ℝ | ∀ i, 0 ≤ v i ∧ v i ≤ 1} =
          ⋂ i : Fin 3, ({v | 0 ≤ v i} ∩ {v | v i ≤ 1}) := by
        ext v; simp
      rw [this]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)
    have hclosed_max : IsClosed {v : Fin 3 → ℝ | v 0 = 1 ∨ v 1 = 1 ∨ v 2 = 1} :=
      (isClosed_eq (continuous_apply 0) continuous_const).union
        ((isClosed_eq (continuous_apply 1) continuous_const).union
          (isClosed_eq (continuous_apply 2) continuous_const))
    exact hclosed_box.inter hclosed_max
  · intro v hv i _; exact hv.1 i

/-- Helper: verify the `(1/8)` bound on any single ball pair `openBall16 e1 ×ˢ openBall16 e2`. -/
private theorem bound_on_zero_ball {e1 e2 x y : Fin 3 → ℝ}
    (hxK : x ∈ normCube3) (hyK : y ∈ normCube3)
    (he1 : e1 ∈ binVecs3) (he2 : e2 ∈ binVecs3)
    (hdz : defect (conv e1 e2) = 0)
    (hbx : x ∈ openBall16 e1) (hby : y ∈ openBall16 e2) :
    (1 / 8 : ℝ) * defect x * defect y ≤ defect (conv x y) := by
  -- Extract bounds from openBall16 e1 / openBall16 e2 for all 7 binary vectors.
  have h100 : ∀ {v : Fin 3 → ℝ}, v ∈ normCube3 → v ∈ openBall16 ![1, 0, 0] →
      ∃ a b, 0 ≤ a ∧ a ≤ 1 / 8 ∧ 0 ≤ b ∧ b ≤ 1 / 8 ∧
        defect v = (v 0) ^ 4 * defect ![1, a, b] ∧
        (fun i => (v 0)⁻¹ * v i) = ![1, a, b] ∧ 0 < v 0 := by
    intro v hvK hbv
    have h0 : 15 / 16 < v 0 := by have := abs_lt.mp (hbv 0); norm_num at this; linarith
    have h1 := ball_ratio_le (hvK.1 1).1 (by have := abs_lt.mp (hbv 1); norm_num at this; linarith) h0
    have h2 := ball_ratio_le (hvK.1 2).1 (by have := abs_lt.mp (hbv 2); norm_num at this; linarith) h0
    have hsc : (fun i => (v 0)⁻¹ * v i) = ![1, v 1 / v 0, v 2 / v 0] := by
      funext i; fin_cases i <;> simp [div_eq_inv_mul, ne_of_gt (by linarith : 0 < v 0)]
    refine ⟨v 1 / v 0, v 2 / v 0, h1.1, h1.2, h2.1, h2.2, ?_, hsc, by linarith⟩
    have hv_eq : v = fun i => v 0 * ![1, v 1 / v 0, v 2 / v 0] i := by
      funext i; fin_cases i <;> simp <;> field_simp [ne_of_gt (by linarith : 0 < v 0)]
    nth_rw 1 [hv_eq]; rw [defect_smul]
  have h010 : ∀ {v : Fin 3 → ℝ}, v ∈ normCube3 → v ∈ openBall16 ![0, 1, 0] →
      ∃ a b, 0 ≤ a ∧ a ≤ 1 / 8 ∧ 0 ≤ b ∧ b ≤ 1 / 8 ∧
        (fun i => (v 1)⁻¹ * v i) = ![a, 1, b] ∧ 0 < v 1 := by
    intro v hvK hbv
    have h1 : 15 / 16 < v 1 := by have := abs_lt.mp (hbv 1); norm_num at this; linarith
    have h0 := ball_ratio_le (hvK.1 0).1 (by have := abs_lt.mp (hbv 0); norm_num at this; linarith) h1
    have h2 := ball_ratio_le (hvK.1 2).1 (by have := abs_lt.mp (hbv 2); norm_num at this; linarith) h1
    refine ⟨v 0 / v 1, v 2 / v 1, h0.1, h0.2, h2.1, h2.2, ?_, by linarith⟩
    funext i; fin_cases i <;> simp [div_eq_inv_mul, ne_of_gt (by linarith : 0 < v 1)]
  have h001 : ∀ {v : Fin 3 → ℝ}, v ∈ normCube3 → v ∈ openBall16 ![0, 0, 1] →
      ∃ a b, 0 ≤ a ∧ a ≤ 1 / 8 ∧ 0 ≤ b ∧ b ≤ 1 / 8 ∧
        (fun i => (v 2)⁻¹ * v i) = ![a, b, 1] ∧ 0 < v 2 := by
    intro v hvK hbv
    have h2 : 15 / 16 < v 2 := by have := abs_lt.mp (hbv 2); norm_num at this; linarith
    have h0 := ball_ratio_le (hvK.1 0).1 (by have := abs_lt.mp (hbv 0); norm_num at this; linarith) h2
    have h1 := ball_ratio_le (hvK.1 1).1 (by have := abs_lt.mp (hbv 1); norm_num at this; linarith) h2
    refine ⟨v 0 / v 2, v 1 / v 2, h0.1, h0.2, h1.1, h1.2, ?_, by linarith⟩
    funext i; fin_cases i <;> simp [div_eq_inv_mul, ne_of_gt (by linarith : 0 < v 2)]
  have h110 : ∀ {v : Fin 3 → ℝ}, v ∈ normCube3 → v ∈ openBall16 ![1, 1, 0] →
      ∃ u b, |u| ≤ 1 / 8 ∧ 0 ≤ b ∧ b ≤ 1 / 8 ∧
        (fun i => (v 0)⁻¹ * v i) = ![1, 1 - u, b] ∧ 0 < v 0 := by
    intro v hvK hbv
    have h0 : 15 / 16 < v 0 := by have := abs_lt.mp (hbv 0); norm_num at this; linarith
    have h1 := ball_one_ratio_abs (hbv 1) (hvK.1 1).2 (hbv 0) (hvK.1 0).2
    have h2 := ball_ratio_le (hvK.1 2).1 (by have := abs_lt.mp (hbv 2); norm_num at this; linarith) h0
    refine ⟨1 - v 1 / v 0, v 2 / v 0, h1, h2.1, h2.2, ?_, by linarith⟩
    funext i; fin_cases i <;> simp [div_eq_inv_mul, ne_of_gt (by linarith : 0 < v 0)]
  have h101 : ∀ {v : Fin 3 → ℝ}, v ∈ normCube3 → v ∈ openBall16 ![1, 0, 1] →
      ∃ c w, |w| ≤ 1 / 8 ∧ 0 ≤ c ∧ c ≤ 1 / 8 ∧
        (fun i => (v 0)⁻¹ * v i) = ![1, c, 1 - w] ∧ 0 < v 0 := by
    intro v hvK hbv
    have h0 : 15 / 16 < v 0 := by have := abs_lt.mp (hbv 0); norm_num at this; linarith
    have h1 := ball_ratio_le (hvK.1 1).1 (by have := abs_lt.mp (hbv 1); norm_num at this; linarith) h0
    have h2 := ball_one_ratio_abs (hbv 2) (hvK.1 2).2 (hbv 0) (hvK.1 0).2
    refine ⟨v 1 / v 0, 1 - v 2 / v 0, h2, h1.1, h1.2, ?_, by linarith⟩
    funext i; fin_cases i <;> simp [div_eq_inv_mul, ne_of_gt (by linarith : 0 < v 0)]
  have h011 : ∀ {v : Fin 3 → ℝ}, v ∈ normCube3 → v ∈ openBall16 ![0, 1, 1] →
      ∃ c u, |u| ≤ 1 / 8 ∧ 0 ≤ c ∧ c ≤ 1 / 8 ∧
        (fun i => (v 2)⁻¹ * v i) = ![c, 1 - u, 1] ∧ 0 < v 2 := by
    intro v hvK hbv
    have h2 : 15 / 16 < v 2 := by have := abs_lt.mp (hbv 2); norm_num at this; linarith
    have h0 := ball_ratio_le (hvK.1 0).1 (by have := abs_lt.mp (hbv 0); norm_num at this; linarith) h2
    have h1 := ball_one_ratio_abs (hbv 1) (hvK.1 1).2 (hbv 2) (hvK.1 2).2
    refine ⟨v 0 / v 2, 1 - v 1 / v 2, h1, h0.1, h0.2, ?_, by linarith⟩
    funext i; fin_cases i <;> simp [div_eq_inv_mul, ne_of_gt (by linarith : 0 < v 2)]
  have h111 : ∀ {v : Fin 3 → ℝ}, v ∈ normCube3 → v ∈ openBall16 ![1, 1, 1] →
      15 / 16 ≤ v 0 ∧ v 0 ≤ 1 ∧ 15 / 16 ≤ v 1 ∧ v 1 ≤ 1 ∧ 15 / 16 ≤ v 2 ∧ v 2 ≤ 1 := by
    intro v hvK hbv
    refine ⟨by have := abs_lt.mp (hbv 0); norm_num at this; linarith, (hvK.1 0).2,
      by have := abs_lt.mp (hbv 1); norm_num at this; linarith, (hvK.1 1).2,
      by have := abs_lt.mp (hbv 2); norm_num at this; linarith, (hvK.1 2).2⟩
  have hrev_ball : ∀ {v e : Fin 3 → ℝ}, v ∈ openBall16 e →
      (fun i => v i.rev) ∈ openBall16 (fun i => e i.rev) := fun hb i => hb i.rev
  have hrev_K : ∀ {v : Fin 3 → ℝ}, v ∈ normCube3 → (fun i => v i.rev) ∈ normCube3 := by
    intro v hv; refine ⟨fun i => hv.1 i.rev, ?_⟩
    rcases hv.2 with e0 | e1 | e2
    · exact Or.inr (Or.inr e0)
    · exact Or.inr (Or.inl e1)
    · exact Or.inl e2
  have hrev100 : (fun i : Fin 3 => (![0, 0, 1] : Fin 3 → ℝ) i.rev) = ![1, 0, 0] := by
    funext i; fin_cases i <;> rfl
  have hrev010 : (fun i : Fin 3 => (![0, 1, 0] : Fin 3 → ℝ) i.rev) = ![0, 1, 0] := by
    funext i; fin_cases i <;> rfl
  have hrev001 : (fun i : Fin 3 => (![1, 0, 0] : Fin 3 → ℝ) i.rev) = ![0, 0, 1] := by
    funext i; fin_cases i <;> rfl
  have hrev011 : (fun i : Fin 3 => (![0, 1, 1] : Fin 3 → ℝ) i.rev) = ![1, 1, 0] := by
    funext i; fin_cases i <;> rfl
  have hrev110 : (fun i : Fin 3 => (![1, 1, 0] : Fin 3 → ℝ) i.rev) = ![0, 1, 1] := by
    funext i; fin_cases i <;> rfl
  have hrev101 : (fun i : Fin 3 => (![1, 0, 1] : Fin 3 → ℝ) i.rev) = ![1, 0, 1] := by
    funext i; fin_cases i <;> rfl
  have hrev111 : (fun i : Fin 3 => (![1, 1, 1] : Fin 3 → ℝ) i.rev) = ![1, 1, 1] := by
    funext i; fin_cases i <;> rfl
  have h111_eq : ∀ {v : Fin 3 → ℝ}, v = ![v 0, v 1, v 2] := by intro v; funext i; fin_cases i <;> rfl
  -- Exhaust the 7 × 7 = 49 cases; the 15 nonzero ones close by norm_num!
  simp only [binVecs3, List.mem_cons, List.not_mem_nil, or_false] at he1 he2
  rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- (100, *)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hxK hbx
    obtain ⟨c, d, hc0, hc1, hd0, hd1, _, hsc2, hp2⟩ := h100 hyK hby
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_100 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hxK hbx
    obtain ⟨c, d, hc0, hc1, hd0, hd1, hsc2, hp2⟩ := h010 hyK hby
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_010 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hxK hbx
    obtain ⟨c, d, hc0, hc1, hd0, hd1, hsc2, hp2⟩ := h001 hyK hby
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_001 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hxK hbx
    obtain ⟨u, c, hu, hc0, hc1, hsc2, hp2⟩ := h110 hyK hby
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_110 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hxK hbx
    obtain ⟨c, v, hv, hc0, hc1, hsc2, hp2⟩ := h101 hyK hby
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_101 ha0 ha1 hb0 hb1 hc0 hc1 hv)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hxK hbx
    obtain ⟨c, u, hu, hc0, hc1, hsc2, hp2⟩ := h011 hyK hby
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_011 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hxK hbx
    have hyb := h111 hyK hby
    exact ineq_scale hp1 one_pos (by
      rw [hsc1, show (fun j : Fin 3 => (1 : ℝ)⁻¹ * y j) = ![y 0, y 1, y 2] by funext j; fin_cases j <;> simp]
      exact local_100_111 ha0 ha1 hb0 hb1 hyb.1 hyb.2.1 hyb.2.2.1 hyb.2.2.2.1 hyb.2.2.2.2.1 hyb.2.2.2.2.2)
  -- (010, *)
  · apply ineq_swap
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hyK hby
    obtain ⟨c, d, hc0, hc1, hd0, hd1, hsc2, hp2⟩ := h010 hxK hbx
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_010 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, hsc1, hp1⟩ := h010 hxK hbx
    obtain ⟨c, d, hc0, hc1, hd0, hd1, hsc2, hp2⟩ := h010 hyK hby
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_010_010 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1)
  · apply ineq_swap; apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hyK) (hrev100 ▸ hrev_ball hby)
    obtain ⟨c, d, hc0, hc1, hd0, hd1, hsc2, hp2⟩ := h010 (hrev_K hxK) (hrev010 ▸ hrev_ball hbx)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_010 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, hsc1, hp1⟩ := h010 hxK hbx
    obtain ⟨u, c, hu, hc0, hc1, hsc2, hp2⟩ := h110 hyK hby
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_010_110 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, hsc1, hp1⟩ := h010 hxK hbx
    obtain ⟨c, v, hv, hc0, hc1, hsc2, hp2⟩ := h101 hyK hby
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_010_101 ha0 ha1 hb0 hb1 hc0 hc1 hv)
  · apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, hsc1, hp1⟩ := h010 (hrev_K hxK) (hrev010 ▸ hrev_ball hbx)
    obtain ⟨u, c, hu, hc0, hc1, hsc2, hp2⟩ := h110 (hrev_K hyK) (hrev011 ▸ hrev_ball hby)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_010_110 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · obtain ⟨a, b, ha0, ha1, hb0, hb1, hsc1, hp1⟩ := h010 hxK hbx
    have hyb := h111 hyK hby
    exact ineq_scale hp1 one_pos (by
      rw [hsc1, show (fun j : Fin 3 => (1 : ℝ)⁻¹ * y j) = ![y 0, y 1, y 2] by funext j; fin_cases j <;> simp]
      exact local_010_111 ha0 ha1 hb0 hb1 hyb.1 hyb.2.1 hyb.2.2.1 hyb.2.2.2.1 hyb.2.2.2.2.1 hyb.2.2.2.2.2)
  -- (001, *)
  · apply ineq_swap
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hyK hby
    obtain ⟨c, d, hc0, hc1, hd0, hd1, hsc2, hp2⟩ := h001 hxK hbx
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_001 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1)
  · apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hxK) (hrev100 ▸ hrev_ball hbx)
    obtain ⟨c, d, hc0, hc1, hd0, hd1, hsc2, hp2⟩ := h010 (hrev_K hyK) (hrev010 ▸ hrev_ball hby)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_010 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1)
  · apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hxK) (hrev100 ▸ hrev_ball hbx)
    obtain ⟨c, d, hc0, hc1, hd0, hd1, _, hsc2, hp2⟩ := h100 (hrev_K hyK) (hrev100 ▸ hrev_ball hby)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_100 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1)
  · apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hxK) (hrev100 ▸ hrev_ball hbx)
    obtain ⟨c, u, hu, hc0, hc1, hsc2, hp2⟩ := h011 (hrev_K hyK) (hrev110 ▸ hrev_ball hby)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_011 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hxK) (hrev100 ▸ hrev_ball hbx)
    obtain ⟨c, v, hv, hc0, hc1, hsc2, hp2⟩ := h101 (hrev_K hyK) (hrev101 ▸ hrev_ball hby)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_101 ha0 ha1 hb0 hb1 hc0 hc1 hv)
  · apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hxK) (hrev100 ▸ hrev_ball hbx)
    obtain ⟨u, c, hu, hc0, hc1, hsc2, hp2⟩ := h110 (hrev_K hyK) (hrev011 ▸ hrev_ball hby)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_110 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hxK) (hrev100 ▸ hrev_ball hbx)
    have hyb := h111 (hrev_K hyK) (hrev111 ▸ hrev_ball hby)
    exact ineq_scale hp1 one_pos (by
      rw [hsc1, show (fun j : Fin 3 => (1 : ℝ)⁻¹ * y j.rev) = ![y 2, y 1, y 0] by funext j; fin_cases j <;> simp]
      exact local_100_111 ha0 ha1 hb0 hb1 hyb.1 hyb.2.1 hyb.2.2.1 hyb.2.2.2.1 hyb.2.2.2.2.1 hyb.2.2.2.2.2)
  -- (110, *)
  · apply ineq_swap
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hyK hby
    obtain ⟨u, c, hu, hc0, hc1, hsc2, hp2⟩ := h110 hxK hbx
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_110 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · apply ineq_swap
    obtain ⟨a, b, ha0, ha1, hb0, hb1, hsc1, hp1⟩ := h010 hyK hby
    obtain ⟨u, c, hu, hc0, hc1, hsc2, hp2⟩ := h110 hxK hbx
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_010_110 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · apply ineq_swap; apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hyK) (hrev100 ▸ hrev_ball hby)
    obtain ⟨c, u, hu, hc0, hc1, hsc2, hp2⟩ := h011 (hrev_K hxK) (hrev110 ▸ hrev_ball hbx)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_011 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  · obtain ⟨u, b, hu, hb0, hb1, hsc1, hp1⟩ := h110 hxK hbx
    obtain ⟨c, v, hv, hc0, hc1, hsc2, hp2⟩ := h101 hyK hby
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_110_101 hu hv hb0 hb1 hc0 hc1)
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  -- (101, *)
  · apply ineq_swap
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hyK hby
    obtain ⟨c, v, hv, hc0, hc1, hsc2, hp2⟩ := h101 hxK hbx
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_101 ha0 ha1 hb0 hb1 hc0 hc1 hv)
  · apply ineq_swap
    obtain ⟨a, b, ha0, ha1, hb0, hb1, hsc1, hp1⟩ := h010 hyK hby
    obtain ⟨c, v, hv, hc0, hc1, hsc2, hp2⟩ := h101 hxK hbx
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_010_101 ha0 ha1 hb0 hb1 hc0 hc1 hv)
  · apply ineq_swap; apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hyK) (hrev100 ▸ hrev_ball hby)
    obtain ⟨c, v, hv, hc0, hc1, hsc2, hp2⟩ := h101 (hrev_K hxK) (hrev101 ▸ hrev_ball hbx)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_101 ha0 ha1 hb0 hb1 hc0 hc1 hv)
  · apply ineq_swap
    obtain ⟨u, b, hu, hb0, hb1, hsc1, hp1⟩ := h110 hyK hby
    obtain ⟨c, v, hv, hc0, hc1, hsc2, hp2⟩ := h101 hxK hbx
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_110_101 hu hv hb0 hb1 hc0 hc1)
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  · apply ineq_swap; apply ineq_rev
    obtain ⟨u, b, hu, hb0, hb1, hsc1, hp1⟩ := h110 (hrev_K hyK) (hrev011 ▸ hrev_ball hby)
    obtain ⟨c, v, hv, hc0, hc1, hsc2, hp2⟩ := h101 (hrev_K hxK) (hrev101 ▸ hrev_ball hbx)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_110_101 hu hv hb0 hb1 hc0 hc1)
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  -- (011, *)
  · apply ineq_swap
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hyK hby
    obtain ⟨c, u, hu, hc0, hc1, hsc2, hp2⟩ := h011 hxK hbx
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_011 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · apply ineq_swap; apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, hsc1, hp1⟩ := h010 (hrev_K hyK) (hrev010 ▸ hrev_ball hby)
    obtain ⟨u, c, hu, hc0, hc1, hsc2, hp2⟩ := h110 (hrev_K hxK) (hrev011 ▸ hrev_ball hbx)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_010_110 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · apply ineq_swap; apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hyK) (hrev100 ▸ hrev_ball hby)
    obtain ⟨u, c, hu, hc0, hc1, hsc2, hp2⟩ := h110 (hrev_K hxK) (hrev011 ▸ hrev_ball hbx)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_100_110 ha0 ha1 hb0 hb1 hc0 hc1 hu)
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  · apply ineq_rev
    obtain ⟨u, b, hu, hb0, hb1, hsc1, hp1⟩ := h110 (hrev_K hxK) (hrev011 ▸ hrev_ball hbx)
    obtain ⟨c, v, hv, hc0, hc1, hsc2, hp2⟩ := h101 (hrev_K hyK) (hrev101 ▸ hrev_ball hby)
    exact ineq_scale hp1 hp2 (by rw [hsc1, hsc2]; exact local_110_101 hu hv hb0 hb1 hc0 hc1)
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  -- (111, *)
  · apply ineq_swap
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 hyK hby
    have hxb := h111 hxK hbx
    exact ineq_scale hp1 one_pos (by
      rw [hsc1, show (fun j : Fin 3 => (1 : ℝ)⁻¹ * x j) = ![x 0, x 1, x 2] by funext j; fin_cases j <;> simp]
      exact local_100_111 ha0 ha1 hb0 hb1 hxb.1 hxb.2.1 hxb.2.2.1 hxb.2.2.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2)
  · apply ineq_swap
    obtain ⟨a, b, ha0, ha1, hb0, hb1, hsc1, hp1⟩ := h010 hyK hby
    have hxb := h111 hxK hbx
    exact ineq_scale hp1 one_pos (by
      rw [hsc1, show (fun j : Fin 3 => (1 : ℝ)⁻¹ * x j) = ![x 0, x 1, x 2] by funext j; fin_cases j <;> simp]
      exact local_010_111 ha0 ha1 hb0 hb1 hxb.1 hxb.2.1 hxb.2.2.1 hxb.2.2.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2)
  · apply ineq_swap; apply ineq_rev
    obtain ⟨a, b, ha0, ha1, hb0, hb1, _, hsc1, hp1⟩ := h100 (hrev_K hyK) (hrev100 ▸ hrev_ball hby)
    have hxb := h111 (hrev_K hxK) (hrev111 ▸ hrev_ball hbx)
    exact ineq_scale hp1 one_pos (by
      rw [hsc1, show (fun j : Fin 3 => (1 : ℝ)⁻¹ * x j.rev) = ![x 2, x 1, x 0] by funext j; fin_cases j <;> simp]
      exact local_100_111 ha0 ha1 hb0 hb1 hxb.1 hxb.2.1 hxb.2.2.1 hxb.2.2.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2)
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz
  · exfalso; rw [conv_three, defect_five] at hdz; norm_num at hdz

/-- Continuity of `p ↦ defect (conv p.1 p.2)`. -/
private theorem continuous_defect_conv3 :
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => defect (conv p.1 p.2)) := by
  have heq : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => defect (conv p.1 p.2)) =
      fun p =>
        let z0 := p.1 0 * p.2 0
        let z1 := p.1 0 * p.2 1 + p.1 1 * p.2 0
        let z2 := p.1 0 * p.2 2 + p.1 1 * p.2 1 + p.1 2 * p.2 0
        let z3 := p.1 1 * p.2 2 + p.1 2 * p.2 1
        let z4 := p.1 2 * p.2 2
        (z0 + z1 + z2 + z3 + z4) * (z0 ^ 3 + z1 ^ 3 + z2 ^ 3 + z3 ^ 3 + z4 ^ 3) -
          (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) ^ 2 := by
    funext p
    have h1 : p.1 = ![p.1 0, p.1 1, p.1 2] := by funext i; fin_cases i <;> rfl
    have h2 : p.2 = ![p.2 0, p.2 1, p.2 2] := by funext j; fin_cases j <;> rfl
    nth_rw 1 [h1, h2]
    rw [conv_three]
    unfold defect
    simp [Fin.sum_univ_five]
  rw [heq]
  fun_prop

/-- **Main Theorem C (Existence of `C₂ > 0` for Non-Cyclic `n = 2`, MO 512339):**
There exists `C > 0` such that for all nonnegative `x, y : Fin 3 → ℝ`,
`C * defect x * defect y ≤ defect (conv x y)`. -/
theorem case_n2_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Fin 3 → ℝ,
      (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) →
      C * defect x * defect y ≤ defect (conv x y) := by
  let Comp : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := (normCube3 ×ˢ normCube3) \ badOpenSet
  have hComp : IsCompact Comp :=
    (isCompact_normCube3.prod isCompact_normCube3).diff isOpen_badOpenSet
  have hpos_on_Comp : ∀ p ∈ Comp, 0 < defect (conv p.1 p.2) := by
    intro p hp
    have hnn : 0 ≤ defect (conv p.1 p.2) := defect_nonneg fun k => by
      unfold conv; refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact mul_nonneg (hp.1.1.1 i).1 (hp.1.2.1 j).1
      · rfl
    refine lt_of_le_of_ne hnn fun hz => ?_
    have hz0 : defect (conv p.1 p.2) = 0 := hz.symm
    obtain ⟨hxb, hyb⟩ := unfair_deg2_of_defect_zero hp.1.1 hp.1.2 hz0
    have hxm : p.1 ∈ binVecs3 := isBinary_mem_binVecs3 hp.1.1 hxb
    have hym : p.2 ∈ binVecs3 := isBinary_mem_binVecs3 hp.1.2 hyb
    have hmem : p ∈ badOpenSet := by
      unfold badOpenSet
      refine Set.mem_iUnion₂.mpr ⟨p.1, hxm, Set.mem_iUnion₂.mpr ⟨p.2, hym, ?_⟩⟩
      rw [ite_eq_left hz0]
      exact ⟨fun i => by simp, fun j => by simp⟩
    exact hp.2 hmem
  -- Get positive minimum c₀ on Comp (or c₀ = 1 if Comp is empty).
  have hc0_exists : ∃ c0 : ℝ, 0 < c0 ∧ ∀ p ∈ Comp, c0 ≤ defect (conv p.1 p.2) := by
    by_cases hne : Comp.Nonempty
    · obtain ⟨p0, hp0_mem, hp0_min⟩ :=
        hComp.exists_isMinOn hne continuous_defect_conv3.continuousOn
      exact ⟨defect (conv p0.1 p0.2), hpos_on_Comp p0 hp0_mem, fun p hp => hp0_min hp⟩
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨c0, hc0_pos, hc0_min⟩ := hc0_exists
  refine ⟨min (1 / 8) c0, by positivity, fun x y hx hy => ?_⟩
  set C := min (1 / 8 : ℝ) c0
  have hC_pos : 0 < C := by positivity
  have hC_le18 : C ≤ 1 / 8 := min_le_left _ _
  have hC_lec0 : C ≤ c0 := min_le_right _ _
  have hnorm_bound : ∀ {u v : Fin 3 → ℝ}, u ∈ normCube3 → v ∈ normCube3 →
      C * defect u * defect v ≤ defect (conv u v) := by
    intro u v hu hv
    by_cases hbad : (u, v) ∈ badOpenSet
    · unfold badOpenSet at hbad
      obtain ⟨e1, he1, hbad1⟩ := Set.mem_iUnion₂.mp hbad
      obtain ⟨e2, he2, hbad2⟩ := Set.mem_iUnion₂.mp hbad1
      by_cases hdz : defect (conv e1 e2) = 0
      · rw [ite_eq_left hdz] at hbad2
        have h18 := bound_on_zero_ball hu hv he1 he2 hdz hbad2.1 hbad2.2
        have hprod_nn : 0 ≤ defect u * defect v :=
          mul_nonneg (defect_nonneg fun i => (hu.1 i).1) (defect_nonneg fun j => (hv.1 j).1)
        calc C * defect u * defect v = C * (defect u * defect v) := by ring
          _ ≤ (1 / 8) * (defect u * defect v) := mul_le_mul_of_nonneg_right hC_le18 hprod_nn
          _ = (1 / 8) * defect u * defect v := by ring
          _ ≤ defect (conv u v) := h18
      · rw [ite_eq_right hdz] at hbad2
        exact hbad2.elim
    · have hmin := hc0_min (u, v) ⟨⟨hu, hv⟩, hbad⟩
      have hfu := defect_le_one_of_mem_normCube3 hu
      have hfv := defect_le_one_of_mem_normCube3 hv
      have hfu_nn := defect_nonneg fun i => (hu.1 i).1
      have hfv_nn := defect_nonneg fun j => (hv.1 j).1
      have hprod_le1 : defect u * defect v ≤ 1 := by nlinarith only [hfu, hfv, hfu_nn, hfv_nn]
      calc C * defect u * defect v = C * (defect u * defect v) := by ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hprod_le1 (le_of_lt hC_pos)
        _ = C := mul_one C
        _ ≤ c0 := hC_lec0
        _ ≤ defect (conv u v) := hmin
  -- Rescale arbitrary nonzero x, y ≥ 0 into normCube3!
  set mx := max (x 0) (max (x 1) (x 2))
  set my := max (y 0) (max (y 1) (y 2))
  have hconv_nn : ∀ k, 0 ≤ conv x y k := fun k => by
    unfold conv; refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact mul_nonneg (hx i) (hy j)
    · rfl
  by_cases hmx0 : mx = 0
  · have hx0 : ∀ i, x i = 0 := fun i => by
      fin_cases i
      · exact le_antisymm (hmx0 ▸ le_max_left _ _) (hx 0)
      · exact le_antisymm (hmx0 ▸ (le_max_left _ _).trans (le_max_right _ _)) (hx 1)
      · exact le_antisymm (hmx0 ▸ (le_max_right _ _).trans (le_max_right _ _)) (hx 2)
    have hdx0 : defect x = 0 := by unfold defect; simp [hx0]
    rw [hdx0]; simp; exact defect_nonneg hconv_nn
  by_cases hmy0 : my = 0
  · have hy0 : ∀ j, y j = 0 := fun j => by
      fin_cases j
      · exact le_antisymm (hmy0 ▸ le_max_left _ _) (hy 0)
      · exact le_antisymm (hmy0 ▸ (le_max_left _ _).trans (le_max_right _ _)) (hy 1)
      · exact le_antisymm (hmy0 ▸ (le_max_right _ _).trans (le_max_right _ _)) (hy 2)
    have hdy0 : defect y = 0 := by unfold defect; simp [hy0]
    rw [hdy0]; simp; exact defect_nonneg hconv_nn
  have hmx_pos : 0 < mx := lt_of_le_of_ne ((hx 0).trans (le_max_left _ _)) (Ne.symm hmx0)
  have hmy_pos : 0 < my := lt_of_le_of_ne ((hy 0).trans (le_max_left _ _)) (Ne.symm hmy0)
  have hmem_of_max : ∀ {v : Fin 3 → ℝ} {m : ℝ}, m = max (v 0) (max (v 1) (v 2)) →
      0 < m → (∀ i, 0 ≤ v i) → (fun i => m⁻¹ * v i) ∈ normCube3 := by
    intro v m hm hmp hv
    refine ⟨fun i => ?_, ?_⟩
    · refine ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hmp)) (hv i), ?_⟩
      have hle : v i ≤ m := by
        rw [hm]; fin_cases i
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      dsimp only
      rw [← div_eq_inv_mul, div_le_one hmp]
      exact hle
    · rcases max_choice (v 0) (max (v 1) (v 2)) with h0 | h12
      · left; have : v 0 = m := by linarith
        simp [this, ne_of_gt hmp]
      · rcases max_choice (v 1) (v 2) with h1 | h2
        · right; left; have : v 1 = m := by linarith
          simp [this, ne_of_gt hmp]
        · right; right; have : v 2 = m := by linarith
          simp [this, ne_of_gt hmp]
  exact ineq_scale hmx_pos hmy_pos
    (hnorm_bound (hmem_of_max rfl hmx_pos hx) (hmem_of_max rfl hmy_pos hy))

end ProofGen.MO512339
