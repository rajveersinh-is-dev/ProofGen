import Mathlib

/-!
# Core definitions for MathOverflow Question 512339

For a finite vector `v : Fin m → ℝ`, the uniformity defect (moment functional) is
`F(v) = (∑ v_k) * (∑ v_k^3) - (∑ v_k^2)^2`.

We prove the fundamental Lagrange-type identity:
`F(v) = (1/2) * ∑ i, ∑ j, v_i * v_j * (v_i - v_j)^2`
and the consequent nonnegativity `0 ≤ F(v)` for nonnegative vectors, zero-padding invariance,
homogeneity of degree 4, and the exact characterization `F(v) = 0 ↔ ∀ i j, v_i > 0 → v_j > 0 → v_i = v_j`.
-/

open Finset BigOperators

namespace ProofGen.MO512339

/-- The uniformity defect `F(v) = (∑ v_k)(∑ v_k^3) - (∑ v_k^2)^2`. -/
def defect {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  (∑ k : Fin m, v k) * (∑ k : Fin m, (v k) ^ 3) - (∑ k : Fin m, (v k) ^ 2) ^ 2

/-- Non-cyclic discrete convolution of `x : Fin (n+1) → ℝ` and `y : Fin (m+1) → ℝ`,
producing a vector of length `n + m + 1` matching `P_x(t) * P_y(t) = P_z(t)`. -/
def conv {n m : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin (m + 1) → ℝ) : Fin (n + m + 1) → ℝ :=
  fun k => ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), if i.val + j.val = k.val then x i * y j else 0

/-- Cyclic convolution of a binomial `(1, a)` with `y : Fin m → ℝ` modulo `m`. -/
def binomCyclicConv {m : ℕ} [NeZero m] (a : ℝ) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun k => y k + a * y (k - 1)

/-- Lagrange-type identity: `2 * defect v = ∑ i, ∑ j, v i * v j * (v i - v j)^2`. -/
theorem two_mul_defect {m : ℕ} (v : Fin m → ℝ) :
    2 * defect v = ∑ i : Fin m, ∑ j : Fin m, v i * v j * (v i - v j) ^ 2 := by
  have h1 :
      ∑ i : Fin m, ∑ j : Fin m, v i * v j * (v i - v j) ^ 2
        = ∑ i : Fin m, ∑ j : Fin m, (v i ^ 3 * v j - 2 * (v i ^ 2 * v j ^ 2) + v i * v j ^ 3) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold defect
  ring

/-- `defect v ≥ 0` whenever all entries of `v` are nonnegative. -/
theorem defect_nonneg {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ defect v := by
  have h : 0 ≤ 2 * defect v := by
    rw [two_mul_defect]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (hv i) (hv j)) (sq_nonneg _)
  linarith

/-- Degree-4 homogeneity of `defect`. -/
theorem defect_smul {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    defect (fun i => c * v i) = c ^ 4 * defect v := by
  unfold defect
  have h1 : (∑ k : Fin m, c * v k) = c * ∑ k : Fin m, v k := by rw [Finset.mul_sum]
  have h2 : (∑ k : Fin m, (c * v k) ^ 2) = c ^ 2 * ∑ k : Fin m, (v k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h3 : (∑ k : Fin m, (c * v k) ^ 3) = c ^ 3 * ∑ k : Fin m, (v k) ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2, h3]
  ring

/-- Reversing a vector preserves `defect`. -/
theorem defect_rev {m : ℕ} (v : Fin m → ℝ) :
    defect (fun i => v i.rev) = defect v := by
  unfold defect
  have e1 := Equiv.sum_comp (Equiv.ofBijective Fin.rev (Function.Involutive.bijective Fin.rev_involutive)) v
  have e2 := Equiv.sum_comp (Equiv.ofBijective Fin.rev (Function.Involutive.bijective Fin.rev_involutive)) (fun i => (v i) ^ 2)
  have e3 := Equiv.sum_comp (Equiv.ofBijective Fin.rev (Function.Involutive.bijective Fin.rev_involutive)) (fun i => (v i) ^ 3)
  simp only [Equiv.ofBijective_apply] at e1 e2 e3
  rw [e1, e2, e3]

/-- Shifting/padding a vector by trailing zeros preserves `defect`. -/
theorem defect_padRight {m k : ℕ} (v : Fin m → ℝ) :
    defect (fun i : Fin (m + k) => if h : i.val < m then v ⟨i.val, h⟩ else 0) = defect v := by
  unfold defect
  have sum_pad : ∀ (f : ℝ → ℝ), f 0 = 0 →
      (∑ i : Fin (m + k), f (if h : i.val < m then v ⟨i.val, h⟩ else 0)) =
      ∑ i : Fin m, f (v i) := by
    intro f hf0
    have hsplit := Fin.sum_univ_add (a := m) (b := k)
      (fun i : Fin (m + k) => f (if h : i.val < m then v ⟨i.val, h⟩ else 0))
    rw [hsplit]
    have hleft : (∑ i : Fin m, f (if h : (Fin.castAdd k i).val < m then v ⟨(Fin.castAdd k i).val, h⟩ else 0)) =
        ∑ i : Fin m, f (v i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.isLt]
    have hright : (∑ i : Fin k, f (if h : (Fin.natAdd m i).val < m then v ⟨(Fin.natAdd m i).val, h⟩ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Nat.not_lt.mpr (Nat.le_add_right m i.val), hf0]
    rw [hleft, hright, add_zero]
  dsimp only
  have hs1 := sum_pad (fun x => x) rfl
  have hs2 := sum_pad (fun x => x ^ 2) (by norm_num)
  have hs3 := sum_pad (fun x => x ^ 3) (by norm_num)
  rw [hs1, hs2, hs3]

/-- `defect v = 0` iff all positive entries of `v` are equal (assuming `v ≥ 0`). -/
theorem defect_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) :
    defect v = 0 ↔ ∀ i j : Fin m, 0 < v i → 0 < v j → v i = v j := by
  constructor
  · intro hzero i j hi hj
    have hsum : ∑ a : Fin m, ∑ b : Fin m, v a * v b * (v a - v b) ^ 2 = 0 := by
      rw [← two_mul_defect, hzero, mul_zero]
    have houter : ∀ a ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ ∑ b : Fin m, v a * v b * (v a - v b) ^ 2 := fun a _ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hv a) (hv b)) (sq_nonneg _)
    have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg houter).mp hsum i (Finset.mem_univ i)
    have hinner : ∀ b ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ v i * v b * (v i - v b) ^ 2 := fun b _ =>
      mul_nonneg (mul_nonneg (hv i) (hv b)) (sq_nonneg _)
    have hij_zero := (Finset.sum_eq_zero_iff_of_nonneg hinner).mp hi_zero j (Finset.mem_univ j)
    have hprod_pos : 0 < v i * v j := mul_pos hi hj
    have hsq : (v i - v j) ^ 2 = 0 := (mul_eq_zero.mp hij_zero).resolve_left (ne_of_gt hprod_pos)
    linarith [sq_eq_zero_iff.mp hsq]
  · intro hall
    have hsum : ∑ i : Fin m, ∑ j : Fin m, v i * v j * (v i - v j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rcases eq_or_lt_of_le (hv i) with hi | hi
      · simp [← hi]
      · rcases eq_or_lt_of_le (hv j) with hj | hj
        · simp [← hj]
        · simp [hall i j hi hj]
    linarith [two_mul_defect v, hsum]

/-- Explicit characterization of `defect` for a length-2 vector `(x0, x1)`:
`defect ![x0, x1] = x0 * x1 * (x0 - x1)^2`. -/
theorem defect_two (x0 x1 : ℝ) :
    defect ![x0, x1] = x0 * x1 * (x0 - x1) ^ 2 := by
  unfold defect
  simp [Fin.sum_univ_two]
  ring

/-- Explicit characterization of `defect` for a length-3 vector `(z0, z1, z2)`. -/
theorem defect_three (z0 z1 z2 : ℝ) :
    defect ![z0, z1, z2] =
      z0 * z1 * (z0 - z1) ^ 2 + z0 * z2 * (z0 - z2) ^ 2 + z1 * z2 * (z1 - z2) ^ 2 := by
  unfold defect
  simp [Fin.sum_univ_three]
  ring

/-- Sum of entries of a non-cyclic convolution is the product of sums. -/
theorem sum_conv {n m : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin (m + 1) → ℝ) :
    ∑ k : Fin (n + m + 1), conv x y k = (∑ i : Fin (n + 1), x i) * (∑ j : Fin (m + 1), y j) := by
  unfold conv
  rw [Finset.sum_comm]
  calc ∑ i : Fin (n + 1), ∑ k : Fin (n + m + 1), ∑ j : Fin (m + 1),
          (if i.val + j.val = k.val then x i * y j else 0)
      = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), ∑ k : Fin (n + m + 1),
          (if i.val + j.val = k.val then x i * y j else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), x i * y j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hlt : i.val + j.val < n + m + 1 := by omega
        rw [Finset.sum_eq_single ⟨i.val + j.val, hlt⟩]
        · simp
        · intro k _ hk
          have hne : i.val + j.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
    _ = (∑ i : Fin (n + 1), x i) * (∑ j : Fin (m + 1), y j) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Alternative variational formula for `defect`:
`defect v = (∑ v_k) * ∑ v_k * (v_k - μ)^2` minimized at `μ = (∑ v_k^2) / (∑ v_k)`. -/
theorem defect_le_sum_mul_sq {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) (μ : ℝ) :
    defect v ≤ (∑ k : Fin m, v k) * ∑ k : Fin m, v k * (v k - μ) ^ 2 := by
  have h1 : ∑ k : Fin m, v k * (v k - μ) ^ 2 =
      (∑ k : Fin m, (v k) ^ 3) - 2 * μ * (∑ k : Fin m, (v k) ^ 2) + μ ^ 2 * (∑ k : Fin m, v k) := by
    have : ∀ k : Fin m, v k * (v k - μ) ^ 2 = (v k) ^ 3 - 2 * μ * (v k) ^ 2 + μ ^ 2 * v k :=
      fun k => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1]
  unfold defect
  have hs1 : 0 ≤ ∑ k : Fin m, v k := Finset.sum_nonneg fun k _ => hv k
  nlinarith [sq_nonneg ((∑ k : Fin m, (v k) ^ 2) - μ * ∑ k : Fin m, v k)]

/-- Exact attainment of the variational formula for `defect` when `∑ v_k > 0`. -/
theorem defect_eq_sum_mul_sq {m : ℕ} {v : Fin m → ℝ} (hs : 0 < ∑ k : Fin m, v k) :
    defect v = (∑ k : Fin m, v k) *
      ∑ k : Fin m, v k * (v k - (∑ j : Fin m, (v j) ^ 2) / (∑ j : Fin m, v j)) ^ 2 := by
  set s1 := ∑ k : Fin m, v k
  set s2 := ∑ k : Fin m, (v k) ^ 2
  set s3 := ∑ k : Fin m, (v k) ^ 3
  set μ := s2 / s1
  have h1 : ∑ k : Fin m, v k * (v k - μ) ^ 2 = s3 - 2 * μ * s2 + μ ^ 2 * s1 := by
    have : ∀ k : Fin m, v k * (v k - μ) ^ 2 = (v k) ^ 3 - 2 * μ * (v k) ^ 2 + μ ^ 2 * v k :=
      fun k => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [h1]
  unfold defect
  change s1 * s3 - s2 ^ 2 = s1 * (s3 - 2 * μ * s2 + μ ^ 2 * s1)
  have hsne : s1 ≠ 0 := ne_of_gt hs
  have hμ : μ = s2 / s1 := rfl
  rw [hμ]
  field_simp [hsne]
  ring

end ProofGen.MO512339
