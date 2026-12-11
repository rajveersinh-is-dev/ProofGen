module

public import ProofGen.Erdos479.Phase131bLargeSieve
public import ProofGen.Erdos479.Phase131Parseval
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Erdős Problem 479: Phase 132 — Large sieve with logarithmic loss (Farey/Hilbert route)

**Deviation from the sharp target (read first).** The sharp inequality
`∑_{q≤Q} ∑^*_{χ mod q} |∑_{n≤N} a_n χ(n)|² ≤ C (N + Q²) ∑ |a_n|²`
with an *absolute* constant `C` is **not** proved here. What is proved is

`∑_{q≤Q} ∑^*_{χ mod q} |∑_{n≤N} a_n χ(n)|²
    ≤ 4 · (N + Q²) · Real.log (Q + 2) · ∑_{n≤N} |a_n|²`

i.e. the Phase 131b loss `Q·N` is replaced by a logarithmic loss
`(N + Q²) · log (Q + 2)`. The extra hypothesis-free loss is exactly the
logarithm in the *absolute-value* Hilbert inequality: after duality the
off-diagonal is bounded by `∑_{s≠r} 1/|lam_r - lam_s|` over Farey points
`lam_r = a/q` (`q ≤ Q`, `(a,q)=1`), whose points are `≥ 1/Q²`-spaced on the
circle, so each row sum is `≪ Q² log Q` (bucket counting: at most one point
per side per dyadic shell `[j/Q², (j+1)/Q²)`). Removing the logarithm needs
the *signed* Montgomery–Vaughan Hilbert inequality for the matrix
`1/(lam_r - lam_s)` (norm `O(Q²)`, no log), whose standard proof is via a
contour/Poisson-summation argument absent from Mathlib; the absolute-value
argument used here cannot remove it, since for equally spaced points the
absolute row sum really is `≍ Q² log Q`.

Route taken (route 2 of the phase plan, with absolute values):

1. **Additive large sieve for Farey points, dual form.** For points
   `lam_r ∈ [0,1)` pairwise at circular distance `≥ δ = 1/Q²`,
   `∑_{n≤N} |∑_r b_r e(nlam_r)|² ≤ (N + δ⁻¹ H_{Q²}) ∑_r |b_r|²` by expanding
   the square: the diagonal contributes `N`, the off-diagonal geometric
   sums are `≤ 1/(2·dist)`, and the resulting positive matrix is bounded by
   Schur's test (AM–GM) with the bucket-counted row bound
   `∑_{s≠r} 1/(2 dist(lam_r,lam_s)) ≤ δ⁻¹ H_{Q²}`.
2. **Duality** (finite Cauchy–Schwarz) turns the dual additive bound into
   the direct additive bound
   `∑_r |∑_n a_n e(nlam_r)|² ≤ (N + Q² H_{Q²}) ∑_n |a_n|²`.
3. **Gauss-sum transfer.** For primitive `χ mod q`,
   `∑_n a_n χ(n) = τ(χ)/q · ∑_u χ⁻¹(-u) Â(u)` (Fourier inversion on
   `ZMod q`, `DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum`),
   `|τ(χ)|² = q`, and fixed-modulus Parseval over *all* characters bounds
   `∑^*_χ |∑_n a_n χ(n)|² ≤ ∑_{u unit} |Â(u)|²`. Summing over `q ≤ Q` gives
   the additive Farey sum of step 2.

Route 1 (Möbius expansion with `Σ_{q'≤Q/d} μ(q')`) was assessed and not
used: with the trivial bound `|Σ μ| ≤ Q/d` it returns the Phase 131b
`QN` loss, and improving it needs quantitative cancellation in summatory
Möbius (a rate in `M(x) = o(x)`), which Mathlib's PNT (no error term)
does not supply — see the module docstring of Phase 131b for the same
obstruction from the per-modulus side.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- `exp(2πiθ)` for real `θ`. -/
noncomputable def exp2pi (θ : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * θ) * Complex.I)

theorem norm_exp2pi (θ : ℝ) : ‖exp2pi θ‖ = 1 := by
  rw [exp2pi, Complex.norm_exp_ofReal_mul_I]

theorem exp2pi_add (θ φ : ℝ) : exp2pi (θ + φ) = exp2pi θ * exp2pi φ := by
  rw [exp2pi, exp2pi, exp2pi, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem exp2pi_period_int (θ : ℝ) (k : ℤ) : exp2pi (θ + k) = exp2pi θ := by
  rw [exp2pi_add]
  have hk : exp2pi (k : ℝ) = 1 := by
    rw [exp2pi]
    have h := Complex.exp_int_mul_two_pi_mul_I k
    convert h using 2
    push_cast
    ring
  rw [hk, mul_one]

theorem exp2pi_nat_mul (θ : ℝ) (n : ℕ) : exp2pi ((n : ℝ) * θ) = (exp2pi θ) ^ n := by
  rw [exp2pi, exp2pi, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem conj_exp2pi (θ : ℝ) : (starRingEnd ℂ) (exp2pi θ) = exp2pi (-θ) := by
  rw [exp2pi, exp2pi, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Circular distance on `[0,1)`: `min |x-y| (1-|x-y|)`. -/
noncomputable def circDist (x y : ℝ) : ℝ := min |x - y| (1 - |x - y|)

/-- Signed circular displacement from `y` to `x`, in `(-1/2, 1/2]`. -/
noncomputable def circDisp (x y : ℝ) : ℝ :=
  if x - y > 1 / 2 then x - y - 1
  else if x - y < -(1 / 2 : ℝ) then x - y + 1
  else x - y

theorem circDisp_mem {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    -(1 / 2 : ℝ) ≤ circDisp x y ∧ circDisp x y ≤ 1 / 2 := by
  unfold circDisp
  split_ifs with h1 h2 <;> constructor <;> linarith

theorem abs_circDisp_le_half {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y)
    (hy1 : y < 1) : |circDisp x y| ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := circDisp_mem hx0 hx1 hy0 hy1
  rw [abs_le]
  constructor <;> linarith

theorem abs_circDisp_eq_circDist {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y)
    (hy1 : y < 1) : |circDisp x y| = circDist x y := by
  unfold circDisp circDist
  split_ifs with h1 h2
  · have e1 : |x - y - 1| = 1 - (x - y) := by
      rw [abs_of_neg (by linarith)]; ring
    have e2 : |x - y| = x - y := abs_of_pos (by linarith)
    rw [e1, e2, min_eq_right (by linarith)]
  · have e1 : |x - y + 1| = (x - y) + 1 := abs_of_pos (by linarith)
    have e2 : |x - y| = -(x - y) := abs_of_neg (by linarith)
    rw [e1, e2, min_eq_right (by linarith)]
    ring
  · have hle : |x - y| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    rw [min_eq_left (by linarith)]

theorem circDist_comm (x y : ℝ) : circDist x y = circDist y x := by
  unfold circDist
  rw [abs_sub_comm x y]

theorem exists_int_sub_circDisp (x y : ℝ) :
    ∃ k : ℤ, x - y - circDisp x y = (k : ℝ) := by
  unfold circDisp
  split_ifs with h1 h2
  · exact ⟨1, by push_cast; ring⟩
  · exact ⟨-1, by push_cast; ring⟩
  · exact ⟨0, by push_cast; ring⟩

theorem exp2pi_sub_eq_exp2pi_circDisp (x y : ℝ) :
    exp2pi (x - y) = exp2pi (circDisp x y) := by
  obtain ⟨k, hk⟩ := exists_int_sub_circDisp x y
  have hxy : x - y = circDisp x y + (k : ℝ) := by linarith
  rw [hxy, exp2pi_period_int]

theorem circDisp_self (x : ℝ) : circDisp x x = 0 := by
  unfold circDisp
  split_ifs with h1 h2
  · rw [sub_self] at h1; norm_num at h1
  · rw [sub_self] at h2; norm_num at h2
  · simp

theorem circDisp_sub_eq {x y z : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y)
    (hy1 : y < 1)
    (h : |circDisp x z - circDisp y z| < 1 / 2) :
    circDisp x y = circDisp x z - circDisp y z := by
  obtain ⟨k1, hk1⟩ := exists_int_sub_circDisp x z
  obtain ⟨k2, hk2⟩ := exists_int_sub_circDisp y z
  obtain ⟨k3, hk3⟩ := exists_int_sub_circDisp x y
  have hint : circDisp x y - (circDisp x z - circDisp y z) = ((k1 - k2 - k3 : ℤ) : ℝ) := by
    push_cast
    linarith
  obtain ⟨hw1, hw2⟩ := circDisp_mem hx0 hx1 hy0 hy1
  have habs : -(1 / 2 : ℝ) < circDisp x z - circDisp y z ∧
      circDisp x z - circDisp y z < 1 / 2 := abs_lt.mp h
  have hlt : |circDisp x y - (circDisp x z - circDisp y z)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hzero : circDisp x y - (circDisp x z - circDisp y z) = 0 := by
    rw [hint] at hlt
    -- integer strictly between -1 and 1 is zero
    have h2 : (k1 - k2 - k3 : ℤ) = 0 := by
      have hlo : (-1 : ℤ) < k1 - k2 - k3 := by
        have := (abs_lt.mp hlt).1
        exact_mod_cast this
      have hhi : k1 - k2 - k3 < (1 : ℤ) := by
        have := (abs_lt.mp hlt).2
        exact_mod_cast this
      omega
    rw [hint, h2]; simp
  linarith

/-- Jordan's inequality in the form `4|θ| ≤ ‖e^{2πiθ} - 1‖` for `|θ| ≤ 1/2`. -/
theorem four_mul_abs_le_norm_exp2pi_sub_one {θ : ℝ} (hhalf : |θ| ≤ 1 / 2) :
    4 * |θ| ≤ ‖exp2pi θ - 1‖ := by
  have hjordan : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
    have h := Real.le_sin_mul (x := 2 * |θ|) (by positivity) (by linarith)
    have e1 : Real.pi / 2 * (2 * |θ|) = Real.pi * |θ| := by ring
    have e2 : Real.sin (Real.pi * |θ|) = |Real.sin (Real.pi * θ)| := by
      have hpi : |Real.pi * θ| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        have hpi2 : (0:ℝ) ≤ Real.pi := Real.pi_pos.le
        nlinarith [hhalf, Real.pi_pos, abs_nonneg θ]
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hpi, abs_mul, abs_of_pos Real.pi_pos, mul_comm]
    rw [e1, e2] at h
    exact h
  have hsq : ‖exp2pi θ - 1‖ ^ 2 = 4 * (Real.sin (Real.pi * θ)) ^ 2 := by
    have hre : (exp2pi θ).re = Real.cos (2 * Real.pi * θ) := by
      rw [exp2pi, Complex.exp_ofReal_mul_I_re]
    have him : (exp2pi θ).im = Real.sin (2 * Real.pi * θ) := by
      rw [exp2pi, Complex.exp_ofReal_mul_I_im]
    have hns : Complex.normSq (exp2pi θ - 1) =
        (Real.cos (2 * Real.pi * θ) - 1) ^ 2 + (Real.sin (2 * Real.pi * θ)) ^ 2 := by
      simp [Complex.normSq, hre, him]
      ring
    rw [← Complex.normSq_eq_norm_sq, hns]
    have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
      have h2 : (2 * Real.pi * θ) = 2 * (Real.pi * θ) := by ring
      rw [h2, Real.cos_two_mul']
      have hsc0 := Real.sin_sq_add_cos_sq (Real.pi * θ)
      linarith [hsc0]
    rw [hcos]
    have hsin : (Real.sin (2 * Real.pi * θ)) ^ 2 =
        4 * (Real.sin (Real.pi * θ)) ^ 2 * (Real.cos (Real.pi * θ)) ^ 2 := by
      have h2 : (2 * Real.pi * θ) = 2 * (Real.pi * θ) := by ring
      rw [h2, Real.sin_two_mul]
      ring
    rw [hsin]
    have hsc : (Real.sin (Real.pi * θ)) ^ 2 + (Real.cos (Real.pi * θ)) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    nlinarith [hsc]
  have hsqle : (4 * |θ|) ^ 2 ≤ ‖exp2pi θ - 1‖ ^ 2 := by
    rw [hsq]
    have h2 : (2 * |θ|) ^ 2 ≤ (Real.sin (Real.pi * θ)) ^ 2 := by
      rw [sq_le_sq]
      simpa [abs_of_nonneg (show (0 : ℝ) ≤ 2 * |θ| by positivity)] using hjordan
    nlinarith [h2]
  have habs := sq_le_sq.mp hsqle
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * |θ|)] at habs

/-- Geometric-sum bound `‖∑_{n=1}^N e^{2πinθ}‖ ≤ 1/(2|θ|)` for `0<|θ|≤1/2`. -/
theorem norm_sum_exp2pi_le {θ : ℝ} (hθ : θ ≠ 0) (hhalf : |θ| ≤ 1 / 2) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * θ)‖ ≤ 1 / (2 * |θ|) := by
  set z := exp2pi θ with hzdef
  have hθpos : 0 < |θ| := abs_pos.mpr hθ
  have hnorm1 : ‖z‖ = 1 := norm_exp2pi θ
  have hge := four_mul_abs_le_norm_exp2pi_sub_one hhalf
  rw [← hzdef] at hge
  have hz1 : z ≠ 1 := by
    intro hz
    rw [hz] at hge
    simp at hge
    linarith
  have hsum : (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * θ)) =
      z * ∑ i ∈ Finset.range N, z ^ i := by
    have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [exp2pi_nat_mul, ← hzdef, pow_add]
    simp
  rw [hsum, geom_sum_eq hz1 N, norm_mul, hnorm1, one_mul, norm_div]
  have hden : 0 < ‖z - 1‖ := by
    have : 0 < 4 * |θ| := by positivity
    linarith
  calc ‖z ^ N - 1‖ / ‖z - 1‖ ≤ (‖z ^ N‖ + 1) / ‖z - 1‖ := by
        exact div_le_div_of_nonneg_right (by
          calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = ‖z ^ N‖ + 1 := by simp) hden.le
    _ = 2 / ‖z - 1‖ := by
        rw [norm_pow, hnorm1]; norm_num
    _ ≤ 1 / (2 * |θ|) := by
        rw [div_le_div_iff₀ hden (by positivity : (0 : ℝ) < 2 * |θ|)]
        simp only [one_mul]
        linarith [hge]

/-- Squared finite Cauchy–Schwarz for complex sums (via the real one). -/
theorem norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖ ^ 2) * ∑ i ∈ s, ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, x i * y i‖ ≤ ∑ i ∈ s, ‖x i‖ * ‖y i‖ := by
    calc ‖∑ i ∈ s, x i * y i‖ ≤ ∑ i ∈ s, ‖x i * y i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖x i‖ * ‖y i‖ := by
          apply Finset.sum_congr rfl; intro i _; rw [norm_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖x i‖) (fun i => ‖y i‖)
  have hnn : 0 ≤ ‖∑ i ∈ s, x i * y i‖ := norm_nonneg _
  have hnn2 : 0 ≤ ∑ i ∈ s, ‖x i‖ * ‖y i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖ * ‖y i‖) ^ 2 :=
        pow_le_pow_left₀ hnn h1 2
    _ ≤ (∑ i ∈ s, ‖x i‖ ^ 2) * ∑ i ∈ s, ‖y i‖ ^ 2 := h2

/-- Off-diagonal Hilbert weight `1/(2·dist)` (zero on the diagonal). -/
noncomputable def hilbertWeight {ι : Type*} (lam : ι → ℝ) (r s : ι) : ℝ :=
  if r = s then 0 else 1 / (2 * |circDisp (lam r) (lam s)|)

theorem hilbertWeight_self {ι : Type*} (lam : ι → ℝ) (r : ι) : hilbertWeight lam r r = 0 := by
  simp [hilbertWeight]

theorem hilbertWeight_nonneg {ι : Type*} (lam : ι → ℝ) (r s : ι) :
    0 ≤ hilbertWeight lam r s := by
  unfold hilbertWeight
  split_ifs
  · exact le_refl 0
  · positivity

theorem hilbertWeight_comm {ι : Type*} (lam : ι → ℝ) (r s : ι)
    (hr : 0 ≤ lam r ∧ lam r < 1) (hs : 0 ≤ lam s ∧ lam s < 1) :
    hilbertWeight lam r s = hilbertWeight lam s r := by
  unfold hilbertWeight
  by_cases hrs : r = s
  · subst hrs; simp
  · have hsr : s ≠ r := fun h => hrs h.symm
    simp only [ite_eq_right hrs, ite_eq_right hsr]
    have e1 := abs_circDisp_eq_circDist hr.1 hr.2 hs.1 hs.2
    have e2 := abs_circDisp_eq_circDist hs.1 hs.2 hr.1 hr.2
    rw [e1, e2, circDist_comm]

/-- **Bucket row bound.** For `δ`-spaced points in `[0,1)`, each row of the
Hilbert weight sums to at most `δ⁻¹ · H_M`, where `H_M = ∑_{j≤M} 1/j` and
`1/(2δ) ≤ M`. At most one point per side lies in each shell
`[jδ, (j+1)δ)`, by spacing. -/
theorem sum_hilbertWeight_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s))
    {M : ℕ} (hM : 1 / (2 * δ) ≤ (M : ℝ)) {r : ι} (hr : r ∈ P) :
    ∑ s ∈ P, hilbertWeight lam r s ≤
      (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹ := by
  have hrlam := hlam r hr
  -- bucket map
  set bucket : ι → Bool × ℕ := fun s =>
    (decide (0 ≤ circDisp (lam s) (lam r)), ⌊|circDisp (lam s) (lam r)| / δ⌋₊) with hbucket
  set g : Bool × ℕ → ℝ := fun p => 1 / (2 * (p.2 : ℝ) * δ) with hg
  have hsum_erase : (∑ s ∈ P, hilbertWeight lam r s) =
      ∑ s ∈ P.erase r, hilbertWeight lam r s := by
    rw [← Finset.add_sum_erase P (hilbertWeight lam r) hr, hilbertWeight_self, zero_add]
  have hterm : ∀ s ∈ P.erase r, hilbertWeight lam r s ≤ g (bucket s) := by
    intro s hs
    obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
    have hslam := hlam s hsP
    set u := circDisp (lam s) (lam r) with hu
    have hsp' : δ ≤ circDist (lam s) (lam r) := hsp s hsP r hr hsr
    have habs_eq : |u| = circDist (lam s) (lam r) :=
      abs_circDisp_eq_circDist hslam.1 hslam.2 hrlam.1 hrlam.2
    have hge : δ ≤ |u| := by rw [habs_eq]; exact hsp'
    set j := ⌊|u| / δ⌋₊ with hj
    have hjge : (j : ℝ) * δ ≤ |u| := by
      have h1 : (j : ℝ) ≤ |u| / δ := Nat.floor_le (div_nonneg (abs_nonneg u) hδpos.le)
      have h2 := (le_div_iff₀ hδpos).mp h1
      linarith [h2]
    have habspos : 0 < |u| := lt_of_lt_of_le hδpos hge
    have hW : hilbertWeight lam r s = 1 / (2 * |u|) := by
      unfold hilbertWeight
      rw [ite_eq_right (fun h => hsr h.symm)]
      have e : |circDisp (lam r) (lam s)| = |u| := by
        rw [hu, abs_circDisp_eq_circDist hrlam.1 hrlam.2 hslam.1 hslam.2,
          abs_circDisp_eq_circDist hslam.1 hslam.2 hrlam.1 hrlam.2, circDist_comm]
      rw [e]
    rw [hW]
    have hden : (0 : ℝ) < 2 * (j : ℝ) * δ := by
      have hj1 : 1 ≤ j := by
        rw [hj, Nat.le_floor_iff (div_nonneg (abs_nonneg u) hδpos.le)]
        have : (1 : ℝ) ≤ |u| / δ := (le_div_iff₀ hδpos).mpr (by linarith [hge])
        exact_mod_cast this
      positivity
    have hle : 2 * (j : ℝ) * δ ≤ 2 * |u| := by
      have : (j : ℝ) * δ ≤ |u| := hjge
      linarith
    have := one_div_le_one_div_of_le hden hle
    simpa [hg, hbucket, hj] using this
  have hinj : ∀ s ∈ P.erase r, ∀ t ∈ P.erase r, bucket s = bucket t → s = t := by
    intro s hs t ht hEq
    obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
    obtain ⟨htr, htP⟩ := Finset.mem_erase.mp ht
    by_contra hst
    have hslam := hlam s hsP
    have htlam := hlam t htP
    set u := circDisp (lam s) (lam r) with hu
    set v := circDisp (lam t) (lam r) with hv
    have hsign : (decide (0 ≤ u) = decide (0 ≤ v)) := by
      have := congrArg Prod.fst hEq
      simpa [hbucket, hu, hv] using this
    have hj : ⌊|u| / δ⌋₊ = ⌊|v| / δ⌋₊ := by
      have := congrArg Prod.snd hEq
      simpa [hbucket, hu, hv] using this
    set j := ⌊|u| / δ⌋₊ with hjdef
    have hub : (j : ℝ) * δ ≤ |u| ∧ |u| < ((j : ℝ) + 1) * δ := by
      constructor
      · have h1 : (j : ℝ) ≤ |u| / δ := Nat.floor_le (div_nonneg (abs_nonneg u) hδpos.le)
        have h2 := (le_div_iff₀ hδpos).mp h1
        linarith [h2]
      · have h1 : |u| / δ < (j : ℝ) + 1 := by
          have := Nat.lt_floor_add_one (|u| / δ)
          rw [← hjdef] at this
          exact_mod_cast this
        have h2 := (div_lt_iff₀ hδpos).mp h1
        linarith [h2]
    have hvb : (j : ℝ) * δ ≤ |v| ∧ |v| < ((j : ℝ) + 1) * δ := by
      have hjv : ⌊|v| / δ⌋₊ = j := hj.symm
      constructor
      · have h1 : (j : ℝ) ≤ |v| / δ := by
          rw [← hjv]
          exact Nat.floor_le (div_nonneg (abs_nonneg v) hδpos.le)
        have h2 := (le_div_iff₀ hδpos).mp h1
        linarith [h2]
      · have h1 : |v| / δ < (j : ℝ) + 1 := by
          have hh := Nat.lt_floor_add_one (|v| / δ)
          rw [hjv] at hh
          exact_mod_cast hh
        have h2 := (div_lt_iff₀ hδpos).mp h1
        linarith [h2]
    -- same sign
    have hsign_iff : (0 ≤ u) ↔ (0 ≤ v) := by
      simpa [decide_eq_decide] using hsign
    have habs_sub : |u - v| = |(|u| - |v|)| := by
      by_cases hu0 : 0 ≤ u
      · have hv0 : 0 ≤ v := hsign_iff.mp hu0
        rw [abs_of_nonneg hu0, abs_of_nonneg hv0]
      · have hu0' : u < 0 := lt_of_not_ge hu0
        have hv0 : v < 0 := by
          by_contra hv'
          have : 0 ≤ v := le_of_not_gt hv'
          exact hu0 (hsign_iff.mpr this)
        have hau : |u| = -u := abs_of_neg hu0'
        have hav : |v| = -v := abs_of_neg hv0
        have e : u - v = -(|u| - |v|) := by rw [hau, hav]; ring
        rw [e, abs_neg]
    have hlt : |u - v| < δ := by
      rw [habs_sub, abs_lt]
      constructor <;> linarith [hub.1, hub.2, hvb.1, hvb.2]
    have hlt2 : |u - v| < 1 / 2 := lt_of_lt_of_le hlt hδhalf
    have hcd := circDisp_sub_eq hslam.1 hslam.2 htlam.1 htlam.2 hlt2
    -- `hcd : circDisp (lam s) (lam t) = u - v`
    rw [← hu, ← hv] at hcd
    have hcirc : circDist (lam s) (lam t) = |u - v| := by
      rw [← abs_circDisp_eq_circDist hslam.1 hslam.2 htlam.1 htlam.2, hcd]
    have hsp' : δ ≤ circDist (lam s) (lam t) := hsp s hsP t htP hst
    linarith [hlt, hcirc ▸ hsp']
  have himage_sub : (P.erase r).image bucket ⊆ Finset.univ ×ˢ Finset.Icc 1 M := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
    have hslam := hlam s hsP
    set u := circDisp (lam s) (lam r) with hu
    have hsp' : δ ≤ circDist (lam s) (lam r) := hsp s hsP r hr hsr
    have habs_eq : |u| = circDist (lam s) (lam r) :=
      abs_circDisp_eq_circDist hslam.1 hslam.2 hrlam.1 hrlam.2
    have hge : δ ≤ |u| := by rw [habs_eq]; exact hsp'
    have hj1 : 1 ≤ ⌊|u| / δ⌋₊ := by
      rw [Nat.le_floor_iff (div_nonneg (abs_nonneg u) hδpos.le)]
      have h1 : (1 : ℝ) ≤ |u| / δ := (le_div_iff₀ hδpos).mpr (by linarith [hge])
      exact_mod_cast h1
    have hjM : ⌊|u| / δ⌋₊ ≤ M := by
      have h1 : (⌊|u| / δ⌋₊ : ℝ) ≤ |u| / δ :=
        Nat.floor_le (div_nonneg (abs_nonneg u) hδpos.le)
      have h2 : |u| / δ ≤ (1 / 2 : ℝ) / δ :=
        div_le_div_of_nonneg_right
          (abs_circDisp_le_half hslam.1 hslam.2 hrlam.1 hrlam.2) hδpos.le
      have h3 : (1 / 2 : ℝ) / δ = 1 / (2 * δ) := by rw [div_div]
      have h4 : (⌊|u| / δ⌋₊ : ℝ) ≤ (M : ℝ) := by linarith [h1, h2, hM]
      exact_mod_cast h4
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    exact ⟨hj1, hjM⟩
  have htarget : (∑ y ∈ Finset.univ ×ˢ Finset.Icc 1 M, g y) =
      (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹ := by
    rw [Finset.sum_product, Finset.sum_comm]
    simp only [hg]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hinner : (∑ _b : Bool, (1 : ℝ) / (2 * (j : ℝ) * δ)) =
        2 * (1 / (2 * (j : ℝ) * δ)) := by
      simp [Finset.sum_const]
    rw [hinner]
    field_simp
  calc ∑ s ∈ P, hilbertWeight lam r s
      = ∑ s ∈ P.erase r, hilbertWeight lam r s := hsum_erase
    _ ≤ ∑ s ∈ P.erase r, g (bucket s) := Finset.sum_le_sum hterm
    _ = ∑ y ∈ (P.erase r).image bucket, g y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ Finset.univ ×ˢ Finset.Icc 1 M, g y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg himage_sub
        intro y hy _
        obtain ⟨-, hy2⟩ := Finset.mem_product.mp hy
        obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hy2
        have hjpos : (0 : ℝ) < 2 * (y.2 : ℝ) * δ := by
          have : (0 : ℝ) < (y.2 : ℝ) := by exact_mod_cast hj1
          positivity
        simp only [hg]
        positivity
    _ = (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹ := htarget

/-- **Schur test (AM–GM form).** For a symmetric weight `w` whose row sums
are `≤ RB`, `∑_{r,s} ((|b_r|²+|b_s|²)/2) w_{rs} ≤ RB ∑_r |b_r|²`. -/
theorem schur_bound {ι : Type*} (P : Finset ι) (w : ι → ι → ℝ)
    (hwsym : ∀ r ∈ P, ∀ s ∈ P, w r s = w s r) {RB : ℝ}
    (hrow : ∀ r ∈ P, ∑ s ∈ P, w r s ≤ RB) (b : ι → ℂ) :
    (∑ r ∈ P, ∑ s ∈ P, ((‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2) * w r s) ≤
      RB * ∑ r ∈ P, ‖b r‖ ^ 2 := by
  set A : ℝ := ∑ r ∈ P, ‖b r‖ ^ 2 with hA
  have hH1 : (∑ r ∈ P, ∑ s ∈ P, ‖b r‖ ^ 2 * w r s) ≤ RB * A := by
    have e : (∑ r ∈ P, ∑ s ∈ P, ‖b r‖ ^ 2 * w r s) =
        ∑ r ∈ P, ‖b r‖ ^ 2 * (∑ s ∈ P, w r s) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
    rw [e]
    calc (∑ r ∈ P, ‖b r‖ ^ 2 * (∑ s ∈ P, w r s))
        ≤ ∑ r ∈ P, ‖b r‖ ^ 2 * RB := by
          apply Finset.sum_le_sum
          intro r hr
          exact mul_le_mul_of_nonneg_left (hrow r hr) (by positivity)
      _ = RB * A := by
          rw [← Finset.sum_mul, hA]
          ring
  have hH2 : (∑ r ∈ P, ∑ s ∈ P, ‖b s‖ ^ 2 * w r s) ≤ RB * A := by
    have e : (∑ r ∈ P, ∑ s ∈ P, ‖b s‖ ^ 2 * w r s) =
        ∑ s ∈ P, ‖b s‖ ^ 2 * (∑ r ∈ P, w s r) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [hwsym s hs r hr]
    rw [e]
    calc (∑ s ∈ P, ‖b s‖ ^ 2 * (∑ r ∈ P, w s r))
        ≤ ∑ s ∈ P, ‖b s‖ ^ 2 * RB := by
          apply Finset.sum_le_sum
          intro s hs
          exact mul_le_mul_of_nonneg_left (hrow s hs) (by positivity)
      _ = RB * A := by
          rw [← Finset.sum_mul, hA]
          ring
  have hsplit : (∑ r ∈ P, ∑ s ∈ P, ((‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2) * w r s) =
      ((∑ r ∈ P, ∑ s ∈ P, ‖b r‖ ^ 2 * w r s) / 2) +
        ((∑ r ∈ P, ∑ s ∈ P, ‖b s‖ ^ 2 * w r s) / 2) := by
    rw [Finset.sum_div, Finset.sum_div]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hsplit]
  linarith [hH1, hH2]

/-- **Dual additive large sieve (adjoint form).** For `δ`-spaced points
`lam r ∈ [0,1)`,
`∑_{n≤N} ‖∑_r b_r e^{-2πin·lam r}‖² ≤ (N + δ⁻¹H_M) ∑_r ‖b_r‖²`,
by expanding the square, bounding off-diagonal geometric sums by
`1/(2·dist)`, and Schur's test with the bucket row bound. -/
theorem dual_additive_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s))
    {M : ℕ} (hM : 1 / (2 * δ) ≤ (M : ℝ)) (N : ℕ) (b : ι → ℂ) :
    (∑ n ∈ Finset.Icc 1 N,
      ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2) ≤
      ((N : ℝ) + (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹) *
        ∑ r ∈ P, ‖b r‖ ^ 2 := by
  set RB : ℝ := (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹ with hRB
  set A : ℝ := ∑ r ∈ P, ‖b r‖ ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun r _ => by positivity
  -- per-`n` expansion
  have hterm : ∀ n : ℕ,
      ((‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
          exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := by
    intro n
    have hns : ((‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 : ℝ) : ℂ) =
        (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))) *
          (starRingEnd ℂ) (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hns, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_mul]
    have hconjF : (starRingEnd ℂ) (exp2pi (-((n : ℝ) * lam s))) =
        exp2pi ((n : ℝ) * lam s) := by
      rw [conj_exp2pi]
      congr 2
      ring
    have eF : exp2pi (-((n : ℝ) * lam r)) *
        (starRingEnd ℂ) (exp2pi (-((n : ℝ) * lam s))) =
        exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := by
      rw [hconjF, ← exp2pi_add]
      have harg : -((n : ℝ) * lam r) + (n : ℝ) * lam s =
          (n : ℝ) * (lam s - lam r) := by ring
      rw [harg, exp2pi_nat_mul, exp2pi_nat_mul, exp2pi_sub_eq_exp2pi_circDisp]
    calc b r * exp2pi (-((n : ℝ) * lam r)) *
          ((starRingEnd ℂ) (b s) *
            (starRingEnd ℂ) (exp2pi (-((n : ℝ) * lam s))))
        = b r * (starRingEnd ℂ) (b s) *
            (exp2pi (-((n : ℝ) * lam r)) *
              (starRingEnd ℂ) (exp2pi (-((n : ℝ) * lam s)))) := by
          ring
      _ = b r * (starRingEnd ℂ) (b s) *
            exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := by rw [eF]
  have hexp : (((∑ n ∈ Finset.Icc 1 N,
        ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 : ℝ)) : ℂ) =
      ∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
        (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))) := by
    calc (((∑ n ∈ Finset.Icc 1 N,
          ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 : ℝ)) : ℂ)
        = ∑ n ∈ Finset.Icc 1 N, ∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
            exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := by
          push_cast
          apply Finset.sum_congr rfl
          intro n _
          rw [← Complex.ofReal_pow]
          exact hterm n
      _ = ∑ r ∈ P, ∑ n ∈ Finset.Icc 1 N, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
            exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := Finset.sum_comm
      _ = ∑ r ∈ P, ∑ s ∈ P, ∑ n ∈ Finset.Icc 1 N, b r * (starRingEnd ℂ) (b s) *
            exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := by
          apply Finset.sum_congr rfl
          intro r _
          exact Finset.sum_comm
      _ = ∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
            (∑ n ∈ Finset.Icc 1 N,
              exp2pi ((n : ℝ) * circDisp (lam s) (lam r))) := by
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
  -- norm bound by triangle inequality
  have hLnonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N,
      ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have htri : (∑ n ∈ Finset.Icc 1 N,
        ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2) ≤
      ∑ r ∈ P, ∑ s ∈ P, ‖b r‖ * ‖b s‖ *
        ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖ := by
    have hnormeq : (∑ n ∈ Finset.Icc 1 N,
          ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2) =
        ‖(((∑ n ∈ Finset.Icc 1 N,
          ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLnonneg]
    rw [hnormeq, hexp]
    calc ‖∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
          (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))‖
        ≤ ∑ r ∈ P, ‖∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
            (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r ∈ P, ∑ s ∈ P, ‖b r * (starRingEnd ℂ) (b s) *
            (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))‖ :=
          Finset.sum_le_sum fun r _ => norm_sum_le _ _
      _ = ∑ r ∈ P, ∑ s ∈ P, ‖b r‖ * ‖b s‖ *
            ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖ := by
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro s _
          simp only [norm_mul, Complex.norm_conj]
  -- diagonal / off-diagonal bound, per row `r`
  have hrowbound : ∀ r ∈ P, (∑ s ∈ P, ‖b r‖ * ‖b s‖ *
        ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖) ≤
      ‖b r‖ ^ 2 * (N : ℝ) +
        ∑ s ∈ P, ((‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2) * hilbertWeight lam r s := by
    intro r hr
    have hrlam := hlam r hr
    have hdiag : ‖∑ n ∈ Finset.Icc 1 N,
        exp2pi ((n : ℝ) * circDisp (lam r) (lam r))‖ = (N : ℝ) := by
      rw [circDisp_self]
      simp [Finset.sum_const, Nat.card_Icc, norm_exp2pi]
    have hsplit : (∑ s ∈ P, ‖b r‖ * ‖b s‖ *
          ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖) =
        ‖b r‖ * ‖b r‖ *
          ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam r) (lam r))‖ +
        ∑ s ∈ P.erase r, ‖b r‖ * ‖b s‖ *
          ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖ := by
      rw [← Finset.add_sum_erase P _ hr]
    rw [hsplit, hdiag]
    have hoff : ∀ s ∈ P.erase r, ‖b r‖ * ‖b s‖ *
          ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖ ≤
        ((‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2) * hilbertWeight lam r s := by
      intro s hs
      obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
      have hslam := hlam s hsP
      have habseq : |circDisp (lam s) (lam r)| = |circDisp (lam r) (lam s)| := by
        rw [abs_circDisp_eq_circDist hslam.1 hslam.2 hrlam.1 hrlam.2,
          abs_circDisp_eq_circDist hrlam.1 hrlam.2 hslam.1 hslam.2, circDist_comm]
      have hne : circDisp (lam s) (lam r) ≠ 0 := by
        intro hz
        have hsp' : δ ≤ circDist (lam s) (lam r) := hsp s hsP r hr hsr
        rw [← abs_circDisp_eq_circDist hslam.1 hslam.2 hrlam.1 hrlam.2, hz] at hsp'
        simp at hsp'
        linarith [hδpos]
      have hgeom : ‖∑ n ∈ Finset.Icc 1 N,
          exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖ ≤
          1 / (2 * |circDisp (lam s) (lam r)|) :=
        norm_sum_exp2pi_le hne
          (abs_circDisp_le_half hslam.1 hslam.2 hrlam.1 hrlam.2) N
      have hW : hilbertWeight lam r s = 1 / (2 * |circDisp (lam s) (lam r)|) := by
        unfold hilbertWeight
        rw [ite_eq_right (fun h => hsr h.symm), habseq]
      have hW0 : 0 ≤ hilbertWeight lam r s := hilbertWeight_nonneg lam r s
      have step1 : ‖b r‖ * ‖b s‖ *
            ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖ ≤
          (‖b r‖ * ‖b s‖) * hilbertWeight lam r s := by
        rw [hW]
        have hnn : (0 : ℝ) ≤ ‖b r‖ * ‖b s‖ := by positivity
        calc ‖b r‖ * ‖b s‖ *
              ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖
            = (‖b r‖ * ‖b s‖) * ‖∑ n ∈ Finset.Icc 1 N,
                exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖ := by ring
          _ ≤ (‖b r‖ * ‖b s‖) * (1 / (2 * |circDisp (lam s) (lam r)|)) :=
              mul_le_mul_of_nonneg_left hgeom hnn
      have step2 : ‖b r‖ * ‖b s‖ ≤ (‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2 := by
        have h := two_mul_le_add_sq ‖b r‖ ‖b s‖
        linarith [h]
      exact step1.trans (mul_le_mul_of_nonneg_right step2 hW0)
    have herase : (∑ s ∈ P.erase r, ((‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2) *
          hilbertWeight lam r s) =
        ∑ s ∈ P, ((‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2) * hilbertWeight lam r s := by
      rw [← Finset.add_sum_erase P _ hr]
      simp [hilbertWeight_self]
    calc ‖b r‖ * ‖b r‖ * (N : ℝ) +
          ∑ s ∈ P.erase r, ‖b r‖ * ‖b s‖ *
            ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖
        ≤ ‖b r‖ * ‖b r‖ * (N : ℝ) +
            ∑ s ∈ P.erase r, ((‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2) *
              hilbertWeight lam r s :=
          add_le_add le_rfl (Finset.sum_le_sum hoff)
      _ = ‖b r‖ ^ 2 * (N : ℝ) +
            ∑ s ∈ P, ((‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2) * hilbertWeight lam r s := by
          rw [herase]; ring
  have hschur := schur_bound P (hilbertWeight lam)
    (fun r hr s hs => hilbertWeight_comm lam r s (hlam r hr) (hlam s hs))
    (RB := RB)
    (fun r hr => sum_hilbertWeight_le P lam hδpos hδhalf hlam hsp hM hr) b
  have hdiag_sum : (∑ r ∈ P, ‖b r‖ ^ 2 * (N : ℝ)) = (N : ℝ) * A := by
    rw [← Finset.sum_mul, hA]; ring
  calc (∑ n ∈ Finset.Icc 1 N,
        ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2)
      ≤ ∑ r ∈ P, ∑ s ∈ P, ‖b r‖ * ‖b s‖ *
          ‖∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))‖ := htri
    _ ≤ ∑ r ∈ P, (‖b r‖ ^ 2 * (N : ℝ) +
          ∑ s ∈ P, ((‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2) * hilbertWeight lam r s) :=
        Finset.sum_le_sum hrowbound
    _ = (∑ r ∈ P, ‖b r‖ ^ 2 * (N : ℝ)) +
          ∑ r ∈ P, ∑ s ∈ P, ((‖b r‖ ^ 2 + ‖b s‖ ^ 2) / 2) *
            hilbertWeight lam r s := Finset.sum_add_distrib
    _ ≤ (N : ℝ) * A + RB * A := by
        rw [hdiag_sum]
        exact add_le_add le_rfl hschur
    _ = ((N : ℝ) + (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹) *
          ∑ r ∈ P, ‖b r‖ ^ 2 := by
        rw [hRB, hA]; ring

/-- **Direct additive large sieve.** Duality (finite Cauchy–Schwarz) from
`dual_additive_le`: `∑_r ‖∑_n a_n e^{2πin·lam r}‖² ≤ (N + δ⁻¹H_M) ∑_n ‖a_n‖²`. -/
theorem additive_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s))
    {M : ℕ} (hM : 1 / (2 * δ) ≤ (M : ℝ)) (N : ℕ) (a : ℕ → ℂ) :
    (∑ r ∈ P, ‖∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * lam r)‖ ^ 2) ≤
      ((N : ℝ) + (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  set Y : ℝ := ∑ r ∈ P, ‖∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * lam r)‖ ^ 2 with hYdef
  set Aann : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 with hAdef
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun r _ => by positivity
  have hA0 : 0 ≤ Aann := Finset.sum_nonneg fun n _ => by positivity
  by_cases hY : Y = 0
  · rw [hY]
    have hH : 0 ≤ ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹ :=
      Finset.sum_nonneg fun j _ => by positivity
    positivity
  · have hYpos : 0 < Y := lt_of_le_of_ne hY0 (fun h => hY h.symm)
    -- dual coefficients `b r = S r`
    set b : ι → ℂ := fun r => ∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * lam r) with hbdef
    have hbapply : ∀ r, b r = ∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * lam r) :=
      fun r => by rw [hbdef]
    have hdual := dual_additive_le P lam hδpos hδhalf hlam hsp hM N b
    have hbY : (∑ r ∈ P, ‖b r‖ ^ 2) = Y := by
      rw [hYdef]
    -- inner product of the dual vector with `a`
    have hinner : (∑ n ∈ Finset.Icc 1 N,
        (starRingEnd ℂ) (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))) * a n) =
        ((Y : ℝ) : ℂ) := by
      have hconjT : ∀ n : ℕ, (starRingEnd ℂ)
          (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))) =
          ∑ r ∈ P, (starRingEnd ℂ) (b r) * exp2pi ((n : ℝ) * lam r) := by
        intro n
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [map_mul, conj_exp2pi]
        simp only [neg_neg]
      calc (∑ n ∈ Finset.Icc 1 N,
            (starRingEnd ℂ) (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))) * a n)
          = ∑ n ∈ Finset.Icc 1 N, ∑ r ∈ P,
              (starRingEnd ℂ) (b r) * exp2pi ((n : ℝ) * lam r) * a n := by
            apply Finset.sum_congr rfl
            intro n _
            rw [hconjT n, Finset.sum_mul]
        _ = ∑ r ∈ P, ∑ n ∈ Finset.Icc 1 N,
              (starRingEnd ℂ) (b r) * exp2pi ((n : ℝ) * lam r) * a n :=
            Finset.sum_comm
        _ = ∑ r ∈ P, (starRingEnd ℂ) (b r) *
              (∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * lam r)) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n _
            ring
        _ = ∑ r ∈ P, ((‖∑ n ∈ Finset.Icc 1 N,
              a n * exp2pi ((n : ℝ) * lam r)‖ ^ 2 : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [hbapply r, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((Y : ℝ) : ℂ) := by
            rw [hYdef]
            push_cast
            rfl
    have hcs := norm_sum_mul_sq_le (Finset.Icc 1 N)
      (fun n => (starRingEnd ℂ) (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r)))) a
    rw [hinner] at hcs
    have hnormY : ‖((Y : ℝ) : ℂ)‖ ^ 2 = Y ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hY0]
    rw [hnormY] at hcs
    have hconj_norm : (∑ n ∈ Finset.Icc 1 N,
        ‖(starRingEnd ℂ) (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r)))‖ ^ 2) =
        ∑ n ∈ Finset.Icc 1 N,
          ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Complex.norm_conj]
    rw [hconj_norm] at hcs
    -- hcs : Y^2 ≤ (dual LHS) * Aann ; hdual bounds dual LHS
    have hbound : Y ^ 2 ≤ (((N : ℝ) + (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹) * Y) * Aann := by
      calc Y ^ 2 ≤ (∑ n ∈ Finset.Icc 1 N,
              ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2) * Aann := hcs
        _ ≤ (((N : ℝ) + (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹) *
              ∑ r ∈ P, ‖b r‖ ^ 2) * Aann :=
            mul_le_mul_of_nonneg_right hdual hA0
        _ = (((N : ℝ) + (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹) * Y) * Aann := by
            rw [hbY]
    have hdiv : Y ≤ ((N : ℝ) + (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹) * Aann := by
      apply (mul_le_mul_iff_left₀ hYpos).mp
      calc Y * Y = Y ^ 2 := by ring
        _ ≤ (((N : ℝ) + (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹) * Y) * Aann := hbound
        _ = (((N : ℝ) + (1 / δ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹) * Aann) * Y := by ring
    exact hdiv

/-- Farey points: pairs `(q, a)` with `1 ≤ q ≤ Q`, `a < q`, `(a,q)=1`. -/
noncomputable def fareyPoints (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 Q).sigma fun q =>
    (Finset.range q).filter (fun a : ℕ => Nat.Coprime a q)

/-- The Farey point `a/q ∈ [0,1)`. -/
noncomputable def fareyLam (p : Σ _ : ℕ, ℕ) : ℝ :=
  (p.2 : ℝ) / (p.1 : ℝ)

theorem fareyLam_mem {Q : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ fareyPoints Q) :
    0 ≤ fareyLam p ∧ fareyLam p < 1 := by
  obtain ⟨q, a⟩ := p
  simp only [fareyPoints, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc] at hp
  constructor
  · unfold fareyLam
    positivity
  · unfold fareyLam
    rw [div_lt_one (by exact_mod_cast hp.1.1)]
    exact_mod_cast hp.2.1

theorem farey_coprime {Q : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ fareyPoints Q) :
    p.2.Coprime p.1 := by
  obtain ⟨q, a⟩ := p
  simp only [fareyPoints, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc] at hp
  exact hp.2.2

/-- Farey points are distinct as reals (`a/q` in lowest terms). -/
theorem farey_inj {Q : ℕ} {p p' : Σ _ : ℕ, ℕ}
    (hp : p ∈ fareyPoints Q) (hp' : p' ∈ fareyPoints Q)
    (h : fareyLam p = fareyLam p') : p = p' := by
  obtain ⟨q, a⟩ := p
  obtain ⟨q', a'⟩ := p'
  simp only [fareyPoints, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc] at hp hp'
  have hcop : a.Coprime q := hp.2.2
  have hcop' : a'.Coprime q' := hp'.2.2
  have hcross : a * q' = a' * q := by
    have hreal : (a : ℝ) * (q' : ℝ) = (a' : ℝ) * (q : ℝ) := by
      have hh : (a : ℝ) / (q : ℝ) = (a' : ℝ) / (q' : ℝ) := h
      exact (div_eq_div_iff (by exact_mod_cast (show q ≠ 0 by omega)) (by exact_mod_cast (show q' ≠ 0 by omega))).mp hh
    exact_mod_cast hreal
  have hdvd : q ∣ q' := by
    have hd : q ∣ a * q' := by
      rw [hcross]; exact dvd_mul_left q a'
    exact hcop.symm.dvd_of_dvd_mul_left hd
  have hdvd' : q' ∣ q := by
    have hd : q' ∣ a' * q := by
      rw [← hcross]; exact dvd_mul_left q' a
    exact hcop'.symm.dvd_of_dvd_mul_left hd
  have hqq : q = q' := Nat.dvd_antisymm hdvd hdvd'
  subst hqq
  have hval : a = a' :=
    Nat.mul_right_cancel hp.1.1 hcross
  rw [hval]

/-- **Farey spacing:** distinct Farey points for `Q` are at circular
distance `≥ 1/Q²`. -/
theorem farey_spacing {Q : ℕ} (_hQ : 1 ≤ Q) {p p' : Σ _ : ℕ, ℕ}
    (hp : p ∈ fareyPoints Q) (hp' : p' ∈ fareyPoints Q) (hne : p ≠ p') :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ circDist (fareyLam p) (fareyLam p') := by
  obtain ⟨q, a⟩ := p
  obtain ⟨q', a'⟩ := p'
  simp only [fareyPoints, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc] at hp hp'
  have hlamne : fareyLam ⟨q, a⟩ ≠ fareyLam ⟨q', a'⟩ := by
    intro hh
    exact hne (farey_inj (by
      simp only [fareyPoints, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc]; exact hp)
      (by
        simp only [fareyPoints, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
          Finset.mem_Icc]; exact hp') hh)
  set A := a with hAdef
  set A' := a' with hA'def
  have hA : A < q := hp.2.1
  have hA' : A' < q' := hp'.2.1
  set D : ℤ := (A : ℤ) * (q' : ℤ) - (A' : ℤ) * (q : ℤ) with hDdef
  have hDne : D ≠ 0 := by
    intro hD
    have hcrossℤ : (A : ℤ) * (q' : ℤ) = (A' : ℤ) * (q : ℤ) := by
      rw [hDdef] at hD
      linarith [hD]
    have hcross : A * q' = A' * q := by exact_mod_cast hcrossℤ
    have hh : (A : ℝ) / (q : ℝ) = (A' : ℝ) / (q' : ℝ) := by
      rw [div_eq_div_iff (by exact_mod_cast (show q ≠ 0 by omega)) (by exact_mod_cast (show q' ≠ 0 by omega))]
      exact_mod_cast hcross
    exact hlamne hh
  have hDge : (1 : ℤ) ≤ |D| := by
    have hpos : 0 < |D| := abs_pos.mpr hDne
    omega
  have hDlt : |D| < (q : ℤ) * (q' : ℤ) := by
    have h1 : A * q' < q * q' := by
      have h1r : (A : ℝ) * (q' : ℝ) < (q : ℝ) * (q' : ℝ) := by
        have hAℝ : (A : ℝ) < (q : ℝ) := by exact_mod_cast hA
        have hq'ℝ : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hp'.1.1
        nlinarith [hAℝ, hq'ℝ]
      exact_mod_cast h1r
    have h2 : A' * q < q * q' := by
      have h2r : (A' : ℝ) * (q : ℝ) < (q : ℝ) * (q' : ℝ) := by
        have hA'ℝ : (A' : ℝ) < (q' : ℝ) := by exact_mod_cast hA'
        have hqℝ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hp.1.1
        nlinarith [hA'ℝ, hqℝ]
      exact_mod_cast h2r
    have h1ℤ : (A : ℤ) * (q' : ℤ) < (q : ℤ) * (q' : ℤ) := by exact_mod_cast h1
    have h2ℤ : (A' : ℤ) * (q : ℤ) < (q : ℤ) * (q' : ℤ) := by exact_mod_cast h2
    rw [hDdef, abs_lt]
    have hnnA : (0 : ℤ) ≤ (A : ℤ) * (q' : ℤ) := by positivity
    have hnnA' : (0 : ℤ) ≤ (A' : ℤ) * (q : ℤ) := by positivity
    constructor
    · linarith [h2ℤ, hnnA]
    · linarith [h1ℤ, hnnA']
  have hdiff : fareyLam ⟨q, a⟩ - fareyLam ⟨q', a'⟩ =
      (D : ℝ) / ((q : ℝ) * (q' : ℝ)) := by
    unfold fareyLam
    rw [div_sub_div _ _ (by exact_mod_cast (show q ≠ 0 by omega)) (by exact_mod_cast (show q' ≠ 0 by omega))]
    congr 1
    rw [hDdef]
    push_cast
    ring
  have habsdiff : |fareyLam ⟨q, a⟩ - fareyLam ⟨q', a'⟩| =
      (|D| : ℝ) / ((q : ℝ) * (q' : ℝ)) := by
    rw [hdiff, abs_div, abs_mul,
      abs_of_pos (show (0 : ℝ) < (q : ℝ) by exact_mod_cast hp.1.1),
      abs_of_pos (show (0 : ℝ) < (q' : ℝ) by exact_mod_cast hp'.1.1)]
  have hdenpos : (0 : ℝ) < (q : ℝ) * (q' : ℝ) := by
    have h1 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hp.1.1
    have h2 : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hp'.1.1
    positivity
  have hbound1 : (1 : ℝ) / ((q : ℝ) * (q' : ℝ)) ≤
      |fareyLam ⟨q, a⟩ - fareyLam ⟨q', a'⟩| := by
    rw [habsdiff]
    apply div_le_div_of_nonneg_right _ hdenpos.le
    exact_mod_cast hDge
  have hbound2 : (1 : ℝ) / ((q : ℝ) * (q' : ℝ)) ≤
      1 - |fareyLam ⟨q, a⟩ - fareyLam ⟨q', a'⟩| := by
    have e2 : (1 : ℝ) - |fareyLam ⟨q, a⟩ - fareyLam ⟨q', a'⟩| =
        (((q : ℤ) * (q' : ℤ) - |D|) : ℝ) / ((q : ℝ) * (q' : ℝ)) := by
      rw [habsdiff, eq_div_iff hdenpos.ne']
      push_cast
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hdenpos.ne']
    rw [e2]
    apply div_le_div_of_nonneg_right _ hdenpos.le
    have hge1 : (1 : ℤ) ≤ (q : ℤ) * (q' : ℤ) - |D| := by omega
    exact_mod_cast hge1
  have hqqle : (q : ℝ) * (q' : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have hnat : q * q' ≤ Q * Q := Nat.mul_le_mul hp.1.2 hp'.1.2
    have h1 : ((q * q' : ℕ) : ℝ) ≤ ((Q * Q : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h1
    nlinarith [h1]
  have hQqq : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * (q' : ℝ)) :=
    one_div_le_one_div_of_le hdenpos hqqle
  unfold circDist
  exact le_min (hQqq.trans hbound1) (hQqq.trans hbound2)

/-- **Additive Farey large sieve (log loss):**
`∑_{q≤Q} ∑_{(a,q)=1} ‖∑_{n≤N} a_n e^{2πina/q}‖²
  ≤ (N + Q² H_{Q²}) ∑ ‖a_n‖²`, where the sum is over `fareyPoints Q`. -/
theorem additive_farey_le (Q N : ℕ) (a : ℕ → ℂ) :
    (∑ p ∈ fareyPoints Q,
      ‖∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * fareyLam p)‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 (Q ^ 2), (j : ℝ)⁻¹) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases (show Q = 0 ∨ Q = 1 ∨ 2 ≤ Q by omega) with hQ0 | hQ1 | hQ2
  · subst hQ0
    have hempty : fareyPoints 0 = ∅ := by simp [fareyPoints]
    rw [hempty]
    simp only [Finset.sum_empty]
    have hA : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
      Finset.sum_nonneg fun n _ => by positivity
    positivity
  · subst hQ1
    have hpts : fareyPoints 1 = {⟨1, 0⟩} := by
      ext p
      obtain ⟨q, a0⟩ := p
      simp only [fareyPoints, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc, Finset.mem_singleton, Sigma.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, -⟩
        have hq : q = 1 := by omega
        subst hq
        have ha0 : a0 = 0 := by omega
        subst ha0
        exact ⟨rfl, HEq.rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨le_refl 1, le_refl 1⟩, by norm_num, by decide⟩
    rw [hpts]
    simp only [Finset.sum_singleton]
    have hA : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
      Finset.sum_nonneg fun n _ => by positivity
    have hsum_eq : (∑ n ∈ Finset.Icc 1 N,
        a n * exp2pi ((n : ℝ) * fareyLam ⟨1, 0⟩)) =
        ∑ n ∈ Finset.Icc 1 N, a n := by
      apply Finset.sum_congr rfl
      intro n _
      simp [fareyLam, exp2pi]
    rw [hsum_eq]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.Icc 1 N) a
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcs
    have hH : 0 ≤ ∑ j ∈ Finset.Icc 1 ((1 : ℕ) ^ 2), (j : ℝ)⁻¹ :=
      Finset.sum_nonneg fun j _ => by positivity
    have hfactor : (N : ℝ) ≤ (N : ℝ) + ((1 : ℕ) : ℝ) ^ 2 *
        ∑ j ∈ Finset.Icc 1 ((1 : ℕ) ^ 2), (j : ℝ)⁻¹ := by
      have : 0 ≤ ((1 : ℕ) : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 ((1 : ℕ) ^ 2), (j : ℝ)⁻¹ := by
        positivity
      linarith [this]
    calc ‖∑ n ∈ Finset.Icc 1 N, a n‖ ^ 2
        ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hcs
      _ ≤ ((N : ℝ) + ((1 : ℕ) : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 ((1 : ℕ) ^ 2), (j : ℝ)⁻¹) *
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfactor hA
  · have hQposℝ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hδpos : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
    have hδhalf : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / 2 := by
      have h4 : (4 : ℝ) ≤ (Q : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
        nlinarith [h2]
      have hle : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) h4
      linarith [hle]
    have hM : 1 / (2 * (1 / (Q : ℝ) ^ 2)) ≤ ((Q ^ 2 : ℕ) : ℝ) := by
      have e : 1 / (2 * (1 / (Q : ℝ) ^ 2)) = (Q : ℝ) ^ 2 / 2 := by
        field_simp
      rw [e]
      push_cast
      have hsq0 : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := by positivity
      linarith [hsq0]
    have hspQ : ∀ p ∈ fareyPoints Q, ∀ p' ∈ fareyPoints Q, p ≠ p' →
        (1 : ℝ) / (Q : ℝ) ^ 2 ≤ circDist (fareyLam p) (fareyLam p') :=
      fun p hp p' hp' hne => farey_spacing (by omega) hp hp' hne
    have h := additive_le (fareyPoints Q) fareyLam hδpos hδhalf
      (fun p hp => fareyLam_mem hp) hspQ hM N a
    have hinv : (1 : ℝ) / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := by
      field_simp
    rwa [hinv] at h

/-- **Parseval over `ZMod q`:** `∑_χ ‖∑_u B u χ(u)‖² = φ(q) ∑_{u unit} ‖B u‖²`,
from pair orthogonality (`sum_char_mul_conj_char`, Phase 131a). -/
theorem parseval_zmod {q : ℕ} [NeZero q] (B : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u : ZMod q, B u * χ u‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : ZMod q, if IsUnit u then ‖B u‖ ^ 2 else 0 := by
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      ((‖∑ u : ZMod q, B u * χ u‖ ^ 2 : ℝ) : ℂ) =
        ∑ u : ZMod q, ∑ v : ZMod q,
          B u * (starRingEnd ℂ) (B v) * (χ u * (starRingEnd ℂ) (χ v)) := by
    intro χ
    have hns : ((‖∑ u : ZMod q, B u * χ u‖ ^ 2 : ℝ) : ℂ) =
        (∑ u : ZMod q, B u * χ u) * (starRingEnd ℂ) (∑ u : ZMod q, B u * χ u) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hns, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [map_mul]
    ring
  have hC : (((∑ χ : DirichletCharacter ℂ q,
        ‖∑ u : ZMod q, B u * χ u‖ ^ 2 : ℝ)) : ℂ) =
      (((q.totient : ℝ) * ∑ u : ZMod q,
        if IsUnit u then ‖B u‖ ^ 2 else 0 : ℝ) : ℂ) := by
    calc (((∑ χ : DirichletCharacter ℂ q,
          ‖∑ u : ZMod q, B u * χ u‖ ^ 2 : ℝ)) : ℂ)
        = ∑ χ : DirichletCharacter ℂ q, ∑ u : ZMod q, ∑ v : ZMod q,
            B u * (starRingEnd ℂ) (B v) * (χ u * (starRingEnd ℂ) (χ v)) := by
          push_cast
          apply Finset.sum_congr rfl
          intro χ _
          rw [← Complex.ofReal_pow]
          exact hterm χ
      _ = ∑ u : ZMod q, ∑ v : ZMod q, ∑ χ : DirichletCharacter ℂ q,
            B u * (starRingEnd ℂ) (B v) * (χ u * (starRingEnd ℂ) (χ v)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro u _
          exact Finset.sum_comm
      _ = ∑ u : ZMod q, ∑ v : ZMod q,
            B u * (starRingEnd ℂ) (B v) *
              (∑ χ : DirichletCharacter ℂ q, χ u * (starRingEnd ℂ) (χ v)) := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.mul_sum]
      _ = ∑ u : ZMod q, ∑ v : ZMod q,
            B u * (starRingEnd ℂ) (B v) *
              (if u = v ∧ IsUnit v then (q.totient : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          rw [sum_char_mul_conj_char]
      _ = ∑ u : ZMod q,
            if IsUnit u then (q.totient : ℂ) * (B u * (starRingEnd ℂ) (B u))
            else 0 := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hu : IsUnit u
          · rw [ite_eq_left hu]
            have hsingle : (∑ v : ZMod q,
                B u * (starRingEnd ℂ) (B v) *
                  (if u = v ∧ IsUnit v then (q.totient : ℂ) else 0)) =
                B u * (starRingEnd ℂ) (B u) *
                  (if u = u ∧ IsUnit u then (q.totient : ℂ) else 0) :=
              Finset.sum_eq_single_of_mem u (Finset.mem_univ u) (fun v _ hvu => by
                have hne : ¬(u = v ∧ IsUnit v) := fun hh => hvu hh.1.symm
                simp [hne])
            rw [hsingle, ite_eq_left ⟨rfl, hu⟩]
            ring
          · rw [ite_eq_right hu]
            apply Finset.sum_eq_zero
            intro v _
            have hne : ¬(u = v ∧ IsUnit v) := by
              rintro ⟨h1, h2⟩
              apply hu
              rw [h1]; exact h2
            simp [hne]
      _ = (((q.totient : ℝ) * ∑ u : ZMod q,
            if IsUnit u then ‖B u‖ ^ 2 else 0 : ℝ) : ℂ) := by
          push_cast
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          by_cases hu : IsUnit u
          · rw [ite_eq_left hu, ite_eq_left hu, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          · rw [ite_eq_right hu, ite_eq_right hu]; simp
  exact_mod_cast hC

/-- Additive Fourier coefficient `∑_{n≤N} a_n e^{2πin(k.val/q)}` at `k : ZMod q`. -/
noncomputable def additiveFourier {q : ℕ} (N : ℕ) (a : ℕ → ℂ) (k : ZMod q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * ((k.val : ℝ) / (q : ℝ)))

/-- Inversion of Dirichlet characters, as an equivalence (for reindexing). -/
noncomputable def charInvEquiv {q : ℕ} :
    DirichletCharacter ℂ q ≃ DirichletCharacter ℂ q where
  toFun χ := χ⁻¹
  invFun χ := χ⁻¹
  left_inv χ := by
    ext x
    simp
  right_inv χ := by
    ext x
    simp

/-- `stdAddChar (k·n) = e^{2πi n (k.val/q)}` for `k : ZMod q`, `n : ℕ`. -/
theorem stdAddChar_mul_natCast_eq_exp2pi {q : ℕ} [NeZero q] (k : ZMod q) (n : ℕ) :
    ZMod.stdAddChar (k * (n : ZMod q)) =
      exp2pi ((n : ℝ) * ((k.val : ℝ) / (q : ℝ))) := by
  have hcast : k * (n : ZMod q) = ((((n * k.val : ℕ) : ℤ)) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [hcast, ZMod.stdAddChar_coe, exp2pi]
  congr 1
  push_cast
  ring

/-- Fourier inversion formula for a primitive character, in norm form:
`‖∑_n a_nχ(n)‖² = (1/q)‖∑_k χ⁻¹(-k)Â(k)‖²`. -/
theorem norm_sum_char_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) (a : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2 =
      (1 / (q : ℝ)) * ‖∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N a k‖ ^ 2 := by
  have hχn : ∀ m : ZMod q, χ m = (q : ℂ)⁻¹ * ∑ k : ZMod q,
      ZMod.stdAddChar (k * m) * (χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar) := by
    intro m
    have h := congrFun (LinearEquiv.symm_apply_apply ZMod.dft χ) m
    rw [← h, ZMod.invDFT_apply]
    simp only [smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum hχ k]
  have hS : (∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)) =
      ((q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) *
        ∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N a k := by
    calc (∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q))
        = ∑ n ∈ Finset.Icc 1 N, ∑ k : ZMod q,
            ((q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) *
              (χ⁻¹ (-k) * (a n * ZMod.stdAddChar (k * (n : ZMod q)))) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [hχn, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = ∑ k : ZMod q, ∑ n ∈ Finset.Icc 1 N,
            ((q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) *
              (χ⁻¹ (-k) * (a n * ZMod.stdAddChar (k * (n : ZMod q)))) :=
          Finset.sum_comm
      _ = ∑ k : ZMod q, ((q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) *
            (χ⁻¹ (-k) * ∑ n ∈ Finset.Icc 1 N,
              a n * ZMod.stdAddChar (k * (n : ZMod q))) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = ((q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) *
            ∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N a k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          have e : (∑ n ∈ Finset.Icc 1 N,
              a n * ZMod.stdAddChar (k * (n : ZMod q))) = additiveFourier N a k := by
            unfold additiveFourier
            apply Finset.sum_congr rfl
            intro n _
            rw [stdAddChar_mul_natCast_eq_exp2pi]
          rw [e]
  rw [hS, norm_mul, mul_pow]
  have hτ : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
    rw [DirichletCharacter.norm_gaussSum_stdAddChar hχ,
      Real.sq_sqrt (by positivity)]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hcoef : ‖(q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar‖ ^ 2 = 1 / (q : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, hτ]
    field_simp
  rw [hcoef]

/-- **Primitive-to-additive transfer at fixed modulus:**
`∑^*_χ ‖∑_n a_nχ(n)‖² ≤ ∑_{u unit} ‖Â(u)‖²`. -/
theorem sum_primitive_le_additive {q : ℕ} [NeZero q] (N : ℕ) (a : ℕ → ℂ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2) ≤
      ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
        ‖additiveFourier N a u‖ ^ 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hper : ∀ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2 =
        (1 / (q : ℝ)) * ‖∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N a k‖ ^ 2 := by
    intro χ hχmem
    exact norm_sum_char_eq (Finset.mem_filter.mp hχmem).2 N a
  have hall : (∑ χ : DirichletCharacter ℂ q,
        ‖∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N a k‖ ^ 2) =
      ∑ χ : DirichletCharacter ℂ q,
        ‖∑ k : ZMod q, additiveFourier N a (-k) * χ k‖ ^ 2 := by
    have hneg : ∀ χ : DirichletCharacter ℂ q,
        (∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N a k) =
          ∑ k : ZMod q, χ⁻¹ k * additiveFourier N a (-k) := by
      intro χ
      exact Fintype.sum_equiv (Equiv.neg (ZMod q))
        (fun k => χ⁻¹ (-k) * additiveFourier N a k)
        (fun k => χ⁻¹ k * additiveFourier N a (-k))
        (fun k => by simp)
    calc (∑ χ : DirichletCharacter ℂ q,
          ‖∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N a k‖ ^ 2)
        = ∑ χ : DirichletCharacter ℂ q,
            ‖∑ k : ZMod q, χ⁻¹ k * additiveFourier N a (-k)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [hneg χ]
      _ = ∑ χ : DirichletCharacter ℂ q,
            ‖∑ k : ZMod q, additiveFourier N a (-k) * χ k‖ ^ 2 := by
          exact Fintype.sum_equiv charInvEquiv
            (fun χ => ‖∑ k : ZMod q, χ⁻¹ k * additiveFourier N a (-k)‖ ^ 2)
            (fun χ => ‖∑ k : ZMod q, additiveFourier N a (-k) * χ k‖ ^ 2)
            (fun χ => by
              congr 1
              congr 1
              apply Finset.sum_congr rfl
              intro k _
              show χ⁻¹ k * additiveFourier N a (-k) =
                additiveFourier N a (-k) * (charInvEquiv χ) k
              rw [charInvEquiv]
              simp only [Equiv.coe_fn_mk]
              ring)
  have hparseval : (∑ χ : DirichletCharacter ℂ q,
        ‖∑ k : ZMod q, additiveFourier N a (-k) * χ k‖ ^ 2) =
      (q.totient : ℝ) * ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
        ‖additiveFourier N a u‖ ^ 2 := by
    rw [parseval_zmod (fun k => additiveFourier N a (-k))]
    congr 1
    rw [← Finset.sum_filter]
    -- now both sides over the unit filter; reindex by negation
    symm
    apply Finset.sum_bij (fun u _ => -u)
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2.neg⟩
    · intro u _ v _ huv
      exact neg_injective huv
    · intro u hu
      rw [Finset.mem_filter] at hu
      exact ⟨-u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.neg⟩,
        neg_neg u⟩
    · intro u _
      simp
  have hU0 : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
      ‖additiveFourier N a u‖ ^ 2 :=
    Finset.sum_nonneg fun u _ => by positivity
  calc (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2)
      = (1 / (q : ℝ)) * ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N a k‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hper
    _ ≤ (1 / (q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          ‖∑ k : ZMod q, χ⁻¹ (-k) * additiveFourier N a k‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun χ _ _ => by positivity)
    _ = (1 / (q : ℝ)) * ((q.totient : ℝ) *
          ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
            ‖additiveFourier N a u‖ ^ 2) := by
        rw [hall, hparseval]
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
          ‖additiveFourier N a u‖ ^ 2 := by
        have hφ : (q.totient : ℝ) / (q : ℝ) ≤ 1 := by
          rw [div_le_one hqpos]
          exact_mod_cast Nat.totient_le q
        calc (1 / (q : ℝ)) * ((q.totient : ℝ) *
              ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
                ‖additiveFourier N a u‖ ^ 2)
            = ((q.totient : ℝ) / (q : ℝ)) *
                ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
                  ‖additiveFourier N a u‖ ^ 2 := by ring
          _ ≤ 1 * ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
                ‖additiveFourier N a u‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hφ hU0
          _ = ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
                ‖additiveFourier N a u‖ ^ 2 := one_mul _

/-- Reindex the unit sum over `ZMod q` by natural representatives `a < q`. -/
theorem sum_filter_unit_additiveFourier_eq {q : ℕ} [NeZero q] (N : ℕ) (a : ℕ → ℂ) :
    (∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
      ‖additiveFourier N a u‖ ^ 2) =
      ∑ a0 ∈ (Finset.range q).filter (fun a0 : ℕ => Nat.Coprime a0 q),
        ‖∑ n ∈ Finset.Icc 1 N,
          a n * exp2pi ((n : ℝ) * ((a0 : ℝ) / (q : ℝ)))‖ ^ 2 := by
  apply Finset.sum_bij (fun u _ => u.val)
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_filter, Finset.mem_range]
    have hcop : Nat.Coprime u.val q := by
      have hunit : IsUnit (u.val : ZMod q) := by
        rw [ZMod.natCast_zmod_val]; exact hu.2
      exact (ZMod.isUnit_iff_coprime u.val q).mp hunit
    exact ⟨ZMod.val_lt u, hcop⟩
  · intro u _ v _ huv
    calc u = (u.val : ZMod q) := (ZMod.natCast_zmod_val u).symm
      _ = (v.val : ZMod q) := by rw [huv]
      _ = v := ZMod.natCast_zmod_val v
  · intro a0 ha0
    rw [Finset.mem_filter, Finset.mem_range] at ha0
    exact ⟨(a0 : ZMod q),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ZMod.isUnit_iff_coprime a0 q).mpr ha0.2⟩,
      ZMod.val_cast_of_lt ha0.1⟩
  · intro u _
    unfold additiveFourier
    rfl

/-- **Large sieve with logarithmic loss (explicit constant `C = 3`):**
`∑_{q≤Q} ∑^*_{χ mod q} ‖∑_{n≤N} a_nχ(n)‖²
  ≤ 3 (N + Q²) log(Q+2) ∑_{n≤N} ‖a_n‖²`.
The sharp form (absolute `C` with no logarithm) is not proved; the
logarithm is the loss in the absolute-value Hilbert row bound
`∑_{s≠r} 1/dist ≪ Q² log Q` (see module docstring). -/
theorem largeSieve_prim_log (Q N : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
      else 0)
      ≤ 3 * ((N : ℝ) + (Q : ℝ) ^ 2) * Real.log ((Q : ℝ) + 2) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hAann : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  by_cases hQ0 : Q = 0
  · subst hQ0
    have hempty : Finset.Icc 1 0 = (∅ : Finset ℕ) :=
      Finset.Icc_eq_empty (by norm_num)
    rw [hempty]
    simp only [Finset.sum_empty]
    positivity
  · have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0
    have hper : ∀ q ∈ Finset.Icc 1 Q,
        (∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
          else 0) ≤
          ∑ a0 ∈ (Finset.range q).filter (fun a0 : ℕ => Nat.Coprime a0 q),
            ‖∑ n ∈ Finset.Icc 1 N,
              a n * exp2pi ((n : ℝ) * ((a0 : ℝ) / (q : ℝ)))‖ ^ 2 := by
      intro q hq
      have : NeZero q := ⟨by
        have := (Finset.mem_Icc.mp hq).1; omega⟩
      calc (∑ χ : DirichletCharacter ℂ q,
            if χ.IsPrimitive then
              ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
            else 0)
          = ∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2 := by
            rw [Finset.sum_filter]
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
              ‖additiveFourier N a u‖ ^ 2 :=
            sum_primitive_le_additive N a
        _ = ∑ a0 ∈ (Finset.range q).filter (fun a0 : ℕ => Nat.Coprime a0 q),
              ‖∑ n ∈ Finset.Icc 1 N,
                a n * exp2pi ((n : ℝ) * ((a0 : ℝ) / (q : ℝ)))‖ ^ 2 :=
            sum_filter_unit_additiveFourier_eq N a
    have hsigma : (∑ q ∈ Finset.Icc 1 Q,
          ∑ a0 ∈ (Finset.range q).filter (fun a0 : ℕ => Nat.Coprime a0 q),
            ‖∑ n ∈ Finset.Icc 1 N,
              a n * exp2pi ((n : ℝ) * ((a0 : ℝ) / (q : ℝ)))‖ ^ 2) =
        ∑ p ∈ fareyPoints Q,
          ‖∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * fareyLam p)‖ ^ 2 := by
      rw [fareyPoints, Finset.sum_sigma']
      apply Finset.sum_congr rfl
      intro p _
      unfold fareyLam
      rfl
    -- factor bound: `N + Q²H_{Q²} ≤ 3(N+Q²)log(Q+2)`
    have hQposℝ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
    have hHsum : (∑ j ∈ Finset.Icc 1 (Q ^ 2), (j : ℝ)⁻¹) =
        ((harmonic (Q ^ 2) : ℚ) : ℝ) := by
      simp [harmonic_eq_sum_Icc]
    have hHle : (∑ j ∈ Finset.Icc 1 (Q ^ 2), (j : ℝ)⁻¹) ≤
        1 + 2 * Real.log (Q : ℝ) := by
      have h1 := harmonic_le_one_add_log (Q ^ 2)
      rw [hHsum]
      have hlogpow : Real.log (((Q ^ 2 : ℕ) : ℝ)) = 2 * Real.log (Q : ℝ) := by
        push_cast
        rw [Real.log_pow]
        simp
      rw [hlogpow] at h1
      exact h1
    have hlog1 : (1 : ℝ) ≤ Real.log ((Q : ℝ) + 2) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have hQ3 : (3 : ℝ) ≤ (Q : ℝ) + 2 := by
        have h1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        linarith [h1]
      have hexp : Real.exp 1 < 3 :=
        lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith [hexp, hQ3]
    have hlogQle : Real.log (Q : ℝ) ≤ Real.log ((Q : ℝ) + 2) :=
      Real.log_le_log hQposℝ (by linarith)
    have hfactor : (N : ℝ) + (Q : ℝ) ^ 2 *
          ∑ j ∈ Finset.Icc 1 (Q ^ 2), (j : ℝ)⁻¹ ≤
        3 * ((N : ℝ) + (Q : ℝ) ^ 2) * Real.log ((Q : ℝ) + 2) := by
      have hQ2nn : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := by positivity
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
      have hstep1 : (Q : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 (Q ^ 2), (j : ℝ)⁻¹ ≤
          (Q : ℝ) ^ 2 * (3 * Real.log ((Q : ℝ) + 2)) := by
        apply mul_le_mul_of_nonneg_left _ hQ2nn
        linarith [hHle, hlog1, hlogQle]
      have hstep2 : (N : ℝ) ≤ (N : ℝ) * (3 * Real.log ((Q : ℝ) + 2)) := by
        calc (N : ℝ) = (N : ℝ) * 1 := by ring
          _ ≤ (N : ℝ) * (3 * Real.log ((Q : ℝ) + 2)) := by
              apply mul_le_mul_of_nonneg_left _ hNnn
              linarith [hlog1]
      have hsumle := add_le_add hstep2 hstep1
      have heq : (N : ℝ) * (3 * Real.log ((Q : ℝ) + 2)) +
            (Q : ℝ) ^ 2 * (3 * Real.log ((Q : ℝ) + 2)) =
          3 * ((N : ℝ) + (Q : ℝ) ^ 2) * Real.log ((Q : ℝ) + 2) := by ring
      linarith [hsumle, heq ▸ hsumle]
    calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
          else 0)
        ≤ ∑ q ∈ Finset.Icc 1 Q,
            ∑ a0 ∈ (Finset.range q).filter (fun a0 : ℕ => Nat.Coprime a0 q),
              ‖∑ n ∈ Finset.Icc 1 N,
                a n * exp2pi ((n : ℝ) * ((a0 : ℝ) / (q : ℝ)))‖ ^ 2 :=
          Finset.sum_le_sum hper
      _ = ∑ p ∈ fareyPoints Q,
            ‖∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * fareyLam p)‖ ^ 2 := hsigma
      _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2 *
            ∑ j ∈ Finset.Icc 1 (Q ^ 2), (j : ℝ)⁻¹) *
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
          additive_farey_le Q N a
      _ ≤ (3 * ((N : ℝ) + (Q : ℝ) ^ 2) * Real.log ((Q : ℝ) + 2)) *
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfactor hAann

end ProofGen.Erdos479
