module

public import ProofGen.Erdos479.Phase152GammaDecay
public import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Erdős Problem 479: Phase 154 — Localized interpolation (tier C)

**Gate outcome (read first).** Tier (A) (sharp width
`1 - c/log(|t|+2)`) and tier (B) (improved width `(log|t|)^{-9}`)
are **not** proved in this file. What is proved here is exactly:

* `pow_add_two_mul_exp_neg_sq_le`: the polynomial–Gaussian bound
  `(|t|+2)^k·exp(-(t-t₀)²) ≤ (2^k·k!)·(|t₀|+2)^k`;
* `norm_exp_sq_sub`, `sq_sub_le_one`: elementary helper identities;
* `norm_le_of_boundary_poly_gauss` (tier C, localized interpolation):
  for an entire `f` on the strip `0 ≤ Re z ≤ 1` satisfying an
  a priori exponential bound `‖f z‖ ≤ A·exp(C·|Im z|)` in the strip
  and polynomial boundary bounds `‖f‖ ≤ A₀·(|t|+2)^k` on both
  boundary lines, one gets `‖f z₀‖ ≤ C(A₀,k)·(|Im z₀|+2)^k` at every
  `z₀` in the strip. The proof applies Mathlib's
  Phragmén–Lindelöf principle
  `PhragmenLindelof.vertical_strip`
  (`Mathlib/Analysis/Complex/PhragmenLindelof.lean:275`) — whose
  hypotheses are boundary bounds by a constant and double-exponential
  growth `f =O[...] fun z ↦ exp(B·exp(c·|Im z|))`, `c < π/(b-a)` —
  to the Gaussian-damped function
  `g(z) = f(z)·exp((z-z₀)²)`. The damping makes `g` bounded on the
  whole strip (hence of admissible growth) and makes its boundary
  suprema finite and `≲ (|Im z₀|+2)^k`: this replaces the
  `BddAbove` hypothesis of Mathlib's Hadamard three-lines theorem
  (`Complex.norm_le_interp_of_mem_verticalClosedStrip'`,
  Hadamard.lean:611), which is unavailable for ζ (unbounded as
  `|Im z| → ∞`, and singular at `z = 1`).

**Remaining gaps for tier (B)/(A) (honest; none of the following is
in this file).** (i) No entire extension `G(z) = (z-1)ζ(z)` (value
`1` at `z = 1`) is defined here, and no a priori strip bound for it
is proved; Phragmén–Lindelöf as used above yields only a
supremum bound with the *same* polynomial exponent `k` throughout
the strip, with no `σ`-dependent sharpening near `Re z = 1`.
Tier (B) (width `(log|t|)^{-9}` via a derivative bound
`≪ (log|t|)²` near `Re s = 1`) needs the σ-dependent three-lines
interpolation on `[0,1]` between the distinct boundary exponents
for `G` (`Re = 0`: `≲ |t|^{3/2}log|t|`; `Re = 1`: `≲ |t|·log|t|`),
fed by Phase 153's strip-piece bounds. Tier (A) (sharp
`1/log|t|`) would additionally need a `D(t) ≪ log|t|`-type input
(indeed `D(t) = O(1)` in the Phase 151 assembly as stated), which
is in neither Mathlib nor this file. No zero-free region is
claimed in this phase.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- **Polynomial–Gaussian bound:** for `y = t - t₀`,
`(|t|+2)^k·exp(-(t-t₀)²) ≤ (2^k·k!)·(|t₀|+2)^k`, since
`|t|+2 ≤ (|t₀|+2)(1+|y|)` and `(1+|y|)^k·exp(-y²) ≤ 2^k·k!`
(for `|y| ≤ 1` trivially; for `|y| ≥ 1` from
`Real.pow_div_factorial_le_exp`: `(y²)^k/k! ≤ exp(y²)` and
`|y|^k ≤ (y²)^k`). -/
theorem pow_add_two_mul_exp_neg_sq_le {t t₀ : ℝ} (k : ℕ) :
    (|t| + 2) ^ k * Real.exp (-(t - t₀) ^ 2)
      ≤ (2 ^ k * (k.factorial : ℝ)) * (|t₀| + 2) ^ k := by
  set y : ℝ := t - t₀ with hydef
  have hbase : |t| + 2 ≤ (|t₀| + 2) * (1 + |y|) := by
    have h1 : |t| ≤ |t₀| + |y| := by
      have h : t = t₀ + y := by rw [hydef]; ring
      rw [h]
      exact abs_add_le t₀ y
    have h2 : |y| ≤ |y| * (|t₀| + 2) := by
      have h3 : (1 : ℝ) ≤ |t₀| + 2 := by
        have := abs_nonneg t₀
        linarith
      calc |y| = |y| * 1 := (mul_one _).symm
        _ ≤ |y| * (|t₀| + 2) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg y)
    nlinarith [h1, h2, abs_nonneg t₀]
  have hgauss : (1 + |y|) ^ k * Real.exp (-y ^ 2) ≤ 2 ^ k * (k.factorial : ℝ) := by
    by_cases hy1 : |y| ≤ 1
    · calc (1 + |y|) ^ k * Real.exp (-y ^ 2)
          ≤ (2 : ℝ) ^ k * 1 := by
            apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
            · exact pow_le_pow_left₀ (by positivity) (by linarith [hy1]) k
            · rw [Real.exp_le_one_iff]
              nlinarith [sq_nonneg y]
        _ ≤ 2 ^ k * (k.factorial : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact_mod_cast Nat.factorial_pos k
    · push Not at hy1
      have hfact : (y ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (y ^ 2) :=
        Real.pow_div_factorial_le_exp (y ^ 2) (sq_nonneg y) k
      have hfact' : (y ^ 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (y ^ 2) := by
        have hpos : (0 : ℝ) < (k.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos k
        exact ((div_le_iff₀ hpos).mp hfact).trans_eq (mul_comm _ _)
      have hpowle : |y| ^ k ≤ (y ^ 2) ^ k := by
        calc |y| ^ k ≤ |y| ^ (2 * k) :=
              pow_le_pow_right₀ hy1.le (by omega)
          _ = (y ^ 2) ^ k := by rw [pow_mul, sq_abs]
      have hkey : |y| ^ k * Real.exp (-y ^ 2) ≤ (k.factorial : ℝ) := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        have h := hpowle.trans hfact'
        linarith [h]
      calc (1 + |y|) ^ k * Real.exp (-y ^ 2)
          ≤ (2 * |y|) ^ k * Real.exp (-y ^ 2) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by linarith [hy1.le]) k)
              (Real.exp_pos _).le
        _ = 2 ^ k * (|y| ^ k * Real.exp (-y ^ 2)) := by
            rw [mul_pow]; ring
        _ ≤ 2 ^ k * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
  calc (|t| + 2) ^ k * Real.exp (-(t - t₀) ^ 2)
      ≤ ((|t₀| + 2) ^ k * (1 + |y|) ^ k) * Real.exp (-y ^ 2) := by
        have hpow : (|t| + 2) ^ k ≤ (|t₀| + 2) ^ k * (1 + |y|) ^ k := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hbase k
        exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (|t₀| + 2) ^ k * ((1 + |y|) ^ k * Real.exp (-y ^ 2)) := by ring
    _ ≤ (|t₀| + 2) ^ k * (2 ^ k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hgauss (by positivity)
    _ = (2 ^ k * (k.factorial : ℝ)) * (|t₀| + 2) ^ k := by ring

/-- `‖exp((z-z₀)²)‖ = exp((Re z-Re z₀)² - (Im z-Im z₀)²)`. -/
theorem norm_exp_sq_sub (z z₀ : ℂ) :
    ‖Complex.exp ((z - z₀) ^ 2)‖
      = Real.exp ((z.re - z₀.re) ^ 2 - (z.im - z₀.im) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]

/-- `(σ-σ₀)² ≤ 1` for `σ, σ₀ ∈ [0,1]`. -/
theorem sq_sub_le_one {σ σ₀ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hσ₀ : 0 ≤ σ₀) (hσ₀1 : σ₀ ≤ 1) : (σ - σ₀) ^ 2 ≤ 1 := by
  have h : |σ - σ₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc (σ - σ₀) ^ 2 = |σ - σ₀| ^ 2 := (sq_abs _).symm
    _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 1 := by norm_num

/-- **Localized interpolation (tier C):** an entire `f` with an
a priori exponential bound `A·exp(C·|Im z|)` in the strip
`0 ≤ Re z ≤ 1` and polynomial boundary bounds
`A₀·(|t|+2)^k` on both boundary lines satisfies
`‖f z₀‖ ≤ (A₀·e·2^k·k!)·(|Im z₀|+2)^k` in the strip.
Proof: apply `PhragmenLindelof.vertical_strip`
(PhragmenLindelof.lean:275) to the Gaussian-damped
`g(z) = f(z)·exp((z-z₀)²)`. Damping makes `g` bounded in the strip
(from the a priori bound, since `C|t|-(t-t₀)² ≤ C|t₀|+C²/4`), hence
of admissible double-exponential growth, and makes its boundary
suprema `≤ A₀·e·2^k·k!·(|Im z₀|+2)^k` by
`pow_add_two_mul_exp_neg_sq_le`. This avoids the `BddAbove`
hypothesis of Hadamard three-lines (Hadamard.lean:611). -/
theorem norm_le_of_boundary_poly_gauss {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {A C A0 : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hA0 : 0 ≤ A0) {k : ℕ}
    (hprior : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖f z‖ ≤ A * Real.exp (C * |z.im|))
    (hb0 : ∀ t : ℝ, ‖f (Complex.I * (t : ℂ))‖ ≤ A0 * (|t| + 2) ^ k)
    (hb1 : ∀ t : ℝ, ‖f (1 + Complex.I * (t : ℂ))‖ ≤ A0 * (|t| + 2) ^ k)
    {z0 : ℂ} (hz0 : 0 ≤ z0.re) (hz1 : z0.re ≤ 1) :
    ‖f z0‖ ≤ (A0 * Real.exp 1 * (2 ^ k * (k.factorial : ℝ))) * (|z0.im| + 2) ^ k := by
  set g : ℂ → ℂ := fun z => f z * Complex.exp ((z - z0) ^ 2) with hgdef
  set M : ℝ := A * Real.exp (1 + C * |z0.im| + C ^ 2 / 4) with hMdef
  have hMnn : 0 ≤ M := mul_nonneg hA (Real.exp_pos _).le
  have hgnorm : ∀ z : ℂ, ‖g z‖
      = ‖f z‖ * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2) := by
    intro z
    show ‖f z * Complex.exp ((z - z0) ^ 2)‖ = _
    rw [norm_mul, norm_exp_sq_sub]
  have hexp_arg : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      C * |z.im| + ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ 1 + C * |z0.im| + C ^ 2 / 4 := by
    intro z hre0 hre1
    have hσ : (z.re - z0.re) ^ 2 ≤ 1 := sq_sub_le_one hre0 hre1 hz0 hz1
    have h1 : |z.im| ≤ |z0.im| + |z.im - z0.im| := by
      have h : |z.im| = |z0.im + (z.im - z0.im)| := by
        congr 1
        ring
      rw [h]
      exact abs_add_le z0.im (z.im - z0.im)
    have h2 : C * |z.im - z0.im| - |z.im - z0.im| ^ 2 ≤ C ^ 2 / 4 := by
      nlinarith [sq_nonneg (2 * |z.im - z0.im| - C)]
    have hquad : C * |z.im| - (z.im - z0.im) ^ 2 ≤ C * |z0.im| + C ^ 2 / 4 := by
      have h3 : C * |z.im| ≤ C * |z0.im| + C * |z.im - z0.im| := by
        have h := mul_le_mul_of_nonneg_left h1 hC
        linarith [h]
      rw [← sq_abs (z.im - z0.im)]
      linarith [h2, h3]
    linarith [hσ, hquad]
  have hgstrip : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ M := by
    intro z hre0 hre1
    rw [hgnorm]
    refine (mul_le_mul (hprior z hre0 hre1) le_rfl (Real.exp_pos _).le
      (mul_nonneg hA (Real.exp_pos _).le)).trans ?_
    rw [hMdef]
    have h := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hexp_arg z hre0 hre1)) hA
    calc A * Real.exp (C * |z.im|) * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        = A * Real.exp (C * |z.im|
            + ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ A * Real.exp (1 + C * |z0.im| + C ^ 2 / 4) := h
  have hgD : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo 0 1) := by
    apply Differentiable.diffContOnCl
    exact hf.mul (Complex.differentiable_exp.comp
      ((differentiable_id.sub_const z0).pow 2))
  have hgrowth : ∃ c < Real.pi / (1 - 0 : ℝ), ∃ B,
      g =O[Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop
        ⊓ Filter.principal (Complex.re ⁻¹' Set.Ioo 0 1)]
        (fun z => Real.exp (B * Real.exp (c * |z.im|))) := by
    refine ⟨1, ?_, 1, ?_⟩
    · simp only [sub_zero, div_one]
      linarith [Real.pi_gt_three]
    · rw [Asymptotics.isBigO_iff]
      refine ⟨M, ?_⟩
      rw [Filter.eventually_inf_principal]
      apply Filter.Eventually.of_forall
      intro z hz
      simp only [Set.mem_preimage, Set.mem_Ioo] at hz
      have h1le : (1 : ℝ) ≤ ‖Real.exp (1 * Real.exp (1 * |z.im|))‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.one_le_exp_iff.mpr
        positivity
      calc ‖g z‖ ≤ M := hgstrip z hz.1.le hz.2.le
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * ‖Real.exp (1 * Real.exp (1 * |z.im|))‖ :=
            mul_le_mul_of_nonneg_left h1le hMnn
  set Bnd : ℝ := A0 * Real.exp 1 * (2 ^ k * (k.factorial : ℝ)) * (|z0.im| + 2) ^ k
    with hBnddef
  have hbnd : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → ‖g z‖ ≤ Bnd := by
    intro z hz
    have hz_eq : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [mul_comm ((z.im : ℝ) : ℂ) Complex.I]
    have hfb : ‖f z‖ ≤ A0 * (|z.im| + 2) ^ k := by
      rcases hz with h0 | h1
      · rw [hz_eq, h0]
        simpa using hb0 z.im
      · rw [hz_eq, h1]
        simpa using hb1 z.im
    have hσdiff : (z.re - z0.re) ^ 2 ≤ 1 := by
      rcases hz with h0 | h1
      · rw [h0]
        exact sq_sub_le_one (le_refl 0) (by norm_num) hz0 hz1
      · rw [h1]
        exact sq_sub_le_one (by norm_num) (le_refl 1) hz0 hz1
    rw [hgnorm]
    calc ‖f z‖ * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ (A0 * (|z.im| + 2) ^ k) * Real.exp (1 - (z.im - z0.im) ^ 2) :=
          mul_le_mul hfb (Real.exp_le_exp.mpr (by linarith [hσdiff]))
            (Real.exp_pos _).le (mul_nonneg hA0 (by positivity))
      _ = (A0 * Real.exp 1) * ((|z.im| + 2) ^ k
            * Real.exp (-(z.im - z0.im) ^ 2)) := by
          rw [show (1 : ℝ) - (z.im - z0.im) ^ 2
              = 1 + (-(z.im - z0.im) ^ 2) by ring, Real.exp_add]
          ring
      _ ≤ (A0 * Real.exp 1) * ((2 ^ k * (k.factorial : ℝ)) * (|z0.im| + 2) ^ k) :=
          mul_le_mul_of_nonneg_left (pow_add_two_mul_exp_neg_sq_le (t := z.im) (t₀ := z0.im) k)
            (mul_nonneg hA0 (Real.exp_pos _).le)
      _ = Bnd := by rw [hBnddef]; ring
  have hPL := PhragmenLindelof.vertical_strip (f := g) (a := 0) (b := 1)
    (C := Bnd) (z := z0) hgD hgrowth
    (fun z hz => hbnd z (Or.inl hz)) (fun z hz => hbnd z (Or.inr hz)) hz0 hz1
  have hg0 : g z0 = f z0 := by simp [hgdef]
  rw [hg0] at hPL
  refine hPL.trans_eq ?_
  rw [hBnddef]

end ProofGen.Erdos479
