module

public import ProofGen.Erdos479.Phase219LogPrincipal
public import ProofGen.Erdos479.Phase195ZetaLogDeriv
public import ProofGen.Erdos479.Phase182ZeroFn
public import ProofGen.Erdos479.Phase234PsiRate
public import ProofGen.Erdos479.Phase179PerronRect
public import ProofGen.Erdos479.Phase199PsiRateAssembly

/-!
# Phase 238: the `ψ₁` (Riesz-kernel) route to the `ψ`-rate

## Mathematical content

`ψ₁(x) = ∫₀^x ψ(t) dt = ∑_{n ≤ x} Λ(n) (x − n)` is the second Chebyshev function.
Its Mellin transform has the *rational* kernel

`ψ₁(x) = (1/2πi) ∫_{c} −(ζ′/ζ)(s) · x^{s+1}/(s(s+1)) ds`  (`c > 1`),

so a single rectangle shift (`s = 1` gives the residue `x²/2`; the kernel poles at
`s = 0, −1` are outside a rectangle with left edge `σ₀ > 0`; zeros contribute
`−x^{ρ+1}/(ρ(ρ+1))`) yields `ψ₁(x) = x²/2 + O(x²/log^A x)` for any `A`, using only
`N(T) ≪ T log T` (Phase 182) and the zero-free region (Phase 219). The unsmoothing
sandwich with `Δ = x/log²x` and monotonicity of `ψ` loses only `min(A−2, 2)`
powers of `log`, so `A ≥ 4` gives the target `ψ`-rate `psiRate173`.

This file is the Phase 238 formalisation of
`research/accelerators/LITERATURE_FINDINGS.md` Round 3A, route (b).

## What is fully proved in this file

* `psiOne238`: the definition `ψ₁(x) = ∑_{n ≤ x} Λ(n)(x−n)`.
* `psiOne238_eq_integral`: the integral representation `ψ₁(x) = ∫₀^x ψ(t) dt`
  for `x ≥ 0` (so the definition is the second Chebyshev function).
* `psiOne238_nonneg`, `psiOne238_mono`: `ψ₁` is nonnegative and monotone.
* `Chebyshev.psi_eq_sum_Icc_one`: `ψ x = ∑_{n ≤ x} Λ(n)` in `Icc 1` form.
* `psiOne238_sub_self`, `psiOne238_sub_self_le`: the monotonicity sandwich
  `h·ψ(x) ≤ ψ₁(x+h) − ψ₁(x)` and `ψ₁(x) − ψ₁(x−h) ≤ h·ψ(x)`.
* `psiNat173_eq_Chebyshev_psi`: `psiNat173 X = ψ X` for `X : ℕ`.
* `psiRate173_of_psiOneRate238`: the unsmoothing sandwich
  `PsiOneRate238 A → psiRate173` for `A ≥ 4`.
* `mellinIntegrand238_hasSum`: the `ψ₁` Mellin kernel is the `Λ`-series
  `Σ_n Λ(n) n^{−s} · x^{s+1}/(s(s+1))` on `Re s > 1` (first step of milestone 1).
* `MellinIdentity238` (as `mellinIdentity238`): the Mellin/Perron identity for
  `ψ₁` at `c = 2`, with integrability of the vertical integrand.

## Named open milestones (Props, not axioms)

* `RectangleShift238` (milestone 2): the rectangle shift identity with residue
  `x²/2` at `s = 1` and `−x^{ρ+1}/(ρ(ρ+1))` at each zero in the rectangle.
* `PsiOneRate238 A` (milestone 3): `ψ₁(x) = x²/2 + O(x²/log^A x)`, obtained from
  the boundary estimates: `exists_sharpWidth173_unconditional219` (zero-free
  region), `norm_logDeriv_riemannZeta_le195` (log-derivative bound),
  `zeroCount182` (`N(T) ≪ T log T`) and the weighted zero sums of Phase 234
  (`weightedZeroCount234_le`, `weightedInvNormPartial234_le`).

Erdős 479 remains open; no infinitude is claimed. No `sorry`/`admit`/axiom/
`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The second Chebyshev function `ψ₁` -/

/-- `ψ₁(x) = ∑_{n ≤ x} Λ(n)·(x − n) = ∫₀^x ψ(t) dt` for `x ≥ 0`: the second
Chebyshev function. -/
noncomputable def psiOne238 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - n)

/-- For `x < 1` the defining sum is empty. -/
theorem psiOne238_of_lt_one {x : ℝ} (hx : x < 1) : psiOne238 x = 0 := by
  rw [psiOne238]
  have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  simp [h0]

/-- `ψ₁(0) = 0`. -/
@[simp]
theorem psiOne238_zero : psiOne238 0 = 0 :=
  psiOne238_of_lt_one zero_lt_one

/-- `ψ₁` is nonnegative on `[0, ∞)`: every term `Λ(n)(x − n)` with `n ≤ x` is `≥ 0`. -/
theorem psiOne238_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psiOne238 x := by
  rw [psiOne238]
  refine Finset.sum_nonneg fun n hn => ?_
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnx : (n : ℝ) ≤ x :=
    le_trans (by exact_mod_cast hn2) (Nat.floor_le hx)
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)

/-- `ψ₁` is monotone: the index set grows and each term `Λ(n)(x − n)` is
nondecreasing in `x` (with nonnegative coefficient). -/
theorem psiOne238_mono : Monotone psiOne238 := by
  intro x y hxy
  rw [psiOne238, psiOne238]
  have hmm : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - n)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (y - n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (by linarith) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n * (y - n) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmm) ?_
        intro n hn hn'
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn2 : n ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp hn).2
        have hy0 : 0 ≤ y := by
          by_contra hneg
          push Not at hneg
          have h0 : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        have hny : (n : ℝ) ≤ y :=
          le_trans (by exact_mod_cast hn2) (Nat.floor_le hy0)
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)

/-! ## 2. `ψ` as a sum over `Icc 1` -/

/-- `ψ(x) = ∑_{n ∈ Icc 1 ⌊x⌋} Λ(n)`: the `Ioc 0`/`Icc 0` definition of
`Chebyshev.psi` rewritten over `Icc 1` (using `Λ 0 = 0`). -/
theorem Chebyshev.psi_eq_sum_Icc_one (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc]
  have h : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp), lam_apply_zero173, zero_add]

/-! ## 3. The monotonicity sandwich for `ψ₁` -/

/-- **Upper half of the sandwich:** `h·ψ(x) ≤ ψ₁(x+h) − ψ₁(x)` for `h > 0`, `x ≥ 0`.
Since `ψ₁` has the right derivative `ψ`, this is `∫_x^{x+h} ψ ≥ h·ψ(x)` by
monotonicity of `ψ`; here it is proved directly from the defining sums. -/
theorem psiOne238_sub_self {x h : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    h * Chebyshev.psi x ≤ psiOne238 (x + h) - psiOne238 x := by
  rw [psiOne238, psiOne238, Chebyshev.psi_eq_sum_Icc_one]
  set m := ⌊x⌋₊
  set m' := ⌊x + h⌋₊
  have hmm : m ≤ m' := Nat.floor_mono (by linarith)
  have hsplit : ∑ n ∈ Finset.Icc 1 m',
        (if n ≤ m then ArithmeticFunction.vonMangoldt n * (x - n) else 0)
      = ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n * (x - n) := by
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hpoint : ∀ n ∈ Finset.Icc 1 m',
      (if n ≤ m then ArithmeticFunction.vonMangoldt n * h else 0) ≤
        ArithmeticFunction.vonMangoldt n * (x + h - n) -
          (if n ≤ m then ArithmeticFunction.vonMangoldt n * (x - n) else 0) := by
    intro n hn
    have hnle : n ≤ m' := (Finset.mem_Icc.mp hn).2
    have hn' : (n : ℝ) ≤ x + h :=
      le_trans (by exact_mod_cast hnle) (Nat.floor_le (by linarith))
    split_ifs with hnm
    · have : ArithmeticFunction.vonMangoldt n * (x + h - n) -
          ArithmeticFunction.vonMangoldt n * (x - n) = ArithmeticFunction.vonMangoldt n * h := by
        ring
      linarith
    · have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n * (x + h - n) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
      simpa using h0
  have hstep : h * ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ Finset.Icc 1 m', (if n ≤ m then ArithmeticFunction.vonMangoldt n * h else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    rw [show (Finset.Icc 1 m').filter (fun n => n ≤ m) = Finset.Icc 1 m from by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega]
    exact Finset.sum_congr rfl fun n _ => by ring
  calc h * ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ Finset.Icc 1 m', (if n ≤ m then ArithmeticFunction.vonMangoldt n * h else 0) :=
        hstep
    _ ≤ ∑ n ∈ Finset.Icc 1 m', (ArithmeticFunction.vonMangoldt n * (x + h - n) -
          (if n ≤ m then ArithmeticFunction.vonMangoldt n * (x - n) else 0)) :=
        Finset.sum_le_sum hpoint
    _ = ∑ n ∈ Finset.Icc 1 m', ArithmeticFunction.vonMangoldt n * (x + h - n) -
          ∑ n ∈ Finset.Icc 1 m',
            (if n ≤ m then ArithmeticFunction.vonMangoldt n * (x - n) else 0) :=
        Finset.sum_sub_distrib _ _
    _ = ∑ n ∈ Finset.Icc 1 m', ArithmeticFunction.vonMangoldt n * (x + h - n) -
          ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n * (x - n) := by
        rw [hsplit]

/-- **Lower half of the sandwich:** `ψ₁(x) − ψ₁(x−h) ≤ h·ψ(x)` for `0 < h ≤ x`.
This is `∫_{x−h}^x ψ ≤ h·ψ(x)` by monotonicity of `ψ`; proved from the sums. -/
theorem psiOne238_sub_self_le {x h : ℝ} (hh : 0 < h) (hx : h ≤ x) :
    psiOne238 x - psiOne238 (x - h) ≤ h * Chebyshev.psi x := by
  have hxh0 : 0 ≤ x - h := by linarith
  rw [psiOne238, psiOne238, Chebyshev.psi_eq_sum_Icc_one]
  set m := ⌊x⌋₊
  set m'' := ⌊x - h⌋₊
  have hmm : m'' ≤ m := Nat.floor_mono (by linarith)
  have hsplit : ∑ n ∈ Finset.Icc 1 m,
        (if n ≤ m'' then ArithmeticFunction.vonMangoldt n * (x - h - n) else 0)
      = ∑ n ∈ Finset.Icc 1 m'', ArithmeticFunction.vonMangoldt n * (x - h - n) := by
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hpoint : ∀ n ∈ Finset.Icc 1 m,
      ArithmeticFunction.vonMangoldt n * (x - n) -
          (if n ≤ m'' then ArithmeticFunction.vonMangoldt n * (x - h - n) else 0) ≤
        (if n ≤ m then ArithmeticFunction.vonMangoldt n * h else 0) := by
    intro n hn
    have hnm : n ≤ m := (Finset.mem_Icc.mp hn).2
    split_ifs with hn'
    · have : ArithmeticFunction.vonMangoldt n * (x - n) -
          ArithmeticFunction.vonMangoldt n * (x - h - n) =
          ArithmeticFunction.vonMangoldt n * h := by
        ring
      linarith
    · have hxnh : x - n ≤ h := by
        have hgt : x - h < (n : ℝ) := by
          by_contra hcon
          push Not at hcon
          have : n ≤ m'' := Nat.le_floor hcon
          omega
        linarith
      have hle : ArithmeticFunction.vonMangoldt n * (x - n) ≤
          ArithmeticFunction.vonMangoldt n * h :=
        mul_le_mul_of_nonneg_left hxnh ArithmeticFunction.vonMangoldt_nonneg
      simpa using hle
  calc ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n * (x - n) -
        ∑ n ∈ Finset.Icc 1 m'', ArithmeticFunction.vonMangoldt n * (x - h - n)
      = ∑ n ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt n * (x - n) -
          (if n ≤ m'' then ArithmeticFunction.vonMangoldt n * (x - h - n) else 0)) := by
        rw [Finset.sum_sub_distrib, hsplit]
    _ ≤ ∑ n ∈ Finset.Icc 1 m, (if n ≤ m then ArithmeticFunction.vonMangoldt n * h else 0) :=
        Finset.sum_le_sum hpoint
    _ = h * ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n := by
        rw [show ∑ n ∈ Finset.Icc 1 m, (if n ≤ m then ArithmeticFunction.vonMangoldt n * h else 0)
            = ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n * h from by
          refine Finset.sum_congr rfl fun n hn => ?_
          split_ifs with hnm
          · rfl
          · exact absurd (Finset.mem_Icc.mp hn).2 hnm]
        rw [← Finset.sum_mul, mul_comm]

/-! ## 4. Bridge to the Phase 173 target `psiNat173` -/

/-- `psiNat173 X = ψ X` for `X : ℕ`: both are `∑_{n ≤ X} Λ(n)` (with `Λ 0 = 0`). -/
theorem psiNat173_eq_Chebyshev_psi (X : ℕ) : psiNat173 X = Chebyshev.psi X := by
  rw [Chebyshev.psi_eq_sum_Icc_one, psiNat173, Nat.floor_natCast]

/-! ## 4.5 The integral representation `ψ₁(x) = ∫₀^x ψ` -/

/-- **The integral representation of `ψ₁`:** for `x ≥ 0`, `ψ₁(x) = ∫₀^x ψ(t) dt`.
On `(0, x]`, `ψ(t) = ∑_{n ≤ x} Λ(n)·1_{n ≤ t}`, so integrating termwise (finite sum)
gives `∑_{n ≤ x} Λ(n)·(x − n)`. -/
theorem psiOne238_eq_integral {x : ℝ} (hx : 0 ≤ x) :
    psiOne238 x = ∫ t in (0)..x, Chebyshev.psi t := by
  rw [psiOne238, intervalIntegral.integral_of_le hx]
  -- pointwise description of `ψ` on `(0, x]`
  have hfun : ∀ t ∈ Set.Ioc (0 : ℝ) x, Chebyshev.psi t =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n * (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have htx : t ≤ x := ht.2
    have hfl : ⌊t⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono htx
    rw [Chebyshev.psi_eq_sum_Icc]
    have h0 : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h0, Finset.sum_insert (by simp), lam_apply_zero173, zero_add]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hnt : (n : ℝ) ≤ t :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le ht0)
      rw [show (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t = 1 from
        Set.indicator_of_mem hnt _, mul_one]
    · intro n hn hn'
      have hnle : ¬ n ≤ ⌊t⌋₊ := fun hh =>
        hn' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hh⟩)
      have hnt : ¬ (n : ℝ) ≤ t := fun hh => hnle (Nat.le_floor hh)
      rw [Set.indicator_of_notMem hnt, mul_zero]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hfun]
  -- integrability of each summand on `(0, x]`
  have hInt : ∀ n : ℕ, MeasureTheory.Integrable
      (fun t : ℝ =>
        ArithmeticFunction.vonMangoldt n * (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t)
      (volume.restrict (Set.Ioc (0 : ℝ) x)) := by
    intro n
    have h1 : MeasureTheory.IntegrableOn
        (fun t : ℝ => (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t) (Set.Ioc (0 : ℝ) x) := by
      have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (0 : ℝ) x) :=
        MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      exact hconst.indicator measurableSet_Ici
    exact h1.const_mul _
  -- exchange the finite sum with the integral
  have hexchange : ∫ t in Set.Ioc (0 : ℝ) x,
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ∫ t in Set.Ioc (0 : ℝ) x, (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t := by
    have hex : ∀ s : Finset ℕ,
        MeasureTheory.Integrable (∑ n ∈ s, fun t : ℝ =>
          ArithmeticFunction.vonMangoldt n * (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t)
          (volume.restrict (Set.Ioc (0 : ℝ) x)) ∧
        ∫ t in Set.Ioc (0 : ℝ) x,
          (∑ n ∈ s, fun t : ℝ =>
            ArithmeticFunction.vonMangoldt n * (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t) t
        = ∑ n ∈ s, ArithmeticFunction.vonMangoldt n *
            ∫ t in Set.Ioc (0 : ℝ) x, (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨by simp, by simp⟩
      | insert a s ha ih =>
        obtain ⟨ihint, iheq⟩ := ih
        have hIns : (∑ n ∈ insert a s, fun t : ℝ =>
            ArithmeticFunction.vonMangoldt n * (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t)
            = (fun t : ℝ =>
                ArithmeticFunction.vonMangoldt a * (Set.Ici (a : ℝ)).indicator (fun _ => (1 : ℝ)) t)
              + (∑ n ∈ s, fun t : ℝ =>
                ArithmeticFunction.vonMangoldt n *
                  (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t) :=
          Finset.sum_insert ha
        constructor
        · rw [hIns]
          exact (hInt a).add ihint
        · rw [hIns]
          simp only [Pi.add_apply]
          rw [MeasureTheory.integral_add (hInt a) ihint,
            MeasureTheory.integral_const_mul, iheq, Finset.sum_insert ha]
    simpa using (hex _).2
  -- the per-`n` kernel integral is `x − n`
  have hker : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ∫ t in Set.Ioc (0 : ℝ) x, (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t = x - n := by
    intro n hn
    have hnx : (n : ℝ) ≤ x :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le hx)
    calc ∫ t in Set.Ioc (0 : ℝ) x, (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t
        = ∫ t, (Set.Ioc (0 : ℝ) x ∩ Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) t := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
          congr 1
          funext t
          by_cases h1 : t ∈ Set.Ioc (0 : ℝ) x <;>
            by_cases h2 : t ∈ Set.Ici (n : ℝ) <;>
            simp [Set.indicator, h1, h2]
      _ = (volume : Measure ℝ).real (Set.Ioc (0 : ℝ) x ∩ Set.Ici (n : ℝ)) :=
          MeasureTheory.integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ici)
      _ = x - n := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hset : Set.Ioc (0 : ℝ) x ∩ Set.Ici (n : ℝ) = Set.Icc (n : ℝ) x := by
            ext t
            simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
            constructor
            · rintro ⟨⟨-, hxt⟩, hnt⟩
              exact ⟨hnt, hxt⟩
            · rintro ⟨hnt, hxt⟩
              exact ⟨⟨lt_of_lt_of_le (by linarith) hnt, hxt⟩, hnt⟩
          rw [hset]
          change (volume (Set.Icc (n : ℝ) x)).toReal = x - n
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  rw [hexchange]
  exact Finset.sum_congr rfl fun n hn => by rw [hker n hn]

/-! ## 5. The unsmoothing sandwich: `ψ₁`-rate ⇒ `ψ`-rate -/

/-- **The `ψ₁`-rate with exponent `A`:** `ψ₁(x) = x²/2 + O(x²/log^A x)`.
This is the conclusion of milestone 3 (boundary estimates in the Mellin rectangle). -/
def PsiOneRate238 (A : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    |psiOne238 x - x ^ 2 / 2| ≤ C * x ^ 2 / (Real.log x) ^ A

/-- **Milestone 4 (proved): the unsmoothing sandwich.** A `ψ₁`-rate with exponent
`A ≥ 4` implies the `ψ`-rate `psiRate173`, with `Δ = x/log²x` and loss `A − 2 ≥ 2`
powers of `log`.

Proof: `ψ` is monotone, so `h·ψ(x) ≤ ψ₁(x+h) − ψ₁(x)` and
`ψ₁(x) − ψ₁(x−h) ≤ h·ψ(x)` (`psiOne238_sub_self`, `psiOne238_sub_self_le`).
Expanding `ψ₁ = x²/2 + O(x²/log^A)` gives
`ψ(x) ≤ x + h/2 + O(x log²x / log^A x)` and `ψ(x) ≥ x − h/2 − O(x log²x / log^A x)`;
with `h = x/log²x` and `A ≥ 4` both errors are `O(x/log²x)`. -/
theorem psiRate173_of_psiOneRate238 {A : ℕ} (hA : 4 ≤ A) (h : PsiOneRate238 A) :
    psiRate173 := by
  obtain ⟨C, hC, x₀, hx₀⟩ := h
  -- reduce the exponent to the minimal case `A = 4`
  have h4 : ∃ x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, x₁ ≤ x →
      |psiOne238 x - x ^ 2 / 2| ≤ C * x ^ 2 / (Real.log x) ^ 4 := by
    refine ⟨max x₀ (Real.exp 1), lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _),
      fun x hx => ?_⟩
    have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
    have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hL1 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hxpos]
      exact hxe
    have hL0 : 0 ≤ Real.log x := le_trans zero_le_one hL1
    have hpow : Real.log x ^ 4 ≤ Real.log x ^ A := by
      have hadd : Real.log x ^ A = Real.log x ^ 4 * Real.log x ^ (A - 4) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hadd]
      have h1 : 1 ≤ Real.log x ^ (A - 4) := one_le_pow₀ hL1
      nlinarith [pow_nonneg hL0 4]
    refine le_trans (hx₀ x hx0) ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  obtain ⟨x₁, hx₁pos, hx₁⟩ := h4
  -- eventual facts in `X : ℕ`
  have hev : ∀ᶠ X : ℕ in atTop,
      2 * x₁ + 4 ≤ (X : ℝ) ∧ 2 ≤ Real.log (X : ℝ) := by
    have h1 : ∀ᶠ X : ℕ in atTop, 2 * x₁ + 4 ≤ (X : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * x₁ + 4))
    have h2 : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ≤ Real.log (X : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 2)
    filter_upwards [h1, h2] with X h1 h2 using ⟨h1, h2⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨1 / 2 + 17 * C, by positivity, X₀ + 1, fun X hX => ?_⟩
  have hX' : X₀ ≤ X := by omega
  obtain ⟨hx1, hlog2⟩ := hX₀ X hX'
  set L : ℝ := Real.log (X : ℝ) with hLdef
  set h : ℝ := (X : ℝ) / L ^ 2 with hhdef
  have hLpos : 0 < L := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < 2 * x₁ + 4 := by linarith
    exact lt_of_lt_of_le this hx1
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hhpos : 0 < h := by rw [hhdef]; positivity
  have hhne : h ≠ 0 := ne_of_gt hhpos
  have hhXL : h * L ^ 2 = (X : ℝ) := by
    rw [hhdef]
    field_simp
  have hL2sq : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have hhX : h ≤ (X : ℝ) := by
    have h1 : h ≤ (X : ℝ) / 1 := by
      rw [hhdef]
      exact div_le_div_of_nonneg_left (le_of_lt hXpos) (by norm_num)
        (by nlinarith : (1 : ℝ) ≤ L ^ 2)
    simpa using h1
  have hh4 : h ≤ (X : ℝ) / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [hL2sq, hhXL]
  have hX0 : 0 ≤ (X : ℝ) := le_of_lt hXpos
  -- a single atom for the error `C·X²/L⁴`
  set m : ℝ := C * (X : ℝ) ^ 2 / L ^ 4 with hm
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  -- the `ψ₁`-error bounds at the three points
  have hE_ge : ∀ y : ℝ, (X : ℝ) ≤ y →
      |psiOne238 y - y ^ 2 / 2| ≤ C * y ^ 2 / L ^ 4 := by
    intro y hy
    have hy1 : x₁ ≤ y := by linarith
    have hypos : 0 < y := lt_of_lt_of_le hXpos hy
    have hlog : L ≤ Real.log y := by rw [hLdef]; exact Real.log_le_log hXpos hy
    refine le_trans (hx₁ y hy1) ?_
    refine div_le_div_of_nonneg_left (show (0 : ℝ) ≤ C * y ^ 2 from by positivity)
      (show (0 : ℝ) < L ^ 4 from by positivity) ?_
    exact pow_le_pow_left₀ (le_of_lt hLpos) hlog 4
  have hE_m : |psiOne238 ((X : ℝ) - h) - ((X : ℝ) - h) ^ 2 / 2|
      ≤ C * (X : ℝ) ^ 2 / (L / 2) ^ 4 := by
    have hXm : x₁ ≤ (X : ℝ) - h := by linarith
    have hhalf : (X : ℝ) / 2 ≤ (X : ℝ) - h := by
      have : h ≤ (X : ℝ) / 2 := by linarith
      linarith
    have hloghalf : L / 2 ≤ Real.log ((X : ℝ) - h) := by
      have h1 : Real.log ((X : ℝ) / 2) ≤ Real.log ((X : ℝ) - h) :=
        Real.log_le_log (by linarith) hhalf
      have h2 : Real.log ((X : ℝ) / 2) = L - Real.log 2 := by
        rw [Real.log_div (ne_of_gt hXpos) (by norm_num), hLdef]
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      rw [h2] at h1
      linarith
    have hlogpos : 0 < Real.log ((X : ℝ) - h) := by linarith
    refine le_trans (hx₁ _ hXm) ?_
    have hstep : C * ((X : ℝ) - h) ^ 2 / (Real.log ((X : ℝ) - h)) ^ 4 ≤
        C * ((X : ℝ) - h) ^ 2 / (L / 2) ^ 4 :=
      div_le_div_of_nonneg_left
        (show (0 : ℝ) ≤ C * ((X : ℝ) - h) ^ 2 from by positivity)
        (show (0 : ℝ) < (L / 2) ^ 4 from by positivity)
        (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ L / 2) hloghalf 4)
    refine le_trans hstep ?_
    apply div_le_div_of_nonneg_right
      (show C * ((X : ℝ) - h) ^ 2 ≤ C * (X : ℝ) ^ 2 from
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (by linarith) 2) (le_of_lt hC))
      (show (0 : ℝ) ≤ (L / 2) ^ 4 from by positivity)
  -- upper bound: `ψ(X) ≤ X + X/(2L²) + 5C·X/L²`
  have hup : Chebyshev.psi (X : ℝ) ≤
      (X : ℝ) + (X : ℝ) / (2 * L ^ 2) + 5 * C * (X : ℝ) / L ^ 2 := by
    have hsand := psiOne238_sub_self hhpos hX0
    have hE1 := hE_ge ((X : ℝ) + h) (by linarith)
    have hE0 := hE_ge (X : ℝ) le_rfl
    have h1 : psiOne238 ((X : ℝ) + h) ≤
        ((X : ℝ) + h) ^ 2 / 2 + C * ((X : ℝ) + h) ^ 2 / L ^ 4 := by
      have := (abs_le.mp hE1).2
      linarith
    have h2 : (X : ℝ) ^ 2 / 2 - m ≤ psiOne238 (X : ℝ) := by
      have h := (abs_le.mp hE0).1
      rw [hm]
      linarith
    have h3 : ((X : ℝ) + h) ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by nlinarith
    have h4 : C * ((X : ℝ) + h) ^ 2 / L ^ 4 ≤ 4 * m := by
      have hstep : C * ((X : ℝ) + h) ^ 2 / L ^ 4 ≤ C * (4 * (X : ℝ) ^ 2) / L ^ 4 :=
        div_le_div_of_nonneg_right
          (show C * ((X : ℝ) + h) ^ 2 ≤ C * (4 * (X : ℝ) ^ 2) from by nlinarith)
          (show (0 : ℝ) ≤ L ^ 4 from by positivity)
      refine le_trans hstep (le_of_eq ?_)
      rw [hm]
      ring
    have hsq : ((X : ℝ) + h) ^ 2 / 2 = (X : ℝ) ^ 2 / 2 + (X : ℝ) * h + h ^ 2 / 2 := by
      ring
    rw [hsq] at h1
    have hnum : psiOne238 ((X : ℝ) + h) - psiOne238 (X : ℝ) ≤
        (X : ℝ) * h + h ^ 2 / 2 + 5 * m := by
      linarith
    have hdiv : (psiOne238 ((X : ℝ) + h) - psiOne238 (X : ℝ)) / h ≤
        (X : ℝ) + (X : ℝ) / (2 * L ^ 2) + 5 * C * (X : ℝ) / L ^ 2 := by
      rw [div_le_iff₀ hhpos]
      have hrhs : ((X : ℝ) + (X : ℝ) / (2 * L ^ 2) + 5 * C * (X : ℝ) / L ^ 2) * h =
          (X : ℝ) * h + h ^ 2 / 2 + 5 * m := by
        rw [hm, hhdef]
        field_simp
      rw [hrhs]
      exact hnum
    have hle_div : Chebyshev.psi (X : ℝ) ≤
        (psiOne238 ((X : ℝ) + h) - psiOne238 (X : ℝ)) / h := by
      rw [le_div_iff₀ hhpos]
      linarith
    linarith
  -- lower bound: `X − X/(2L²) − 17C·X/L² ≤ ψ(X)`
  have hlow : (X : ℝ) - (X : ℝ) / (2 * L ^ 2) - 17 * C * (X : ℝ) / L ^ 2 ≤
      Chebyshev.psi (X : ℝ) := by
    have hsand := psiOne238_sub_self_le hhpos hhX
    have hE0 := hE_ge (X : ℝ) le_rfl
    have hEm := hE_m
    have h1 : (X : ℝ) ^ 2 / 2 - m ≤ psiOne238 (X : ℝ) := by
      have h := (abs_le.mp hE0).1
      rw [hm]
      linarith
    have h5 : C * (X : ℝ) ^ 2 / (L / 2) ^ 4 = 16 * m := by
      rw [hm]
      field_simp
      ring
    have h2 : psiOne238 ((X : ℝ) - h) ≤ ((X : ℝ) - h) ^ 2 / 2 + 16 * m := by
      have h := (abs_le.mp hEm).2
      rw [h5] at h
      linarith
    have hsq : ((X : ℝ) - h) ^ 2 / 2 = (X : ℝ) ^ 2 / 2 - (X : ℝ) * h + h ^ 2 / 2 := by
      ring
    rw [hsq] at h2
    have hnum : h * (X : ℝ) - h ^ 2 / 2 - 17 * m ≤
        psiOne238 (X : ℝ) - psiOne238 ((X : ℝ) - h) := by
      linarith
    have hdiv : (X : ℝ) - h / 2 - 17 * C * (X : ℝ) / L ^ 2 ≤
        (psiOne238 (X : ℝ) - psiOne238 ((X : ℝ) - h)) / h := by
      rw [le_div_iff₀ hhpos]
      have hrhs : ((X : ℝ) - h / 2 - 17 * C * (X : ℝ) / L ^ 2) * h =
          h * (X : ℝ) - h ^ 2 / 2 - 17 * m := by
        rw [hm, hhdef]
        field_simp
      rw [hrhs]
      exact hnum
    have hge_div : (psiOne238 (X : ℝ) - psiOne238 ((X : ℝ) - h)) / h ≤
        Chebyshev.psi (X : ℝ) := by
      rw [div_le_iff₀ hhpos]
      linarith [hsand]
    have hhalf_ge : h / 2 ≤ (X : ℝ) / (2 * L ^ 2) := by
      rw [hhdef]
      rw [div_div]
      apply le_of_eq
      ring_nf
    linarith
  -- assemble
  have hmain : |Chebyshev.psi (X : ℝ) - (X : ℝ)| ≤
      (1 / 2 + 17 * C) * (X : ℝ) / L ^ 2 := by
    have h5 : 5 * C * (X : ℝ) / L ^ 2 ≤ 17 * C * (X : ℝ) / L ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ L ^ 2)
      nlinarith
    have hK : (1 / 2 + 17 * C) * (X : ℝ) / L ^ 2 =
        (X : ℝ) / (2 * L ^ 2) + 17 * C * (X : ℝ) / L ^ 2 := by ring
    rw [abs_le, hK]
    constructor <;> linarith
  have hmain' : |psiNat173 X - (X : ℝ)| ≤
      (1 / 2 + 17 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [psiNat173_eq_Chebyshev_psi, ← hLdef]
    exact hmain
  exact hmain'

/-! ## 6. The Mellin/Perron route: kernel, edges and named milestones -/

/-- The `ψ₁` Mellin/Perron kernel `−(ζ′/ζ)(s) · x^{s+1}/(s(s+1))`
(rational kernel: no `Γ` factor, no Mellin inversion needed). -/
noncomputable def mellinIntegrand238 (x : ℝ) (s : ℂ) : ℂ :=
  -(logDeriv riemannZeta s) * (x : ℂ) ^ (s + 1) / (s * (s + 1))

/-- The vertical-line piece `∫_{−T}^{T} F(σ+it) dt` of the `ψ₁` Mellin integral. -/
noncomputable def mellinVertical238 (x σ T : ℝ) : ℂ :=
  ∫ t in (-T)..T, mellinIntegrand238 x ((σ : ℂ) + (t : ℂ) * Complex.I)

/-- The horizontal-edge piece `∫_{σ₀}^{σ} F(u+iT) du` of the `ψ₁` Mellin integral. -/
noncomputable def mellinHorizontal238 (x σ₀ σ T : ℝ) : ℂ :=
  ∫ u in σ₀..σ, mellinIntegrand238 x ((u : ℂ) + (T : ℂ) * Complex.I)

/-- **Pointwise series expansion of the `ψ₁` Mellin kernel** on `Re s > 1`:
`−(ζ′/ζ)(s)·x^{s+1}/(s(s+1)) = Σ_n Λ(n) n^{−s} · x^{s+1}/(s(s+1))`
(Phase 179's `hasSum_lamC179` times the kernel). This is the first step of
the Mellin identity: each summand is `n·(x/n)^{s+1}/(s(s+1))`, whose line
integral is `(x − n)₊`. -/
theorem mellinIntegrand238_hasSum {s : ℂ} (hs : 1 < s.re) (x : ℝ) :
    HasSum (fun n : ℕ =>
      LSeries.term lamC173 s n * ((x : ℂ) ^ (s + 1) / (s * (s + 1))))
      (mellinIntegrand238 x s) := by
  have h := (hasSum_lamC179 hs).mul_right ((x : ℂ) ^ (s + 1) / (s * (s + 1)))
  have htot : (-(deriv riemannZeta s / riemannZeta s)) *
      ((x : ℂ) ^ (s + 1) / (s * (s + 1))) = mellinIntegrand238 x s := by
    rw [mellinIntegrand238, logDeriv_apply]
    ring
  rwa [htot] at h

/-! ## 6.1 The Perron kernel `(1/2πi)∫_(c) y^{s+1}/(s(s+1)) ds = (y−1)₊`

The kernel of the `ψ₁` Mellin integral is *rational*, so its line integral is
elementary from Phase 163's truncated Perron kernel `kernel163`:
`1/(s(s+1)) = 1/s − 1/(s+1)` and
`(2π)⁻¹∫_{−T}^{T} y^{c+it}/(c+it) dt = K_T(y,c) → 1_{y>1}` (with `1/2` at `y = 1`).
Hence `∫_{−T}^{T} y^{s+1}/(s(s+1)) dt = 2π(y·K_T(y,c) − K_T(y,c+1)) → 2π(y−1)₊`,
and the full-line integral is absolutely convergent (`≪ y^{c+1}/(1+t²)`). -/

/-- Norm bound for the `ψ₁` kernel on a vertical line `Re s > 1`, `y > 0`:
`‖y^{s+1}/(s(s+1))‖ = y^{Re s+1}/(‖s‖·‖s+1‖) ≤ 2y^{Re s+1}/(1+(Im s)²)`. -/
theorem norm_perronKernel_le238 {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : 1 < s.re) :
    ‖(y : ℂ) ^ (s + 1) / (s * (s + 1))‖ ≤ 2 * y ^ (s.re + 1) * (1 + s.im ^ 2)⁻¹ := by
  have hs0 : s ≠ 0 := by
    intro h
    have hre : s.re = 0 := by rw [h]; simp
    linarith
  have hs10 : s + 1 ≠ 0 := by
    intro h
    have hre : (s + 1).re = 0 := by rw [h]; simp
    simp at hre
    linarith [hs]
  have hpow : ‖(y : ℂ) ^ (s + 1)‖ = y ^ (s.re + 1) := by
    rw [norm_ofReal_cpow163 hy]
    simp
  rw [norm_div, norm_mul, hpow]
  have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h2 : |s.im| ≤ ‖s + 1‖ := by
    have := Complex.abs_im_le_norm (s + 1)
    simpa using this
  have h3 : s.re ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    rwa [abs_of_pos (by linarith : 0 < s.re)] at this
  have h4 : s.re + 1 ≤ ‖s + 1‖ := by
    have := Complex.abs_re_le_norm (s + 1)
    have hre : (s + 1).re = s.re + 1 := by simp
    rw [hre, abs_of_pos (by linarith : 0 < s.re + 1)] at this
    exact this
  have hyn : (0 : ℝ) ≤ y ^ (s.re + 1) := Real.rpow_nonneg hy.le _
  rcases le_or_gt 1 (s.im ^ 2) with him | him
  · have himpos : 0 < s.im ^ 2 := by linarith
    have hprod : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
      have hm := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      rwa [← sq, sq_abs] at hm
    calc y ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) ≤ y ^ (s.re + 1) / s.im ^ 2 :=
          div_le_div_of_nonneg_left hyn himpos hprod
      _ ≤ 2 * y ^ (s.re + 1) * (1 + s.im ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hyn]
  · have him1 : s.im ^ 2 ≤ 1 := him.le
    have hprod : 2 ≤ ‖s‖ * ‖s + 1‖ := by
      have hm := mul_le_mul h3 h4 (by linarith : (0 : ℝ) ≤ s.re + 1) (norm_nonneg _)
      nlinarith [hs]
    calc y ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) ≤ y ^ (s.re + 1) / 2 :=
          div_le_div_of_nonneg_left hyn (by norm_num) hprod
      _ ≤ 2 * y ^ (s.re + 1) * (1 + s.im ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [hyn, him1]

/-- Integrability of the `ψ₁` Mellin kernel `y^{s+1}/(s(s+1))` on the line
`Re s = c`, `c > 1`, `y ≥ 0` (dominated by `2y^{c+1}/(1+t²)`). -/
theorem integrable_perronKernel238 {y c : ℝ} (hy : 0 ≤ y) (hc : 1 < c) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
  have hbase : MeasureTheory.Integrable
      (fun t : ℝ => 2 * y ^ (c + 1) * (1 + t ^ 2)⁻¹) := by
    have h := integrable_inv_one_add_sq
    exact h.const_mul (2 * y ^ (c + 1))
  rcases eq_or_lt_of_le hy with h0 | hpos
  · subst h0
    have hzero : (fun t : ℝ =>
        ((0 : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)))
        = fun _ => 0 := by
      funext t
      have hs : ((c : ℂ) + (t : ℂ) * Complex.I + 1) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      simp [Complex.zero_cpow hs]
    rw [hzero]
    exact MeasureTheory.integrable_zero ℝ ℂ MeasureTheory.volume
  · refine hbase.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have heq : (fun t : ℝ =>
          (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)))
          = fun t : ℝ => Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I + 1) * (Real.log y : ℂ)) /
            (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)) := by
        funext t
        rw [ofReal_cpow_exp163 hpos]
      rw [heq]
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro t
        apply mul_ne_zero
        · intro h
          have hre := congrArg Complex.re h
          simp at hre
          linarith
        · intro h
          have hre := congrArg Complex.re h
          simp at hre
          linarith
    · filter_upwards with t
      have hs := norm_perronKernel_le238 (s := (c : ℂ) + (t : ℂ) * Complex.I) hpos (by simpa using hc)
      simpa using hs

/-- Continuity of `t ↦ y^{c+it}/(c+it)` for `y > 0`, `c > 0` (Phase 163's path
continuity). -/
theorem continuous_kernel_line238 {y : ℝ} (hy : 0 < y) {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
      ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  have h := continuous_kernel_integrand_path163 (y := y) hy
    (p := fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) (by fun_prop) (fun u => by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith)
  simpa [div_eq_mul_inv] using h

/-- `2π·K_T(y,c)` is the untruncated-normalization kernel integral. -/
theorem two_pi_mul_kernel163 {y c T : ℝ} :
    ((2 * Real.pi : ℝ) : ℂ) * kernel163 y c T
      = ∫ t in (-T)..T, ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹ := by
  rw [kernel163, ← mul_assoc]
  have h : ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  rw [h, one_mul]

/-- Splitting the `ψ₁` kernel: `y^{s+1}/(s(s+1)) = y·(y^s/s) − y^{s+1}/(s+1)`. -/
theorem perronKernel_split238 {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    (y : ℂ) ^ (s + 1) / (s * (s + 1))
      = (y : ℂ) * ((y : ℂ) ^ s / s) - (y : ℂ) ^ (s + 1) / (s + 1) := by
  have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h1 : (y : ℂ) ^ (s + 1) = (y : ℂ) * (y : ℂ) ^ s := by
    rw [Complex.cpow_add s 1 hyne, Complex.cpow_one, mul_comm]
  have h2 : (y : ℂ) ^ s / s - (y : ℂ) ^ s / (s + 1) = (y : ℂ) ^ s / (s * (s + 1)) := by
    field_simp
    ring
  calc (y : ℂ) ^ (s + 1) / (s * (s + 1))
      = (y : ℂ) * ((y : ℂ) ^ s / (s * (s + 1))) := by rw [h1, mul_div_assoc]
    _ = (y : ℂ) * ((y : ℂ) ^ s / s - (y : ℂ) ^ s / (s + 1)) := by rw [h2]
    _ = (y : ℂ) * ((y : ℂ) ^ s / s) - (y : ℂ) * ((y : ℂ) ^ s / (s + 1)) := by rw [mul_sub]
    _ = (y : ℂ) * ((y : ℂ) ^ s / s) - (y : ℂ) ^ (s + 1) / (s + 1) := by
        rw [h1]
        congr 1
        rw [mul_div_assoc]

/-- **Truncated kernel identity:**
`∫_{−T}^{T} y^{s+1}/(s(s+1)) dt = 2π(y·K_T(y,c) − K_T(y,c+1))` for `y > 0`, `c > 1`. -/
theorem intervalIntegral_perronKernel238 {y c T : ℝ} (hy : 0 < y) (hc : 1 < c) :
    (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)))
      = ((2 * Real.pi : ℝ) : ℂ) *
          (y * kernel163 y c T - kernel163 y (c + 1) T) := by
  have hcpos : 0 < c := by linarith
  -- pointwise split of the kernel at `s = c + it`
  have hpt : ∀ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1))
      = (y : ℂ) * (((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I))
        - (y : ℂ) ^ (((c : ℂ) + (t : ℂ) * Complex.I) + 1) /
            (((c : ℂ) + (t : ℂ) * Complex.I) + 1) := by
    intro t
    exact perronKernel_split238 hy (by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith) (by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith)
  rw [intervalIntegral.integral_congr (fun t _ => hpt t)]
  have hint1 : IntervalIntegrable
      (fun t : ℝ => (y : ℂ) * ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        ((c : ℂ) + (t : ℂ) * Complex.I))) MeasureTheory.volume (-T) T :=
    (continuous_const.mul (continuous_kernel_line238 hy hcpos)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t : ℝ => (y : ℂ) ^ (((c : ℂ) + (t : ℂ) * Complex.I) + 1) /
        (((c : ℂ) + (t : ℂ) * Complex.I) + 1)) MeasureTheory.volume (-T) T := by
    have harg : (fun t : ℝ => (y : ℂ) ^ (((c : ℂ) + (t : ℂ) * Complex.I) + 1) /
        (((c : ℂ) + (t : ℂ) * Complex.I) + 1))
        = fun t : ℝ => (y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      funext t
      rw [show (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          = ((c : ℂ) + (t : ℂ) * Complex.I) + 1 from by push_cast; ring]
    rw [harg]
    exact (continuous_kernel_line238 hy (by linarith : (0 : ℝ) < c + 1)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  have h2 : (∫ t in (-T)..T, (y : ℂ) ^ (((c : ℂ) + (t : ℂ) * Complex.I) + 1) /
        (((c : ℂ) + (t : ℂ) * Complex.I) + 1))
      = ∫ t in (-T)..T, (y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro t _
    show (y : ℂ) ^ (((c : ℂ) + (t : ℂ) * Complex.I) + 1) / (((c : ℂ) + (t : ℂ) * Complex.I) + 1)
      = (y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    rw [show (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        = ((c : ℂ) + (t : ℂ) * Complex.I) + 1 from by push_cast; ring]
  have hk1 : (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
      ((c : ℂ) + (t : ℂ) * Complex.I)) = ((2 * Real.pi : ℝ) : ℂ) * kernel163 y c T := by
    rw [two_pi_mul_kernel163]
    simp only [div_eq_mul_inv]
  have hk2 : (∫ t in (-T)..T, (y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
      (((c + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      = ((2 * Real.pi : ℝ) : ℂ) * kernel163 y (c + 1) T := by
    rw [two_pi_mul_kernel163 (c := c + 1)]
    simp only [div_eq_mul_inv]
  rw [h2, hk1, hk2]
  ring

/-- The kernel indicator `1_{y>1}` with the half-jump at `y = 1`. -/
noncomputable def perronInd238 (y : ℝ) : ℂ :=
  if 1 < y then 1 else if y = 1 then 1 / 2 else 0

/-- `y·1_{y>1} − 1_{y>1}` (with the half-jump) is `(y−1)₊`. -/
theorem mul_perronInd238_sub (y : ℝ) :
    y * perronInd238 y - perronInd238 y = ((max (y - 1) 0 : ℝ) : ℂ) := by
  rcases lt_trichotomy y 1 with hlt | heq | hgt
  · rw [perronInd238, ite_eq_right (by linarith), ite_eq_right (by linarith : y ≠ 1),
      max_eq_right (by linarith)]
    norm_num
  · subst heq
    rw [perronInd238, ite_eq_right (by norm_num), ite_eq_left rfl, max_eq_right (by norm_num)]
    norm_num
  · rw [perronInd238, ite_eq_left hgt, max_eq_left (by linarith)]
    push_cast
    ring

/-- The truncated Perron kernel converges: `K_T(y,c) → 1_{y>1}` (`1/2` at `y = 1`),
`c > 0`, `y > 0`. -/
theorem tendsto_kernel163_atTop {y : ℝ} (hy : 0 < y) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℝ => kernel163 y c T) Filter.atTop (𝓝 (perronInd238 y)) := by
  rcases eq_or_ne y 1 with h1 | h1
  · subst h1
    rw [perronInd238, ite_eq_right (by norm_num), ite_eq_left rfl]
    have hfun : (fun T : ℝ => kernel163 1 c T)
        = fun T : ℝ => ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) := by
      funext T
      rw [kernel163_one hc]
    rw [hfun]
    have hT : Filter.Tendsto (fun T : ℝ => T / c) Filter.atTop Filter.atTop := by
      simpa [div_eq_mul_inv] using Filter.tendsto_id.atTop_mul_const (inv_pos.mpr hc)
    have hlim : Filter.Tendsto (fun T : ℝ => Real.arctan (T / c)) Filter.atTop
        (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.comp hT).mono_right nhdsWithin_le_nhds
    have hcast : Filter.Tendsto (fun T : ℝ => ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ))
        Filter.atTop (𝓝 (((Real.pi / 2) / Real.pi : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hlim.div_const Real.pi)
    have hval : ((Real.pi / 2) / Real.pi : ℝ) = 1 / 2 := by
      field_simp [Real.pi_pos.ne']
    rw [hval] at hcast
    have hhalf : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 := by
      push_cast
      norm_num
    rwa [hhalf] at hcast
  · have hInd : perronInd238 y = if 1 < y then (1 : ℂ) else 0 := by
      rw [perronInd238]
      by_cases hlt : 1 < y
      · rw [ite_eq_left hlt, ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right (by intro he; exact h1 he)]
    rw [hInd]
    have hle : ∀ᶠ T : ℝ in Filter.atTop,
        ‖kernel163 y c T - (if 1 < y then (1 : ℂ) else 0)‖
          ≤ 2 * (y ^ c / (T * |Real.log y|)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      exact norm_kernel163_sub_indicator hy h1 hc hT
    have hlim : Filter.Tendsto (fun T : ℝ => 2 * (y ^ c / (T * |Real.log y|)))
        Filter.atTop (𝓝 0) := by
      have hlog : 0 < |Real.log y| :=
        abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy h1)
      have hT : Filter.Tendsto (fun T : ℝ => T * |Real.log y|) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.atTop_mul_const hlog
      have hinv : Filter.Tendsto (fun T : ℝ => (T * |Real.log y|)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hT
      have h2 : Filter.Tendsto (fun T : ℝ => 2 * y ^ c * (T * |Real.log y|)⁻¹)
          Filter.atTop (𝓝 (2 * y ^ c * 0)) :=
        tendsto_const_nhds.mul hinv
      rw [mul_zero] at h2
      refine h2.congr (fun T => ?_)
      rw [div_eq_mul_inv, mul_assoc]
    have hzero : Filter.Tendsto
        (fun T : ℝ => kernel163 y c T - (if 1 < y then (1 : ℂ) else 0))
        Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall (fun T => norm_nonneg _)) hle hlim
    have hrec : Filter.Tendsto
        (fun T : ℝ => (if 1 < y then (1 : ℂ) else 0) +
          (kernel163 y c T - (if 1 < y then (1 : ℂ) else 0)))
        Filter.atTop (𝓝 ((if 1 < y then (1 : ℂ) else 0) + 0)) :=
      tendsto_const_nhds.add hzero
    rw [add_zero] at hrec
    refine hrec.congr (fun T => ?_)
    ring

/-- **Limit of the truncated `ψ₁` kernel:**
`∫_{−T}^{T} y^{s+1}/(s(s+1)) dt → 2π(y−1)₊` as `T → ∞` (`y ≥ 0`, `c > 1`). -/
theorem tendsto_intervalIntegral_perronKernel238 {y c : ℝ} (hy : 0 ≤ y) (hc : 1 < c) :
    Filter.Tendsto (fun T : ℝ => ∫ t in (-T)..T,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)))
      Filter.atTop (𝓝 (((2 * Real.pi * max (y - 1) 0 : ℝ)) : ℂ)) := by
  rcases eq_or_lt_of_le hy with h0 | hpos
  · subst h0
    have hzero : (fun T : ℝ => ∫ t in (-T)..T,
        ((0 : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)))
        = fun _ => 0 := by
      funext T
      have hpt : ∀ t : ℝ,
          ((0 : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)) = 0 := by
        intro t
        have hs : ((c : ℂ) + (t : ℂ) * Complex.I + 1) ≠ 0 := by
          intro h
          have hre := congrArg Complex.re h
          simp at hre
          linarith
        simp [Complex.zero_cpow hs]
      rw [intervalIntegral.integral_congr (fun t _ => hpt t)]
      simp
    rw [hzero, max_eq_right (by norm_num : (0 : ℝ) - 1 ≤ 0)]
    simp
  · have hKlim : Filter.Tendsto (fun T : ℝ => y * kernel163 y c T - kernel163 y (c + 1) T)
        Filter.atTop (𝓝 (((max (y - 1) 0 : ℝ)) : ℂ)) := by
      have h1 : Filter.Tendsto (fun T : ℝ => y * kernel163 y c T) Filter.atTop
          (𝓝 (y * perronInd238 y)) := by
        simpa using tendsto_const_nhds.mul (tendsto_kernel163_atTop hpos (by linarith : (0 : ℝ) < c))
      have h2 := tendsto_kernel163_atTop hpos (by linarith : (0 : ℝ) < c + 1)
      have hsub := h1.sub h2
      rwa [mul_perronInd238_sub] at hsub
    have hmain : Filter.Tendsto
        (fun T : ℝ => (((2 * Real.pi : ℝ) : ℂ)) *
          (y * kernel163 y c T - kernel163 y (c + 1) T))
        Filter.atTop (𝓝 ((((2 * Real.pi : ℝ) : ℂ)) * ((max (y - 1) 0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul hKlim
    have hcast : ((2 * Real.pi : ℝ) : ℂ) * (((max (y - 1) 0 : ℝ)) : ℂ)
        = ((2 * Real.pi * max (y - 1) 0 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast] at hmain
    refine hmain.congr (fun T => ?_)
    exact (intervalIntegral_perronKernel238 hpos hc).symm

/-- **The Perron kernel `(y−1)₊`:**
`(1/2π)∫_ℝ y^{s+1}/(s(s+1)) dt = (y−1)₊` on the line `Re s = c > 1`, `y ≥ 0`. -/
theorem perronKernel238 {y c : ℝ} (hy : 0 ≤ y) (hc : 1 < c) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1))
      = ((max (y - 1) 0 : ℝ) : ℂ) := by
  have hInt := integrable_perronKernel238 hy hc
  have h1 : Filter.Tendsto (fun T : ℝ => ∫ t in (-T)..T,
      (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)))
      Filter.atTop (𝓝 (∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hInt tendsto_neg_atTop_atBot tendsto_id
  have h2 := tendsto_intervalIntegral_perronKernel238 hy hc
  have hval : (∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I + 1) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)))
      = ((2 * Real.pi * max (y - 1) 0 : ℝ) : ℂ) := tendsto_nhds_unique h1 h2
  rw [hval]
  have hsplit : ((2 * Real.pi * max (y - 1) 0 : ℝ) : ℂ)
      = (2 * (Real.pi : ℂ)) * ((max (y - 1) 0 : ℝ) : ℂ) := by
    push_cast
    ring
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hp : (Real.pi : ℂ) ≠ 0 := by
      simp
    exact mul_ne_zero h2 hp
  rw [hsplit, div_eq_mul_inv, one_mul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-! ## 6.2 The Mellin identity for `ψ₁` (milestone 1) -/

/-- The `n`-th summand of the `ψ₁` Mellin series on the line `Re s = 2`:
`Λ(n)·n^{−s}·x^{s+1}/(s(s+1))` at `s = 2 + it`. -/
noncomputable def mellinTerm238 (x : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term lamC173 ((2 : ℂ) + (t : ℂ) * Complex.I) n *
    ((x : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) /
      (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))

/-- Absolute convergence of the `Λ` series at `s = 2`: `Σ Λ(n)/n² < ∞`. -/
theorem summable_norm_term238 :
    Summable (fun n : ℕ => ‖LSeries.term lamC173 (2 : ℂ) n‖) :=
  (hasSum_lamC179 (s := (2 : ℂ)) (by norm_num)).summable.norm

/-- The norm of the `n`-th `Λ`-term depends only on `Re s`. -/
theorem norm_term_line_eq238 {s : ℂ} (hs : s.re = 2) (n : ℕ) :
    ‖LSeries.term lamC173 s n‖ = ‖LSeries.term lamC173 (2 : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hs]
  norm_num

/-- Continuity of the `n`-th `Λ`-term `Λ(n)/n^{2+it}` in `t`. -/
theorem continuous_term_line238 {n : ℕ} (hn : n ≠ 0) :
    Continuous (fun t : ℝ => LSeries.term lamC173 ((2 : ℂ) + (t : ℂ) * Complex.I) n) := by
  have hnne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have heq : (fun t : ℝ => LSeries.term lamC173 ((2 : ℂ) + (t : ℂ) * Complex.I) n)
      = fun t : ℝ =>
        lamC173 n * Complex.exp (-(Complex.log n * ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
    funext t
    rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hnne, div_eq_mul_inv,
      ← Complex.exp_neg]
  rw [heq]
  exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

/-- Continuity of the `ψ₁` kernel `x^{s+1}/(s(s+1))` in `t` on `Re s = 2`. -/
theorem continuous_perronKernel238 {x : ℝ} (hx : 0 < x) :
    Continuous (fun t : ℝ =>
      (x : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
  have heq : (fun t : ℝ =>
      (x : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))
      = fun t : ℝ =>
        Complex.exp ((((2 : ℂ) + (t : ℂ) * Complex.I) + 1) * (Real.log x : ℂ)) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) := by
    funext t
    rw [ofReal_cpow_exp163 hx]
  rw [heq]
  refine Continuous.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro t
    apply mul_ne_zero
    · intro h
      have hre := congrArg Complex.re h
      norm_num at hre
    · intro h
      have hre := congrArg Complex.re h
      norm_num at hre

/-- Continuity of the `n`-th `ψ₁` Mellin summand in `t`. -/
theorem continuous_mellinTerm238 {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Continuous (mellinTerm238 x n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : mellinTerm238 x 0 = fun _ => 0 := by
      funext t
      simp [mellinTerm238]
    rw [h0]
    exact continuous_const
  · show Continuous (fun t : ℝ =>
      LSeries.term lamC173 ((2 : ℂ) + (t : ℂ) * Complex.I) n *
        ((x : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))))
    exact (continuous_term_line238 hn).mul (continuous_perronKernel238 hx)

/-- Pointwise norm bound: `‖F_n(t)‖ ≤ ‖Λ(n)/n²‖ · 2x³/(1+t²)`. -/
theorem norm_mellinTerm238_le {x : ℝ} (hx : 0 < x) (n : ℕ) (t : ℝ) :
    ‖mellinTerm238 x n t‖ ≤ ‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3) * (1 + t ^ 2)⁻¹ := by
  have hs : (((2 : ℂ) + (t : ℂ) * Complex.I)).re = 2 := by simp
  have him : (((2 : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
  have hpow : x ^ ((2 : ℝ) + 1) = x ^ 3 := by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hk := norm_perronKernel_le238 hx (s := ((2 : ℂ) + (t : ℂ) * Complex.I))
    (by rw [hs]; norm_num)
  rw [hs, him, hpow] at hk
  rw [mellinTerm238, norm_mul, norm_term_line_eq238 hs n]
  calc ‖LSeries.term lamC173 (2 : ℂ) n‖ *
        ‖(x : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))‖
      ≤ ‖LSeries.term lamC173 (2 : ℂ) n‖ * ((2 * x ^ 3) * (1 + t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hk (norm_nonneg _)
    _ = ‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3) * (1 + t ^ 2)⁻¹ := by ring

/-- Integrability of the `n`-th summand on the line. -/
theorem integrable_mellinTerm238 {x : ℝ} (hx : 0 < x) (n : ℕ) :
    MeasureTheory.Integrable (mellinTerm238 x n) MeasureTheory.volume := by
  have hg : MeasureTheory.Integrable
      (fun t : ℝ => (‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3)) * (1 + t ^ 2)⁻¹)
      MeasureTheory.volume :=
    integrable_inv_one_add_sq.const_mul _
  refine hg.mono (continuous_mellinTerm238 hx n).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg
    (by positivity : (0 : ℝ) ≤ (‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3)) *
      (1 + t ^ 2)⁻¹)]
  exact norm_mellinTerm238_le hx n t

/-- Integral bound for the `n`-th summand: `∫ ‖F_n‖ ≤ ‖Λ(n)/n²‖·2x³·π`. -/
theorem integral_norm_mellinTerm238_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∫ t : ℝ, ‖mellinTerm238 x n t‖
      ≤ ‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3) * Real.pi := by
  have hg : MeasureTheory.Integrable
      (fun t : ℝ => (‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3)) * (1 + t ^ 2)⁻¹)
      MeasureTheory.volume :=
    integrable_inv_one_add_sq.const_mul _
  have hle := MeasureTheory.integral_mono (integrable_mellinTerm238 hx n).norm hg
    (fun t => norm_mellinTerm238_le hx n t)
  calc ∫ t : ℝ, ‖mellinTerm238 x n t‖
      ≤ ∫ t : ℝ, ‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3) * (1 + t ^ 2)⁻¹ := hle
    _ = ‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3) * Real.pi := by
        rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]

/-- Summability of `n ↦ ∫ ‖F_n‖` (dominated by `Σ Λ(n)/n²`). -/
theorem summable_integral_norm_mellinTerm238 {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => ∫ t : ℝ, ‖mellinTerm238 x n t‖) := by
  refine (summable_norm_term238.mul_left ((2 * x ^ 3) * Real.pi)).of_nonneg_of_le
    (fun n => MeasureTheory.integral_nonneg (fun t => norm_nonneg _)) (fun n => ?_)
  calc ∫ t : ℝ, ‖mellinTerm238 x n t‖
      ≤ ‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3) * Real.pi :=
        integral_norm_mellinTerm238_le hx n
    _ = ((2 * x ^ 3) * Real.pi) * ‖LSeries.term lamC173 (2 : ℂ) n‖ := by ring

/-- **Per-term Perron integral:** the `n`-th summand integrates to
`2π·Λ(n)·(x−n)₊`. Proof: at `s = 2 + it` the summand is
`Λ(n)·x·(y^s/(s(s+1)))` with `y = x/n`, and
`(1/2π)∫ y^{s+1}/(s(s+1)) = (y−1)₊` (`perronKernel238`), while
`y^{s+1} = y·y^s` and `y⁻¹·(y−1)₊ = (x−n)₊/x`. -/
theorem integral_mellinTerm238 {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∫ t : ℝ, mellinTerm238 x n t
      = ((2 * Real.pi * (ArithmeticFunction.vonMangoldt n * max (x - n) 0) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : mellinTerm238 x 0 = fun _ => 0 := by
      funext t
      simp [mellinTerm238]
    rw [h0]
    simp
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hypos : 0 < x / n := div_pos hx hnpos
    have hyne : (x / n : ℝ) ≠ 0 := hypos.ne'
    -- step 1: rewrite the summand as `Λ(n)·x·(y^s/(s(s+1)))`
    have hF_eq : (fun t => mellinTerm238 x n t) = fun (t : ℝ) =>
        lamC173 n * (x : ℂ) *
          (((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
      funext t
      rw [mellinTerm238, LSeries.term_of_ne_zero hn]
      have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have hxs : (x : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)
          = (x : ℂ) * (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) := by
        rw [Complex.cpow_add _ _ hxne, Complex.cpow_one]
        ring
      rw [hxs]
      have hdiv : (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
            (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)
          = ((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) :=
        ofReal_cpow_div163 hx hnpos _
      calc lamC173 n / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) *
            ((x : ℂ) * (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))
          = lamC173 n * (x : ℂ) *
              (((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
                (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
            ring
        _ = lamC173 n * (x : ℂ) *
              ((((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
            rw [hdiv]
    rw [hF_eq, integral_const_mul]
    -- step 2: the inner integral over `t`
    have hI : (∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))
        = ((2 * Real.pi * (max (x - n) 0 / x) : ℝ) : ℂ) := by
      have hsplit : (∫ t : ℝ,
            ((x / n : ℝ) : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))
          = ((x / n : ℝ) : ℂ) *
              ∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with t
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hyne), Complex.cpow_one]
        ring
      have hper' : (∫ t : ℝ,
            ((x / n : ℝ) : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))
          = (2 * (Real.pi : ℂ)) * ((max (x / n - 1) 0 : ℝ) : ℂ) := by
        have hper := perronKernel238 (y := x / n) (c := 2) hypos.le (by norm_num)
        have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
          refine mul_ne_zero (by norm_num) ?_
          have hp : (Real.pi : ℂ) ≠ 0 := by
            simp
          exact hp
        have h := congrArg (fun z : ℂ => (2 * (Real.pi : ℂ)) * z) hper
        rwa [← mul_assoc, one_div, mul_inv_cancel₀ h2pi, one_mul] at h
      have hm : (x / n : ℝ)⁻¹ * max (x / n - 1) 0 = max (x - n) 0 / x := by
        have h1 : max (x / n - 1) 0 = max (x - n) 0 / n := by
          rw [show x / n - 1 = (x - n) / n by field_simp]
          conv_lhs => rw [show (0 : ℝ) = 0 / n by simp]
          rw [max_div_div_right hnpos.le]
        rw [h1, inv_div]
        field_simp
      have h0 : (∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))
          = ((x / n : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) := by
        have hyne' : ((x / n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyne
        rw [hsplit, inv_mul_cancel_left₀ hyne']
      rw [h0, hper']
      calc ((x / n : ℝ)⁻¹ : ℂ) *
            ((2 * (Real.pi : ℂ)) * ((max (x / n - 1) 0 : ℝ) : ℂ))
          = (2 * (Real.pi : ℂ)) *
              (((x / n : ℝ)⁻¹ * max (x / n - 1) 0 : ℝ) : ℂ) := by
            push_cast
            ring
        _ = (2 * (Real.pi : ℂ)) * ((max (x - n) 0 / x : ℝ) : ℂ) := by rw [hm]
        _ = ((2 * Real.pi * (max (x - n) 0 / x) : ℝ) : ℂ) := by
            push_cast
            ring
    rw [hI]
    rw [show lamC173 n = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) from rfl]
    push_cast
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp

/-- The finite sum of residues of the `ψ₁` Mellin kernel at the nontrivial zeros
inside the rectangle `[σ₀, 2] × [−T, T]`, with multiplicity:
`Σ_ρ weight(ρ)·x^{ρ+1}/(ρ(ρ+1))`. The `if` has finite support by `N(T) ≪ T log T`
(`zeroCount182`); outside the critical strip there are no nontrivial zeros. -/
noncomputable def rectZeroSum238 (x σ₀ T : ℝ) : ℂ :=
  ∑ᶠ ρ : Zero190,
    if σ₀ < (ρ : ℂ).re ∧ |(ρ : ℂ).im| ≤ T then
      (weight190 ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))
    else 0

/-- **Milestone 1 (proved as `mellinIdentity238`).** The Mellin/Perron identity for `ψ₁`:
for `x > 1`,
`ψ₁(x) = (1/2πi)∫_{(2)} −(ζ′/ζ)(s)·x^{s+1}/(s(s+1)) ds
       = (1/2π)∫_{−∞}^{∞} F(2+it) dt`,
with `F = mellinIntegrand238 x`, together with integrability of the vertical
integrand. Proof route: `mellinIntegrand238_hasSum` (Tonelli, absolute
convergence on `Re s = 2`), then the per-`n` kernel identity
`(1/2πi)∫_{(c)} y^{s+1}/(s(s+1)) ds = (y − 1)₊` (`y = x/n`) from
`1/(s(s+1)) = 1/s − 1/(s+1)` and Perron's lemma `(1/2πi)∫_{(c)} y^s/s ds = 1_{y≥1}`. -/
def MellinIdentity238 : Prop :=
  ∀ x : ℝ, 1 < x →
    MeasureTheory.Integrable (fun t : ℝ => mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I)) ∧
      (psiOne238 x : ℂ) =
        (1 / (2 * Real.pi)) *
          ∫ t : ℝ, mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I)

/-- **Milestone 1: the Mellin/Perron identity for `ψ₁`** (`MellinIdentity238`), by
Tonelli: expand `−(ζ′/ζ)(2+it) = Σ Λ(n)/n^{2+it}`, integrate termwise (absolute
convergence `Σ Λ(n)/n² < ∞`), and use `∫_t y^{2+it}/(s(s+1)) = 2π(y−1)₊` at
`y = x/n` (`perronKernel238`) to get `2π·Λ(n)·(x−n)₊` per term. -/
theorem mellinIdentity238 : MellinIdentity238 := by
  intro x hx
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  constructor
  · -- integrability of the vertical integrand
    have hcont : Continuous
        (fun t : ℝ => mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      have hu : Summable (fun n : ℕ => ‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3)) :=
        summable_norm_term238.mul_right _
      have h := continuous_tsum (f := fun n : ℕ => mellinTerm238 x n)
        (continuous_mellinTerm238 hxpos) hu (fun n t => by
          refine le_trans (norm_mellinTerm238_le hxpos n t) ?_
          have h1 : (1 + t ^ 2)⁻¹ ≤ 1 := by
            rw [← one_div, div_le_one (by positivity)]
            linarith [sq_nonneg t]
          simpa using mul_le_mul_of_nonneg_left h1
            (by positivity : (0 : ℝ) ≤ ‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3)))
      have heq : (fun t : ℝ => mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I))
          = fun t => ∑' n, mellinTerm238 x n t := by
        funext t
        have h := (mellinIntegrand238_hasSum (s := ((2 : ℂ) + (t : ℂ) * Complex.I))
          (by simp) x).tsum_eq
        simp only [mellinTerm238]
        exact h.symm
      rwa [heq]
    refine (integrable_inv_one_add_sq.const_mul
      ((∑' n, ‖LSeries.term lamC173 (2 : ℂ) n‖) * (2 * x ^ 3))).mono
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hf_eq : mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I)
        = ∑' n, mellinTerm238 x n t := by
      have h := (mellinIntegrand238_hasSum (s := ((2 : ℂ) + (t : ℂ) * Complex.I))
        (by simp) x).tsum_eq
      simp only [mellinTerm238]
      exact h.symm
    have hnorm : Summable (fun n : ℕ => ‖mellinTerm238 x n t‖) :=
      (mellinIntegrand238_hasSum (s := ((2 : ℂ) + (t : ℂ) * Complex.I)) (by simp) x).summable.norm
    have hgs : Summable (fun n : ℕ =>
        ‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3) * (1 + t ^ 2)⁻¹) :=
      (summable_norm_term238.mul_right (2 * x ^ 3)).mul_right _
    rw [hf_eq, Real.norm_of_nonneg
      (by positivity :
        (0 : ℝ) ≤ (∑' n, ‖LSeries.term lamC173 (2 : ℂ) n‖) * (2 * x ^ 3) * (1 + t ^ 2)⁻¹)]
    calc ‖∑' n, mellinTerm238 x n t‖
        ≤ ∑' n, ‖mellinTerm238 x n t‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' n, ‖LSeries.term lamC173 (2 : ℂ) n‖ * (2 * x ^ 3) * (1 + t ^ 2)⁻¹ :=
          hnorm.tsum_le_tsum (fun n => norm_mellinTerm238_le hxpos n t) hgs
      _ = (∑' n, ‖LSeries.term lamC173 (2 : ℂ) n‖) * (2 * x ^ 3) * (1 + t ^ 2)⁻¹ := by
          rw [tsum_mul_right, tsum_mul_right]
  · -- the Mellin identity
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
      (μ := MeasureTheory.volume) (F := mellinTerm238 x)
      (integrable_mellinTerm238 hxpos) (summable_integral_norm_mellinTerm238 hxpos)
    have hIntEq : (∫ t : ℝ, mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I))
        = ∑' n : ℕ, ∫ t : ℝ, mellinTerm238 x n t := by
      rw [show (fun t : ℝ => mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I))
          = fun t => ∑' n, mellinTerm238 x n t from by
        funext t
        have h := (mellinIntegrand238_hasSum (s := ((2 : ℂ) + (t : ℂ) * Complex.I))
          (by simp) x).tsum_eq
        simp only [mellinTerm238]
        exact h.symm]
      exact hswap.symm
    rw [hIntEq]
    have hsum2 : (∑' n : ℕ, ∫ t : ℝ, mellinTerm238 x n t)
        = ∑' n : ℕ, ((2 * Real.pi : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt n * max (x - n) 0 : ℝ) : ℂ) :=
      tsum_congr fun n => by
        rw [integral_mellinTerm238 hxpos n]
        push_cast
        ring
    rw [hsum2, tsum_mul_left]
    have hcast2 : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
      push_cast
      ring
    rw [hcast2]
    have hpsi : (psiOne238 x : ℂ)
        = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * max (x - n) 0 : ℝ) : ℂ) := by
      have hsupp : ∀ n : ℕ, n ∉ Finset.Icc 1 ⌊x⌋₊ →
          ((ArithmeticFunction.vonMangoldt n * max (x - n) 0 : ℝ) : ℂ) = 0 := by
        intro n hn
        rcases eq_or_ne n 0 with h0 | hpos
        · subst h0
          simp
        · have hgt : ⌊x⌋₊ < n := by
            by_contra hle
            push Not at hle
            exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hpos, hle⟩)
          have hnx : x < n := by
            have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith [Nat.lt_floor_add_one x]
          have hmax : max (x - n) 0 = 0 := max_eq_right (by linarith)
          simp [hmax]
      calc (psiOne238 x : ℂ)
          = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              ((ArithmeticFunction.vonMangoldt n * (x - n) : ℝ) : ℂ) := by
            rw [psiOne238, Complex.ofReal_sum]
        _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              ((ArithmeticFunction.vonMangoldt n * max (x - n) 0 : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro n hn
            have hnx : (n : ℝ) ≤ x :=
              le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le hxpos.le)
            rw [max_eq_left (show 0 ≤ x - n by linarith)]
        _ = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * max (x - n) 0 : ℝ) : ℂ) :=
            (tsum_eq_sum hsupp).symm
    rw [hpsi]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      refine mul_ne_zero (by norm_num) ?_
      simp
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]


/-- **Milestone 2 (open).** The rectangle shift identity for the `ψ₁` kernel:
for `1 < c`, `2 ≤ T`, `0 < σ₀ < 1` and no zero of `ζ` on the boundary of
`[σ₀, c] × [−T, T]`, the normalized boundary integral
`(1/2π)[V(c) − V(σ₀) + H(T) − H(−T)]` equals the residues inside:
`x²/2` at `s = 1` (the pole of `ζ`), minus `rectZeroSum238 x σ₀ T`
(the zeros; the kernel poles at `s = 0, −1` lie outside since `σ₀ > 0`).
Proved by Cauchy–Goursat (Phase 179's `boundary_perronIntegrand179` pattern)
for the shifted kernel. -/
def RectangleShift238 : Prop :=
  ∀ (x c T σ₀ : ℝ), 1 < x → 1 < c → 2 ≤ T → 0 < σ₀ → σ₀ < 1 → σ₀ < c →
    (∀ ρ ∈ (finite_zeroSet182 T).toFinset,
      (ρ : ℂ).re ≠ σ₀ ∧ (ρ : ℂ).re ≠ c ∧ (ρ : ℂ).im ≠ T ∧ (ρ : ℂ).im ≠ -T) →
    (1 / (2 * Real.pi)) *
        (mellinVertical238 x c T - mellinVertical238 x σ₀ T +
          Complex.I * mellinHorizontal238 x σ₀ c T -
          Complex.I * mellinHorizontal238 x σ₀ c (-T)) =
      (x : ℂ) ^ 2 / 2 - rectZeroSum238 x σ₀ T

/-- **Milestone 3 (open).** The boundary estimates at height `T = (log x)^M`
and `c = 1 + 1/log x`, on the zero-free line `σ₀ = 1 − c'/(2·log(T+2))`
(a consequence of the sharp zero-free region `SharpWidth173 c'`,
Phase 219): all four edge pieces are `≪ x²/log^A x`.
Inputs used in the intended proof: `norm_logDeriv_riemannZeta_le195`
(log-derivative bound), `zeroCount182` (`N(T) ≪ T log T`) and the weighted
zero sums `weightedZeroCount234_le`, `weightedInvNormPartial234_le`. -/
def BoundaryEstimate238 (A M : ℕ) (c' : ℝ) : Prop :=
  SharpWidth173 c' →
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      let T : ℝ := (Real.log x) ^ M
      let σ₀ : ℝ := 1 - c' / (2 * Real.log (T + 2))
      ‖mellinVertical238 x (1 + 1 / Real.log x) T‖ ≤ C * x ^ 2 / (Real.log x) ^ A ∧
      ‖mellinVertical238 x σ₀ T‖ ≤ C * x ^ 2 / (Real.log x) ^ A ∧
      ‖mellinHorizontal238 x σ₀ (1 + 1 / Real.log x) T‖ ≤ C * x ^ 2 / (Real.log x) ^ A ∧
      ‖mellinHorizontal238 x σ₀ (1 + 1 / Real.log x) (-T)‖ ≤ C * x ^ 2 / (Real.log x) ^ A

end

end ProofGen.Erdos479
