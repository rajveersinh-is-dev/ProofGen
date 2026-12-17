module

public import ProofGen.Erdos479.Phase230RelativePIT
public import ProofGen.Erdos479.Phase180Xi
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.ZetaValues

/-!
# Erdős Problem 479: Phase 231 — the completed `L(s, χ₃)` and its `Ξ`-function:
# entire, functional equation, log-derivative bridge, growth modulo one strip bound

## Inventory of Mathlib (task item C)

Mathlib **does** have the completed Dirichlet `L`-function and its functional
equation (`Mathlib/NumberTheory/LSeries/DirichletContinuation.lean`):

* `DirichletCharacter.completedLFunction` (line 231), defined via
  `ZMod.completedLFunction` (`ZMod.lean:295`);
* `DirichletCharacter.differentiable_completedLFunction` (line 257): entire for
  nontrivial `χ`;
* `DirichletCharacter.LFunction_eq_completed_div_gammaFactor` (line 266):
  `LFunction χ s = completedLFunction χ s / gammaFactor χ s`;
* `DirichletCharacter.gammaFactor` (line 206): `Gammaℝ s` if `χ` even,
  `Gammaℝ (s+1)` if odd (`Odd.gammaFactor_def`, line 213);
* `DirichletCharacter.rootNumber` (line 279) and the **functional equation**
  `IsPrimitive.completedLFunction_one_sub` (line 291):
  `completedLFunction χ (1-s) = N^(s-1/2) · rootNumber χ · completedLFunction χ⁻¹ s`
  for primitive `χ`;
* nonvanishing `completedLFunction_ne_zero_of_one_le_re`
  (`Nonvanishing.lean:425`).

Mathlib has **no** Hadamard factorisation, zero count, or partial fractions for
any Dirichlet `L`-function (`Mathlib/Analysis/Complex/Hadamard.lean` is the
three-lines theorem and Jensen's formula only), and no strip bound for
`L(1+it, χ)`. The tree's Phases 180–196 machinery
(`riemannXi181`, Jensen count, affine factor, partial fractions) is
`riemannZeta`-specific. This file builds the `χ₃` analogues of the first
bricks and names the two remaining inputs precisely.

## The character `χ₃` (Tier A, §1–§2)

`χ₃ = chi3Dir226` (Phase 226) is **odd** (`χ₃(-1) = χ₃(2) = -1`), **primitive**
mod `3` (conductor divides `3` and is not `1`), self-inverse (`χ₃² = 1`,
Phase 230), and its **root number is `1`**: the Gauss sum is
`e^{2πi/3} − e^{4πi/3} = i√3`, and `rootNumber = gaussSum / I / √3 = 1`.
Hence the Mathlib FE becomes, for the completed `L`-function `Λ₃`,
`Λ₃(1-s) = 3^{s-1/2} Λ₃(s)`.

## The function `Ξχ` (Tier A, §3)

`XiChi231 s := (3:ℂ)^(s/2) · Λ₃(s)`. The factor `3^{s/2}` is chosen so that
`XiChi231 (1-s) = XiChi231 s` exactly (the exponent `a = 1/2` is forced by
`a(1-s) + (s-1/2) = as`). `XiChi231` is entire (Mathlib differentiability of
`Λ₃` for nontrivial `χ₃`, times the entire `3^{s/2}`), satisfies the symmetric
FE, is nonzero at `2`, and on the open strip `0 < Re s < 1` its zeros are
exactly those of `L(s, χ₃)`: `XiChi231 s = 3^{s/2} · L(s,χ₃) · Gammaℝ(s+1)`
with both outer factors nonzero there. Note there are **no** polynomial
factors `s(s-1)` to multiply in, unlike `riemannXi181`: `Λ₃` is already
entire for nontrivial `χ₃`, and the trivial zeros of `L(s,χ₃)` at negative
odd integers are zeros of the *uncompleted* `L` coming from poles of
`Gammaℝ(s+1)`, not zeros of `Ξχ` (which is `≠ 0` there in the classical
normalisation; in any case `Ξχ` is entire by Mathlib).

## Log-derivative bridge (Tier A, §4)

For `-1 < Re s` and `L(s,χ₃) ≠ 0`,
`logDeriv L₃ s = logDeriv Ξχ s − (log 3)/2 + (log π)/2 − ψ((s+1)/2)/2`,
the exact analogue of Phase 195 `zeta_eq195` + `logDeriv_riemannZeta_eq195`
minus the Hadamard sum. Consequently a Hadamard factorisation of `Ξχ`
(Phase 194 analogue) differentiates to the partial-fraction formula for
`L₃'/L₃` by the *proved* bridge (§6, conditional Tier B).

## Growth (Tier A unconditional on `Re ≥ 2` and on compacta; Tier B in the strip, §5)

`‖L₃(s)‖ ≤ 2` for `Re s ≥ 2` (Dirichlet series dominated by `ζ(2) = π²/6`),
and `‖Gammaℝ(s+1)‖ ≤ Γ((Re s + 1)/2)` with `realGamma_le_exp_log`
(Phase 180) gives `exp(O(r log r))` growth of `Ξχ` for `Re s ≥ 2`; compacta
are absorbed by continuity. In the strip `1/2 ≤ Re s ≤ 2` the missing input is
a polynomial bound for `L₃` itself, named `StripBoundL231` (Tier B): the
route is Phase 150's cutoff proof for `ζ(1+it)` (`Phase150MertensRate.lean:599`)
adapted to `χ₃` by grouping the tail in triples of consecutive integers
(using `χ₃` bounded partial sums: each triple contributes a difference of two
`n^{-s}` terms), then Phase 155's three-lines pattern
(`Phase155Interp12.lean:388`) — but three-lines on `[1,2]` additionally needs
an a priori polynomial bound on `[1/2,1]`, which is the partial-summation /
Hurwitz–Mellin step not in Mathlib or the tree. From `StripBoundL231` the
full bound `‖Ξχ s‖ ≤ exp(A + B(‖s‖+2)log(‖s‖+2))` for all `s` is **proved**
here (§5). The Jensen zero count `N(T) ≪ T log T` for `Ξχ` then follows by
Phase 181's argument from this growth (centre `2`, `Ξχ(2) ≠ 0` proved in §3);
it is not reproved here.

## Tiers

* **Tier A (proved):** §1 (`χ₃` odd, primitive, `χ₃⁻¹ = χ₃`), §2
  (`rootNumber χ₃ = 1`), §3 (`Ξχ` entire, symmetric FE, `Ξχ(2) ≠ 0`, strip
  zero correspondence), §4 (log-derivative bridge), §5 `‖L₃‖ ≤ 2` on
  `Re ≥ 2`, `‖Gammaℝ(s+1)‖ ≤ 4` on `1/2 ≤ Re ≤ 2`, growth on compacta and on
  `Re ≥ 2`.
* **Tier B (named, OPEN):** `StripBoundL231` (§5) ⇒ full growth (§5);
  `HadamardXiChi231` (§6: partial-fraction identity for `logDeriv Ξχ` with
  summable zero sum) + `HadamardRest231` (§6: the Phase 196-type rest bound
  for the non-distinguished zeros and the digamma term) ⇒
  `PrincipalPartChi230` (§6), discharging the single OPEN input of
  Phase 230 §4. The Dedekind shortcut (`L'/L = ζ_K'/ζ_K − ζ'/ζ` on `Re > 1`,
  Phase 226/230) is *not* used: it would need the same Hadamard package for
  `ζ_{ℚ(ω)}`, which is absent (§6 remark).
* **Tier C (analysis):** this header and the blocker list in §5/§6.

No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

set_option linter.style.setOption false
set_option linter.style.openClassical false

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology

/-! ## 1. `χ₃` is odd, primitive, and self-inverse (Tier A) -/

/-- **`χ₃` is odd (Phase 231):** `χ₃(-1) = -1`, since `-1 = 2` in `ZMod 3` and
`χ₃(2) = -1` (Phase 226). Hence its gamma factor is `Gammaℝ(s+1)`
(`DirichletCharacter.Odd.gammaFactor_def`). -/
theorem chi3Dir226_odd231 : DirichletCharacter.Odd chi3Dir226 := by
  have hneg : (-1 : ZMod 3) = 2 := by decide
  show chi3Dir226 (-1) = -1
  rw [hneg]
  exact chi3Dir226_two

/-- **`χ₃` is primitive mod 3 (Phase 231):** its conductor divides `3`
(`conductor_dvd_level`), is nonzero (`conductor_ne_zero`), and is not `1`
(otherwise `χ₃ = 1` by `eq_one_iff_conductor_eq_one`, contradicting
`chi3Dir226_ne_one`). Since `3` is prime, the conductor is `3`. -/
theorem chi3Dir226_isPrimitive231 : DirichletCharacter.IsPrimitive chi3Dir226 := by
  have hdvd : chi3Dir226.conductor ∣ 3 :=
    DirichletCharacter.conductor_dvd_level chi3Dir226
  have hne0 : chi3Dir226.conductor ≠ 0 :=
    DirichletCharacter.conductor_ne_zero chi3Dir226
  have hne1 : chi3Dir226.conductor ≠ 1 := by
    intro h
    exact chi3Dir226_ne_one
      (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h | h
  · exact absurd h hne1
  · exact h

/-- **`χ₃⁻¹ = χ₃` (Phase 231):** from `χ₃² = 1` (Phase 230 `chi3Dir226_sq`). -/
theorem chi3Dir226_inv231 : chi3Dir226⁻¹ = chi3Dir226 := by
  have h : chi3Dir226 * chi3Dir226 = 1 := by
    rw [← pow_two]
    exact chi3Dir226_sq
  exact inv_eq_of_mul_eq_one_left h

/-! ## 2. The root number of `χ₃` is `1` (Tier A) -/

/-- `exp((2π/3)·i) = -1/2 + i·√3/2` (Phase 231). -/
theorem exp_two_pi_div_three_I231 :
    Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [heq, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [Complex.ext_iff]
  constructor
  · simp only [Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    rw [hcos]
    norm_num
  · simp only [Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    rw [hsin]
    norm_num

/-- `exp((4π/3)·i) = -1/2 - i·√3/2` (Phase 231). -/
theorem exp_four_pi_div_three_I231 :
    Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hcos : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have heq : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [heq, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  have hsin : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have heq : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [heq, Real.sin_add_pi, Real.sin_pi_div_three]
  rw [Complex.ext_iff]
  constructor
  · simp only [Complex.exp_ofReal_mul_I_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    rw [hcos]
    norm_num
  · simp only [Complex.exp_ofReal_mul_I_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    rw [hsin]
    norm_num

/-- **Gauss sum of `χ₃` (Phase 231):** `∑_{a ∈ ZMod 3} χ₃(a)·e^{2πia/3} = i√3`.
Only `a = 1, 2` contribute: `e^{2πi/3} − e^{4πi/3} = i√3`. -/
theorem gaussSum_chi3Dir226231 :
    gaussSum chi3Dir226 ZMod.stdAddChar = Complex.I * (Real.sqrt 3 : ℂ) := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h1 : ZMod.stdAddChar (1 : ZMod 3) =
      Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    have h := ZMod.stdAddChar_coe (N := 3) (1 : ℤ)
    rw [show ((1 : ℤ) : ZMod 3) = 1 by norm_num] at h
    rw [h]
    congr 1
    push_cast
    ring
  have h2 : ZMod.stdAddChar (2 : ZMod 3) =
      Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    have h := ZMod.stdAddChar_coe (N := 3) (2 : ℤ)
    rw [show ((2 : ℤ) : ZMod 3) = 2 by norm_num] at h
    rw [h]
    congr 1
    push_cast
    ring
  unfold gaussSum
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [chi3Dir226_zero, chi3Dir226_one, chi3Dir226_two, h1, h2,
    exp_two_pi_div_three_I231, exp_four_pi_div_three_I231]
  simp only [AddChar.map_zero_eq_one, zero_mul, mul_one, mul_neg, add_zero]
  ring

/-- **Root number of `χ₃` is `1` (Phase 231):**
`rootNumber χ₃ = gaussSum / I^(if even then 0 else 1) / 3^(1/2) = (i√3)/I/√3 = 1`.
`χ₃` is odd, so the `if`dyresolves to `I^1 = I`; `(3:ℂ)^(1/2) = √3`. -/
theorem rootNumber_chi3Dir226231 :
    DirichletCharacter.rootNumber chi3Dir226 = 1 := by
  have hnotEven : ¬ DirichletCharacter.Even chi3Dir226 := by
    intro hEven
    have h1 : chi3Dir226 (-1) = 1 := hEven
    have h2 : chi3Dir226 (-1) = -1 := chi3Dir226_odd231
    rw [h1] at h2
    norm_num at h2
  have h3sqrt : ((3 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by push_cast; ring,
      show ((3 : ℕ) : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    rw [Real.sqrt_eq_rpow]
  rw [DirichletCharacter.rootNumber, if_neg hnotEven, gaussSum_chi3Dir226231, h3sqrt]
  have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)
  simp only [pow_one]
  field_simp

/-! ## 3. The function `Ξχ` (Tier A) -/

/-- **The completed `Ξ`-function of `χ₃` (Phase 231):**
`XiChi231 s = 3^{s/2} · Λ₃(s)`, where `Λ₃ = completedLFunction χ₃` is Mathlib's
completed Dirichlet `L`-function. The factor `3^{s/2}` normalises the Mathlib
functional equation `Λ₃(1-s) = 3^{s-1/2} Λ₃(s)` (root number `1`, `χ₃⁻¹ = χ₃`)
to the symmetric form `XiChi231 (1-s) = XiChi231 s`. -/
noncomputable def XiChi231 (s : ℂ) : ℂ :=
  (3 : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction chi3Dir226 s

/-- `3^(s/2) ≠ 0` (Phase 231). -/
theorem three_cpow_div_two_ne_zero231 (s : ℂ) : (3 : ℂ) ^ (s / 2) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))

/-- **`Ξχ` is entire (Phase 231):** `3^{s/2}` is entire and
`completedLFunction χ₃` is entire by Mathlib
(`DirichletCharacter.differentiable_completedLFunction`, `χ₃ ≠ 1`). -/
theorem differentiable_XiChi231 : Differentiable ℂ XiChi231 := by
  unfold XiChi231
  have hcpow : Differentiable ℂ (fun s : ℂ => (3 : ℂ) ^ (s / 2)) := fun s =>
    (differentiableAt_id.div_const 2).const_cpow (Or.inl (by norm_num : (3 : ℂ) ≠ 0))
  exact hcpow.mul (DirichletCharacter.differentiable_completedLFunction
    chi3Dir226_ne_one)

/-- **Symmetric functional equation for `Ξχ` (Phase 231):**
`XiChi231 (1-s) = XiChi231 s`. From Mathlib
`IsPrimitive.completedLFunction_one_sub` at `χ₃`, with `χ₃` primitive (§1),
`χ₃⁻¹ = χ₃` (§1), `rootNumber χ₃ = 1` (§2), and
`(1-s)/2 + (s - 1/2) = s/2`. -/
theorem XiChi231_one_sub231 (s : ℂ) : XiChi231 (1 - s) = XiChi231 s := by
  have hfe := chi3Dir226_isPrimitive231.completedLFunction_one_sub (χ := chi3Dir226) s
  rw [chi3Dir226_inv231, rootNumber_chi3Dir226231] at hfe
  unfold XiChi231
  rw [hfe]
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  simp only [mul_one, Nat.cast_ofNat]
  rw [← mul_assoc, ← Complex.cpow_add _ _ h3,
    show (1 - s) / 2 + (s - 1 / 2) = s / 2 by ring]

/-- **`Ξχ` at the gamma-factor relation (Phase 231):**
`completedLFunction χ₃ s = LFunction χ₃ s · Gammaℝ(s+1)` whenever
`Gammaℝ(s+1) ≠ 0`, from `LFunction_eq_completed_div_gammaFactor` and
`Odd.gammaFactor_def` (`χ₃` odd). -/
theorem completedLFunction_chi3_eq231 {s : ℂ} (hΓ : Complex.Gammaℝ (s + 1) ≠ 0) :
    DirichletCharacter.completedLFunction chi3Dir226 s =
      DirichletCharacter.LFunction chi3Dir226 s * Complex.Gammaℝ (s + 1) := by
  have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi3Dir226 s
    (Or.inr (by norm_num : (3 : ℕ) ≠ 1))
  rw [chi3Dir226_odd231.gammaFactor_def] at h
  rw [h, div_mul_cancel₀ _ hΓ]

/-- **`Ξχ = 3^{s/2} · L₃(s) · Gammaℝ(s+1)` (Phase 231)** when `Gammaℝ(s+1) ≠ 0`. -/
theorem XiChi231_eq231 {s : ℂ} (hΓ : Complex.Gammaℝ (s + 1) ≠ 0) :
    XiChi231 s = (3 : ℂ) ^ (s / 2) * DirichletCharacter.LFunction chi3Dir226 s *
      Complex.Gammaℝ (s + 1) := by
  rw [XiChi231, completedLFunction_chi3_eq231 hΓ]
  ring

/-- **`Ξχ(2) ≠ 0` (Phase 231):** the analogue of Phase 181
`riemannXi181_two_ne_zero`, for use as Jensen centre. `Γℝ(3) ≠ 0` since
`Re 3 > 0`; `L₃(2) ≠ 0` by Mathlib nonvanishing on `Re ≥ 1` (Phase 226). -/
theorem XiChi231_two_ne_zero231 : XiChi231 2 ≠ 0 := by
  have hΓ : Complex.Gammaℝ ((2 : ℂ) + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  rw [XiChi231_eq231 hΓ]
  refine mul_ne_zero (mul_ne_zero (three_cpow_div_two_ne_zero231 2) ?_) hΓ
  exact chi3Dir226_LFunction_ne_zero_of_one_le_re (by norm_num)

/-- **Zero correspondence on the open strip (Phase 231):** for
`0 < Re s < 1`, `XiChi231 s = 0 ↔ LFunction χ₃ s = 0`. Both outer factors are
nonzero: `3^{s/2} ≠ 0` always, and `Gammaℝ(s+1) ≠ 0` since `Re (s+1) > 0`.
The analogue of Phase 180 `xi180_eq_zero_iff`. -/
theorem XiChi231_eq_zero_iff231 {s : ℂ} (h1 : 0 < s.re) (h2 : s.re < 1) :
    XiChi231 s = 0 ↔ DirichletCharacter.LFunction chi3Dir226 s = 0 := by
  have hΓ : Complex.Gammaℝ (s + 1) ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith
  rw [XiChi231_eq231 hΓ]
  constructor
  · intro hzero
    rcases mul_eq_zero.mp hzero with h | h
    · rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (three_cpow_div_two_ne_zero231 s)
      · exact h1
    · exact absurd h hΓ
  · intro h
    rw [h]
    simp

/-! ## 4. The log-derivative bridge (Tier A)

The analogue of Phase 195 `zeta_eq195` + `logDeriv_riemannZeta_eq195` for
`Ξχ`: differentiating `XiChi231_eq231` logarithmically. The elementary
`logDeriv` lemmas are Phase 195 §2 adapted (base `3` instead of `π`, shift
`s ↦ s+1` for the odd gamma factor). -/

/-- Log-derivative of a pointwise product, in `λ`-shape (Phase 195
`logDeriv_mul_lambda195`). -/
theorem logDeriv_mul_lambda231 {f g : ℂ → ℂ} {x : ℂ} (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt ℂ f x) (hdg : DifferentiableAt ℂ g x) :
    logDeriv (fun z => f z * g z) x = logDeriv f x + logDeriv g x := by
  change logDeriv (f * g) x = _
  exact logDeriv_mul x hf hg hdf hdg

/-- `logDeriv (c^(z/2)) s = (1/2) log c` for `c ≠ 0` (Phase 195
`logDeriv_cpow_div_two195`, generalised base). -/
theorem logDeriv_cpow_div_two231 {c : ℂ} (hc : c ≠ 0) (s : ℂ) :
    logDeriv (fun z : ℂ => c ^ (z / 2)) s = (1 / 2) * Complex.log c := by
  have hcomp : logDeriv ((fun z : ℂ => c ^ z) ∘ (fun z : ℂ => z / 2)) s =
      logDeriv (fun z : ℂ => c ^ z) (s / 2) *
        deriv (fun z : ℂ => z / 2) s :=
    logDeriv_comp (f := fun z : ℂ => c ^ z) (g := fun z : ℂ => z / 2)
      (differentiableAt_id.const_cpow (Or.inl hc)) (by fun_prop)
  rw [show (fun z : ℂ => c ^ (z / 2)) =
      ((fun z : ℂ => c ^ z) ∘ (fun z : ℂ => z / 2)) from rfl, hcomp,
    Complex.logDeriv_const_cpow hc]
  have hd : deriv (fun z : ℂ => z / 2) s = 1 / 2 := by
    have h := (hasDerivAt_id s).div_const 2
    exact h.deriv
  rw [hd]
  ring

/-- `logDeriv (Γ((z+1)/2)) s = (1/2) ψ((s+1)/2)` (Phase 195
`logDeriv_Gamma_div_two195`, shifted). Requires `Γ((s+1)/2) ≠ 0`, which
excludes the poles `-ℕ`. -/
theorem logDeriv_Gamma_add_one_div_two231 {s : ℂ}
    (hG : Complex.Gamma ((s + 1) / 2) ≠ 0) :
    logDeriv (fun z : ℂ => Complex.Gamma ((z + 1) / 2)) s =
      (1 / 2) * Complex.digamma ((s + 1) / 2) := by
  have hpole : ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ) := by
    intro m hm
    exact hG ((Complex.Gamma_eq_zero_iff _).mpr ⟨m, hm⟩)
  have hcomp : logDeriv (Complex.Gamma ∘ (fun z : ℂ => (z + 1) / 2)) s =
      logDeriv Complex.Gamma ((s + 1) / 2) *
        deriv (fun z : ℂ => (z + 1) / 2) s :=
    logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => (z + 1) / 2)
      (Complex.differentiableAt_Gamma ((s + 1) / 2) hpole) (by fun_prop)
  rw [show (fun z : ℂ => Complex.Gamma ((z + 1) / 2)) =
      Complex.Gamma ∘ (fun z : ℂ => (z + 1) / 2) from rfl, hcomp, Complex.digamma_def]
  have hd : deriv (fun z : ℂ => (z + 1) / 2) s = 1 / 2 := by
    have h := ((hasDerivAt_id s).add_const (1 : ℂ)).div_const 2
    simpa using h.deriv
  rw [hd]
  ring

/-- `logDeriv (Γℝ(z+1)) s = -(1/2) log π + (1/2) ψ((s+1)/2)` (Phase 231),
from `Γℝ(w) = π^{-w/2} Γ(w/2)` at `w = s+1`. -/
theorem logDeriv_Gammaℝ_add_one231 {s : ℂ} (hΓ : Complex.Gammaℝ (s + 1) ≠ 0) :
    logDeriv (fun z : ℂ => Complex.Gammaℝ (z + 1)) s =
      -(1 / 2) * Complex.log (Real.pi : ℂ) +
        (1 / 2) * Complex.digamma ((s + 1) / 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : Complex.Gamma ((s + 1) / 2) ≠ 0 := by
    intro hG0
    apply hΓ
    rw [Complex.Gammaℝ_def, hG0, mul_zero]
  have hpole : ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ) := by
    intro m hm
    exact hG ((Complex.Gamma_eq_zero_iff _).mpr ⟨m, hm⟩)
  have hdπ : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + 1) / 2)) s :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -(z + 1) / 2) s).const_cpow
      (Or.inl hπ)
  have hdΓ : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((z + 1) / 2)) s :=
    (Complex.differentiableAt_Gamma ((s + 1) / 2) hpole).comp s (by fun_prop)
  have hfun : (fun z : ℂ => Complex.Gammaℝ (z + 1)) =
      fun z : ℂ => (Real.pi : ℂ) ^ (-(z + 1) / 2) * Complex.Gamma ((z + 1) / 2) :=
    funext fun z => Complex.Gammaℝ_def (z + 1)
  have hπlog : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + 1) / 2)) s =
      -(1 / 2) * Complex.log (Real.pi : ℂ) := by
    have hcomp : logDeriv ((fun z : ℂ => (Real.pi : ℂ) ^ z) ∘
        (fun z : ℂ => -(z + 1) / 2)) s =
        logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ z) (-(s + 1) / 2) *
          deriv (fun z : ℂ => -(z + 1) / 2) s :=
      logDeriv_comp (f := fun z : ℂ => (Real.pi : ℂ) ^ z)
        (g := fun z : ℂ => -(z + 1) / 2)
        (differentiableAt_id.const_cpow (Or.inl hπ)) (by fun_prop)
    rw [show (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + 1) / 2)) =
        ((fun z : ℂ => (Real.pi : ℂ) ^ z) ∘ (fun z : ℂ => -(z + 1) / 2)) from rfl,
      hcomp, Complex.logDeriv_const_cpow hπ]
    have hd : deriv (fun z : ℂ => -(z + 1) / 2) s = -(1 / 2) := by
      have h := (((hasDerivAt_id s).add_const (1 : ℂ)).neg).div_const 2
      have h2 : HasDerivAt (fun z : ℂ => -(z + 1) / 2) (-1 / 2) s := by
        convert h using 1
        ext z
        simp
      rw [h2.deriv]
      ring
    rw [hd]
    ring
  have hπne : (Real.pi : ℂ) ^ (-(s + 1) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)
  rw [hfun,
    logDeriv_mul_lambda231 (f := fun z : ℂ => (Real.pi : ℂ) ^ (-(z + 1) / 2))
      (g := fun z : ℂ => Complex.Gamma ((z + 1) / 2)) (x := s) hπne hG hdπ hdΓ,
    hπlog, logDeriv_Gamma_add_one_div_two231 hG]

/-- Differentiability of `z ↦ (3:ℂ)^(z/2)` at a point (Phase 231). -/
theorem differentiableAt_three_cpow_div_two231 (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => (3 : ℂ) ^ (z / 2)) s :=
  (differentiableAt_id.div_const 2).const_cpow
    (Or.inl (by norm_num : (3 : ℂ) ≠ 0))

/-- **Log-derivative bridge for `L(s, χ₃)` (Phase 231, Tier A):** for
`-1 < Re s` with `L(s,χ₃) ≠ 0`,
`logDeriv L₃ s = logDeriv Ξχ s − (log 3)/2 + (log π)/2 − ψ((s+1)/2)/2`.
Proof: differentiate `Ξχ = 3^{s/2} · L₃ · Γℝ(s+1)` (§3) logarithmically;
`Γℝ(s+1) ≠ 0` near `s` since `Re(s+1) > 0` persists in a neighbourhood.
This is the exact analogue of Phase 195 `logDeriv_riemannZeta_eq195`
with `Ξχ` in place of `riemannXi181` and no Hadamard sum yet. -/
theorem logDeriv_LFunction_chi3_eq231 {s : ℂ} (hs : -1 < s.re)
    (hL : DirichletCharacter.LFunction chi3Dir226 s ≠ 0) :
    logDeriv (DirichletCharacter.LFunction chi3Dir226) s =
      logDeriv XiChi231 s - (1 / 2) * Complex.log (3 : ℂ) +
        (1 / 2) * Complex.log (Real.pi : ℂ) -
        (1 / 2) * Complex.digamma ((s + 1) / 2) := by
  have hΓ : Complex.Gammaℝ (s + 1) ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hΞfun : XiChi231 =ᶠ[𝓝 s]
      fun z : ℂ => (3 : ℂ) ^ (z / 2) *
        (DirichletCharacter.LFunction chi3Dir226 z * Complex.Gammaℝ (z + 1)) := by
    have hmem : {z : ℂ | -1 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hmem] with z hz
    have hΓz : Complex.Gammaℝ (z + 1) ≠ 0 := by
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      simp only [Complex.add_re, Complex.one_re]
      linarith
    rw [XiChi231_eq231 hΓz]
    ring
  have hΞlog : logDeriv XiChi231 s =
      logDeriv (fun z : ℂ => (3 : ℂ) ^ (z / 2) *
        (DirichletCharacter.LFunction chi3Dir226 z * Complex.Gammaℝ (z + 1))) s :=
    (logDeriv_congr_nhds hΞfun).self_of_nhds
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : Complex.Gamma ((s + 1) / 2) ≠ 0 := by
    intro hG0
    apply hΓ
    rw [Complex.Gammaℝ_def, hG0, mul_zero]
  have hpole : ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ) := by
    intro m hm
    exact hG ((Complex.Gamma_eq_zero_iff _).mpr ⟨m, hm⟩)
  have hdΓadd : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℝ (z + 1)) s := by
    have hfun : (fun z : ℂ => Complex.Gammaℝ (z + 1)) =
        fun z : ℂ => (Real.pi : ℂ) ^ (-(z + 1) / 2) * Complex.Gamma ((z + 1) / 2) :=
      funext fun z => Complex.Gammaℝ_def (z + 1)
    rw [hfun]
    refine DifferentiableAt.mul ?_ ?_
    · exact (by fun_prop :
        DifferentiableAt ℂ (fun z : ℂ => -(z + 1) / 2) s).const_cpow (Or.inl hπ)
    · exact (Complex.differentiableAt_Gamma ((s + 1) / 2) hpole).comp s (by fun_prop)
  have hdL : DifferentiableAt ℂ (DirichletCharacter.LFunction chi3Dir226) s :=
    chi3Dir226_differentiable_LFunction s
  rw [hΞlog,
    logDeriv_mul_lambda231 (f := fun z : ℂ => (3 : ℂ) ^ (z / 2))
      (g := fun z : ℂ => DirichletCharacter.LFunction chi3Dir226 z *
        Complex.Gammaℝ (z + 1)) (x := s)
      (three_cpow_div_two_ne_zero231 s) (mul_ne_zero hL hΓ)
      (differentiableAt_three_cpow_div_two231 s) (hdL.mul hdΓadd),
    logDeriv_mul_lambda231 (f := DirichletCharacter.LFunction chi3Dir226)
      (g := fun z : ℂ => Complex.Gammaℝ (z + 1)) (x := s) hL hΓ hdL hdΓadd,
    logDeriv_cpow_div_two231 (by norm_num : (3 : ℂ) ≠ 0) s,
    logDeriv_Gammaℝ_add_one231 hΓ]
  ring

/-! ## 5. Growth of `Ξχ`: series bound on `Re ≥ 2`, gamma bounds, and the
strip bound from one named input (Tier A + Tier B) -/

/-- `‖χ₃(n)‖ ≤ 1` for naturals `n` (Phase 231), from the real values of
Phase 230 (`chi3Dir226_natCast_real230`): values in `{-1, 0, 1}`. -/
theorem norm_chi3Dir226_natCast231 (n : ℕ) :
    ‖chi3Dir226 (n : ZMod 3)‖ ≤ 1 := by
  rw [chi3Dir226_natCast_real230]
  unfold chi3Real230
  by_cases h1 : n % 3 = 1 <;> by_cases h2 : n % 3 = 2 <;> simp [h1, h2]

/-- Term bound for the Dirichlet series of `L₃` on `Re s ≥ 2` (Phase 231):
`‖χ₃(n)·n^{-s}‖ ≤ n^{-2}` (with the `n = 0` term `0`). -/
theorem norm_term_chi3_le231 {s : ℂ} (hs : 2 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun k : ℕ => chi3Dir226 (k : ZMod 3)) s n‖ ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [LSeries.term_zero]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hnorm : ‖((n : ℂ)) ^ s‖ = (n : ℝ) ^ s.re := by
      rw [show ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hnR]
    have hX : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hnR _
    rw [LSeries.term_of_ne_zero hn0, norm_div, hnorm, div_le_iff₀ hX]
    calc ‖chi3Dir226 (n : ZMod 3)‖ ≤ 1 := norm_chi3Dir226_natCast231 n
      _ = (n : ℝ) ^ (-s.re) * (n : ℝ) ^ s.re := by
          rw [Real.rpow_neg hnR.le]
          exact (inv_mul_cancel₀ hX.ne').symm
      _ ≤ (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ s.re :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hX.le

/-- `(n:ℝ)^{-(2:ℝ)} = 1/(n:ℝ)^2` for all naturals `n` (Phase 231; both sides
`0` at `n = 0`). -/
theorem rpow_neg_two_eq231 (n : ℕ) : (n : ℝ) ^ (-(2 : ℝ)) = 1 / (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two, one_div]

/-- **`‖L₃(s)‖ ≤ 2` for `Re s ≥ 2` (Phase 231, Tier A):** the Dirichlet series
is dominated termwise by `ζ(2) = π²/6 ≤ 2` (`hasSum_zeta_two`). -/
theorem norm_LFunction_chi3_le_two231 {s : ℂ} (hs : 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction chi3Dir226 s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  have hg : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := by
    have h := hasSum_zeta_two.summable
    refine h.congr (fun n => ?_)
    rw [rpow_neg_two_eq231 n]
  have hnorm_summ : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k : ℕ => chi3Dir226 (k : ZMod 3)) s n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n =>
      norm_term_chi3_le231 hs n) hg
  have hπ2 : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [chi3Dir226_LFunction_eq_LSeries hs1]
  calc ‖LSeries (fun k : ℕ => chi3Dir226 (k : ZMod 3)) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => chi3Dir226 (k : ZMod 3)) s n‖ :=
        norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) :=
        hnorm_summ.tsum_le_tsum (fun n => norm_term_chi3_le231 hs n) hg
    _ = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := tsum_congr fun n => rpow_neg_two_eq231 n
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ 2 := by linarith

/-- **`‖Gammaℝ(s+1)‖ ≤ 4` on `1/2 ≤ Re s ≤ 2` (Phase 231, Tier A):**
`‖Gammaℝ(s+1)‖ = π^{-(Re s+1)/2} ‖Γ((s+1)/2)‖ ≤ Γ((Re s+1)/2) ≤ 4` by
`norm_Gamma_le_realGamma` and Phase 152 `realGamma_le_four_of_mem`
(`(Re s + 1)/2 ∈ [3/4, 3/2]`). The analogue of Phase 180
`norm_Gammaℝ_le_four`, shifted by the odd gamma factor. -/
theorem norm_Gammaℝ_add_one_le_four231 {s : ℂ} (h1 : (1 : ℝ) / 2 ≤ s.re)
    (h2 : s.re ≤ 2) : ‖Complex.Gammaℝ (s + 1)‖ ≤ 4 := by
  rw [Complex.Gammaℝ_def, norm_mul]
  have hπ : ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre : (-(s + 1) / 2).re = -(s.re + 1) / 2 := by simp
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      (by linarith)
  have hΓ : ‖Complex.Gamma ((s + 1) / 2)‖ ≤ 4 := by
    have hre : ((s + 1) / 2).re = (s.re + 1) / 2 := by simp
    refine (norm_Gamma_le_realGamma (by rw [hre]; linarith)).trans ?_
    rw [hre]
    exact realGamma_le_four_of_mem (by linarith) (by linarith)
  calc ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ * ‖Complex.Gamma ((s + 1) / 2)‖ ≤ 1 * 4 :=
        mul_le_mul hπ hΓ (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

/-- **`‖Gammaℝ(s+1)‖` on `Re s ≥ 1` (Phase 231, Tier A):**
`‖Gammaℝ(s+1)‖ ≤ exp(((Re s + 1)/2 + 1)·log((Re s + 1)/2 + 1))` by
`norm_Gamma_le_realGamma` and Phase 180 `realGamma_le_exp_log`. -/
theorem norm_Gammaℝ_add_one_le_exp231 {s : ℂ} (hs : 1 ≤ s.re) :
    ‖Complex.Gammaℝ (s + 1)‖ ≤
      Real.exp (((s.re + 1) / 2 + 1) * Real.log ((s.re + 1) / 2 + 1)) := by
  rw [Complex.Gammaℝ_def, norm_mul]
  have hπ : ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre : (-(s + 1) / 2).re = -(s.re + 1) / 2 := by simp
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      (by linarith)
  have hΓ : ‖Complex.Gamma ((s + 1) / 2)‖ ≤
      Real.exp (((s.re + 1) / 2 + 1) * Real.log ((s.re + 1) / 2 + 1)) := by
    have hre : ((s + 1) / 2).re = (s.re + 1) / 2 := by simp
    refine (norm_Gamma_le_realGamma (by rw [hre]; linarith)).trans ?_
    rw [hre]
    exact realGamma_le_exp_log (by linarith)
  calc ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ * ‖Complex.Gamma ((s + 1) / 2)‖
      ≤ 1 * Real.exp (((s.re + 1) / 2 + 1) * Real.log ((s.re + 1) / 2 + 1)) :=
        mul_le_mul hπ hΓ (norm_nonneg _) (by norm_num)
    _ = Real.exp (((s.re + 1) / 2 + 1) * Real.log ((s.re + 1) / 2 + 1)) := one_mul _

/-- **Named strip bound for `L(s, χ₃)` (Phase 231, Tier B, OPEN):** there is
`C ≥ 1` with `‖L₃(s)‖ ≤ C·(|Im s|+2)²·(4 + log(|Im s|+2))` on the strip
`1/2 ≤ Re s ≤ 2`. A polynomial bound of this shape is the Phase 155
`exists_norm_riemannZeta₁_le_strip` analogue for `ζ₁`. Route: Phase 150's
cutoff proof for `ζ(1+it)` (`norm_riemannZeta_le_log_of_one_lt_re_le_two`,
`Phase150MertensRate.lean:599`) adapted to `χ₃` by triple grouping, then
three-lines on `[1,2]` (`Phase155Interp12.lean:388` pattern); the a priori
bound on `[1/2,1]` needed for the Gaussian damping is *not* in Mathlib or the
tree (partial summation for the continuation, or Hurwitz–Mellin bounds for
`completedHurwitzZetaOdd`). No proof is claimed. -/
def StripBoundL231 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re → s.re ≤ 2 →
    ‖DirichletCharacter.LFunction chi3Dir226 s‖ ≤
      C * ((|s.im| + 2) ^ 2 * (4 + Real.log (|s.im| + 2)))

/-- **Full `exp(O(r log r))` growth of `Ξχ` from the strip bound (Phase 231,
Tier B conditional on `StripBoundL231`):** there are `A B` with
`‖XiChi231 s‖ ≤ exp(A + B·(‖s‖+2)·log(‖s‖+2))` for all `s`. Outside the strip:
`Re s ≥ 2` uses `‖L₃‖ ≤ 2` (proved above) and
`‖Gammaℝ(s+1)‖ ≤ exp(((Re+1)/2+1)log((Re+1)/2+1))`; `Re s < 1/2` reflects by
the symmetric FE (§3); `‖s‖ ≤ 3` is compactness. The strip uses
`StripBoundL231` and `‖Gammaℝ(s+1)‖ ≤ 4`. The shape mirrors Phase 180
`xi180_growth` / Phase 194 `exists_riemannXi181_bound_on_circle`. -/
theorem exists_XiChi231_growth_of_strip231 (hstrip : StripBoundL231) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s : ℂ,
      ‖XiChi231 s‖ ≤ Real.exp (A + B * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
  obtain ⟨C, hC1, hC⟩ := hstrip
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 3, ‖XiChi231 z‖ ≤ M := by
    have hK : IsCompact (Metric.closedBall (0 : ℂ) 3) := isCompact_closedBall _ _
    have hcont : ContinuousOn (fun z : ℂ => ‖XiChi231 z‖)
        (Metric.closedBall (0 : ℂ) 3) :=
      differentiable_XiChi231.continuous.norm.continuousOn
    obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
    exact ⟨max M 1, le_max_right _ _, fun z hz =>
      (hM ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  set A : ℝ := max (max (Real.log (max M 1)) (Real.log (60 * C))) 1 with hAdef
  have hAM : Real.log (max M 1) ≤ A :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hAC : Real.log (60 * C) ≤ A :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hA1 : (1 : ℝ) ≤ A := le_max_right _ _
  have hAlog2 : Real.log 2 ≤ A := by
    refine le_trans ?_ hAC
    exact Real.log_le_log (by norm_num) (by linarith)
  have hhalf : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re →
      ‖XiChi231 u‖ ≤ Real.exp (A + 10 * (‖u‖ + 2) * Real.log (‖u‖ + 2)) := by
    intro u hu
    set x : ℝ := ‖u‖ + 2 with hxdef
    have hx2 : (2 : ℝ) ≤ x := by rw [hxdef]; linarith [norm_nonneg u]
    have hlogx : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
    by_cases hsmall : ‖u‖ ≤ 3
    · have humem : u ∈ Metric.closedBall (0 : ℂ) 3 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hsmall
      have hMu := hM u humem
      refine hMu.trans ?_
      calc M ≤ max M 1 := le_max_left _ _
        _ = Real.exp (Real.log (max M 1)) :=
            (Real.exp_log (by positivity : (0 : ℝ) < max M 1)).symm
        _ ≤ Real.exp A := Real.exp_le_exp.mpr hAM
        _ ≤ Real.exp (A + 10 * (‖u‖ + 2) * Real.log (‖u‖ + 2)) := by
            apply Real.exp_le_exp.mpr
            have hX : (0 : ℝ) ≤ 10 * (‖u‖ + 2) * Real.log (‖u‖ + 2) :=
              mul_nonneg (mul_nonneg (by norm_num) (by linarith [norm_nonneg u]))
                (Real.log_nonneg (by linarith [norm_nonneg u]))
            linarith
    · have hu3 : 3 < ‖u‖ := lt_of_not_ge hsmall
      have hx5 : (5 : ℝ) < x := by rw [hxdef]; linarith
      have hlogx1 : (1 : ℝ) ≤ Real.log x := by
        rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < x)]
        linarith [Real.exp_one_lt_three]
      have hΓne : Complex.Gammaℝ (u + 1) ≠ 0 := by
        apply Complex.Gammaℝ_ne_zero_of_re_pos
        simp only [Complex.add_re, Complex.one_re]
        linarith
      have heq : ‖XiChi231 u‖ = ‖(3 : ℂ) ^ (u / 2)‖ *
          ‖DirichletCharacter.LFunction chi3Dir226 u‖ *
          ‖Complex.Gammaℝ (u + 1)‖ := by
        rw [XiChi231_eq231 hΓne]
        simp only [norm_mul]
      have h3pow : ‖(3 : ℂ) ^ (u / 2)‖ = (3 : ℝ) ^ (u.re / 2) := by
        rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3)]
        simp
      by_cases hσ2 : u.re ≤ 2
      · have h3le : ‖(3 : ℂ) ^ (u / 2)‖ ≤ 3 := by
          rw [h3pow]
          calc (3 : ℝ) ^ (u.re / 2) ≤ (3 : ℝ) ^ ((1 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 3 := Real.rpow_one 3
        have hL : ‖DirichletCharacter.LFunction chi3Dir226 u‖ ≤
            C * (x ^ 2 * (4 + Real.log x)) := by
          have h := hC u hu hσ2
          refine h.trans ?_
          have hdst : |u.im| + 2 ≤ x := by
            have hh := Complex.abs_im_le_norm u
            rw [hxdef]; linarith
          have hlogmono : Real.log (|u.im| + 2) ≤ Real.log x :=
            Real.log_le_log (by linarith [abs_nonneg u.im]) hdst
          have hlognn : (0 : ℝ) ≤ Real.log (|u.im| + 2) :=
            Real.log_nonneg (by linarith [abs_nonneg u.im])
          have hnn : (0 : ℝ) ≤ 4 + Real.log (|u.im| + 2) := by linarith
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact mul_le_mul (pow_le_pow_left₀ (by linarith [abs_nonneg u.im]) hdst 2)
            (by linarith) hnn (by positivity)
        have hΓ4 : ‖Complex.Gammaℝ (u + 1)‖ ≤ 4 :=
          norm_Gammaℝ_add_one_le_four231 hu hσ2
        have hbound : ‖XiChi231 u‖ ≤ 12 * C * (x ^ 2 * (4 + Real.log x)) := by
          rw [heq]
          calc ‖(3 : ℂ) ^ (u / 2)‖ *
                ‖DirichletCharacter.LFunction chi3Dir226 u‖ *
                ‖Complex.Gammaℝ (u + 1)‖
              ≤ 3 * (C * (x ^ 2 * (4 + Real.log x))) * 4 := by
                refine mul_le_mul ?_ hΓ4 (norm_nonneg _) ?_
                · exact mul_le_mul h3le hL (norm_nonneg _) (by norm_num)
                · exact mul_nonneg (by norm_num)
                    (mul_nonneg (by linarith) (by positivity))
            _ = 12 * C * (x ^ 2 * (4 + Real.log x)) := by ring
        have hfin : 12 * C * (x ^ 2 * (4 + Real.log x)) ≤ 60 * C * x ^ 3 := by
          have h1 : 4 + Real.log x ≤ 5 * Real.log x := by linarith
          have h2 : Real.log x ≤ x := Real.log_le_self (by linarith)
          calc 12 * C * (x ^ 2 * (4 + Real.log x))
              ≤ 12 * C * (x ^ 2 * (5 * Real.log x)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ 12 * C * (x ^ 2 * (5 * x)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
            _ = 60 * C * x ^ 3 := by ring
        have hx3exp : x ^ 3 = Real.exp (3 * Real.log x) := by
          rw [show (3 : ℝ) * Real.log x = ((3 : ℕ) : ℝ) * Real.log x by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith)]
        refine (hbound.trans hfin).trans ?_
        calc 60 * C * x ^ 3
            = Real.exp (Real.log (60 * C)) * Real.exp (3 * Real.log x) := by
              rw [Real.exp_log (by positivity), hx3exp]
          _ = Real.exp (Real.log (60 * C) + 3 * Real.log x) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (A + 10 * (‖u‖ + 2) * Real.log (‖u‖ + 2)) := by
              apply Real.exp_le_exp.mpr
              have h3le10 : 3 * Real.log x ≤ 10 * x * Real.log x := by
                nlinarith [hlogx, mul_nonneg (show (0 : ℝ) ≤ 10 * x - 3 by linarith) hlogx]
              rw [hxdef] at h3le10
              linarith
      · have hσ2' : 2 ≤ u.re := le_of_not_ge hσ2
        have hL2 : ‖DirichletCharacter.LFunction chi3Dir226 u‖ ≤ 2 :=
          norm_LFunction_chi3_le_two231 hσ2'
        have hΓe := norm_Gammaℝ_add_one_le_exp231 (s := u) (by linarith)
        have hσle : u.re ≤ x := by
          have h1 : u.re ≤ ‖u‖ := Complex.re_le_norm u
          rw [hxdef]; linarith
        have h3exp : (3 : ℝ) ^ (u.re / 2) =
            Real.exp (Real.log 3 * (u.re / 2)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hlog3le : Real.log 3 ≤ 2 * Real.log x := by
          calc Real.log 3 ≤ Real.log (x ^ 2) :=
                Real.log_le_log (by norm_num) (by nlinarith)
            _ = 2 * Real.log x := by
                rw [Real.log_pow]; push_cast; ring
        have hexp1 : Real.log 3 * (u.re / 2) ≤ 2 * x * Real.log x := by
          calc Real.log 3 * (u.re / 2) ≤ (2 * Real.log x) * x :=
                mul_le_mul hlog3le (by linarith)
                  (by linarith : (0 : ℝ) ≤ u.re / 2) (by linarith)
            _ = 2 * x * Real.log x := by ring
        have hexp2 : ((u.re + 1) / 2 + 1) * Real.log ((u.re + 1) / 2 + 1) ≤
            x * Real.log x := by
          set y : ℝ := (u.re + 1) / 2 + 1 with hydef
          have hy1 : (1 : ℝ) ≤ y := by rw [hydef]; linarith
          have hyx : y ≤ x := by rw [hydef, hxdef]; linarith [Complex.re_le_norm u]
          exact mul_le_mul hyx (Real.log_le_log (by linarith) hyx)
            (Real.log_nonneg hy1) (by linarith)
        have hbound : ‖XiChi231 u‖ ≤
            Real.exp (Real.log 2 + Real.log 3 * (u.re / 2) +
              ((u.re + 1) / 2 + 1) * Real.log ((u.re + 1) / 2 + 1)) := by
          rw [heq, h3pow, h3exp]
          have step1 : Real.exp (Real.log 3 * (u.re / 2)) *
                ‖DirichletCharacter.LFunction chi3Dir226 u‖ *
                ‖Complex.Gammaℝ (u + 1)‖ ≤
              Real.exp (Real.log 3 * (u.re / 2)) * 2 *
                Real.exp (((u.re + 1) / 2 + 1) * Real.log ((u.re + 1) / 2 + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL2 (Real.exp_pos _).le) hΓe
              (norm_nonneg _) (by positivity)
          have step2 : Real.exp (Real.log 3 * (u.re / 2)) * 2 *
                Real.exp (((u.re + 1) / 2 + 1) * Real.log ((u.re + 1) / 2 + 1)) =
              Real.exp (Real.log 2 + Real.log 3 * (u.re / 2) +
                ((u.re + 1) / 2 + 1) * Real.log ((u.re + 1) / 2 + 1)) := by
            rw [Real.exp_add, Real.exp_add,
              Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            ring
          exact step1.trans_eq step2
        refine hbound.trans (Real.exp_le_exp.mpr ?_)
        have hxlogx : (0 : ℝ) ≤ x * Real.log x :=
          mul_nonneg (by linarith) hlogx
        rw [hxdef] at hxlogx hexp1 hexp2
        linarith [hAlog2, hexp1, hexp2, hxlogx]
  refine ⟨A, 40, by linarith, by norm_num, fun s => ?_⟩
  by_cases hsσ : (1 : ℝ) / 2 ≤ s.re
  · refine (hhalf s hsσ).trans (Real.exp_le_exp.mpr ?_)
    have hX : (0 : ℝ) ≤ (‖s‖ + 2) * Real.log (‖s‖ + 2) :=
      mul_nonneg (by linarith [norm_nonneg s])
        (Real.log_nonneg (by linarith [norm_nonneg s]))
    nlinarith
  · have hure : (1 : ℝ) / 2 ≤ (1 - s).re := by
      have h1 : (1 - s).re = 1 - s.re := by simp
      rw [h1]; linarith [hsσ]
    have hnormeq : ‖XiChi231 s‖ = ‖XiChi231 (1 - s)‖ := by
      rw [XiChi231_one_sub231 s]
    rw [hnormeq]
    refine (hhalf (1 - s) hure).trans (Real.exp_le_exp.mpr ?_)
    set x : ℝ := ‖s‖ + 2 with hxdef
    set y : ℝ := ‖1 - s‖ + 2 with hydef
    have hx2 : (2 : ℝ) ≤ x := by rw [hxdef]; linarith [norm_nonneg s]
    have hy2 : (2 : ℝ) ≤ y := by rw [hydef]; linarith [norm_nonneg (1 - s)]
    have hyle : y ≤ x + 1 := by
      have h1 : ‖1 - s‖ ≤ ‖s‖ + 1 := by
        calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le 1 s
          _ = ‖s‖ + 1 := by rw [norm_one]; ring
      rw [hydef, hxdef]; linarith
    have hylog : y * Real.log y ≤ 4 * x * Real.log x := by
      have hlognn : (0 : ℝ) ≤ Real.log y := Real.log_nonneg (by linarith)
      have h1 : y * Real.log y ≤ (2 * x) * (2 * Real.log x) := by
        refine mul_le_mul ?_ ?_ hlognn (by linarith)
        · linarith
        · calc Real.log y ≤ Real.log (x + 1) :=
                Real.log_le_log (by linarith) hyle
            _ ≤ Real.log (x ^ 2) :=
                Real.log_le_log (by linarith) (by nlinarith)
            _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
      calc y * Real.log y ≤ (2 * x) * (2 * Real.log x) := h1
        _ = 4 * x * Real.log x := by ring
    have hxlogx : (0 : ℝ) ≤ x * Real.log x :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    linarith [hylog, hxlogx]

/-! ## 6. The Hadamard package for `Ξχ` and `PrincipalPartChi230` (Tier B)

The remaining input for the Phase 230 sharp width is the principal part at a
zero of `L(s,χ₃)`. For `ζ` it comes from the Hadamard partial fractions
(Phases 194–196, differentiated in Phase 195). The exact analogue for `Ξχ`
is named here in two parts, mirroring Phase 195's output shape:

* `HadamardXiChi231`: `logDeriv Ξχ` is `a` plus a summable zero sum over an
  abstract zero type `Ω` with multiplicities `w ≥ 1`, complete for all zeros
  of `Ξχ` — the differentiated form of a Hadamard factorisation
  `Ξχ = exp(affine) · (canonical product over Ω)`. The canonical-product
  construction, the affine-factor argument (Phase 194 pattern, needing the
  §5 growth on circles), and the Jensen count `N(T) ≪ T log T` for `Ξχ`
  (Phase 181 pattern, available from §5 growth once `StripBoundL231` is
  discharged) are absent from Mathlib and the tree.
* `HadamardRest231`: the Phase 196-type rest bound — the combined
  non-distinguished zero sum, the `w₀/ρ₀` term, and the digamma term of §4
  are `≥ −Kc·log(|t|+2)` on `Re s ∈ (1,2]`. For `ζ` this is the dyadic
  estimate of Phase 196 fed by the Phase 181 count; for `Ξχ` it is OPEN.

From these, `PrincipalPartChi230` is **proved** below (§4 bridge +
`Summable.tsum_eq_add_tsum_ite` split, exactly as in Phase 195
`logDeriv_riemannZeta_eq_principal195`). The Dedekind shortcut
(`L'/L = ζ_K'/ζ_K − ζ'/ζ` for `ζ_K = ζ·L₃` on `Re > 1`, Phases 226/230)
would need the same Hadamard package for `ζ_{ℚ(ω)}` itself, which is absent;
it is not used. -/

/-- **Hadamard partial fractions for `Ξχ` (Phase 231, Tier B, OPEN):**
there are a zero type `Ω`, zeros `ρ` of `Ξχ` with multiplicities `w ≥ 1`,
complete over all zeros of `Ξχ`, and `a : ℂ`, such that `logDeriv Ξχ` is
`a + ∑' ω, w(ω)·(1/(s−ρ(ω)) + 1/ρ(ω))` off the zero set, with summable
zero sum at every `s`. This is the Phase 195 `logDeriv_riemannXi181_eq195`
conclusion with `Ξχ` in place of `riemannXi181`; no proof is claimed. -/
def HadamardXiChi231 : Prop :=
  ∃ (Ω : Type) (ρ : Ω → ℂ) (w : Ω → ℕ) (a : ℂ),
    (∀ ω, XiChi231 (ρ ω) = 0) ∧
    (∀ ω, 1 ≤ w ω) ∧
    (∀ s, XiChi231 s = 0 → ∃ ω, ρ ω = s) ∧
    (∀ s, (∀ ω, s ≠ ρ ω) → logDeriv XiChi231 s =
      a + ∑' ω, (w ω : ℂ) * (1 / (s - ρ ω) + 1 / (ρ ω))) ∧
    (∀ s, Summable fun ω => (w ω : ℂ) * (1 / (s - ρ ω) + 1 / (ρ ω)))

/-- **Hadamard package + rest bound for `Ξχ` (Phase 231, Tier B, OPEN):**
`HadamardXiChi231` together with `Kc ≥ 0` such that the rest expression
(constant `a`, distinguished-zero term `w₀/ρ₀`, non-distinguished zero sum,
and the §4 correction `−(log 3)/2 + (log π)/2 − ψ((s+1)/2)/2`) has real part
`≥ −Kc·log(|t|+2)` at `s = σ+it`, `1 < σ ≤ 2`, `|t| ≥ 2`, `ρ(ω₀) = β+it`,
`β < σ`. This is the Phase 196 rest estimate for `ζ` transported to `Ξχ`;
no proof is claimed. -/
def HadamardRest231 : Prop :=
  ∃ (Ω : Type) (ρ : Ω → ℂ) (w : Ω → ℕ) (a : ℂ) (Kc : ℝ),
    0 ≤ Kc ∧
    (∀ ω, XiChi231 (ρ ω) = 0) ∧
    (∀ ω, 1 ≤ w ω) ∧
    (∀ s, XiChi231 s = 0 → ∃ ω, ρ ω = s) ∧
    (∀ s, (∀ ω, s ≠ ρ ω) → logDeriv XiChi231 s =
      a + ∑' ω, (w ω : ℂ) * (1 / (s - ρ ω) + 1 / (ρ ω))) ∧
    (∀ s, Summable fun ω => (w ω : ℂ) * (1 / (s - ρ ω) + 1 / (ρ ω))) ∧
    (∀ (β t σ : ℝ) (ω0 : Ω), 2 ≤ |t| →
      ρ ω0 = (β : ℂ) + (t : ℂ) * Complex.I → β < σ → 1 < σ → σ ≤ 2 →
      -Kc * Real.log (|t| + 2) ≤
        (a + (w ω0 : ℂ) / (ρ ω0) +
          ∑' ω, (if ω = ω0 then 0 else
            (w ω : ℂ) * (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ ω) +
              1 / (ρ ω)))
          - (1 / 2) * Complex.log (3 : ℂ) + (1 / 2) * Complex.log (Real.pi : ℂ)
          - (1 / 2) * Complex.digamma
              ((((σ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)).re)

/-- **`PrincipalPartChi230` from the Hadamard package (Phase 231, Tier B
conditional on `HadamardRest231`, OPEN):** there is `Kc ≥ 0` with
`PrincipalPartChi230 Kc` (Phase 230 §4, the named principal-part input for
the `1/log` width of `L(s,χ₃)` and of `zetaExtension ℚ(ω)`). Proof: the
§4 log-derivative bridge differentiates `Ξχ = 3^{s/2}L₃Gammaℝ(s+1)`; the
Hadamard identity gives `logDeriv Ξχ`; splitting off the distinguished zero
`ω₀` (which exists since `Ξχ(β+it) = 0` from `L₃(β+it) = 0` and
`Gammaℝ(β+it+1) ≠ 0` for `|t| ≥ 2`, the poles of `Γ` being real) isolates
the main term `w₀/(σ−β) ≥ 1/(σ−β)`; the rest is `≥ −Kc·log(|t|+2)` by
`HadamardRest231`. Exactly as in Phase 195
`logDeriv_riemannZeta_eq_principal195`. -/
theorem principalPartChi230_of_hadamard231 (h : HadamardRest231) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ PrincipalPartChi230 Kc := by
  obtain ⟨Ω, ρ, w, a, Kc, hKc, hzero, hwge, hcomplete, hformula, hsumm, hrest⟩ := h
  refine ⟨Kc, hKc, ?_⟩
  intro β t σ ht2 hL0 hβlt hβσ hσ1 hσ2 hclose
  set s0 : ℂ := (β : ℂ) + (t : ℂ) * Complex.I with hs0def
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have ht0 : t ≠ 0 := by
    intro hh
    rw [hh] at ht2
    norm_num at ht2
  have hΓ0 : Complex.Gammaℝ (s0 + 1) ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (by exact_mod_cast Real.pi_ne_zero))) ?_
    intro hG0
    obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp hG0
    have him := congrArg Complex.im hn
    have him2 : ((s0 + 1) / 2).im = t / 2 := by
      rw [hs0def]
      simp
    rw [him2] at him
    simp at him
    exact ht0 (by linarith)
  have hΞ0 : XiChi231 s0 = 0 := by
    rw [XiChi231_eq231 hΓ0, hL0]
    simp
  obtain ⟨ω0, hω0⟩ := hcomplete s0 hΞ0
  have hsre : s.re = σ := by simp [hsdef]
  have hsL : DirichletCharacter.LFunction chi3Dir226 s ≠ 0 :=
    chi3Dir226_LFunction_ne_zero_of_one_le_re (by rw [hsre]; linarith [hσ1.le])
  have hΓs : Complex.Gammaℝ (s + 1) ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re, hsre]
    linarith
  have hsΞ : XiChi231 s ≠ 0 := by
    rw [XiChi231_eq231 hΓs]
    exact mul_ne_zero (mul_ne_zero (three_cpow_div_two_ne_zero231 s) hsL) hΓs
  have hsne : ∀ ω, s ≠ ρ ω := by
    intro ω hω
    exact hsΞ (by rw [hω]; exact hzero ω)
  have hbridge := logDeriv_LFunction_chi3_eq231 (s := s)
    (by rw [hsre]; linarith) hsL
  have hΞform := hformula s hsne
  have hsum := hsumm s
  have hsplit := hsum.tsum_eq_add_tsum_ite ω0
  have hLform : logDeriv (DirichletCharacter.LFunction chi3Dir226) s =
      (w ω0 : ℂ) / (s - ρ ω0) +
      (a + (w ω0 : ℂ) / (ρ ω0) +
        ∑' ω, (if ω = ω0 then 0 else
          (w ω : ℂ) * (1 / (s - ρ ω) + 1 / (ρ ω)))
        - (1 / 2) * Complex.log (3 : ℂ) + (1 / 2) * Complex.log (Real.pi : ℂ)
        - (1 / 2) * Complex.digamma ((s + 1) / 2)) := by
    rw [hbridge, hΞform, hsplit, mul_add]
    ring
  have hρ0 : ρ ω0 = (β : ℂ) + (t : ℂ) * Complex.I := hω0.trans hs0def
  have hsub : s - ρ ω0 = ((σ - β : ℝ) : ℂ) := by
    rw [hρ0, hsdef]
    push_cast
    ring
  have hmain_re : ((w ω0 : ℂ) / (s - ρ ω0)).re = (w ω0 : ℝ) / (σ - β) := by
    have hne : σ - β ≠ 0 := sub_ne_zero.mpr (ne_of_gt hβσ)
    rw [hsub, Complex.div_re]
    simp only [Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.normSq_ofReal, mul_zero, add_zero, zero_mul]
    field_simp
    ring
  have hw0ge1 : (1 : ℝ) ≤ (w ω0 : ℝ) := by exact_mod_cast hwge ω0
  have hσβpos : 0 < σ - β := sub_pos.mpr hβσ
  have hmain_ge : 1 / (σ - β) ≤ (w ω0 : ℝ) / (σ - β) :=
    (div_le_div_iff_of_pos_right hσβpos).mpr hw0ge1
  have hrest' := hrest β t σ ω0 ht2 hρ0 hβσ hσ1 hσ2
  rw [← hsdef] at hrest'
  rw [← logDeriv_apply, hLform, Complex.add_re, hmain_re]
  linarith [hmain_ge, hrest']

end ProofGen.Erdos479
