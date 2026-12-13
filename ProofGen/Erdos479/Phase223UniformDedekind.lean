module

public import ProofGen.Erdos479.Phase222Dedekind
public import ProofGen.Erdos479.Phase79Continuation
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Erdős Problem 479: Phase 223 — uniform Dedekind inputs: explicit `κ, C` formulas, quantified 3-4-1 lower bound, Newman gap audit

Target (Phase 222, `UniformZetaInputs222D` in `Phase222Dedekind.lean:502`): counting
constants `κ_ℓ, C_ℓ ≤ ℓ^P` at `θ_ℓ = 1 - 1/[M4_ℓ:ℚ]` **and**
`(log(|t|+2))^{-B} ≤ ‖zetaExtension (M4 ℓ k) (κ_ℓ) (1+it)‖` on `Re s = 1`, `B`
independent of `ℓ`.  This file attacks both halves and audits the Newman bridge.

## §1–2. `κ_K` is explicit (Tier A): the residue formula (new)

Phase 90 (`idealCountingHyp_proved`, `Phase90IdealCounting.lean:363`) builds
`κ = Σ_C classCoeff K (JC C)` (`:375`) with `JC` a `choose` over class
representatives, and `C = Σ_C CC C` with `CC` a `choose` over the per-class
existential `class_abs_sub_le` (`:217`).  Here `rep223`, `kappa223` (§1) name
exactly that sum, so `kappa223_pos` and the counting assembly are by the
Phase 90 proof.  The new content is the closed form:

* `volumeReal_normLeOne_eq223`: `vol(normLeOne K) = 2^{r1} π^{r2} R_K`
  (Mathlib `volume_normLeOne`, as in Phase 90:157-162).
* `classCoeff_eq223`: each per-class coefficient is **independent of the
  representative** and equals
  `2^{r1} (2π)^{r2} R_K / (w_K √|discr K|)`, by Mathlib's covolume formula
  `mixedEmbedding.covolume_idealLattice`
  (`Discriminant/Basic.lean:136-139`):
  `covol(idealLattice J) = N(J) · 2^{-r2} · √|discr K|` — the `N(J)` in
  `classCoeff` (`Phase90:169-172`) cancels the `N(J)` in the covolume.
* `kappa223_eq_residue223`: `kappa223 K = NumberField.dedekindZeta_residue K`
  (Mathlib `DedekindZeta.lean:57-64`), i.e.
  `κ_K = h_K · 2^{r1} (2π)^{r2} R_K / (w_K √|discr K|)`.
* `kappa223_le_explicit223`: `κ_K ≤ h_K · R_K · (2π)^{d_K}` (dropping
  `w_K, √|discr| ≥ 1`, using `r1 + r2 ≤ d_K`).

**This does not give `κ_ℓ ≤ ℓ^P`.**  The formula reduces that to
`h_{M4_ℓ} · R_{M4_ℓ} / √|discr| ≪ ℓ^P/(2π)^{r2}2^{r1}`, and no upper bound on
the class number `h_K` or the regulator `R_K` in terms of `d_K, |discr K|` is
in Mathlib or the tree (grep: no `classNumber_le`, no `regulator_le` theorem;
the only regulator facts are positivity/volume formulas).  What *is* in
Mathlib: Minkowski representatives (`exists_ideal_in_class_of_norm_le`,
`ClassNumber.lean:78-99`, bound `(4/π)^{r2} d!/d^d √|discr|`, cf.
`exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr`, `Discriminant/Basic.lean:147`),
and `minkowskiBound_lt_boundOfDiscBdd` (`Discriminant/Basic.lean:372`, with
`boundOfDiscBdd N = √N · 2^{rankOfDiscrBdd N} + 1` at `:339`).  §2 proves
`minkowskiBound223_le`: `M_K ≤ 4^{d_K} √|discr K|` and deduces
`exists_minkRep223_norm_le` plus the injection bound
`classNumber_le_card_ideals_norm_le223`: `h_K ≤ #{ideals of norm ≤ B}` for any
working `B`.  Bounding the right side needs an effective ideal-counting bound
`a_n ≤ …` or `ζ_K(2) ≤ 2^{d_K}` via the prime-ideal Euler product
(`dedekindZeta_eq_eulerProduct_primeIdeals`, `Phase53LocalFactor.lean:1008`;
grouping by rational prime, `≤ d_K` prime ideals over each `p`); neither is in
tree.  Note the Phase 222 data `d_{M4_ℓ} ≤ 2ℓ²` and
`|discr| ∣ (16ℓ²)^{2ℓ²}` (`log_natAbs_discr_M4_le222D`) only turn the
residue formula into `κ ≤ h·R·(2π)^{2ℓ²}`: an `exp(O(ℓ²))`-shaped factor
times `h·R`, with `h, R` themselves expected super-polynomial in `ℓ`
(cyclotomic analogue: class numbers grow faster than any fixed power).
**Verdict on `κ_ℓ ≤ ℓ^P`: not provable from tree/Mathlib inputs; the
polynomial form is doubtful.  The proved replacement is the equality above.**

## §3. `C_K` explicit modulo tube constants (Tier A/B)

`C223 K` (§3) is defined as the sum of the *named* per-class constants
`tubeConst223 K C / (w_K · covol_J) · N(J)^θ` — the exact expression Phase 90's
`class_abs_sub_le` proof produces (`:245-247`) — with `tubeConst223` the
`choose` of Phase 89's `normLeOne_frontier_tube_bound`
(`Phase89TubeBound.lean:1010-1016`) at `B = F_J - F_J`.  `explicitClass223`
reproves the per-class bound with this named constant, and
`counting223` is the assembly.  With the covolume formula,
`perClassExplicit223_le223`: each summand `≤ tubeConst223 K C · 2^{d_K}`
(the `N(J)^θ/N(J) = N(J)^{-1/d} ≤ 1`), hence
`C223_K ≤ 2^{d_K} · Σ_C tubeConst223 K C`.

The remaining gap is exactly Phase 89's constant: inside its proof
(`Phase89TubeBound.lean:824-869`) `Ctube = PcR · U^{r2} · (Ct·R + V_R·R)` where
`R` bounds `B = F_J - F_J` (fundamental domain of
`Module.Free.chooseBasis ℤ (idealLattice J)`, an *arbitrary* basis — no norm
bound in terms of `d, discr` is available from `chooseBasis`'s spec),
`U = U0 + R` with `U0` a compactness bound for `compactSet K`, `Ct` the
real-space frontier constant (`:699-702`, Lipschitz suprema of `expMapBasis`/
`coneParam` over box faces, i.e. `completeBasis`-dependent), and `V_R` a
volume.  A reduced-basis (successive-minima) choice would be needed for an
effective `R_J`; Mathlib has no successive-minima bound for lattices here.
`C223_le_of_tubeConst_le223` records the reduction: a bound
`tubeConst223 ≤ G` gives `C223 ≤ h_K · G · 2^{d_K}`.

## §4. Quantitative lower bound on `Re s = 1` (Tier A polynomial; Tier B log)

Phase 78 (`Phase78Nonvanishing.lean`) proves the product form of 3-4-1,
`‖ζ_K(σ)‖³‖ζ_K(σ+it)‖⁴‖ζ_K(σ+2it)‖ ≥ 1` (`:218`), and deduces only
nonvanishing by a limit (`:256-467`): the derivative bound `C` there is a
compactness `exists_bound_of_continuousOn` (`:273`), ineffective.
Quantified here:

* `norm_deriv_zetaExtension_le223` (new): from the Phase 79 integral
  representation, `‖deriv H s‖ ≤ |κ| + ‖s‖E + ‖s-1‖(E + ‖s‖E₂)` on `Re s ≥ 1`,
  with `E = C/(1-θ)`, `E₂ = 4C/(1-θ)²` (the `I'` integral bounded via
  `log x ≤ x^ε/ε`, Phase 79's `log_le_rpow_div`).  On the ball around `1+it`
  this is `≤ lowerK223 · (|t|+3)²` (`norm_zetaExtension_sub_le223`, MVT).
* Upper bounds on `ζ_K` at `σ = 1+δ` and `σ+2it` from Phase 221's extension
  bound (`norm_zetaExtension_le221`): `≤ lowerA223/δ` and `≤ lowerA223·T`.
* `zetaExtension_one_add_it_norm_ge223` (new, Tier A): for `3 ≤ |t|` and
  `4·lowerA223·lowerK223 ≤ |t|+3` (explicit threshold in `κ, C, θ`),
  `‖H_K(1+it)‖ ≥ (4·lowerA223)^{-1} (|t|+3)^{-6}` — a **polynomial**
  quantitative nonvanishing with exponent `6`, obtained at `δ = (|t|+3)^{-9}`
  balancing the crude derivative bound `O(|t|²) ` against 3-4-1.  Optimising
  `δ` in this argument cannot beat polynomial decay: the losses are the
  `O(|t|)` bound at `σ+2it` and the `O(|t|²)` derivative bound (both from
  ignoring oscillation in the integral).
* `norm_dedekindZeta_le_re223`: `‖ζ_K(s)‖ ≤ ‖ζ_K(Re s)‖` for `Re s > 1`
  (Dirichlet-series triangle inequality), the Euler-product monotonicity.
* `norm_zetaExtension_ge_of_bounds223` (Tier B): abstract transfer — *given*
  `‖ζ_K(σ+2it)‖ ≤ V`, `‖deriv H‖ ≤ D` on the ball, and the largeness
  hypothesis `Dδ ≤ |t|(U³V)^{-1/4}/2`, one gets
  `‖H(1+it)‖ ≥ |t|(U³V)^{-1/4}/2`.  The `log^{-B}` form of
  `UniformZetaInputs222D` would follow from `U ≤ A·log T`,
  `V ≤ (log(discr·T))^{O(1)}` (convexity, needs the functional equation) and
  `D ≤ (log T)^{O(1)}` (needs cancellation in the integral / FE), at
  `δ = 1/log T`, `B = (3+E)/4` rounded up — for `|t|` past an explicit
  threshold; the remaining compact range `|t| ≤ T_K` still needs an effective
  positive minimum of `‖H‖` on `Re s = 1`, which Phase 78 gives only
  qualitatively.  All three inputs (FE convexity bound, polylog derivative
  bound, effective compact minimum) are absent; see §5.

## §5. Dedekind Newman gap (audit)

Phase 222's `NewmanBridge222D` (`Phase222Dedekind.lean:519`) is the missing
Newman–Zagier theorem for `ζ_{M4_ℓ}`.  For Riemann `ζ` the tree has Phase 154's
generic-entire interpolation (`norm_le_of_boundary_poly_gauss`,
`Phase154SharpZFR.lean:158`, needs boundary bounds on *both* strip edges plus
an a-priori bound — inputs, not conclusions).  For `ζ_K` Mathlib has:
`dedekindZeta` as an `LSeries` (`DedekindZeta.lean:50`), its residue
(`:57-84`), and ideal-counting asymptotics
(`NumberField/Ideal/Asymptotics.lean:127-154`).  There is **no**
`completedDedekindZeta` in Mathlib (grep `completedDedekindZeta`: 0 hits;
`completedRiemannZeta₀`/`completedRiemannZeta` exist only for Riemann,
`LSeries/RiemannZeta.lean:64-107`, with FE `completedRiemannZeta_one_sub`),
no functional equation for `ζ_K`, no Hadamard factorisation for any zeta
function in Mathlib (grep `Hadamard` in `Mathlib/NumberTheory`: only matrix
Hadamard products and Hadamard three-lines, `Analysis/Complex/Hadamard.lean`),
and no zero-density/zero-count for `ζ_K` in tree (the Phase 180-182 campaign
is for `ζ` only).  A Dedekind Newman theorem therefore needs, in order:
(1) completed `Ξ_K` entire with FE (gamma factors `Γ_ℝ^{r1} Γ_ℂ^{r2}`,
`√|discr|` conductor) — continuation to `Re s > θ_K` in tree is only the
Phase 79 `zetaExtension` on `Re s ≥ 1`-side, no reflection;
(2) Hadamard product for `Ξ_K` (order-1 entire, zero count
`N_K(T) ≪ T log(|discr| T^{d})`);
(3) strip convexity bound from FE (the `V, D` inputs above);
(4) the resulting Newman interpolation (Phase 154's lemma is the template,
with `K`-uniform constants).  None of (1)-(4) is in tree or Mathlib.

## §6. `M4` specialization

`kappa223_M4_le223`: `κ_{M4_ℓ} ≤ h·R·(2π)^{2ℓ²}`; Minkowski bound for `M4_ℓ`
in terms of `ℓ` via `|discr| ≤ (16ℓ²)^{2ℓ²}`; and
`zetaExtension_M4_norm_ge223`: *under* the polynomial bounds
`κ_ℓ, C_ℓ ≤ ℓ^P` (the doubtful half above), the §4 lower bound has
constant/threshold polynomial in `ℓ` (`ℓ^{2P+6}` threshold scale), exponent
`6` in `|t|`.  Nothing here proves `UniformZetaInputs222D`,
`NewmanBridge222D`, `KummerCharRemainder172`, or any piece of Erdős 479.
No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology Pointwise nonZeroDivisors NNReal ENNReal
open Filter MeasureTheory
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Ideal

set_option linter.style.haveILetI false

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

set_option linter.style.haveILetI false in
/-- Chosen representative of the inverse class `C⁻¹` (Phase 90's `JC`). -/
noncomputable def rep223 (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  Classical.choose (ClassGroup.mk0_surjective C⁻¹)

theorem rep223_spec (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (rep223 K C) = C⁻¹ :=
  Classical.choose_spec (ClassGroup.mk0_surjective C⁻¹)

/-- **Explicit `κ_K` (Phase 223):** the Phase 90 sum `Σ_C classCoeff K (JC C)`
with the named representatives `rep223`. -/
noncomputable def kappa223 : ℝ :=
  ∑ C ∈ Finset.univ, classCoeff K (rep223 K C)

theorem kappa223_pos223 : 0 < kappa223 K := by
  unfold kappa223
  exact Finset.sum_pos (fun C _ => classCoeff_pos K (rep223 K C))
    ⟨1, Finset.mem_univ 1⟩

/-- Volume formula for `normLeOne` (Phase 90:157-162 restated as an equation). -/
theorem volumeReal_normLeOne_eq223 :
    volume.real (normLeOne K)
      = 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * Units.regulator K := by
  rw [measureReal_def, volume_normLeOne]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (Units.regulator_pos K).le, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
    NNReal.coe_real_pi]

/-- **Per-class coefficient closed form (Phase 223, Tier A):**
`classCoeff K J = 2^{r1} (2π)^{r2} R_K / (w_K √|discr K|)`, independent of `J`.
Via `mixedEmbedding.covolume_idealLattice`
(`Mathlib/NumberTheory/NumberField/Discriminant/Basic.lean:136`):
`covol = N(J) · 2^{-r2} · √|discr|`, cancelling `N(J)`. -/
theorem classCoeff_eq223 (J : (Ideal (𝓞 K))⁰) :
    classCoeff K J
      = (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * Units.regulator K) /
          ((Units.torsionOrder K : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) := by
  have hNJ : ((absNorm (J : Ideal (𝓞 K)) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (absNorm_pos_of_nonZeroDivisors J).ne'
  have hw : ((Units.torsionOrder K : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Units.torsionOrder_pos K).ne'
  have hsqrt : Real.sqrt |(NumberField.discr K : ℝ)| ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
  have hcov := mixedEmbedding.covolume_idealLattice K (FractionalIdeal.mk0 K J)
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast] at hcov
  unfold classCoeff
  rw [volumeReal_normLeOne_eq223, hcov]
  rw [mul_pow, inv_pow]
  field_simp [hNJ, hw, hsqrt]

/-- **`κ_K` equals the Dedekind-zeta residue (Phase 223, Tier A):**
`kappa223 K = NumberField.dedekindZeta_residue K`
(Mathlib `DedekindZeta.lean:57-64`). -/
theorem kappa223_eq_residue223 :
    kappa223 K = NumberField.dedekindZeta_residue K := by
  have hw : ((Units.torsionOrder K : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Units.torsionOrder_pos K).ne'
  have hsqrt : Real.sqrt |(NumberField.discr K : ℝ)| ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
  rw [NumberField.dedekindZeta_residue_def]
  unfold kappa223 NumberField.classNumber
  rw [Finset.sum_congr rfl (fun C _ => classCoeff_eq223 K (rep223 K C))]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hw, hsqrt]

/-- `r1 + r2 ≤ d_K` (via `Fintype.card (InfinitePlace K) = finrank ℚ K`). -/
theorem nrReal_add_nrComplex_le223 :
    nrRealPlaces K + nrComplexPlaces K ≤ Module.finrank ℚ K := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  omega

/-- **Explicit upper bound for `κ_K` (Phase 223, Tier A):**
`κ_K ≤ h_K · R_K · (2π)^{d_K}`, dropping `w_K ≥ 1`, `√|discr| ≥ 1` and using
`r1 + r2 ≤ d_K`, `2 ≤ 2π`.  (No bound on `h_K` or `R_K` is claimed; see header.) -/
theorem kappa223_le_explicit223 :
    kappa223 K ≤ (NumberField.classNumber K : ℝ) * Units.regulator K *
      (2 * Real.pi) ^ (Module.finrank ℚ K) := by
  rw [kappa223_eq_residue223, NumberField.dedekindZeta_residue_def]
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr K : ℝ)| := by
    rw [Real.one_le_sqrt, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hw1 : (1 : ℝ) ≤ (Units.torsionOrder K : ℝ) := by
    exact_mod_cast Units.torsionOrder_pos K
  have hnum_nn : (0 : ℝ) ≤ 2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
      Units.regulator K * (NumberField.classNumber K : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
      (pow_nonneg (by positivity) _)) (Units.regulator_pos K).le) (Nat.cast_nonneg _)
  have hden1 : (1 : ℝ) ≤ (Units.torsionOrder K : ℝ) *
      Real.sqrt |(NumberField.discr K : ℝ)| :=
    one_le_mul_of_one_le_of_one_le hw1 hsqrt1
  refine (div_le_self hnum_nn hden1).trans ?_
  have hpi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpow : (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K
      ≤ (2 * Real.pi) ^ (Module.finrank ℚ K) := by
    calc (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K
        ≤ (2 * Real.pi) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num) hpi _)
            (pow_nonneg (by positivity) _)
      _ = (2 * Real.pi) ^ (nrRealPlaces K + nrComplexPlaces K) := (pow_add _ _ _).symm
      _ ≤ (2 * Real.pi) ^ (Module.finrank ℚ K) :=
          pow_le_pow_right₀ (by linarith [Real.pi_pos]) (nrReal_add_nrComplex_le223 K)
  calc (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
          Units.regulator K * (NumberField.classNumber K : ℝ)
      = ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K) *
          (Units.regulator K * (NumberField.classNumber K : ℝ)) := by ring
    _ ≤ (2 * Real.pi) ^ (Module.finrank ℚ K) *
          (Units.regulator K * (NumberField.classNumber K : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow
          (mul_nonneg (Units.regulator_pos K).le (Nat.cast_nonneg _))
    _ = (NumberField.classNumber K : ℝ) * Units.regulator K *
          (2 * Real.pi) ^ (Module.finrank ℚ K) := by ring

/-! ## 2. Minkowski bound and class-number reduction -/

/-- The Minkowski bound `M_K ≤ 4^{d_K} √|discr K|` (from Mathlib's
`exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr` value
`(4/π)^{r2} · d!/d^d · √|discr|`, bounding `(4/π)^{r2} ≤ 4^{r2} ≤ 4^d` and
`d!/d^d ≤ 1`). -/
theorem minkowskiBound223_le :
    (4 / Real.pi) ^ nrComplexPlaces K *
        (((Module.finrank ℚ K).factorial : ℝ) /
          (Module.finrank ℚ K : ℝ) ^ (Module.finrank ℚ K) *
            Real.sqrt |(NumberField.discr K : ℝ)|)
      ≤ (4 : ℝ) ^ (Module.finrank ℚ K) * Real.sqrt |(NumberField.discr K : ℝ)| := by
  have hdpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt |(NumberField.discr K : ℝ)| := Real.sqrt_nonneg _
  have hr2le : nrComplexPlaces K ≤ Module.finrank ℚ K :=
    le_trans (Nat.le_add_left _ _) (nrReal_add_nrComplex_le223 K)
  have h4pi : (4 : ℝ) / Real.pi ≤ 4 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have h1 : (4 / Real.pi : ℝ) ^ nrComplexPlaces K ≤ (4 : ℝ) ^ (Module.finrank ℚ K) :=
    (pow_le_pow_left₀ (by positivity) h4pi (nrComplexPlaces K)).trans
      (pow_le_pow_right₀ (by norm_num) hr2le)
  have h2 : ((Module.finrank ℚ K).factorial : ℝ) /
        (Module.finrank ℚ K : ℝ) ^ (Module.finrank ℚ K) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h := Nat.factorial_le_pow (Module.finrank ℚ K)
    exact_mod_cast h
  calc (4 / Real.pi) ^ nrComplexPlaces K *
          (((Module.finrank ℚ K).factorial : ℝ) /
            (Module.finrank ℚ K : ℝ) ^ (Module.finrank ℚ K) *
              Real.sqrt |(NumberField.discr K : ℝ)|)
      = ((4 / Real.pi) ^ nrComplexPlaces K *
          (((Module.finrank ℚ K).factorial : ℝ) /
            (Module.finrank ℚ K : ℝ) ^ (Module.finrank ℚ K))) *
          Real.sqrt |(NumberField.discr K : ℝ)| := by ring
    _ ≤ ((4 : ℝ) ^ (Module.finrank ℚ K) * 1) *
          Real.sqrt |(NumberField.discr K : ℝ)| := by
        apply mul_le_mul_of_nonneg_right _ hsqrt_nn
        exact mul_le_mul h1 h2 (div_nonneg (Nat.cast_nonneg _) (by positivity))
          (pow_nonneg (by norm_num) _)
    _ = (4 : ℝ) ^ (Module.finrank ℚ K) * Real.sqrt |(NumberField.discr K : ℝ)| := by ring

/-- **Minkowski representatives (Phase 223):** every class has an ideal of norm
`≤ 4^{d_K} √|discr K|` (Mathlib `exists_ideal_in_class_of_norm_le`,
`ClassNumber.lean:78`, with the bound above). -/
theorem exists_ideal_norm_le223 (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤
        (4 : ℝ) ^ (Module.finrank ℚ K) * Real.sqrt |(NumberField.discr K : ℝ)| := by
  obtain ⟨I, hI, hle⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  exact ⟨I, hI, le_trans hle (minkowskiBound223_le K)⟩

/-- **Class number ≤ number of small-norm ideals (Phase 223):** for any bound
`B` with a representative in every class of norm `≤ B`,
`h_K ≤ #{I ≠ 0 : N(I) ≤ B}`.  The remaining effective bound on the right side
(counting ideals of norm `≤ B`, e.g. via `ζ_K(2)`) is absent from tree/Mathlib;
see header. -/
theorem classNumber_le_card_ideals_norm_le223 {B : ℝ} (hB : 0 ≤ B)
    (hex : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 I = C ∧ (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ B) :
    NumberField.classNumber K ≤
      Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ B} := by
  choose f hfC hfB using hex
  have hfin : Finite {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ B} := by
    have h := Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) ⌊B⌋₊
    have h' : Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ ⌊B⌋₊} := h
    exact Finite.of_equiv _ (Equiv.subtypeEquivRight fun I => Nat.le_floor_iff hB)
  haveI := Fintype.ofFinite {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ B}
  have hinj : Function.Injective
      (fun C : ClassGroup (𝓞 K) =>
        (⟨f C, hfB C⟩ : {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ B})) := by
    intro C₁ C₂ hCC
    have h1 : f C₁ = f C₂ := congrArg Subtype.val hCC
    calc C₁ = ClassGroup.mk0 (f C₁) := (hfC C₁).symm
      _ = ClassGroup.mk0 (f C₂) := by rw [h1]
      _ = C₂ := hfC C₂
  have hle := Fintype.card_le_of_injective _ hinj
  unfold NumberField.classNumber
  rw [Nat.card_eq_fintype_card]
  exact hle

/-- Corollary: `h_K ≤ #{I : N(I) ≤ 4^{d_K} √|discr K|}`. -/
theorem classNumber_le_card_ideals_norm_le_minkowski223 :
    NumberField.classNumber K ≤
      Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤
        (4 : ℝ) ^ (Module.finrank ℚ K) * Real.sqrt |(NumberField.discr K : ℝ)|} :=
  classNumber_le_card_ideals_norm_le223 K
    (by positivity) (exists_ideal_norm_le223 K)

/-! ## 3. Explicit `C_K` modulo Phase 89 tube constants -/

/-- The bounded set `B_J = F_J - F_J` feeding Phase 89's tube bound, where
`F_J` is the fundamental domain of Phase 90's chosen lattice basis (verbatim
Phase 90:234-241). -/
noncomputable def tubeSet223 (J : (Ideal (𝓞 K))⁰) : Set (mixedSpace K) :=
  ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))).ofZLatticeBasis ℝ
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))) -
    ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))).ofZLatticeBasis ℝ
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)))

/-- **Named tube constant (Phase 223):** the `choose` of Phase 89's
`normLeOne_frontier_tube_bound` at `B_J`.  Phase 89's proof
(`Phase89TubeBound.lean:824-869`) shows this constant has the shape
`PcR · U^{r2} · (Ct·R + V_R·R)` with `R` a radius for `B_J`, `U = U0 + R`;
no bound in terms of `d_K, |discr K|` is extracted there (see header). -/
noncomputable def tubeConst223 (J : (Ideal (𝓞 K))⁰) : ℝ :=
  Classical.choose (Phase89.normLeOne_frontier_tube_bound (K := K) (B := tubeSet223 K J)
    (by simpa [tubeSet223] using
      ((ZSpan.fundamentalDomain_isBounded _).sub (ZSpan.fundamentalDomain_isBounded _))))

theorem tubeConst223_nonneg (J : (Ideal (𝓞 K))⁰) : 0 ≤ tubeConst223 K J :=
  (Classical.choose_spec (Phase89.normLeOne_frontier_tube_bound (K := K)
    (B := tubeSet223 K J)
    (by simpa [tubeSet223] using
      ((ZSpan.fundamentalDomain_isBounded _).sub (ZSpan.fundamentalDomain_isBounded _))))).1

theorem tubeConst223_spec (J : (Ideal (𝓞 K))⁰) :
    ∀ t ∈ Set.Ici (1 : ℝ),
      volume.real (frontier (t • normLeOne K) + tubeSet223 K J)
        ≤ tubeConst223 K J * t ^ (Module.finrank ℚ K - 1) :=
  (Classical.choose_spec (Phase89.normLeOne_frontier_tube_bound (K := K)
    (B := tubeSet223 K J)
    (by simpa [tubeSet223] using
      ((ZSpan.fundamentalDomain_isBounded _).sub (ZSpan.fundamentalDomain_isBounded _))))).2

/-- **Named per-class error constant (Phase 223):** the exact expression in
Phase 90's `class_abs_sub_le` proof (`Phase90IdealCounting.lean:245-247`):
`Ctube_J / (w_K · covol_J) · N(J)^θ`. -/
noncomputable def perClassExplicit223 (J : (Ideal (𝓞 K))⁰) : ℝ :=
  tubeConst223 K J / ((Units.torsionOrder K : ℝ) * ZLattice.covolume
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) *
    (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)

theorem perClassExplicit223_nonneg (J : (Ideal (𝓞 K))⁰) :
    0 ≤ perClassExplicit223 K J := by
  unfold perClassExplicit223
  exact mul_nonneg (div_nonneg (tubeConst223_nonneg K J)
    (mul_pos (by exact_mod_cast Units.torsionOrder_pos K)
      (ZLattice.covolume_pos _ volume)).le)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- **Per-class bound with the named constant (Phase 223):** Phase 90's
`class_abs_sub_le` proof with `Ctube := tubeConst223 K J` (its chosen Phase 89
constant), so the constant is the explicit `perClassExplicit223`. -/
theorem explicitClass_abs_sub_le223 {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = C⁻¹) {x : ℝ} (hx : 1 ≤ x) :
    |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x ∧
        ClassGroup.mk0 I = C} : ℝ) - classCoeff K J * x|
      ≤ perClassExplicit223 K J * x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  set d := Module.finrank ℚ K with hddef
  set θ : ℝ := 1 - (d : ℝ)⁻¹ with hθdef
  have hdpos : 0 < d := Module.finrank_pos
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hNJpos : 0 < absNorm (J : Ideal (𝓞 K)) := absNorm_pos_of_nonZeroDivisors J
  have hNJ1 : (1 : ℝ) ≤ (absNorm (J : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hNJpos
  have htorspos : (0 : ℝ) < (Units.torsionOrder K : ℝ) := by
    exact_mod_cast Units.torsionOrder_pos K
  have hcovpos : 0 < ZLattice.covolume
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume :=
    ZLattice.covolume_pos _ volume
  have hCtube0 : 0 ≤ tubeConst223 K J := tubeConst223_nonneg K J
  have htube := tubeConst223_spec K J
  unfold tubeSet223 at htube
  have hdenpos : (0 : ℝ) < (Units.torsionOrder K : ℝ) * ZLattice.covolume
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume :=
    mul_pos htorspos hcovpos
  have hx0 : (0 : ℝ) ≤ x := zero_le_one.trans hx
  have hu1 : (1 : ℝ) ≤ x * (absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    have h := mul_le_mul hx hNJ1 zero_le_one hx0
    simpa using h
  set t := (x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) ^ ((d : ℝ)⁻¹) with htdef
  have ht1 : 1 ≤ t := Real.one_le_rpow hu1 (inv_nonneg.mpr (Nat.cast_nonneg d))
  have htpos : 0 < t := zero_lt_one.trans_le ht1
  have htd : t ^ d = x * (absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    rw [htdef]
    exact rpow_inv_natCast_pow (mul_nonneg hx0 (Nat.cast_nonneg _)) hdpos.ne'
  have hcard1 := card_mk_eq_card_principal_dvd K hJ x
  have hcard2 := card_isPrincipal_dvd_norm_le K J
    (x * (absNorm (J : Ideal (𝓞 K)) : ℝ))
  have hlat := card_idealSet_le_eq_ncard_smul_inter K J htpos
  rw [htd] at hlat
  have hcard_real : (Nat.card {I : (Ideal (𝓞 K))⁰ //
        absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ)
      = (((t • normLeOne K) ∩ (mixedEmbedding.idealLattice K
          (FractionalIdeal.mk0 K J) : Set (mixedSpace K))).ncard : ℝ) /
        (Units.torsionOrder K : ℝ) := by
    rw [hcard1, eq_div_iff htorspos.ne', ← hlat]
    exact_mod_cast hcard2
  have hbd : Bornology.IsBounded (t • normLeOne K) :=
    (isBounded_normLeOne K).smul₀ t
  have h88 := Phase88.zlat_abs_ncard_smul_mul_covolume_sub_le (μ := volume)
    (S := normLeOne K)
    (L := mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
    (b := Module.Free.chooseBasis ℤ
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)))
    (t := t) hbd
  have hvolscale : volume.real (t • normLeOne K)
      = (x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) * volume.real (normLeOne K) := by
    rw [Phase89.measureReal_smul_set htpos.le (normLeOne K),
      mixedEmbedding.finrank, ← hddef, htd]
  rw [hvolscale] at h88
  have htube_t := htube t ht1
  rw [← hddef] at htube_t
  have hexp : t ^ (d - 1) = x ^ θ * (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ θ := by
    have he : (d : ℝ)⁻¹ * (((d - 1 : ℕ) : ℝ)) = θ := by
      rw [hθdef]
      have h1 : (((d - 1 : ℕ)) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        simp
      rw [h1]
      field_simp [hdR]
    calc t ^ (d - 1) = (x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) ^ θ := by
          rw [← Real.rpow_natCast t (d - 1), htdef,
            ← Real.rpow_mul (mul_nonneg hx0 (Nat.cast_nonneg _)), he]
      _ = x ^ θ * (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ θ :=
          Real.mul_rpow hx0 (Nat.cast_nonneg _)
  have hmain : classCoeff K J * x
      = ((x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) * volume.real (normLeOne K)) /
        ((Units.torsionOrder K : ℝ) * ZLattice.covolume
          (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) := by
    unfold classCoeff
    field_simp [htorspos.ne', hcovpos.ne']
  have hinside : (Nat.card {I : (Ideal (𝓞 K))⁰ //
        absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ) -
        classCoeff K J * x
      = ((((t • normLeOne K) ∩ (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J) : Set (mixedSpace K))).ncard : ℝ) *
            ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume -
            (x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) *
              volume.real (normLeOne K)) /
            ((Units.torsionOrder K : ℝ) * ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) := by
    rw [hcard_real, hmain, eq_div_iff hdenpos.ne']
    field_simp [htorspos.ne']
  have hgoal : perClassExplicit223 K J * x ^ θ
      = (tubeConst223 K J / ((Units.torsionOrder K : ℝ) * ZLattice.covolume
            (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) *
          (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ θ) * x ^ θ := by
    unfold perClassExplicit223
    rw [← hθdef]
  rw [hgoal]
  calc |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x ∧
            ClassGroup.mk0 I = C} : ℝ) - classCoeff K J * x|
      = |(((t • normLeOne K) ∩ (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J) : Set (mixedSpace K))).ncard : ℝ) *
            ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume -
            (x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) *
              volume.real (normLeOne K)| /
            ((Units.torsionOrder K : ℝ) * ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) := by
          rw [hinside, abs_div, abs_of_pos hdenpos]
    _ ≤ volume.real (frontier (t • normLeOne K) +
            (ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ
                (mixedEmbedding.idealLattice K
                  (FractionalIdeal.mk0 K J))).ofZLatticeBasis ℝ
                (mixedEmbedding.idealLattice K
                  (FractionalIdeal.mk0 K J))) -
              ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ
                (mixedEmbedding.idealLattice K
                  (FractionalIdeal.mk0 K J))).ofZLatticeBasis ℝ
                (mixedEmbedding.idealLattice K
                  (FractionalIdeal.mk0 K J))))) /
            ((Units.torsionOrder K : ℝ) * ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) :=
        (div_le_div_iff_of_pos_right hdenpos).mpr h88
    _ ≤ (tubeConst223 K J * t ^ (d - 1)) /
            ((Units.torsionOrder K : ℝ) * ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) :=
        (div_le_div_iff_of_pos_right hdenpos).mpr htube_t
    _ = (tubeConst223 K J / ((Units.torsionOrder K : ℝ) * ZLattice.covolume
            (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) *
          (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ θ) * x ^ θ := by
        rw [hexp]
        field_simp [hdenpos.ne']

/-- **Explicit `C_K` (Phase 223):** sum of the named per-class constants over
`rep223` representatives. -/
noncomputable def C223 : ℝ :=
  ∑ C ∈ Finset.univ, perClassExplicit223 K (rep223 K C)

theorem C223_nonneg223 : 0 ≤ C223 K :=
  Finset.sum_nonneg fun C _ => perClassExplicit223_nonneg K _

/-- **Ideal counting with the explicit constants (Phase 223):**
`|idealSummatory K x - kappa223 K · x| ≤ C223 K · x^{1-1/d_K}|` for `x ≥ 1`
(Phase 90 assembly with `explicitClass_abs_sub_le223`). -/
theorem counting223 {x : ℝ} (hx : 1 ≤ x) :
    |idealSummatory K x - kappa223 K * x|
      ≤ C223 K * x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  rw [idealSummatory_eq_sum_class K hx]
  have hsum : (∑ C ∈ Finset.univ, (Nat.card {I : (Ideal (𝓞 K))⁰ //
          absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ)) -
        (∑ C ∈ Finset.univ, classCoeff K (rep223 K C)) * x
      = ∑ C ∈ Finset.univ, ((Nat.card {I : (Ideal (𝓞 K))⁰ //
            absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ) -
            classCoeff K (rep223 K C) * x) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  unfold kappa223 C223
  rw [hsum]
  calc |∑ C ∈ Finset.univ, ((Nat.card {I : (Ideal (𝓞 K))⁰ //
            absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ) -
            classCoeff K (rep223 K C) * x)|
      ≤ ∑ C ∈ Finset.univ, |(Nat.card {I : (Ideal (𝓞 K))⁰ //
            absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ) -
            classCoeff K (rep223 K C) * x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ C ∈ Finset.univ, perClassExplicit223 K (rep223 K C) *
          x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
        Finset.sum_le_sum fun C _ =>
          explicitClass_abs_sub_le223 K (rep223_spec K C) hx
    _ = (∑ C ∈ Finset.univ, perClassExplicit223 K (rep223 K C)) *
          x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
        (Finset.sum_mul _ _ _).symm

/-- **Per-class constant bound (Phase 223):**
`perClassExplicit223 K J ≤ tubeConst223 K J · 2^{d_K}`, via the covolume
formula and `N(J)^{-1/d} ≤ 1`. -/
theorem perClassExplicit223_le223 (J : (Ideal (𝓞 K))⁰) :
    perClassExplicit223 K J
      ≤ tubeConst223 K J * (2 : ℝ) ^ (Module.finrank ℚ K) := by
  have hdpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hNJ1 : (1 : ℝ) ≤ (absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast absNorm_pos_of_nonZeroDivisors J
  have hNJposR : (0 : ℝ) < (absNorm (J : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hNJ1
  have hw1 : (1 : ℝ) ≤ (Units.torsionOrder K : ℝ) := by
    exact_mod_cast Units.torsionOrder_pos K
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr K : ℝ)| := by
    rw [Real.one_le_sqrt, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hr2le : nrComplexPlaces K ≤ Module.finrank ℚ K :=
    le_trans (Nat.le_add_left _ _) (nrReal_add_nrComplex_le223 K)
  have hcov := mixedEmbedding.covolume_idealLattice K (FractionalIdeal.mk0 K J)
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast] at hcov
  have hθ : (1 - (Module.finrank ℚ K : ℝ)⁻¹)
      = 1 + (-(Module.finrank ℚ K : ℝ)⁻¹) := by ring
  have hNJθ : (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)
      = (absNorm (J : Ideal (𝓞 K)) : ℝ) *
        (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-(Module.finrank ℚ K : ℝ)⁻¹) := by
    rw [hθ, Real.rpow_add hNJposR, Real.rpow_one]
  have hrewrite : perClassExplicit223 K J
      = tubeConst223 K J *
          ((absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-(Module.finrank ℚ K : ℝ)⁻¹)) *
          (2 : ℝ) ^ nrComplexPlaces K /
          ((Units.torsionOrder K : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) := by
    unfold perClassExplicit223
    rw [hNJθ, hcov, inv_pow]
    have hwne : ((Units.torsionOrder K : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Units.torsionOrder_pos K).ne'
    have hsqrtne : Real.sqrt |(NumberField.discr K : ℝ)| ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
    have hNJne : ((absNorm (J : Ideal (𝓞 K)) : ℝ)) ≠ 0 := hNJposR.ne'
    have h2ne : ((2 : ℝ) ^ nrComplexPlaces K) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hwne, hsqrtne, hNJne, h2ne]
  rw [hrewrite]
  have hNJle : (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-(Module.finrank ℚ K : ℝ)⁻¹) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hNJ1
      (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hnumle : tubeConst223 K J *
        ((absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-(Module.finrank ℚ K : ℝ)⁻¹)) *
        (2 : ℝ) ^ nrComplexPlaces K
      ≤ tubeConst223 K J * (2 : ℝ) ^ (Module.finrank ℚ K) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr2le) (tubeConst223_nonneg K J))
    calc tubeConst223 K J *
          ((absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-(Module.finrank ℚ K : ℝ)⁻¹)) *
          (2 : ℝ) ^ nrComplexPlaces K
        = (tubeConst223 K J * (2 : ℝ) ^ nrComplexPlaces K) *
            ((absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-(Module.finrank ℚ K : ℝ)⁻¹)) := by ring
      _ ≤ (tubeConst223 K J * (2 : ℝ) ^ nrComplexPlaces K) * 1 :=
          mul_le_mul_of_nonneg_left hNJle
            (mul_nonneg (tubeConst223_nonneg K J) (pow_nonneg (by norm_num) _))
      _ = tubeConst223 K J * (2 : ℝ) ^ nrComplexPlaces K := by ring
  refine (div_le_self (mul_nonneg (mul_nonneg (tubeConst223_nonneg K J)
      (Real.rpow_nonneg hNJposR.le _)) (pow_nonneg (by norm_num) _))
    (one_le_mul_of_one_le_of_one_le hw1 hsqrt1)).trans hnumle

/-- **Explicit `C_K` bound modulo tube constants (Phase 223):**
`C223 K ≤ (Σ_C tubeConst223) · 2^{d_K}`. -/
theorem C223_le223 :
    C223 K ≤ (∑ C ∈ Finset.univ, tubeConst223 K (rep223 K C)) *
      (2 : ℝ) ^ (Module.finrank ℚ K) := by
  unfold C223
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun C _ => perClassExplicit223_le223 K _

/-- Reduction: a uniform tube-constant bound `tubeConst223 ≤ G` gives
`C223 K ≤ h_K · G · 2^{d_K}`. -/
theorem C223_le_of_tubeConst_le223 {G : ℝ}
    (hG : ∀ C : ClassGroup (𝓞 K), tubeConst223 K (rep223 K C) ≤ G) :
    C223 K ≤ (NumberField.classNumber K : ℝ) * G *
      (2 : ℝ) ^ (Module.finrank ℚ K) := by
  refine (C223_le223 K).trans ?_
  have hsum : (∑ C ∈ Finset.univ, tubeConst223 K (rep223 K C))
      ≤ (NumberField.classNumber K : ℝ) * G := by
    calc (∑ C ∈ Finset.univ, tubeConst223 K (rep223 K C))
        ≤ ∑ _C ∈ Finset.univ, G := Finset.sum_le_sum fun C _ => hG C
      _ = (NumberField.classNumber K : ℝ) * G := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rfl
  calc (∑ C ∈ Finset.univ, tubeConst223 K (rep223 K C)) *
        (2 : ℝ) ^ (Module.finrank ℚ K)
      ≤ ((NumberField.classNumber K : ℝ) * G) *
          (2 : ℝ) ^ (Module.finrank ℚ K) :=
        mul_le_mul_of_nonneg_right hsum (pow_nonneg (by norm_num) _)
    _ = (NumberField.classNumber K : ℝ) * G *
          (2 : ℝ) ^ (Module.finrank ℚ K) := by ring

/-! ## 4. Quantitative lower bound on `Re s = 1` -/

/-- Constant in the `ζ_K(1+δ)` / `ζ_K(1+δ+2it)` upper bounds (Phase 223):
`2κ + 2C/(1-θ)`. -/
noncomputable def lowerA223 (κ C θ : ℝ) : ℝ := 2 * κ + 2 * (C / (1 - θ))

/-- Constant in the derivative bound on the ball around `1+it` (Phase 223):
`κ + 2C/(1-θ) + 4C/(1-θ)²`. -/
noncomputable def lowerK223 (κ C θ : ℝ) : ℝ :=
  κ + 2 * (C / (1 - θ)) + 4 * C / (1 - θ) ^ 2

theorem lowerA223_pos223 {κ C θ : ℝ} (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C) :
    0 < lowerA223 κ C θ := by
  unfold lowerA223
  have hE : 0 ≤ C / (1 - θ) := div_nonneg hC (by linarith)
  linarith

theorem lowerK223_nonneg223 {κ C θ : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ) (hC : 0 ≤ C) :
    0 ≤ lowerK223 κ C θ := by
  unfold lowerK223
  have h1 : 0 ≤ C / (1 - θ) := div_nonneg hC (by linarith)
  have h2 : 0 ≤ 4 * C / (1 - θ) ^ 2 :=
    div_nonneg (by linarith) (pow_nonneg (by linarith) _)
  linarith

/-- Norm bound for the error integral `I(s)` on `Re s ≥ 1` (Phase 223):
`‖I(s)‖ ≤ C/(1-θ)` (Phase 221's integral computation). -/
theorem norm_idealIntegral_le223 {κ θ C : ℝ} (hθ : θ < 1) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1))‖ ≤ C / (1 - θ) := by
  have hint : IntegrableOn (fun x : ℝ => idealError K κ x * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) :=
    integrableOn_idealError_mul_cpow K hC hbound (hθ.trans_le hs)
  have hg : IntegrableOn (fun x : ℝ => C * x ^ (θ - 2)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  have hpt : ∀ x ∈ Set.Ioi (1 : ℝ),
      ‖idealError K κ x * (x : ℂ) ^ (-(s + 1))‖ ≤ C * x ^ (θ - 2) := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx.le
    have hxpos : (0 : ℝ) < x := zero_lt_one.trans hx
    calc ‖idealError K κ x * (x : ℂ) ^ (-(s + 1))‖
        = ‖idealError K κ x‖ * x ^ (-(s.re + 1)) := by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
          simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      _ ≤ (C * x ^ θ) * x ^ (-(s.re + 1)) :=
          mul_le_mul_of_nonneg_right (hbound x hx1) (Real.rpow_nonneg hxpos.le _)
      _ = C * x ^ (θ - s.re - 1) := by
          rw [mul_assoc, ← Real.rpow_add hxpos]
          ring_nf
      _ ≤ C * x ^ (θ - 2) := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hInt : (∫ x in Set.Ioi (1 : ℝ), C * x ^ (θ - 2)) = C / (1 - θ) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (show θ - 2 < -1 by linarith)
      zero_lt_one]
    simp only [Real.one_rpow]
    have h1 : (θ - 2 + 1 : ℝ) = -(1 - θ) := by ring
    rw [h1, neg_div_neg_eq, mul_one_div]
  calc ‖∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1))‖
      ≤ ∫ x in Set.Ioi 1, ‖idealError K κ x * (x : ℂ) ^ (-(s + 1))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi (1 : ℝ), C * x ^ (θ - 2) :=
        setIntegral_mono_on hint.norm hg measurableSet_Ioi hpt
    _ = C / (1 - θ) := hInt

/-- Norm bound for the derivative integral `I'(s)` on `Re s ≥ 1` (Phase 223):
`‖I'(s)‖ ≤ 4C/(1-θ)²`, via `log x ≤ x^ε/ε` at `ε = (1-θ)/2`
(Phase 79's `log_le_rpow_div`). -/
theorem norm_derivIdealIntegral_le223 {κ θ C : ℝ} (hθ : θ < 1) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖∫ x in Set.Ioi 1, idealError K κ x *
        ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ)))‖
      ≤ 4 * C / (1 - θ) ^ 2 := by
  set ε : ℝ := (1 - θ) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hexp : θ - 2 + ε < -1 := by rw [hεdef]; linarith
  have hg : IntegrableOn (fun x : ℝ => (C / ε) * x ^ (θ - 2 + ε)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul _
  have hlog_ae : AEStronglyMeasurable (fun x : ℝ => -((Real.log x : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.neg
    exact Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun x hx =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt (zero_lt_one.trans hx)))
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => idealError K κ x *
        ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ))))
      (volume.restrict (Set.Ioi 1)) :=
    (aestronglyMeasurable_idealError K κ).mul
      ((aestronglyMeasurable_cpow_Ioi s).mul hlog_ae)
  have hpt : ∀ x ∈ Set.Ioi (1 : ℝ),
      ‖idealError K κ x * ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ)))‖
        ≤ (C / ε) * x ^ (θ - 2 + ε) := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx.le
    have hxpos : (0 : ℝ) < x := zero_lt_one.trans hx
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hnormF' : ‖idealError K κ x *
          ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ)))‖
        = ‖idealError K κ x‖ * (x ^ (-(s.re + 1)) * Real.log x) := by
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlognn]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    rw [hnormF']
    calc ‖idealError K κ x‖ * (x ^ (-(s.re + 1)) * Real.log x)
        ≤ (C * x ^ θ) * (x ^ (-(2 : ℝ)) * Real.log x) := by
          refine mul_le_mul (hbound x hx1) ?_
            (mul_nonneg (Real.rpow_nonneg hxpos.le _) hlognn)
            (mul_nonneg hC (Real.rpow_nonneg hxpos.le _))
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hlognn
      _ ≤ (C * x ^ θ) * (x ^ (-(2 : ℝ)) * (x ^ ε / ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (log_le_rpow_div hx1 hε)
              (Real.rpow_nonneg hxpos.le _))
            (mul_nonneg hC (Real.rpow_nonneg hxpos.le _))
      _ = (C / ε) * x ^ (θ - 2 + ε) := by
          rw [show θ - 2 + ε = θ + (-2) + ε by ring, Real.rpow_add hxpos,
            Real.rpow_add hxpos]
          field_simp [hε.ne']
  have hint : IntegrableOn
      (fun x : ℝ => idealError K κ x *
        ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ)))) (Set.Ioi 1) := by
    refine Integrable.mono' hg hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpt x hx
  have hInt : (∫ x in Set.Ioi (1 : ℝ), (C / ε) * x ^ (θ - 2 + ε))
      = 4 * C / (1 - θ) ^ 2 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one]
    simp only [Real.one_rpow]
    have h1 : (θ - 2 + ε + 1 : ℝ) = -(1 - θ) / 2 := by rw [hεdef]; ring
    rw [h1, hεdef]
    have h1θ : (1 - θ) ≠ 0 := by linarith
    field_simp
    ring
  calc ‖∫ x in Set.Ioi 1, idealError K κ x *
          ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ)))‖
      ≤ ∫ x in Set.Ioi 1, ‖idealError K κ x *
          ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ)))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi (1 : ℝ), (C / ε) * x ^ (θ - 2 + ε) :=
        setIntegral_mono_on hint.norm hg measurableSet_Ioi hpt
    _ = 4 * C / (1 - θ) ^ 2 := hInt

/-- **Explicit derivative bound for the extension (Phase 223, Tier A):** on
`Re s ≥ 1`, `‖deriv (zetaExtension K κ) s‖ ≤ |κ| + ‖s‖·E + ‖s-1‖·(E + ‖s‖·E₂)`
with `E = C/(1-θ)`, `E₂ = 4C/(1-θ)²`, from differentiating the Phase 79
integral representation.  Phase 78's compactness bound is replaced by this
formula (polynomial in `‖s‖`). -/
theorem norm_deriv_zetaExtension_le223 {κ θ C : ℝ} (hθ : θ < 1) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖deriv (zetaExtension K κ) s‖
      ≤ |κ| + ‖s‖ * (C / (1 - θ)) +
          ‖s - 1‖ * (C / (1 - θ) + ‖s‖ * (4 * C / (1 - θ) ^ 2)) := by
  have hsθ : θ < s.re := hθ.trans_le hs
  have hI := hasDerivAt_idealErrorIntegral K hC hbound hsθ
  have hR : HasDerivAt (zetaRemainder K κ)
      ((∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1))) +
        s * (∫ x in Set.Ioi 1, idealError K κ x *
          ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ))))) s := by
    have hraw := (hasDerivAt_id' s).mul hI
    simp only [one_mul] at hraw
    convert hraw using 1
    funext y
    rfl
  have hH : HasDerivAt (zetaExtension K κ)
      ((κ : ℂ) + zetaRemainder K κ s +
        (s - 1) * ((∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1))) +
          s * (∫ x in Set.Ioi 1, idealError K κ x *
            ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ)))))) s := by
    have h1 : HasDerivAt (fun s : ℂ => s * (κ : ℂ)) (κ : ℂ) s := by
      simpa using (hasDerivAt_id' s).mul_const (κ : ℂ)
    have h2 := ((hasDerivAt_id' s).sub_const (1 : ℂ)).mul hR
    have hraw := h1.add h2
    convert hraw using 1
    · funext y
      rfl
    · simp only [zetaRemainder]
      ring
  rw [hH.deriv]
  have hIbound := norm_idealIntegral_le223 K hθ hC hbound hs
  have hI'bound := norm_derivIdealIntegral_le223 K hθ hC hbound hs
  have hRbound := norm_zetaRemainder_le221 K hθ hC hbound hs
  have hR'bound : ‖(∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1))) +
        s * (∫ x in Set.Ioi 1, idealError K κ x *
          ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ))))‖
      ≤ C / (1 - θ) + ‖s‖ * (4 * C / (1 - θ) ^ 2) := by
    refine le_trans (norm_add_le _ _) ?_
    refine add_le_add hIbound ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hI'bound (norm_nonneg _)
  calc ‖(κ : ℂ) + zetaRemainder K κ s +
          (s - 1) * ((∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1))) +
            s * (∫ x in Set.Ioi 1, idealError K κ x *
              ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ)))))‖
      ≤ ‖(κ : ℂ)‖ + ‖zetaRemainder K κ s‖ +
          ‖s - 1‖ * ‖(∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1))) +
            s * (∫ x in Set.Ioi 1, idealError K κ x *
              ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ))))‖ := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul]
        exact add_le_add (norm_add_le _ _) le_rfl
    _ ≤ |κ| + ‖s‖ * (C / (1 - θ)) +
          ‖s - 1‖ * (C / (1 - θ) + ‖s‖ * (4 * C / (1 - θ) ^ 2)) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (add_le_add le_rfl hRbound)
          (mul_le_mul_of_nonneg_left hR'bound (norm_nonneg _))

/-- Derivative bound on the ball around `1+it` in the form
`‖deriv H s‖ ≤ lowerK223 · (|t|+3)²` (Phase 223). -/
theorem norm_deriv_zetaExtension_ball223 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ)
    {t : ℝ} {s : ℂ} (hsre : 1 ≤ s.re) (hsnorm : ‖s‖ ≤ |t| + 3)
    (hs1norm : ‖s - 1‖ ≤ |t| + 3) :
    ‖deriv (zetaExtension K κ) s‖ ≤ lowerK223 κ C θ * (|t| + 3) ^ 2 := by
  have hE : 0 ≤ C / (1 - θ) := div_nonneg hC (by linarith)
  have hE2 : 0 ≤ 4 * C / (1 - θ) ^ 2 :=
    div_nonneg (by linarith) (pow_nonneg (by linarith) _)
  set T : ℝ := |t| + 3 with hTdef
  have hT1 : (1 : ℝ) ≤ T := by rw [hTdef]; linarith [abs_nonneg t]
  have hTnn : (0 : ℝ) ≤ T := by rw [hTdef]; positivity
  have hT2 : T ≤ T ^ 2 := by
    calc T = T * 1 := (mul_one _).symm
      _ ≤ T * T := mul_le_mul_of_nonneg_left hT1 hTnn
      _ = T ^ 2 := by ring
  have h := norm_deriv_zetaExtension_le223 K hθ hC hbound hsre
  rw [abs_of_nonneg hκ] at h
  refine h.trans ?_
  have hs1 : ‖s‖ * (C / (1 - θ)) ≤ T * (C / (1 - θ)) :=
    mul_le_mul_of_nonneg_right hsnorm hE
  have hs2 : C / (1 - θ) + ‖s‖ * (4 * C / (1 - θ) ^ 2)
      ≤ C / (1 - θ) + T * (4 * C / (1 - θ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hsnorm hE2
    linarith
  have hs3 : ‖s - 1‖ * (C / (1 - θ) + ‖s‖ * (4 * C / (1 - θ) ^ 2))
      ≤ T * (C / (1 - θ) + T * (4 * C / (1 - θ) ^ 2)) :=
    mul_le_mul hs1norm hs2
      (add_nonneg hE (mul_nonneg (norm_nonneg _) hE2)) hTnn
  have hκle : κ ≤ κ * T ^ 2 :=
    le_mul_of_one_le_right hκ (by nlinarith [hT1, hTnn])
  have hEle : T * (C / (1 - θ)) ≤ T ^ 2 * (C / (1 - θ)) :=
    mul_le_mul_of_nonneg_right hT2 hE
  have heq : lowerK223 κ C θ * T ^ 2
      = κ * T ^ 2 + 2 * (T ^ 2 * (C / (1 - θ))) + (4 * C / (1 - θ) ^ 2) * T ^ 2 := by
    unfold lowerK223
    ring
  rw [heq]
  have hsplit : T * (C / (1 - θ) + T * (4 * C / (1 - θ) ^ 2))
      = T * (C / (1 - θ)) + (4 * C / (1 - θ) ^ 2) * T ^ 2 := by ring
  linarith [hs1, hs3, hκle, hEle, hsplit.le]

/-- Generic MVT transfer on the ball around `1+it` (Phase 223): a derivative
bound `D` on `closedBall (1+it) 1 ∩ {Re ≥ 1}` gives
`‖H(1+δ+it) - H(1+it)‖ ≤ D·δ` for `0 ≤ δ ≤ 1`. -/
theorem norm_zetaExtension_sub_le_of_bound223 {κ θ C D : ℝ} (hθ : θ < 1)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ)
    {t : ℝ} (hD : ∀ s ∈ Metric.closedBall (1 + (t : ℂ) * Complex.I) 1 ∩
        {s : ℂ | 1 ≤ s.re}, ‖deriv (zetaExtension K κ) s‖ ≤ D)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖zetaExtension K κ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
        zetaExtension K κ (1 + (t : ℂ) * Complex.I)‖ ≤ D * δ := by
  set a : ℂ := 1 + (t : ℂ) * Complex.I with ha_def
  set b : ℂ := ((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I with hb_def
  set Tset : Set ℂ := Metric.closedBall a 1 ∩ {s | 1 ≤ s.re} with hTdef
  have haT : a ∈ Tset := by
    refine ⟨Metric.mem_closedBall_self (by norm_num), ?_⟩
    rw [ha_def]
    simp
  have hbT : b ∈ Tset := by
    have hba : b - a = (δ : ℂ) := by
      rw [hb_def, ha_def]
      push_cast
      ring
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, hba, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hδ0]
      exact hδ1
    · rw [hb_def]
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
        mul_one, sub_zero, add_zero]
      linarith
  have hTconvex : Convex ℝ Tset :=
    (convex_closedBall a 1).inter (convex_halfSpace_re_ge 1)
  have hboundAbs : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory K x) - κ * x| ≤ C * x ^ θ := by
    intro x hx
    have h := hbound x hx
    rwa [norm_idealError] at h
  have hdiffT : ∀ x ∈ Tset, DifferentiableAt ℂ (zetaExtension K κ) x := by
    intro x hx
    exact differentiableAt_zetaExtension K hC hboundAbs (hθ.trans_le hx.2)
  have hmvt := hTconvex.norm_image_sub_le_of_norm_deriv_le hdiffT hD haT hbT
  have hba : b - a = (δ : ℂ) := by
    rw [hb_def, ha_def]
    push_cast
    ring
  rw [hba, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ0] at hmvt
  exact hmvt

/-- MVT transfer with the explicit derivative bound (Phase 223):
`‖H(1+δ+it) - H(1+it)‖ ≤ lowerK223 · (|t|+3)² · δ`. -/
theorem norm_zetaExtension_sub_le223 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ)
    {t δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖zetaExtension K κ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
        zetaExtension K κ (1 + (t : ℂ) * Complex.I)‖
      ≤ (lowerK223 κ C θ * (|t| + 3) ^ 2) * δ := by
  refine norm_zetaExtension_sub_le_of_bound223 K hθ hC hbound (t := t)
    (D := lowerK223 κ C θ * (|t| + 3) ^ 2) ?_ hδ0 hδ1
  intro s hs
  have hsre : 1 ≤ s.re := hs.2
  have hdist : dist s (1 + (t : ℂ) * Complex.I) ≤ 1 := hs.1
  rw [dist_eq_norm] at hdist
  have hre2 : s.re ≤ 2 := by
    have h1 : (s - (1 + (t : ℂ) * Complex.I)).re ≤
        ‖s - (1 + (t : ℂ) * Complex.I)‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero,
      add_zero] at h1
    linarith
  have him : |s.im| ≤ |t| + 1 := by
    have h1 : |(s - (1 + (t : ℂ) * Complex.I)).im| ≤
        ‖s - (1 + (t : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      mul_one, zero_add, add_zero] at h1
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [le_abs_self t, neg_le_abs t, h1.1, h1.2]
  have hsnorm : ‖s‖ ≤ |t| + 3 := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im s) ?_
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s.re)]
    linarith
  have hs1norm : ‖s - 1‖ ≤ |t| + 3 := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im (s - 1)) ?_
    have hre1 : |(s - 1).re| ≤ 1 := by
      simp only [Complex.sub_re, Complex.one_re]
      rw [abs_le]
      constructor <;> linarith
    have him1 : |(s - 1).im| = |s.im| := by simp
    linarith [hre1, him, him1.le]
  exact norm_deriv_zetaExtension_ball223 K hθ hκ hC hbound hsre hsnorm hs1norm

/-- `‖ζ_K(s)‖ = ‖H(s)‖/‖s-1‖` for `Re s > 1` (Phase 223), from
`zetaExtension_eq` (Phase 79). -/
theorem norm_dedekindZeta_eq_div223 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 < s.re) :
    ‖NumberField.dedekindZeta K s‖ = ‖zetaExtension K κ s‖ / ‖s - 1‖ := by
  have hs1ne : s - 1 ≠ (0 : ℂ) := by
    intro hsub
    have hre : s.re = 1 := by
      have h := congrArg Complex.re hsub
      simp at h
      linarith
    linarith
  calc ‖NumberField.dedekindZeta K s‖
      = ‖(s - 1) * NumberField.dedekindZeta K s‖ / ‖s - 1‖ := by
        rw [norm_mul, mul_div_cancel_left₀ _
          (norm_ne_zero_iff.mpr hs1ne)]
    _ = ‖zetaExtension K κ s‖ / ‖s - 1‖ := by
        rw [← zetaExtension_eq K hθ hκ hC hbound hs]

/-- Upper bound at the real point `σ = 1+δ` (Phase 223):
`‖ζ_K(1+δ)‖ ≤ lowerA223/δ`, from Phase 221's extension bound. -/
theorem norm_dedekindZeta_real_le223 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖NumberField.dedekindZeta K (((1 + δ : ℝ)) : ℂ)‖
      ≤ lowerA223 κ C θ / δ := by
  have hboundNorm : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ := by
    intro x hx
    rw [norm_idealError]
    exact hbound x hx
  have hsre : (1 : ℝ) < (((1 + δ : ℝ)) : ℂ).re := by simp; linarith
  have hH := norm_zetaExtension_le221 K hθ hC hboundNorm (s := (((1 + δ : ℝ)) : ℂ))
    hsre.le
  have hnorms : ‖(((1 + δ : ℝ)) : ℂ)‖ = 1 + δ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hnorm1 : ‖(((1 + δ : ℝ)) : ℂ) - 1‖ = δ := by
    have hcast : (((1 + δ : ℝ)) : ℂ) - 1 = (δ : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
  rw [hnorms, hnorm1, abs_of_nonneg hκ] at hH
  have hE : 0 ≤ C / (1 - θ) := div_nonneg hC (by linarith)
  calc ‖NumberField.dedekindZeta K (((1 + δ : ℝ)) : ℂ)‖
      = ‖zetaExtension K κ (((1 + δ : ℝ)) : ℂ)‖ / δ := by
        rw [norm_dedekindZeta_eq_div223 K hθ hκ hC hbound hsre, hnorm1]
    _ ≤ ((1 + δ) * κ + δ * (1 + δ) * (C / (1 - θ))) / δ :=
        (div_le_div_iff_of_pos_right hδ0).mpr hH
    _ ≤ lowerA223 κ C θ / δ := by
        refine (div_le_div_iff_of_pos_right hδ0).mpr ?_
        have h1 : (1 + δ) * κ ≤ 2 * κ :=
          mul_le_mul_of_nonneg_right (by linarith) hκ
        have hδprod : δ * (1 + δ) ≤ 2 := by
          calc δ * (1 + δ) ≤ 1 * 2 :=
                mul_le_mul hδ1 (by linarith) (by linarith) (by norm_num)
            _ = 2 := by ring
        have h2 : δ * (1 + δ) * (C / (1 - θ)) ≤ 2 * (C / (1 - θ)) :=
          mul_le_mul_of_nonneg_right hδprod hE
        unfold lowerA223
        linarith

/-- Upper bound at height `2t` (Phase 223): for `|t| ≥ 1`, `0 < δ ≤ 1`,
`‖ζ_K(1+δ+2it)‖ ≤ lowerA223 · (|t|+3)`, from Phase 221's extension bound
(the `O(|t|)` loss discussed in the header). -/
theorem norm_dedekindZeta_two_le223 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {t δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 1 ≤ |t|) :
    ‖NumberField.dedekindZeta K ((((1 + δ : ℝ)) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖
      ≤ lowerA223 κ C θ * (|t| + 3) := by
  have hboundNorm : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ := by
    intro x hx
    rw [norm_idealError]
    exact hbound x hx
  set s2 : ℂ := (((1 + δ : ℝ)) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I with hs2def
  have hsre : (1 : ℝ) < s2.re := by
    rw [hs2def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  have hH := norm_zetaExtension_le221 K hθ hC hboundNorm (s := s2) hsre.le
  rw [abs_of_nonneg hκ] at hH
  have hre : s2.re = 1 + δ := by
    rw [hs2def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
  have him : s2.im = 2 * t := by
    rw [hs2def]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]
  have hs2norm : ‖s2‖ ≤ 2 + 2 * |t| := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im s2) ?_
    rw [hre, him, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ), abs_mul]
    simp only [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hdge : 2 * |t| ≤ ‖s2 - 1‖ := by
    have him1 : (s2 - 1).im = 2 * t := by simp [him]
    calc 2 * |t| = |(s2 - 1).im| := by rw [him1, abs_mul]; norm_num
      _ ≤ ‖s2 - 1‖ := Complex.abs_im_le_norm _
  have hdpos : (0 : ℝ) < ‖s2 - 1‖ := lt_of_lt_of_le (by linarith : (0 : ℝ) < 2 * |t|) hdge
  have hE : 0 ≤ C / (1 - θ) := div_nonneg hC (by linarith)
  have hratio : ‖s2‖ * κ / ‖s2 - 1‖ ≤ 2 * κ := by
    refine (div_le_iff₀ hdpos).mpr ?_
    have hs2le : ‖s2‖ ≤ 2 * ‖s2 - 1‖ := by linarith [hs2norm, hdge, ht]
    calc ‖s2‖ * κ ≤ (2 * ‖s2 - 1‖) * κ := mul_le_mul_of_nonneg_right hs2le hκ
      _ = (2 * κ) * ‖s2 - 1‖ := by ring
  have hEle : ‖s2‖ * (C / (1 - θ)) ≤ 2 * (|t| + 3) * (C / (1 - θ)) :=
    mul_le_mul_of_nonneg_right (by linarith [hs2norm]) hE
  have hζ : ‖NumberField.dedekindZeta K s2‖
      ≤ ‖s2‖ * κ / ‖s2 - 1‖ + ‖s2‖ * (C / (1 - θ)) := by
    calc ‖NumberField.dedekindZeta K s2‖
        = ‖zetaExtension K κ s2‖ / ‖s2 - 1‖ :=
          norm_dedekindZeta_eq_div223 K hθ hκ hC hbound hsre
      _ ≤ (‖s2‖ * κ + ‖s2 - 1‖ * ‖s2‖ * (C / (1 - θ))) / ‖s2 - 1‖ :=
          (div_le_div_iff_of_pos_right hdpos).mpr hH
      _ = ‖s2‖ * κ / ‖s2 - 1‖ + ‖s2‖ * (C / (1 - θ)) := by
          field_simp [hdpos.ne']
  refine (hζ.trans (add_le_add hratio hEle)).trans ?_
  have hT1 : (1 : ℝ) ≤ |t| + 3 := by linarith [abs_nonneg t]
  have hκle : 2 * κ ≤ 2 * κ * (|t| + 3) :=
    le_mul_of_one_le_right (by linarith) hT1
  have heq : lowerA223 κ C θ * (|t| + 3)
      = 2 * κ * (|t| + 3) + 2 * (|t| + 3) * (C / (1 - θ)) := by
    unfold lowerA223
    ring
  rw [heq]
  linarith

/-- **Quantitative nonvanishing on `Re s = 1` (Phase 223, Tier A):**
for `3 ≤ |t|` and `4 · lowerA223 · lowerK223 ≤ |t| + 3` (explicit threshold
in `κ, C, θ`),
`‖zetaExtension K κ (1+it)‖ ≥ (4·lowerA223)⁻¹ · (|t|+3)^{-6}`.
Proof: 3-4-1 product (Phase 78) at `δ = (|t|+3)^{-9}`, the two upper bounds
above, and the MVT transfer `norm_zetaExtension_sub_le223`.  This is a
polynomial lower bound, not `(log(|t|+2))^{-B}`; see header §4. -/
theorem zetaExtension_one_add_it_norm_ge223 {κ θ C : ℝ} (hθ : θ < 1)
    (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {t : ℝ} (ht : 3 ≤ |t|)
    (hT : 4 * lowerA223 κ C θ * lowerK223 κ C θ ≤ |t| + 3) :
    ((4 * lowerA223 κ C θ)⁻¹) * (((|t| + 3) ^ 6)⁻¹)
      ≤ ‖zetaExtension K κ (1 + (t : ℂ) * Complex.I)‖ := by
  have hboundNorm : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ := by
    intro x hx
    rw [norm_idealError]
    exact hbound x hx
  set T : ℝ := |t| + 3 with hTdef
  have hTpos : (0 : ℝ) < T := by rw [hTdef]; linarith [abs_nonneg t]
  have hT1 : (1 : ℝ) ≤ T := by rw [hTdef]; linarith [abs_nonneg t]
  have hApos : 0 < lowerA223 κ C θ := lowerA223_pos223 hθ hκ hC
  set δ : ℝ := ((T ^ 9)⁻¹) with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hT1)
  set b : ℂ := (((1 + δ : ℝ)) : ℂ) + (t : ℂ) * Complex.I with hbdef
  have hb_re : (1 : ℝ) < b.re := by
    rw [hbdef]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  set B : ℝ := ‖NumberField.dedekindZeta K b‖ with hBdef
  have h0 : ‖NumberField.dedekindZeta K (((1 + δ : ℝ)) : ℂ)‖
      ≤ lowerA223 κ C θ / δ :=
    norm_dedekindZeta_real_le223 K hθ hκ.le hC hbound hδ0 hδ1
  have h2 : ‖NumberField.dedekindZeta K
      ((((1 + δ : ℝ)) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖
      ≤ lowerA223 κ C θ * T := by
    have h := norm_dedekindZeta_two_le223 K hθ hκ.le hC hbound hδ0 hδ1
      (show 1 ≤ |t| by linarith)
    exact h
  have hprod := norm_dedekindZeta_product_ge_one K
    (σ := 1 + δ) (t := t) (show (1 : ℝ) < 1 + δ by linarith)
  have hprodle : ‖NumberField.dedekindZeta K (((1 + δ : ℝ)) : ℂ)‖ ^ 3 * B ^ 4 *
        ‖NumberField.dedekindZeta K
          ((((1 + δ : ℝ)) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖
      ≤ (lowerA223 κ C θ * T ^ 7 * B) ^ 4 := by
    have hAδ : lowerA223 κ C θ / δ = lowerA223 κ C θ * T ^ 9 := by
      rw [hδdef, div_inv_eq_mul]
    have step : ‖NumberField.dedekindZeta K (((1 + δ : ℝ)) : ℂ)‖ ^ 3 * B ^ 4 *
          ‖NumberField.dedekindZeta K
            ((((1 + δ : ℝ)) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖
        ≤ (lowerA223 κ C θ * T ^ 9) ^ 3 * B ^ 4 * (lowerA223 κ C θ * T) := by
      rw [← hAδ]
      refine mul_le_mul ?_ h2 (norm_nonneg _) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 3) le_rfl
        (pow_nonneg (norm_nonneg _) 4)
        (pow_nonneg (div_nonneg hApos.le hδ0.le) 3)
    refine step.trans (le_of_eq ?_)
    ring
  have hB1 : (1 : ℝ) ≤ lowerA223 κ C θ * T ^ 7 * B := by
    by_contra hlt
    push_neg at hlt
    have hnn : 0 ≤ lowerA223 κ C θ * T ^ 7 * B :=
      mul_nonneg (mul_nonneg hApos.le (pow_nonneg hTpos.le _)) (norm_nonneg _)
    have hlt4 : (lowerA223 κ C θ * T ^ 7 * B) ^ 4 < 1 :=
      pow_lt_one₀ hnn hlt (by norm_num)
    have h1le : (1 : ℝ) ≤ (lowerA223 κ C θ * T ^ 7 * B) ^ 4 :=
      le_trans hprod hprodle
    linarith
  have hATpos : (0 : ℝ) < lowerA223 κ C θ * T ^ 7 :=
    mul_pos hApos (pow_pos hTpos _)
  have hBge : (lowerA223 κ C θ * T ^ 7)⁻¹ ≤ B := by
    rw [inv_eq_one_div, div_le_iff₀ hATpos, mul_comm]
    exact hB1
  have hBeq : B = ‖zetaExtension K κ b‖ / ‖b - 1‖ :=
    norm_dedekindZeta_eq_div223 K hθ hκ.le hC hbound hb_re
  have hdge : |t| ≤ ‖b - 1‖ := by
    have him1 : (b - 1).im = t := by
      rw [hbdef]
      simp
    calc |t| = |(b - 1).im| := by rw [him1]
      _ ≤ ‖b - 1‖ := Complex.abs_im_le_norm _
  have hdpos : (0 : ℝ) < ‖b - 1‖ := by linarith [hdge, ht]
  have hHb_eq : ‖zetaExtension K κ b‖ = B * ‖b - 1‖ := by
    rw [hBeq, div_mul_cancel₀ _ hdpos.ne']
  have hT2le : T / 2 ≤ |t| := by rw [hTdef]; linarith
  have hmain : ((2 * lowerA223 κ C θ)⁻¹) * ((T ^ 6)⁻¹)
      ≤ ‖zetaExtension K κ b‖ := by
    calc ((2 * lowerA223 κ C θ)⁻¹) * ((T ^ 6)⁻¹)
        = (lowerA223 κ C θ * T ^ 7)⁻¹ * (T / 2) := by
          field_simp [hApos.ne', hTpos.ne']
      _ ≤ B * ‖b - 1‖ :=
          mul_le_mul hBge (le_trans hT2le hdge) (by linarith [hTpos]) (norm_nonneg _)
      _ = ‖zetaExtension K κ b‖ := hHb_eq.symm
  have htrans := norm_zetaExtension_sub_le223 K hθ hκ.le hC hboundNorm
    hδ0.le hδ1 (t := t) (δ := δ)
  have htransle : (lowerK223 κ C θ * T ^ 2) * δ
      ≤ ((4 * lowerA223 κ C θ)⁻¹) * ((T ^ 6)⁻¹) := by
    have hδeq : (lowerK223 κ C θ * T ^ 2) * δ
        = lowerK223 κ C θ * (T ^ 7)⁻¹ := by
      rw [hδdef]
      field_simp [pow_ne_zero 7 hTpos.ne', pow_ne_zero 9 hTpos.ne']
    rw [hδeq]
    have hrhs : ((4 * lowerA223 κ C θ)⁻¹) * ((T ^ 6)⁻¹)
        = 1 / (4 * lowerA223 κ C θ * T ^ 6) := by
      field_simp [hApos.ne', pow_ne_zero 6 hTpos.ne']
    rw [hrhs, show lowerK223 κ C θ * (T ^ 7)⁻¹ = lowerK223 κ C θ / T ^ 7 from by
      rw [div_eq_mul_inv]]
    rw [div_le_div_iff₀ (pow_pos hTpos 7)
      (mul_pos (mul_pos (by norm_num) hApos) (pow_pos hTpos 6))]
    have h7eq : T ^ 7 = T * T ^ 6 := by ring
    calc lowerK223 κ C θ * (4 * lowerA223 κ C θ * T ^ 6)
        = (4 * lowerA223 κ C θ * lowerK223 κ C θ) * T ^ 6 := by ring
      _ ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right hT (pow_nonneg hTpos.le 6)
      _ = 1 * T ^ 7 := by rw [h7eq]; ring
  have hnormsub : ‖zetaExtension K κ b‖ -
        ‖zetaExtension K κ (1 + (t : ℂ) * Complex.I)‖
      ≤ ‖zetaExtension K κ b -
          zetaExtension K κ (1 + (t : ℂ) * Complex.I)‖ :=
    norm_sub_norm_le _ _
  have hmain2 : ((2 * lowerA223 κ C θ)⁻¹) * ((T ^ 6)⁻¹)
      = 2 * (((4 * lowerA223 κ C θ)⁻¹) * ((T ^ 6)⁻¹)) := by
    field_simp [hApos.ne', pow_ne_zero 6 hTpos.ne']
    ring
  rw [← hTdef] at htrans
  have htransb : ‖zetaExtension K κ b -
        zetaExtension K κ (1 + (t : ℂ) * Complex.I)‖
      ≤ (lowerK223 κ C θ * T ^ 2) * δ := htrans
  linarith [hmain, htransb, htransle, hnormsub, hmain2.le]

/-- **Abstract quantitative 3-4-1 transfer (Phase 223, Tier B):** given
`‖ζ_K(1+δ)‖ ≤ U`, `‖ζ_K(1+δ+2it)‖ ≤ V`, a derivative bound `D` on the ball
around `1+it`, and `Dδ ≤ |t|(U³V)^{-1/4}/2`, then
`‖H_K(1+it)‖ ≥ |t|(U³V)^{-1/4}/2`.  With `δ = 1/log(|t|+2)`,
`U ≪ log`, `V ≪ (log)^{O(1)}` (functional-equation convexity, absent) and
`D ≪ (log)^{O(1)}` (absent), this is the `(log)^{-B}` lower bound of
`UniformZetaInputs222D` for large `|t|`; see header §4. -/
theorem norm_zetaExtension_ge_of_bounds223 {κ θ C : ℝ} (hθ : θ < 1)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {t δ U V D : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht0 : t ≠ 0)
    (hU0 : 0 < U) (hV0 : 0 < V) (hD0 : 0 ≤ D)
    (hU : ‖NumberField.dedekindZeta K (((1 + δ : ℝ)) : ℂ)‖ ≤ U)
    (hV : ‖NumberField.dedekindZeta K
      ((((1 + δ : ℝ)) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖ ≤ V)
    (hD : ∀ s ∈ Metric.closedBall (1 + (t : ℂ) * Complex.I) 1 ∩
        {s : ℂ | 1 ≤ s.re}, ‖deriv (zetaExtension K κ) s‖ ≤ D)
    (hbig : D * δ ≤ (1 / 2) * (|t| * (U ^ 3 * V) ^ (-(1 / 4 : ℝ)))) :
    (1 / 2) * (|t| * (U ^ 3 * V) ^ (-(1 / 4 : ℝ)))
      ≤ ‖zetaExtension K κ (1 + (t : ℂ) * Complex.I)‖ := by
  have hboundNorm : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ := by
    intro x hx
    rw [norm_idealError]
    exact hbound x hx
  set b : ℂ := (((1 + δ : ℝ)) : ℂ) + (t : ℂ) * Complex.I with hbdef
  have hb_re : (1 : ℝ) < b.re := by
    rw [hbdef]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  set B : ℝ := ‖NumberField.dedekindZeta K b‖ with hBdef
  have hprod := norm_dedekindZeta_product_ge_one K
    (σ := 1 + δ) (t := t) (show (1 : ℝ) < 1 + δ by linarith)
  have hUV : (0 : ℝ) < U ^ 3 * V := mul_pos (pow_pos hU0 _) hV0
  have hrpow4 : ((U ^ 3 * V) ^ (-(1 / 4 : ℝ))) ^ 4 = (U ^ 3 * V)⁻¹ := by
    calc ((U ^ 3 * V) ^ (-(1 / 4 : ℝ))) ^ 4
        = (U ^ 3 * V) ^ ((-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hUV.le]
      _ = (U ^ 3 * V)⁻¹ := by
          have hexp : (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 := by norm_num
          rw [hexp, Real.rpow_neg_one]
  have hBge : (U ^ 3 * V) ^ (-(1 / 4 : ℝ)) ≤ B := by
    by_contra hlt
    push_neg at hlt
    have h4lt : B ^ 4 < (U ^ 3 * V)⁻¹ := by
      rw [← hrpow4]
      exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    have hle : ‖NumberField.dedekindZeta K (((1 + δ : ℝ)) : ℂ)‖ ^ 3 * B ^ 4 *
          ‖NumberField.dedekindZeta K
            ((((1 + δ : ℝ)) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖
        ≤ U ^ 3 * B ^ 4 * V :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hU 3) le_rfl
        (pow_nonneg (norm_nonneg _) 4) (pow_nonneg hU0.le 3)) hV
        (norm_nonneg _) (mul_nonneg (pow_nonneg hU0.le 3)
          (pow_nonneg (norm_nonneg _) 4))
    have hlt1 : (U ^ 3 * V) * B ^ 4 < 1 := by
      calc (U ^ 3 * V) * B ^ 4 < (U ^ 3 * V) * (U ^ 3 * V)⁻¹ :=
            mul_lt_mul_of_pos_left h4lt hUV
        _ = 1 := mul_inv_cancel₀ hUV.ne'
    have heq : U ^ 3 * B ^ 4 * V = (U ^ 3 * V) * B ^ 4 := by ring
    rw [heq] at hle
    linarith [hprod, hle, hlt1]
  have hBeq : B = ‖zetaExtension K κ b‖ / ‖b - 1‖ :=
    norm_dedekindZeta_eq_div223 K hθ hκ hC hbound hb_re
  have hdge : |t| ≤ ‖b - 1‖ := by
    have him1 : (b - 1).im = t := by
      rw [hbdef]
      simp
    calc |t| = |(b - 1).im| := by rw [him1]
      _ ≤ ‖b - 1‖ := Complex.abs_im_le_norm _
  have hdpos : (0 : ℝ) < ‖b - 1‖ :=
    lt_of_lt_of_le (abs_pos.mpr ht0) hdge
  have hHb_eq : ‖zetaExtension K κ b‖ = B * ‖b - 1‖ := by
    rw [hBeq, div_mul_cancel₀ _ hdpos.ne']
  have hHbge : |t| * (U ^ 3 * V) ^ (-(1 / 4 : ℝ)) ≤ ‖zetaExtension K κ b‖ := by
    calc |t| * (U ^ 3 * V) ^ (-(1 / 4 : ℝ))
        ≤ |t| * B := mul_le_mul_of_nonneg_left hBge (abs_nonneg t)
      _ ≤ ‖b - 1‖ * B := mul_le_mul_of_nonneg_right hdge (norm_nonneg _)
      _ = ‖zetaExtension K κ b‖ := by rw [hHb_eq, mul_comm]
  have htrans := norm_zetaExtension_sub_le_of_bound223 K hθ hC hboundNorm hD
    hδ0.le hδ1 (t := t) (δ := δ)
  have hnormsub : ‖zetaExtension K κ b‖ -
        ‖zetaExtension K κ (1 + (t : ℂ) * Complex.I)‖
      ≤ ‖zetaExtension K κ b -
          zetaExtension K κ (1 + (t : ℂ) * Complex.I)‖ :=
    norm_sub_norm_le _ _
  linarith [hHbge, htrans, hbig, hnormsub]

/-- **Monotonicity in `Re s` (Phase 223):** `‖ζ_K(s)‖ ≤ ‖ζ_K(Re s)‖` for
`Re s > 1`, by the Dirichlet-series triangle inequality (term norms depend
only on `Re s`, and the real-point terms are nonnegative reals).  This is
the Euler-product bound `‖ζ_K(s)‖ ≤ ζ_K(σ)` of Phase 53 in `LSeries` form. -/
theorem norm_dedekindZeta_le_re223 {s : ℂ} (hs : 1 < s.re) :
    ‖NumberField.dedekindZeta K s‖
      ≤ ‖NumberField.dedekindZeta K ((s.re : ℝ) : ℂ)‖ := by
  have hcpow : ∀ {n : ℕ}, n ≠ 0 →
      (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) = (n : ℂ) ^ (-((s.re : ℝ) : ℂ)) := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hlog : Complex.log ((n : ℕ) : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      rw [show ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) by norm_cast,
        ← Complex.ofReal_log hnR.le]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn : ((n : ℕ) : ℂ) ≠ 0), hlog]
    have hmul : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-((s.re : ℝ) : ℂ))
        = (((Real.log (n : ℝ)) * (-s.re) : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, ← Complex.ofReal_exp]
    congr 1
    exact Real.rpow_def_of_pos hnR _
  have hcast_eq : ∀ n : ℕ,
      (if n = 0 then (0 : ℂ)
        else idealCount K n * (n : ℂ) ^ (-(((s.re : ℝ)) : ℂ)))
      = (((if n = 0 then (0 : ℝ)
          else idealCountReal K n * (n : ℝ) ^ (-s.re)) : ℝ) : ℂ) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [if_neg hn, if_neg hn, idealCount_eq_ofReal, ← hcpow hn,
        ← Complex.ofReal_mul]
  have hnorm_eq : ∀ n : ℕ,
      ‖(if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-s))‖
      = ‖(if n = 0 then (0 : ℂ)
          else idealCount K n * (n : ℂ) ^ (-(((s.re : ℝ)) : ℂ)))‖ := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have e1 : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
        have h := Complex.norm_cpow_eq_rpow_re_of_pos hnR (y := -s)
        simpa using h
      have e2 : ‖(n : ℂ) ^ (-(((s.re : ℝ)) : ℂ))‖ = (n : ℝ) ^ (-s.re) := by
        have h := Complex.norm_cpow_eq_rpow_re_of_pos hnR (y := -(((s.re : ℝ)) : ℂ))
        simp only [Complex.neg_re, Complex.ofReal_re] at h
        simpa using h
      rw [if_neg hn, if_neg hn, norm_mul, norm_mul, e1, e2]
  have hreal_nonneg : ∀ n : ℕ, 0 ≤ (if n = 0 then (0 : ℝ)
      else idealCountReal K n * (n : ℝ) ^ (-s.re)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [if_neg hn]
      refine mul_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      unfold idealCountReal
      positivity
  have hnormσ : ∀ n : ℕ,
      ‖(if n = 0 then (0 : ℂ)
        else idealCount K n * (n : ℂ) ^ (-(((s.re : ℝ)) : ℂ)))‖
      = (if n = 0 then (0 : ℝ)
          else idealCountReal K n * (n : ℝ) ^ (-s.re)) := by
    intro n
    rw [hcast_eq n, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hreal_nonneg n)]
  rw [dedekindZeta_eq_tsum K s, dedekindZeta_eq_tsum K (((s.re : ℝ)) : ℂ)]
  calc ‖∑' n : ℕ, (if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖(if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm (summable_norm_idealCount_term K hs)
    _ = ∑' n : ℕ, (if n = 0 then (0 : ℝ)
          else idealCountReal K n * (n : ℝ) ^ (-s.re)) :=
        tsum_congr fun n => by rw [hnorm_eq n, hnormσ n]
    _ = ‖∑' n : ℕ, (((if n = 0 then (0 : ℝ)
          else idealCountReal K n * (n : ℝ) ^ (-s.re)) : ℝ) : ℂ)‖ := by
        rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (tsum_nonneg hreal_nonneg)]
    _ = ‖∑' n : ℕ, (if n = 0 then (0 : ℂ)
          else idealCount K n * (n : ℂ) ^ (-(((s.re : ℝ)) : ℂ)))‖ := by
        rw [tsum_congr hcast_eq]

/-! ## 6. `M4` specialization -/

/-- `κ_{M4_ℓ} ≤ h·R·(2π)^{2ℓ²}` (Phase 223, from `kappa223_le_explicit223`
and `finrank_M4_le222D`). -/
theorem kappa223_M4_le223 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    kappa223 (M4 ℓ k) ≤ (NumberField.classNumber (M4 ℓ k) : ℝ) *
      Units.regulator (M4 ℓ k) * (2 * Real.pi) ^ (2 * ℓ ^ 2) := by
  refine (kappa223_le_explicit223 (M4 ℓ k)).trans ?_
  calc (NumberField.classNumber (M4 ℓ k) : ℝ) * Units.regulator (M4 ℓ k) *
          (2 * Real.pi) ^ (Module.finrank ℚ (M4 ℓ k))
      = (2 * Real.pi) ^ (Module.finrank ℚ (M4 ℓ k)) *
          ((NumberField.classNumber (M4 ℓ k) : ℝ) * Units.regulator (M4 ℓ k)) := by ring
    _ ≤ (2 * Real.pi) ^ (2 * ℓ ^ 2) *
          ((NumberField.classNumber (M4 ℓ k) : ℝ) * Units.regulator (M4 ℓ k)) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith [Real.pi_gt_three])
            (finrank_M4_le222D hℓ h3 (k := k)))
          (mul_nonneg (Nat.cast_nonneg _) (Units.regulator_pos _).le)
    _ = (NumberField.classNumber (M4 ℓ k) : ℝ) * Units.regulator (M4 ℓ k) *
          (2 * Real.pi) ^ (2 * ℓ ^ 2) := by ring

/-- Minkowski bound for `M4_ℓ` in terms of `ℓ` (Phase 223):
`4^{d}√|discr| ≤ 4^{2ℓ²} · (16ℓ²)^{2ℓ²}` from
`natAbs_discr_M4_dvd222D` (Phase 222). -/
theorem minkowski_M4_le223 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    (4 : ℝ) ^ (Module.finrank ℚ (M4 ℓ k)) *
        Real.sqrt |(NumberField.discr (M4 ℓ k) : ℝ)|
      ≤ (4 : ℝ) ^ (2 * ℓ ^ 2) * ((16 * (ℓ : ℝ) ^ 2) ^ (2 * ℓ ^ 2)) := by
  have hle_nat : (NumberField.discr (M4 ℓ k)).natAbs ≤ (16 * ℓ ^ 2) ^ (2 * ℓ ^ 2) := by
    refine le_trans (Nat.le_of_dvd (by positivity)
      (natAbs_discr_M4_dvd222D hℓ h3 hk)) ?_
    refine pow_le_pow_right₀ (by
      have hpos : 0 < 16 * ℓ ^ 2 := by positivity
      omega) ?_
    have h1 : (ℓ - 1) * (2 * ℓ) ≤ ℓ * (2 * ℓ) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : ℓ * (2 * ℓ) = 2 * ℓ ^ 2 := by ring
    omega
  have hle_real : |(NumberField.discr (M4 ℓ k) : ℝ)|
      ≤ ((16 * ℓ ^ 2) ^ (2 * ℓ ^ 2) : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hle_nat
  have hsqrtle : Real.sqrt |(NumberField.discr (M4 ℓ k) : ℝ)|
      ≤ (16 * (ℓ : ℝ) ^ 2) ^ (2 * ℓ ^ 2) := by
    have hcast : (((16 * ℓ ^ 2) ^ (2 * ℓ ^ 2) : ℕ) : ℝ)
        = (16 * (ℓ : ℝ) ^ 2) ^ (2 * ℓ ^ 2) := by push_cast; ring
    rw [hcast] at hle_real
    refine le_trans (Real.sqrt_le_sqrt hle_real) ?_
    have hY1 : (1 : ℝ) ≤ (16 * (ℓ : ℝ) ^ 2) ^ (2 * ℓ ^ 2) := by
      apply one_le_pow₀
      have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
      nlinarith
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc (16 * (ℓ : ℝ) ^ 2) ^ (2 * ℓ ^ 2)
        = (16 * (ℓ : ℝ) ^ 2) ^ (2 * ℓ ^ 2) * 1 := (mul_one _).symm
      _ ≤ (16 * (ℓ : ℝ) ^ 2) ^ (2 * ℓ ^ 2) * (16 * (ℓ : ℝ) ^ 2) ^ (2 * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left hY1 (by positivity)
      _ = ((16 * (ℓ : ℝ) ^ 2) ^ (2 * ℓ ^ 2)) ^ 2 := by ring
  exact mul_le_mul
    (pow_le_pow_right₀ (by norm_num) (finrank_M4_le222D hℓ h3 (k := k)))
    hsqrtle (Real.sqrt_nonneg _) (pow_nonneg (by norm_num) _)

/-- **Lower bound for `M4_ℓ` under polynomial `κ, C` bounds (Phase 223,
conditional):** *assuming* `kappa223 (M4 ℓ k), C223 (M4 ℓ k) ≤ ℓ^P`, for
`3 ≤ |t|` and `504·ℓ^{2P+6} ≤ |t|+3`,
`‖H_{M4_ℓ}(1+it)‖ ≥ (24ℓ^{P+2})⁻¹ (|t|+3)^{-6}`.
The constants `lowerA223 ≤ 6ℓ^{P+2}`, `lowerK223 ≤ 21ℓ^{P+4}` use
`d_{M4_ℓ} ≤ 2ℓ²` (Phase 222).  The hypothesis `κ ≤ ℓ^P` itself is *not*
proved here and is doubtful by the residue formula (header §1). -/
theorem zetaExtension_M4_norm_ge223 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    (k : ℤ) {P : ℕ}
    (hκP : kappa223 (M4 ℓ k) ≤ (ℓ : ℝ) ^ P)
    (hCP : C223 (M4 ℓ k) ≤ (ℓ : ℝ) ^ P)
    {t : ℝ} (ht : 3 ≤ |t|) (hT : 504 * (ℓ : ℝ) ^ (2 * P + 6) ≤ |t| + 3) :
    ((24 * (ℓ : ℝ) ^ (P + 2))⁻¹) * (((|t| + 3) ^ 6)⁻¹)
      ≤ ‖zetaExtension (M4 ℓ k) (kappa223 (M4 ℓ k)) (1 + (t : ℂ) * Complex.I)‖ := by
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have hdposR : (0 : ℝ) < (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hdle : (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤ 2 * (ℓ : ℝ) ^ 2 := by
    have h := finrank_M4_le222D hℓ h3 (k := k)
    have h' : (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤ ((2 * ℓ ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hθ1 : (1 : ℝ) - (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹)
      = (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹ := by ring
  have hCnn : 0 ≤ C223 (M4 ℓ k) := C223_nonneg223 _
  have hκpos : 0 < kappa223 (M4 ℓ k) := kappa223_pos223 _
  have hθlt : (1 : ℝ) - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹ < 1 := by
    have := inv_pos.mpr hdposR
    linarith
  have hCle : C223 (M4 ℓ k) * (Module.finrank ℚ (M4 ℓ k) : ℝ)
      ≤ 2 * (ℓ : ℝ) ^ (P + 2) := by
    calc C223 (M4 ℓ k) * (Module.finrank ℚ (M4 ℓ k) : ℝ)
        ≤ (ℓ : ℝ) ^ P * (2 * (ℓ : ℝ) ^ 2) :=
          mul_le_mul hCP hdle hdposR.le (pow_nonneg (by linarith) _)
      _ = 2 * (ℓ : ℝ) ^ (P + 2) := by
          rw [pow_add (ℓ : ℝ) P 2]
          ring
  have hAle : lowerA223 (kappa223 (M4 ℓ k)) (C223 (M4 ℓ k))
        (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹)
      ≤ 6 * (ℓ : ℝ) ^ (P + 2) := by
    have hpowle : (ℓ : ℝ) ^ P ≤ (ℓ : ℝ) ^ (P + 2) :=
      pow_le_pow_right₀ hℓ1 (by omega)
    unfold lowerA223
    rw [hθ1, div_inv_eq_mul]
    linarith [hκP, hCle, hpowle]
  have hKle : lowerK223 (kappa223 (M4 ℓ k)) (C223 (M4 ℓ k))
        (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹)
      ≤ 21 * (ℓ : ℝ) ^ (P + 4) := by
    have hpowle1 : (ℓ : ℝ) ^ P ≤ (ℓ : ℝ) ^ (P + 4) :=
      pow_le_pow_right₀ hℓ1 (by omega)
    have hpowle2 : (ℓ : ℝ) ^ (P + 2) ≤ (ℓ : ℝ) ^ (P + 4) :=
      pow_le_pow_right₀ hℓ1 (by omega)
    have hCd2 : C223 (M4 ℓ k) * (Module.finrank ℚ (M4 ℓ k) : ℝ) ^ 2
        ≤ 4 * (ℓ : ℝ) ^ (P + 4) := by
      have hd2le : (Module.finrank ℚ (M4 ℓ k) : ℝ) ^ 2 ≤ (2 * (ℓ : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ hdposR.le hdle 2
      calc C223 (M4 ℓ k) * (Module.finrank ℚ (M4 ℓ k) : ℝ) ^ 2
          ≤ (ℓ : ℝ) ^ P * (2 * (ℓ : ℝ) ^ 2) ^ 2 :=
            mul_le_mul hCP hd2le (by positivity) (pow_nonneg (by linarith) _)
        _ = 4 * (ℓ : ℝ) ^ (P + 4) := by
            rw [pow_add (ℓ : ℝ) P 4]
            ring
    have hEeq : C223 (M4 ℓ k) /
          (1 - (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹))
        = C223 (M4 ℓ k) * (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
      rw [hθ1, div_inv_eq_mul]
    have hE2eq : 4 * C223 (M4 ℓ k) /
          (1 - (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹)) ^ 2
        = 4 * (C223 (M4 ℓ k) * (Module.finrank ℚ (M4 ℓ k) : ℝ) ^ 2) := by
      rw [hθ1, inv_pow, div_inv_eq_mul]
      ring
    unfold lowerK223
    rw [hEeq, hE2eq]
    linarith [hκP, hCle, hCd2, hpowle1, hpowle2]
  have hApos : 0 < lowerA223 (kappa223 (M4 ℓ k)) (C223 (M4 ℓ k))
      (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹) :=
    lowerA223_pos223 hθlt hκpos hCnn
  have hKnn : 0 ≤ lowerK223 (kappa223 (M4 ℓ k)) (C223 (M4 ℓ k))
      (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹) :=
    lowerK223_nonneg223 hθlt hκpos.le hCnn
  have hTcheck : 4 * lowerA223 (kappa223 (M4 ℓ k)) (C223 (M4 ℓ k))
        (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹) *
      lowerK223 (kappa223 (M4 ℓ k)) (C223 (M4 ℓ k))
        (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹) ≤ |t| + 3 := by
    refine le_trans ?_ hT
    calc 4 * lowerA223 (kappa223 (M4 ℓ k)) (C223 (M4 ℓ k))
            (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹) *
          lowerK223 (kappa223 (M4 ℓ k)) (C223 (M4 ℓ k))
            (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹)
        ≤ 4 * (6 * (ℓ : ℝ) ^ (P + 2)) * (21 * (ℓ : ℝ) ^ (P + 4)) := by
          have hnn1 : (0 : ℝ) ≤ 4 * lowerA223 (kappa223 (M4 ℓ k)) (C223 (M4 ℓ k))
              (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹) := by linarith [hApos.le]
          have hmul := mul_le_mul_of_nonneg_left hKle hnn1
          have hmul2 := mul_le_mul_of_nonneg_right hAle hKnn
          nlinarith [hmul, hmul2, hApos.le, hKnn, hAle, hKle,
            pow_nonneg (show (0 : ℝ) ≤ (ℓ : ℝ) by linarith) (P + 2),
            pow_nonneg (show (0 : ℝ) ≤ (ℓ : ℝ) by linarith) (P + 4)]
      _ = 504 * (ℓ : ℝ) ^ (2 * P + 6) := by
          rw [show 2 * P + 6 = (P + 2) + (P + 4) by ring, pow_add]
          ring
  have hmain := zetaExtension_one_add_it_norm_ge223 (M4 ℓ k) hθlt hκpos hCnn
    (fun x hx => counting223 (M4 ℓ k) hx) ht hTcheck
  refine le_trans ?_ hmain
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine inv_anti₀ (by linarith [hApos] : (0 : ℝ) <
    4 * lowerA223 (kappa223 (M4 ℓ k)) (C223 (M4 ℓ k))
      (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹)) ?_
  linarith [hAle]

end

end ProofGen.Erdos479
