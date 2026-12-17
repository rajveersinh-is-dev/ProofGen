module

public import ProofGen.Erdos479.Phase257Orbit3DOF
public import ProofGen.Erdos479.Phase250Kummer2DR3
public import ProofGen.Erdos479.Phase250Orbit1D

/-!
# Erdős Problem 479: Phase 260 — base-2 covariance, variance bound and 1-D orbit identity

Formalises part of `research/wave16/WALL_base2_R2.md` Item B (the Fourier-block
interface) in the Kummer table of the base-2 tower `K2MN ℓ ℓ k`.

## Main results

* `interactionResTwo_eq_covariance260`: the interaction residual is the
  empirical covariance of the two power-residue indicators,
  `ℓ² · res = ∑_{p ∈ AP} ε_ℓ(2)(p) · ε_ℓ(k)(p)`, where
  `ε_ℓ(a)(p) = ℓ · 1[a^((p−1)/ℓ) = 1] − 1` is `kummerIndicatorTwo`
  (the brief's `kummerCharSign`);
* `sq_interactionResTwo_le260`: the exact Cauchy–Schwarz variance bound
  `res² ≤ (ℓ(ℓ−2)L_{ℓ,1} + N) · (ℓ(ℓ−2)L_{1,ℓ} + N) / ℓ⁴`;
* `abs_interactionResTwo_le260`: the per-level bound `|res| ≤ (ℓ−1)N/ℓ²`,
  **conditional** on the two marginal bounds `L_{ℓ,1}, L_{1,ℓ} ≤ N/ℓ`
  (see the correction below);
* `abs_interactionResTwo_le_sq260`: the unconditional consequence of the
  variance bound, `|res| ≤ (ℓ−1)²N/ℓ²`;
* `orbitWeighted1D_eq_axis260`: the 1-D orbit aggregate is
  `ℓ/(ℓ−1) · u²`, i.e. exactly `ℓ/(ℓ−1)` times the square of the left axis
  deviation `u = L_{ℓ,1} − N/ℓ`.

## Correction of the memo's per-level bound (`[NO-GO]`)

`WALL_base2_R2.md` §4.4 derives `|res| ≤ (ℓ−1)N/ℓ²` from Cauchy–Schwarz and
`L ≤ N`, but `∑ ε² = ℓ(ℓ−2)L + N ≤ N(ℓ−1)²` only yields `|res| ≤ N(ℓ−1)²/ℓ²`;
the claimed bound would additionally need `L ≤ N/ℓ` per level, which is not a
theorem (the splitting density is `1/ℓ` only on average).  The claimed
inequality is in fact **false**: at `ℓ = 5`, `k = 2`, `X = 20000` one has
`N = 563` and `L_{5,1} = L_{1,5} = L_{5,5} = 114`, hence
`res = 114·3/5 + 563/25 = 2273/25 = 90.92 > 90.08 = 4·563/25 = (ℓ−1)N/ℓ²`.
Both the conditional sharp form (with the missing hypothesis named) and the
unconditional corrected form are proved below.

## Not formalised here (documented gaps)

The two block-energy (Parseval) identities of the memo §4.3,
`∑_{j≠0} ‖S_{j,0}‖² = ℓ ∑_v (M_v − N/ℓ)²` and the interaction analogue, are
not proved in this file.

Erdős 479 remains **OPEN**: nothing here claims an infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The power-residue indicator `ε_ℓ(a)(p)` -/

/-- **Power-residue indicator at base 2** (the memo's `kummerIndicatorTwo`,
the brief's `kummerCharSign`):
`ε_ℓ(a)(p) = ℓ · 1[a is an ℓ-th power residue mod p] − 1`, using the chosen
Kummer character value `powResidueValTwo p ℓ a`, which equals `1` exactly at
the primes where `a ^ ((p−1)/ℓ) = 1`. -/
noncomputable def kummerIndicatorTwo (p ℓ : ℕ) (a : ℤ) : ℝ :=
  if powResidueValTwo p ℓ a = 1 then (ℓ : ℝ) - 1 else -1

/-- The indicator as `ℓ · 1 − 1`. -/
theorem kummerIndicatorTwo_eq (p ℓ : ℕ) (a : ℤ) :
    kummerIndicatorTwo p ℓ a =
      (ℓ : ℝ) * (if powResidueValTwo p ℓ a = 1 then 1 else 0) - 1 := by
  unfold kummerIndicatorTwo
  by_cases h : powResidueValTwo p ℓ a = 1 <;> simp [h]

/-- The square of the indicator: `ε² = ℓ(ℓ−2)·1 + 1` (since
`ε ∈ {ℓ−1, −1}`). -/
theorem kummerIndicatorTwo_sq (p ℓ : ℕ) (a : ℤ) :
    kummerIndicatorTwo p ℓ a ^ 2 =
      (ℓ : ℝ) * ((ℓ : ℝ) - 2) * (if powResidueValTwo p ℓ a = 1 then 1 else 0) + 1 := by
  rw [kummerIndicatorTwo_eq]
  by_cases h : powResidueValTwo p ℓ a = 1
  · rw [ite_eq_left h]
    ring
  · rw [ite_eq_right h]
    ring

/-! ## 2. The covariance identity

`ℓ² · res = ∑_{p ∈ AP} ε_ℓ(2)(p) · ε_ℓ(k)(p)`:
expanding `(ℓ1₁ − 1)(ℓ1₂ − 1) = ℓ²1₁1₂ − ℓ1₁ − ℓ1₂ + 1` and folding the four
counts into `L_{ℓ,ℓ}`, `L_{ℓ,1}`, `L_{1,ℓ}`, `N`. -/

/-- **Covariance identity** (`WALL_base2_R2.md` §4.1): `ℓ²` times the
interaction residual is the sum over the AP finset of the products of the two
power-residue indicators. -/
theorem interactionResTwo_eq_covariance260 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} :
    (ℓ : ℝ) ^ 2 * interactionResTwo k X ℓ =
      ∑ p ∈ apFinsetTwo X ℓ k, kummerIndicatorTwo p ℓ 2 * kummerIndicatorTwo p ℓ k := by
  have hkey : ∀ p ∈ apFinsetTwo X ℓ k,
      kummerIndicatorTwo p ℓ 2 * kummerIndicatorTwo p ℓ k =
        (ℓ : ℝ) ^ 2 *
            (if powResidueValTwo p ℓ 2 = 1 ∧ powResidueValTwo p ℓ k = 1 then 1 else 0)
          - (ℓ : ℝ) * (if powResidueValTwo p ℓ 2 = 1 then 1 else 0)
          - (ℓ : ℝ) * (if powResidueValTwo p ℓ k = 1 then 1 else 0) + 1 := by
    intro p _
    rw [kummerIndicatorTwo_eq, kummerIndicatorTwo_eq]
    by_cases h1 : powResidueValTwo p ℓ 2 = 1 <;>
      by_cases h2 : powResidueValTwo p ℓ k = 1 <;>
      simp [h1, h2] <;> ring
  have h11 : ((apFinsetTwo X ℓ k).filter
        (fun p => powResidueValTwo p ℓ 2 = 1 ∧ powResidueValTwo p ℓ k = 1)).card =
      levelCountTwo k X ℓ ℓ := by
    have h := levelCountTwo_eq_residueCount2D_one_one admissibleTwo_powResidueValTwo hℓp h3
      (X := X) (k := k)
    have hfilter : (apFinsetTwo X ℓ k).filter
          (fun p => powResidueValTwo p ℓ 2 = 1 ∧ powResidueValTwo p ℓ k = 1) =
        (apFinsetTwo X ℓ k).filter
          (fun p => (powResidueValTwo p ℓ 2, powResidueValTwo p ℓ k) = (1, 1)) := by
      apply Finset.filter_congr
      intro p _
      rw [Prod.mk.injEq]
    rw [hfilter]
    unfold residueCount2D at h
    exact_mod_cast h.symm
  have h10 : ((apFinsetTwo X ℓ k).filter (fun p => powResidueValTwo p ℓ 2 = 1)).card =
      levelCountTwo k X ℓ 1 :=
    (levelCountTwo_axis_left_eq_card_filter hℓp h3 (X := X) (k := k)).symm
  have h01 : ((apFinsetTwo X ℓ k).filter (fun p => powResidueValTwo p ℓ k = 1)).card =
      levelCountTwo k X 1 ℓ :=
    (levelCountTwo_axis_right_eq_card_filter hℓp h3 (X := X) (k := k)).symm
  rw [Finset.sum_congr rfl hkey, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one, h11, h10, h01]
  unfold interactionResTwo
  have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓp.pos.ne'
  field_simp

/-! ## 3. Variance bound and absolute bounds -/

/-- The `2`-coordinate variance sum: `∑ ε_ℓ(2)² = ℓ(ℓ−2)L_{ℓ,1} + N`. -/
theorem sum_sq_kummerIndicatorTwo_two {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    (∑ p ∈ apFinsetTwo X ℓ k, kummerIndicatorTwo p ℓ 2 ^ 2) =
      (ℓ : ℝ) * ((ℓ : ℝ) - 2) * (levelCountTwo k X ℓ 1 : ℝ) +
        ((apFinsetTwo X ℓ k).card : ℝ) := by
  rw [Finset.sum_congr rfl (fun p _ => kummerIndicatorTwo_sq p ℓ 2)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    levelCountTwo_axis_left_eq_card_filter hℓp h3]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The `k`-coordinate variance sum: `∑ ε_ℓ(k)² = ℓ(ℓ−2)L_{1,ℓ} + N`. -/
theorem sum_sq_kummerIndicatorTwo_k {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    (∑ p ∈ apFinsetTwo X ℓ k, kummerIndicatorTwo p ℓ k ^ 2) =
      (ℓ : ℝ) * ((ℓ : ℝ) - 2) * (levelCountTwo k X 1 ℓ : ℝ) +
        ((apFinsetTwo X ℓ k).card : ℝ) := by
  rw [Finset.sum_congr rfl (fun p _ => kummerIndicatorTwo_sq p ℓ k)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    levelCountTwo_axis_right_eq_card_filter hℓp h3]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Exact variance bound** (Cauchy–Schwarz on the covariance form, with the
exact variance sums): `res² ≤ (ℓ(ℓ−2)L_{ℓ,1} + N)(ℓ(ℓ−2)L_{1,ℓ} + N)/ℓ⁴`. -/
theorem sq_interactionResTwo_le260 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    interactionResTwo k X ℓ ^ 2 ≤
      (((ℓ : ℝ) * ((ℓ : ℝ) - 2) * (levelCountTwo k X ℓ 1 : ℝ) +
            ((apFinsetTwo X ℓ k).card : ℝ)) *
          ((ℓ : ℝ) * ((ℓ : ℝ) - 2) * (levelCountTwo k X 1 ℓ : ℝ) +
            ((apFinsetTwo X ℓ k).card : ℝ))) /
        (ℓ : ℝ) ^ 4 := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
  have hℓR : (ℓ : ℝ) ≠ 0 := hℓ0.ne'
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (apFinsetTwo X ℓ k)
    (fun p => kummerIndicatorTwo p ℓ 2) (fun p => kummerIndicatorTwo p ℓ k)
  have hS := interactionResTwo_eq_covariance260 hℓp h3 (X := X) (k := k)
  rw [← hS] at hcs
  have hsq : ((ℓ : ℝ) ^ 2 * interactionResTwo k X ℓ) ^ 2 =
      (ℓ : ℝ) ^ 4 * interactionResTwo k X ℓ ^ 2 := by ring
  rw [hsq] at hcs
  have hle : interactionResTwo k X ℓ ^ 2 ≤
      (1 / (ℓ : ℝ) ^ 4) *
        ((∑ p ∈ apFinsetTwo X ℓ k, kummerIndicatorTwo p ℓ 2 ^ 2) *
          ∑ p ∈ apFinsetTwo X ℓ k, kummerIndicatorTwo p ℓ k ^ 2) := by
    calc interactionResTwo k X ℓ ^ 2
        = (1 / (ℓ : ℝ) ^ 4) *
            ((ℓ : ℝ) ^ 4 * interactionResTwo k X ℓ ^ 2) := by
          field_simp
      _ ≤ (1 / (ℓ : ℝ) ^ 4) *
            ((∑ p ∈ apFinsetTwo X ℓ k, kummerIndicatorTwo p ℓ 2 ^ 2) *
              ∑ p ∈ apFinsetTwo X ℓ k, kummerIndicatorTwo p ℓ k ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
  rw [sum_sq_kummerIndicatorTwo_two hℓp h3,
    sum_sq_kummerIndicatorTwo_k hℓp h3] at hle
  refine le_trans hle (le_of_eq ?_)
  field_simp

/-- **Per-level bound, sharp form** (`WALL_base2_R2.md` §4.4):
`|res| ≤ (ℓ−1)N/ℓ²`, conditional on the two marginal bounds
`L_{ℓ,1} ≤ N/ℓ` and `L_{1,ℓ} ≤ N/ℓ`.  The memo states this unconditionally,
but its proof needs exactly these two bounds (see the file header for the
counterexample to the unconditional form). -/
theorem abs_interactionResTwo_le260 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (h1 : (levelCountTwo k X ℓ 1 : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ))
    (h2 : (levelCountTwo k X 1 ℓ : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) :
    |interactionResTwo k X ℓ| ≤
      ((ℓ : ℝ) - 1) * ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
  have h3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  have hN : (0 : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) := by positivity
  have hA : (ℓ : ℝ) * ((ℓ : ℝ) - 2) * (levelCountTwo k X ℓ 1 : ℝ) +
        ((apFinsetTwo X ℓ k).card : ℝ) ≤
      ((ℓ : ℝ) - 1) * ((apFinsetTwo X ℓ k).card : ℝ) := by
    have hpos : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1 hpos
    have hcalc : (ℓ : ℝ) * ((ℓ : ℝ) - 2) *
          (((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) =
        ((ℓ : ℝ) - 2) * ((apFinsetTwo X ℓ k).card : ℝ) := by
      field_simp
    rw [hcalc] at hmul
    linarith
  have hB : (ℓ : ℝ) * ((ℓ : ℝ) - 2) * (levelCountTwo k X 1 ℓ : ℝ) +
        ((apFinsetTwo X ℓ k).card : ℝ) ≤
      ((ℓ : ℝ) - 1) * ((apFinsetTwo X ℓ k).card : ℝ) := by
    have hpos : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h2 hpos
    have hcalc : (ℓ : ℝ) * ((ℓ : ℝ) - 2) *
          (((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) =
        ((ℓ : ℝ) - 2) * ((apFinsetTwo X ℓ k).card : ℝ) := by
      field_simp
    rw [hcalc] at hmul
    linarith
  have hA0 : (0 : ℝ) ≤ ((ℓ : ℝ) - 1) * ((apFinsetTwo X ℓ k).card : ℝ) :=
    mul_nonneg (by linarith) hN
  have hB0 : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) * (levelCountTwo k X 1 ℓ : ℝ) +
      ((apFinsetTwo X ℓ k).card : ℝ) := by
    have h1' : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) := by nlinarith
    have h2' : (0 : ℝ) ≤ (levelCountTwo k X 1 ℓ : ℝ) := by positivity
    nlinarith [mul_nonneg h1' h2', hN]
  apply abs_le_of_sq_le_sq _ (by
    have h : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by linarith
    positivity)
  refine le_trans (sq_interactionResTwo_le260 hℓp h3) ?_
  have hAB := mul_le_mul hA hB hB0 hA0
  refine le_trans (div_le_div_of_nonneg_right hAB (by positivity)) (le_of_eq ?_)
  field_simp

/-- **Per-level bound, unconditional corrected form**: `|res| ≤ (ℓ−1)²N/ℓ²`.
This is what Cauchy–Schwarz plus `L ≤ N` actually proves; it is a factor
`ℓ−1` weaker than the memo's claimed `(ℓ−1)N/ℓ²` (which is false). -/
theorem abs_interactionResTwo_le_sq260 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    |interactionResTwo k X ℓ| ≤
      ((ℓ : ℝ) - 1) ^ 2 * ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
  have h3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  have hN : (0 : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) := by positivity
  have hL1N : (levelCountTwo k X ℓ 1 : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) := by
    rw [levelCountTwo_axis_left_eq_card_filter hℓp h3]
    exact_mod_cast Finset.card_filter_le _ _
  have hL2N : (levelCountTwo k X 1 ℓ : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) := by
    rw [levelCountTwo_axis_right_eq_card_filter hℓp h3]
    exact_mod_cast Finset.card_filter_le _ _
  have hA : (ℓ : ℝ) * ((ℓ : ℝ) - 2) * (levelCountTwo k X ℓ 1 : ℝ) +
        ((apFinsetTwo X ℓ k).card : ℝ) ≤
      ((ℓ : ℝ) - 1) ^ 2 * ((apFinsetTwo X ℓ k).card : ℝ) := by
    have hpos : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hL1N hpos
    nlinarith [hmul]
  have hB : (ℓ : ℝ) * ((ℓ : ℝ) - 2) * (levelCountTwo k X 1 ℓ : ℝ) +
        ((apFinsetTwo X ℓ k).card : ℝ) ≤
      ((ℓ : ℝ) - 1) ^ 2 * ((apFinsetTwo X ℓ k).card : ℝ) := by
    have hpos : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hL2N hpos
    nlinarith [hmul]
  have hA0 : (0 : ℝ) ≤ ((ℓ : ℝ) - 1) ^ 2 * ((apFinsetTwo X ℓ k).card : ℝ) := by
    have h : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by linarith
    positivity
  have hB0 : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) * (levelCountTwo k X 1 ℓ : ℝ) +
      ((apFinsetTwo X ℓ k).card : ℝ) := by
    have h1' : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) := by nlinarith
    have h2' : (0 : ℝ) ≤ (levelCountTwo k X 1 ℓ : ℝ) := by positivity
    nlinarith [mul_nonneg h1' h2', hN]
  apply abs_le_of_sq_le_sq _ (by
    have h : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by linarith
    positivity)
  refine le_trans (sq_interactionResTwo_le260 hℓp h3) ?_
  have hAB := mul_le_mul hA hB hB0 hA0
  refine le_trans (div_le_div_of_nonneg_right hAB (by positivity)) (le_of_eq ?_)
  field_simp

/-! ## 4. The 1-D orbit aggregate at a prime level

At a prime level `ℓ` the divisors are `{1, ℓ}`, the two orbit deviations sum
to zero (`O_ℓ − (ℓ−1)N/ℓ = −(O₁ − N/ℓ)`), and hence
`orbitWeighted1D = u² + u²/(ℓ−1) = ℓ/(ℓ−1)·u²` with `u = L_{ℓ,1} − N/ℓ` the
left axis deviation. -/

/-- On the AP finset, `powResidueValTwo p ℓ 2` is an `ℓ`-th root of unity
(the public re-derivation of the private Phase 255 helper, needed for the
1-D orbit decomposition). -/
theorem powResidueValTwo_two_pow_eq_one_of_mem_ap260 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} {p : ℕ} (hp : p ∈ apFinsetTwo X ℓ k) :
    powResidueValTwo p ℓ 2 ^ ℓ = 1 := by
  obtain ⟨hp3, -, hpp, -, hdvd⟩ := mem_apFinsetTwo.mp hp
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    simpa using h
  exact (powResidueValTwo_spec p ℓ 2 hℓp.pos hpp hdvd h2ne).1

/-- **The 1-D orbit aggregate is `ℓ/(ℓ−1)` times the squared axis deviation**
(`WALL_base2_R2.md` §4.3): `orbitWeighted1D = ℓ/(ℓ−1) · (L_{ℓ,1} − N/ℓ)²`. -/
theorem orbitWeighted1D_eq_axis260 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    orbitWeighted1D powResidueValTwo X ℓ k =
      ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) * axisDevTwoLeft k X ℓ ^ 2 := by
  have hℓ0 : 0 < ℓ := hℓp.pos
  have hpair : (1 : ℕ) ≠ ℓ := by omega
  have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ0.ne'
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
    linarith
  have hz : ∀ p ∈ apFinsetTwo X ℓ k, powResidueValTwo p ℓ 2 ^ ℓ = 1 :=
    fun p hp => powResidueValTwo_two_pow_eq_one_of_mem_ap260 hℓp hp
  have hO1 : orbitCount1D powResidueValTwo X ℓ k 1 = (levelCountTwo k X ℓ 1 : ℝ) := by
    rw [orbitCount1D_one hℓ0]
    unfold residueCount1D
    rw [← levelCountTwo_axis_left_eq_card_filter hℓp h3]
  have hOsum : orbitCount1D powResidueValTwo X ℓ k 1 +
      orbitCount1D powResidueValTwo X ℓ k ℓ = ((apFinsetTwo X ℓ k).card : ℝ) := by
    have h := sum_orbitCount1D hℓ0 hz
    rwa [hℓp.divisors, Finset.sum_pair hpair] at h
  have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  unfold orbitWeighted1D
  rw [hℓp.divisors, Finset.sum_pair hpair, Nat.totient_one, Nat.totient_prime hℓp, hcast]
  rw [hO1]
  have hu : orbitCount1D powResidueValTwo X ℓ k ℓ -
        ((ℓ : ℝ) - 1) * ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) =
      - ((levelCountTwo k X ℓ 1 : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) := by
    have h := hOsum
    rw [hO1] at h
    have hOℓ : orbitCount1D powResidueValTwo X ℓ k ℓ =
        ((apFinsetTwo X ℓ k).card : ℝ) - (levelCountTwo k X ℓ 1 : ℝ) := by linarith
    rw [hOℓ]
    field_simp
    ring
  rw [hu]
  unfold axisDevTwoLeft
  field_simp
  ring

end ProofGen.Erdos479
