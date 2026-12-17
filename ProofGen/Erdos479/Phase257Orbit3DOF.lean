module

public import ProofGen.Erdos479.Phase255FullKummerTwo

/-!
# Erdős Problem 479: Phase 257 — exact 3-DOF decomposition of the base-2 orbit statistic

Implementation of `research/wave15/WALL_base2.md` §3 Item 1 (Move 1): at a
prime level `ℓ` the weighted 2-D orbit statistic `orbitWeighted2D` is an exact
sum of three nonnegative pieces built from the two axis marginals and one
scalar interaction residual,

`OW = (u² + v²)/(ℓ−1) + (ℓ/(ℓ−1))² · res²`,

with `u = levelCountTwo k X ℓ 1 − N/ℓ`, `v = levelCountTwo k X 1 ℓ − N/ℓ` and
`res = levelCountTwo k X ℓ ℓ − levelCountTwo k X ℓ 1/ℓ − levelCountTwo k X 1 ℓ/ℓ
+ N/ℓ²` (where `N = #(apFinsetTwo X ℓ k)`).

This is pure algebra over the in-tree definitions (`Phase249KummerTwo.lean`,
`Phase255FullKummerTwo.lean`): the double sum over `ℓ.divisors × ℓ.divisors`
has exactly four terms (`φ(1) = 1`, `φ(ℓ) = ℓ−1`), the four orbit counts sum to
`N`, and the resulting identity is a rational-function identity closed by
`field_simp; ring`.

Immediate consequences formalised here:

* `axisMarginal_le_257` (joint marginal): `u² + v² ≤ (ℓ−1)·OW`, sharpening the
  in-tree per-axis bounds `sq_axisDev2D_{left,right}_le_ell_mul_orbitWeighted2D`
  (`Phase255FullKummerTwo.lean:463,:531`) from `ℓ` to `ℓ−1` and adding the
  joint form;
* `sq_axisDevTwoLeft_le_pred_257`, `sq_axisDevTwoRight_le_pred_257`: the
  individual marginals with the same improved constant;
* `sq_interactionResTwo_le_257`: `(ℓ/(ℓ−1))²·res² ≤ OW`.

The analytic content of the wall is **not** proved here: bounds for
`∑_ℓ ℓ⁻¹|res_ℓ|`, `∑_ℓ |u_ℓ|`, … are the open first-moment inputs described in
the memo (§4, proposed `InteractionRemainderTwo` / `AxisRemainderTwo` /
`APLevelDevTwo`).  Erdős 479 remains **OPEN**; nothing here claims infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The three degrees of freedom -/

/-- Left axis marginal deviation at a prime level: `u = levelCountTwo k X ℓ 1 − N/ℓ`. -/
noncomputable def axisDevTwoLeft (k : ℤ) (X ℓ : ℕ) : ℝ :=
  (levelCountTwo k X ℓ 1 : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)

/-- Right axis marginal deviation at a prime level: `v = levelCountTwo k X 1 ℓ − N/ℓ`. -/
noncomputable def axisDevTwoRight (k : ℤ) (X ℓ : ℕ) : ℝ :=
  (levelCountTwo k X 1 ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)

/-- **Interaction residual** at a prime level: the `(1,1)`-cell of the ANOVA
interaction table of the joint `(2,k)` power-residue distribution,
`res = L_{ℓ,ℓ} − L_{ℓ,1}/ℓ − L_{1,ℓ}/ℓ + N/ℓ²`.

Equivalently (memo §5.1(a), not formalised here) it is the empirical covariance
`ℓ⁻² ∑_{p∈AP} ε_ℓ(2)·ε_ℓ(k)` of the two power-residue indicators
`ε_ℓ(t) = ℓ·1[t split] − 1`. -/
noncomputable def interactionResTwo (k : ℤ) (X ℓ : ℕ) : ℝ :=
  (levelCountTwo k X ℓ ℓ : ℝ) - (levelCountTwo k X ℓ 1 : ℝ) / (ℓ : ℝ) -
    (levelCountTwo k X 1 ℓ : ℝ) / (ℓ : ℝ) + ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2

/-! ## 2. The four orbit counts sum to the AP count -/

/-- The four order-class orbit counts `O_{d₁,d₂}` (`d₁, d₂ ∈ {1, ℓ}`) sum to
`N = #AP`: the order-pair fibres partition `μ_ℓ × μ_ℓ` and the class counts sum
to the AP count (`sum_residueCount2D`). -/
private theorem sum_orbitCount2D_eq_card {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} :
    (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ ℓ.divisors,
        orbitCount2D powResidueValTwo powResidueValTwo X ℓ k d₁ d₂) =
      ((apFinsetTwo X ℓ k).card : ℝ) := by
  have hm : ℓ ≠ 0 := hℓp.pos.ne'
  have hz : ∀ p ∈ apFinsetTwo X ℓ k,
      powResidueValTwo p ℓ 2 ^ ℓ = 1 ∧ powResidueValTwo p ℓ k ^ ℓ = 1 := by
    intro p hp
    obtain ⟨hp3, -, hpp, hp2k, hdvd⟩ := mem_apFinsetTwo.mp hp
    have : Fact p.Prime := ⟨hpp⟩
    have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
      have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd2
        have := Nat.le_of_dvd (by norm_num) hd2
        omega
      simpa using h
    have hkne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0
      exact hp2k (dvd_mul_of_dvd_right hd 2)
    exact ⟨(powResidueValTwo_spec p ℓ 2 hℓp.pos hpp hdvd h2ne).1,
      (powResidueValTwo_spec p ℓ k hℓp.pos hpp hdvd hkne).1⟩
  have hN :=
    sum_residueCount2D (z₁ := powResidueValTwo) (z₂ := powResidueValTwo) hℓp.pos hz
  have hmaps : ∀ v ∈ rootsOfUnity2D ℓ,
      (orderOf v.1, orderOf v.2) ∈ ℓ.divisors ×ˢ ℓ.divisors := by
    intro v hv
    rw [rootsOfUnity2D, Finset.mem_product] at hv
    rw [Finset.mem_product]
    exact ⟨Nat.mem_divisors.mpr
        ⟨orderOf_dvd_of_pow_eq_one (pow_eq_one_of_mem_rootsOfUnityFinset221 hv.1), hm⟩,
      Nat.mem_divisors.mpr
        ⟨orderOf_dvd_of_pow_eq_one (pow_eq_one_of_mem_rootsOfUnityFinset221 hv.2), hm⟩⟩
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := rootsOfUnityFinset221 ℓ ×ˢ rootsOfUnityFinset221 ℓ)
    (t := ℓ.divisors ×ˢ ℓ.divisors)
    (g := fun v : ℂ × ℂ => (orderOf v.1, orderOf v.2)) hmaps
    (fun v => residueCount2D powResidueValTwo powResidueValTwo X ℓ k v)
  rw [← hN]
  rw [show rootsOfUnity2D ℓ =
    rootsOfUnityFinset221 ℓ ×ˢ rootsOfUnityFinset221 ℓ from rfl]
  rw [← hfib, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d₁ _
  apply Finset.sum_congr rfl
  intro d₂ _
  unfold orbitCount2D
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
  tauto

/-! ## 3. Expansion of the orbit statistic at a prime level -/

/-- At a prime level `ℓ ≥ 3`, `orbitWeighted2D` is the four-term sum
`A² + B²/(ℓ−1) + C²/(ℓ−1) + D²/(ℓ−1)²` of the normalised order-class
deviations `A = O_{1,1} − N/ℓ²`, `B = O_{1,ℓ} − (ℓ−1)N/ℓ²`,
`C = O_{ℓ,1} − (ℓ−1)N/ℓ²`, `D = O_{ℓ,ℓ} − (ℓ−1)²N/ℓ²`. -/
private theorem orbitWeighted2D_prime_eq_fourTerm {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} :
    orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k =
      (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 1 -
          ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2
      + (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 ℓ -
          ((ℓ : ℝ) - 1) * ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2 /
            ((ℓ : ℝ) - 1)
      + (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k ℓ 1 -
          ((ℓ : ℝ) - 1) * ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2 /
            ((ℓ : ℝ) - 1)
      + (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k ℓ ℓ -
          ((ℓ : ℝ) - 1) ^ 2 * ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2 /
            ((ℓ : ℝ) - 1) ^ 2 := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓp.pos.ne'
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
    linarith
  have hdiv : ℓ.divisors = {1, ℓ} := hℓp.divisors
  have hpair : (1 : ℕ) ≠ ℓ := by omega
  have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have hφ1 : ((Nat.totient 1 * Nat.totient 1 : ℕ) : ℝ) = 1 := by simp
  have hφ2 : ((Nat.totient 1 * Nat.totient ℓ : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.totient_one, one_mul, Nat.totient_prime hℓp, hcast]
  have hφ3 : ((Nat.totient ℓ * Nat.totient 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.totient_one, mul_one, Nat.totient_prime hℓp, hcast]
  have hφ4 : ((Nat.totient ℓ * Nat.totient ℓ : ℕ) : ℝ) = ((ℓ : ℝ) - 1) ^ 2 := by
    rw [Nat.totient_prime hℓp, Nat.cast_mul, hcast, sq]
  unfold orbitWeighted2D
  rw [hdiv]
  simp only [Finset.sum_pair hpair, hφ1, hφ2, hφ3, hφ4]
  field_simp
  ring

/-- The exact ANOVA identity behind the 3-DOF decomposition: for real
`O11, O1l, Ol1, Oll, N` with `O11 + O1l + Ol1 + Oll = N` (the four orbit counts
of a prime level) and `ℓ > 1`,

`A² + B²/(ℓ−1) + C²/(ℓ−1) + D²/(ℓ−1)²
   = (u² + v²)/(ℓ−1) + (ℓ/(ℓ−1))²·res²`

where `A = O11 − N/ℓ²`, `B = O1l − (ℓ−1)N/ℓ²`, `C = Ol1 − (ℓ−1)N/ℓ²`,
`D = Oll − (ℓ−1)²N/ℓ²`, `u = O11 + O1l − N/ℓ`, `v = O11 + Ol1 − N/ℓ` and
`res = O11 − (O11+O1l)/ℓ − (O11+Ol1)/ℓ + N/ℓ²`.

Proof: `D = −A−B−C` by the sum relation; expanding in `A` gives
`A² + (B²+C²)/(ℓ−1) + D²/(ℓ−1)² = (u²+v²)/(ℓ−1) + (ℓ/(ℓ−1))²·res²`
(after completing the square at `A = (u+v)/ℓ`), closed by `field_simp; ring`. -/
private theorem threeDOF_algebra {l N O11 O1l Ol1 Oll : ℝ} (hl : 1 < l)
    (hsum : O11 + O1l + Ol1 + Oll = N) :
    (O11 - N / l ^ 2) ^ 2 +
        (O1l - (l - 1) * N / l ^ 2) ^ 2 / (l - 1) +
        (Ol1 - (l - 1) * N / l ^ 2) ^ 2 / (l - 1) +
        (Oll - (l - 1) ^ 2 * N / l ^ 2) ^ 2 / (l - 1) ^ 2 =
      (((O11 + O1l) - N / l) ^ 2 + ((O11 + Ol1) - N / l) ^ 2) / (l - 1) +
        (l / (l - 1)) ^ 2 *
          (O11 - (O11 + O1l) / l - (O11 + Ol1) / l + N / l ^ 2) ^ 2 := by
  have hl0 : l ≠ 0 := by linarith
  have hl1 : l - 1 ≠ 0 := by linarith
  have hOll : Oll = N - O11 - O1l - Ol1 := by linarith
  rw [hOll]
  field_simp
  ring

/-! ## 4. The 3-DOF identity -/

/-- **Exact 3-DOF decomposition of the base-2 orbit statistic at prime level**
(memo `WALL_base2.md` Item 1):

`orbitWeighted2D = (u² + v²)/(ℓ−1) + (ℓ/(ℓ−1))²·res²`

with the two axis marginals `u = L_{ℓ,1} − N/ℓ`, `v = L_{1,ℓ} − N/ℓ` and the
interaction residual `res` of `interactionResTwo`. -/
theorem orbitWeighted2D_eq_threeDOF257 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} :
    orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k =
      (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2) / ((ℓ : ℝ) - 1) +
        ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2 := by
  have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hpair : (1 : ℕ) ≠ ℓ := by omega
  have hL1 : (levelCountTwo k X ℓ 1 : ℝ) =
      orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 1 +
        orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 ℓ := by
    rw [levelCountTwo_axis_left_eq_orbitCount2D_sum hℓp h3, hℓp.divisors,
      Finset.sum_pair hpair]
  have hL2 : (levelCountTwo k X 1 ℓ : ℝ) =
      orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 1 +
        orbitCount2D powResidueValTwo powResidueValTwo X ℓ k ℓ 1 := by
    rw [levelCountTwo_axis_right_eq_orbitCount2D_sum hℓp h3, hℓp.divisors,
      Finset.sum_pair hpair]
  have hL3 : (levelCountTwo k X ℓ ℓ : ℝ) =
      orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 1 := by
    rw [levelCountTwo_eq_residueCount2D_one_one admissibleTwo_powResidueValTwo hℓp h3,
      orbitCount2D_one_one hℓp.pos]
  have hsum := sum_orbitCount2D_eq_card hℓp (X := X) (k := k)
  have hOsum : orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 1 +
      orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 ℓ +
      orbitCount2D powResidueValTwo powResidueValTwo X ℓ k ℓ 1 +
      orbitCount2D powResidueValTwo powResidueValTwo X ℓ k ℓ ℓ =
        ((apFinsetTwo X ℓ k).card : ℝ) := by
    have h := hsum
    rw [hℓp.divisors] at h
    simp only [Finset.sum_pair hpair] at h
    linarith
  unfold axisDevTwoLeft axisDevTwoRight interactionResTwo
  rw [hL1, hL2, hL3]
  rw [orbitWeighted2D_prime_eq_fourTerm hℓp h3]
  exact threeDOF_algebra hℓ1 hOsum

/-! ## 5. Marginal and interaction corollaries -/

/-- **Joint marginal bound**: `u² + v² ≤ (ℓ−1)·orbitWeighted2D` (the memo's
`sq_marginals_le_orbitWeighted2D`; a factor `2ℓ/(ℓ−1)` improvement over the
sum of the in-tree `ℓ·` bounds). -/
theorem axisMarginal_le_257 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2 ≤
      ((ℓ : ℝ) - 1) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
    linarith
  have hid := orbitWeighted2D_eq_threeDOF257 hℓp h3 (X := X) (k := k)
  have hnn : (0 : ℝ) ≤ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hle : (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2) / ((ℓ : ℝ) - 1) ≤
      orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
    rw [hid]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hℓ1)
  rw [div_mul_cancel₀ _ hℓ1.ne'] at hmul
  calc axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2
      ≤ orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k * ((ℓ : ℝ) - 1) := hmul
    _ = ((ℓ : ℝ) - 1) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
        ring

/-- Left marginal with the sharpened constant: `u² ≤ (ℓ−1)·orbitWeighted2D`
(improves `sq_axisDev2D_left_le_ell_mul_orbitWeighted2D`, Phase 255). -/
theorem sq_axisDevTwoLeft_le_pred_257 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    axisDevTwoLeft k X ℓ ^ 2 ≤
      ((ℓ : ℝ) - 1) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k :=
  le_trans (le_add_of_nonneg_right (sq_nonneg _)) (axisMarginal_le_257 hℓp h3)

/-- Right marginal with the sharpened constant: `v² ≤ (ℓ−1)·orbitWeighted2D`
(improves `sq_axisDev2D_right_le_ell_mul_orbitWeighted2D`, Phase 255). -/
theorem sq_axisDevTwoRight_le_pred_257 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    axisDevTwoRight k X ℓ ^ 2 ≤
      ((ℓ : ℝ) - 1) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (axisMarginal_le_257 hℓp h3)

/-- Interaction bound: `(ℓ/(ℓ−1))²·res² ≤ orbitWeighted2D`, i.e.
`res² ≤ ((ℓ−1)/ℓ)²·orbitWeighted2D`. -/
theorem sq_interactionResTwo_le_257 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2 ≤
      orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
  have hid := orbitWeighted2D_eq_threeDOF257 hℓp h3 (X := X) (k := k)
  have hnn : (0 : ℝ) ≤
      (axisDevTwoLeft k X ℓ ^ 2 + axisDevTwoRight k X ℓ ^ 2) / ((ℓ : ℝ) - 1) :=
    div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (by
        have : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
        linarith)
  rw [hid]
  linarith

end ProofGen.Erdos479
