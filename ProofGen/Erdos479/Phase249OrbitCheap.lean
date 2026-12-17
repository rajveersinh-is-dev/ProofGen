module

public import ProofGen.Erdos479.Phase237FourChiSqSplit
public import ProofGen.Erdos479.Phase237RefuteFour
public import ProofGen.Erdos479.Phase237RefuteFourB
public import ProofGen.Erdos479.Phase237TwistMinFour
public import ProofGen.Erdos479.Phase172RemainderSplit

/-!
# Erdős Problem 479: Phase 249 — cheap reductions on the four orbit aggregates

## What this file does

`research/wave7/WALL_ORBIT.md` lists four targets of difficulty ≤ 2 on the four
orbit aggregates `OrbitFourLogFive237`, `WithinFourLogFive237`,
`OrbitKLogFive237` and the choice-free pair `FourRepChiSq225CF`:

* **O1** `k`-independence of the `a = 4` aggregates: `E4' ℓ k ⊆ {2, ℓ}` for
  every `k ≠ 0`, so the AP finset (and every statistic built on it) is the same
  function of `(X, ℓ)` for all nonzero `k`.

## Honesty notes

`OrbitFourLogFive237`, `WithinFourLogFive237`, `OrbitKLogFive237` and
`FourChiSqLogFive230` are **open, named** hypotheses; this file proves
reductions/equivalences between them, never the hypotheses themselves.
Erdős 479 remains **OPEN**: no infinitude of any `A(k)` is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## O1 — `k`-independence of the `a = 4` aggregates -/

/-- The AP finset only sees `E4' ℓ k` through `{2, ℓ}`: for nonzero `k, k'`,
`apFinset169 X ℓ (E4' ℓ k) = apFinset169 X ℓ (E4' ℓ k')`. -/
theorem apFinset169_E4'_eq237 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    apFinset169 X ℓ (E4' ℓ k) = apFinset169 X ℓ (E4' ℓ k') := by
  rw [apFinset169_eq_of_subset_pair237 hℓ (E4'_subset hℓ hk),
    apFinset169_eq_of_subset_pair237 hℓ (E4'_subset hℓ hk')]

/-- **`k`-independence of the orbit aggregate over `μ_ℓ`.** -/
theorem orbitWeightedFour237_eq237 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    orbitWeightedFour237 X ℓ k = orbitWeightedFour237 X ℓ k' := by
  unfold orbitWeightedFour237 orbitCountFour237 residueCount221
  rw [apFinset169_E4'_eq237 hℓ hk hk']

/-- **`k`-independence of the within-orbit aggregate over `μ_ℓ`.** -/
theorem withinOrbitFour237_eq237 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    withinOrbitFour237 X ℓ k = withinOrbitFour237 X ℓ k' := by
  unfold withinOrbitFour237 orbitCountFour237 residueCount221
  rw [apFinset169_E4'_eq237 hℓ hk hk']

/-- The summed orbit aggregate over the level range is `k`-free. -/
theorem sum_orbitWeightedFour237_eq237 (X : ℕ) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) =
      ∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k' := by
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  exact orbitWeightedFour237_eq237 (mem_levelRange169.mp hℓ).2.2.1 hk hk'

/-- The summed within-orbit aggregate over the level range is `k`-free. -/
theorem sum_withinOrbitFour237_eq237 (X : ℕ) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    (∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k) =
      ∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k' := by
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  exact withinOrbitFour237_eq237 (mem_levelRange169.mp hℓ).2.2.1 hk hk'

/-- **O1: `OrbitFourLogFive237` is `k`-independent** (`k, k' ≠ 0`). -/
theorem orbitFourLogFive237_iff237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    OrbitFourLogFive237 k ↔ OrbitFourLogFive237 k' := by
  have hsum : ∀ X, (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) =
      ∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k' := fun X =>
    sum_orbitWeightedFour237_eq237 X hk hk'
  unfold OrbitFourLogFive237
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by rw [← hsum X]; exact hb X hX⟩
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by rw [hsum X]; exact hb X hX⟩

/-- **O1: `WithinFourLogFive237` is `k`-independent** (`k, k' ≠ 0`). -/
theorem withinFourLogFive237_iff237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    WithinFourLogFive237 k ↔ WithinFourLogFive237 k' := by
  have hsum : ∀ X, (∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k) =
      ∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k' := fun X =>
    sum_withinOrbitFour237_eq237 X hk hk'
  unfold WithinFourLogFive237
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by rw [← hsum X]; exact hb X hX⟩
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by rw [hsum X]; exact hb X hX⟩

/-- **O1: `FourChiSqLogFive230` is `k`-independent** (`k, k' ≠ 0`), through
`sum_chiRepFour225_eq237`. -/
theorem fourChiSqLogFive230_iff237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    FourChiSqLogFive230 k ↔ FourChiSqLogFive230 k' := by
  have hsum : ∀ X, (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) =
      ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k' := fun X =>
    sum_chiRepFour225_eq237 hk hk'
  unfold FourChiSqLogFive230
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by rw [← hsum X]; exact hb X hX⟩
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by rw [hsum X]; exact hb X hX⟩

/-- **O1 corollary: the choice-free pair can be anchored at any nonzero `k₀`**:
`FourRepChiSq225CF k ↔ OrbitKLogFive237 k ∧ OrbitFourLogFive237 k₀`. -/
theorem fourRepChiSq225CF_iff_orbitK_and_orbitFour_fixed237 {k k₀ : ℤ}
    (hk : k ≠ 0) (hk₀ : k₀ ≠ 0) :
    FourRepChiSq225CF k ↔ OrbitKLogFive237 k ∧ OrbitFourLogFive237 k₀ := by
  rw [fourRepChiSq225CF_iff_orbitPair237]
  constructor
  · rintro ⟨hK, h4⟩
    exact ⟨hK, (orbitFourLogFive237_iff237 hk hk₀).mp h4⟩
  · rintro ⟨hK, h4⟩
    exact ⟨hK, (orbitFourLogFive237_iff237 hk hk₀).mpr h4⟩

/-! ## O3 — support collapse: `μ_{2ℓ}` orbit aggregate = `μ_ℓ` aggregate + `N²/(2ℓ)` -/

/-- **The `μ_ℓ` orbit aggregate** (the `μ_{2ℓ}` aggregate with the even order
classes removed): sums over the order classes `d ∣ ℓ` of `μ_ℓ` with mean
`φ(d)·N/ℓ`. -/
noncomputable def orbitWeightedMuL237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  ∑ d ∈ ℓ.divisors,
    (1 / (Nat.totient d : ℝ)) *
      ((∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
          residueCount221 z X ℓ a E v) -
        (Nat.totient d : ℝ) * ((apFinset169 X ℓ E).card : ℝ) / (ℓ : ℝ)) ^ 2

/-- **Every value in an order-`d` class with `d ∤ ℓ` is unrepresented:** if
`z p ℓ a` has order `d` and `z^ℓ = 1` on the AP finset, then `d ∣ ℓ`, so for
`d ∤ ℓ` the class count is zero. -/
theorem residueCount221_eq_zero_of_not_dvd249 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ}
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ℓ = 1)
    {v : ℂ} {d : ℕ} (hvd : orderOf v = d) (hdℓ : ¬ d ∣ ℓ) :
    residueCount221 z X ℓ a E v = 0 := by
  unfold residueCount221
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hpeq
  have h1 := hzℓ p hp
  rw [hpeq] at h1
  exact hdℓ (hvd ▸ orderOf_dvd_of_pow_eq_one h1)

/-- **The orbit count of a class with `d ∤ ℓ` vanishes** (under `z^ℓ = 1`). -/
theorem orbitCount235_eq_zero_of_not_dvd249 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ}
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ℓ = 1)
    {d : ℕ} (hdℓ : ¬ d ∣ ℓ) :
    orbitCount235 z X ℓ a E d = 0 := by
  unfold orbitCount235
  apply Finset.sum_eq_zero
  intro v hv
  exact residueCount221_eq_zero_of_not_dvd249 hzℓ (Finset.mem_filter.mp hv).2 hdℓ

/-- For `d ∣ ℓ` the order-`d` class of `μ_{2ℓ}` is the order-`d` class of
`μ_ℓ` (both are the primitive `d`-th roots). -/
theorem filter_orderOf_two_mul_eq249 {ℓ d : ℕ} (hℓp : ℓ.Prime) (hd : d ∣ ℓ) :
    (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d) =
      (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d) := by
  have hℓ0 : ℓ ≠ 0 := hℓp.pos.ne'
  rw [filter_orderOf_eq_primitiveRoots237 (m := 2 * ℓ) (d := d) (by omega)
      (hd.trans (dvd_mul_left ℓ 2)),
    filter_orderOf_eq_primitiveRoots237 (m := ℓ) (d := d) hℓ0 hd]

/-- `(2ℓ).divisors` filtered by divisibility of `ℓ` is `ℓ.divisors`. -/
theorem divisors_two_mul_filter249 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (2 * ℓ).divisors.filter (fun d => d ∣ ℓ) = ℓ.divisors := by
  ext d
  rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨-, hd⟩
    exact ⟨hd, hℓ⟩
  · rintro ⟨hd, -⟩
    exact ⟨⟨hd.trans (dvd_mul_left ℓ 2), by omega⟩, hd⟩

/-- **The within-orbit part over `μ_{2ℓ}` is the within-orbit part over
`μ_ℓ`:** the even order classes are empty, the odd ones coincide. -/
theorem withinOrbit237_eq_withinOrbitFour237 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    withinOrbit237 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      withinOrbitFour237 X ℓ k := by
  have hzℓ : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1 :=
    fun p hp => powResidueVal169_four_pow_ell223 hℓp hp
  have hfilter : (2 * ℓ).divisors.filter (fun d => d ∣ ℓ) = ℓ.divisors :=
    divisors_two_mul_filter249 hℓp.pos.ne'
  have hzero : (∑ d ∈ (2 * ℓ).divisors.filter (fun d => ¬ d ∣ ℓ),
      ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
        (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v -
          orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) d /
            (Nat.totient d : ℝ)) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have hdℓ : ¬ d ∣ ℓ := (Finset.mem_filter.mp hd).2
    have hO : orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) d = 0 :=
      orbitCount235_eq_zero_of_not_dvd249 hzℓ hdℓ
    rw [hO]
    apply Finset.sum_eq_zero
    intro v hv
    have hvd : orderOf v = d := (Finset.mem_filter.mp hv).2
    rw [residueCount221_eq_zero_of_not_dvd249 hzℓ hvd hdℓ]
    simp
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (2 * ℓ).divisors)
    (p := fun d => d ∣ ℓ)
    (f := fun d => ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
      (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v -
        orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) d /
          (Nat.totient d : ℝ)) ^ 2)
  rw [hfilter, hzero, add_zero] at hsplit
  unfold withinOrbit237 withinOrbitFour237
  rw [← hsplit]
  apply Finset.sum_congr rfl
  intro d hd
  have hcl := filter_orderOf_two_mul_eq249 hℓp (Nat.mem_divisors.mp hd).1
  have hO : orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) d =
      orbitCountFour237 X ℓ k d := by
    unfold orbitCount235 orbitCountFour237
    rw [hcl]
  rw [hcl, hO]

/-- At `a = 4` the `μ_ℓ` aggregate is literally the `a = 4` orbit aggregate. -/
theorem orbitWeightedMuL237_four_eq_orbitFour237 {X ℓ : ℕ} (k : ℤ) :
    orbitWeightedMuL237 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      orbitWeightedFour237 X ℓ k := rfl

/-- **O3 (support collapse, `a = 4`):** the `μ_{2ℓ}` orbit aggregate is the
`μ_ℓ` orbit aggregate plus the exact principal floor `N²/(2ℓ)` (twice the
proved `N²/12` floor at `ℓ = 3`): every value lies in `μ_ℓ`, so the even order
classes contribute exactly `N²/(4ℓ)` in the mean and `N²/(4ℓ)` through the
recentring cross terms. -/
theorem orbitWeighted237_four_eq_orbitFour_add237 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    orbitWeighted237 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      orbitWeightedFour237 X ℓ k +
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) := by
  have hℓ : 0 < ℓ := hℓp.pos
  have hzℓ : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1 :=
    fun p hp => powResidueVal169_four_pow_ell223 hℓp hp
  have hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 := by
    intro p hp
    rw [mul_comm, pow_mul, hzℓ p hp, one_pow]
  have hA := chiSq221_eq_withinOrbit_add_orbitWeighted237
    (z := powResidueVal169) (X := X) (ℓ := ℓ) (a := (4 : ℤ)) (E := E4' ℓ k) hℓ hz
  have hB := chiRepFour225_eq_withinOrbitFour_add_orbitWeightedFour237 hℓp k X
  have hC := chiRepFour225_eq_chiSqFourRepaired225226 hℓp k X
  have hD := chiSqFourRepaired225_eq225
    (z := powResidueVal169) (X := X) (ℓ := ℓ) (E := E4' ℓ k) hℓ hz hzℓ
  have hW := withinOrbit237_eq_withinOrbitFour237 (X := X) hℓp k
  linarith

/-- **O3 in the `μ_ℓ` form**: `orbitWeighted237 = orbitWeightedMuL237 + N²/(2ℓ)`
at `a = 4`. -/
theorem orbitWeighted237_four_eq_orbitWeightedMuL_add237 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (k : ℤ) :
    orbitWeighted237 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      orbitWeightedMuL237 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) +
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) := by
  rw [orbitWeighted237_four_eq_orbitFour_add237 hℓp k,
    orbitWeightedMuL237_four_eq_orbitFour237]

/-- **The sharp principal floor:** `N²/(2ℓ) ≤ orbitWeighted237` at `a = 4`,
from the support-collapse identity and nonnegativity of the `μ_ℓ` aggregate. -/
theorem sq_div_two_mul_le_orbitWeighted237_four {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) ≤
      orbitWeighted237 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) := by
  rw [orbitWeighted237_four_eq_orbitFour_add237 hℓp k]
  linarith [orbitWeightedFour237_nonneg X ℓ k]

/-! ## O2a — the within defect at the twist minimum is automatic -/

/-- `∑_{ℓ ∈ levelRange X} ℓ ≤ 2·X·(log X)²` for `X ≥ 16` (each level is at most
`√X·logX` and there are at most `2√X·logX` levels). -/
theorem sum_levelRange169_le249 (X : ℕ) (hX16 : 16 ≤ X) :
    (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)) ≤ 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlog0 : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := card_levelRange169_le X hX16
  have hs0 : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  calc (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ))
      ≤ ∑ _ℓ ∈ levelRange169 X, (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
        Finset.sum_le_sum fun ℓ hℓ => (mem_levelRange169.mp hℓ).2.2.2
    _ = ((levelRange169 X).card : ℝ) * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
          (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hs0 hlog0)
    _ = 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        rw [show (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
              (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) =
            2 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
              (Real.log (X : ℝ)) ^ 2 by ring,
          Real.mul_self_sqrt (Nat.cast_nonneg X)]

/-- **O2a (`a = 4`):** the summed within remainder at the twist minimum is
`O(X log²X)`, hence `O(X√X/(log X)^5)` (`log⁷ X ≤ √X` eventually). -/
theorem withinRemainderFourLogFive237 (k : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRange169 X, withinRemainderFour237 X ℓ k) ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
  obtain ⟨X₂, hX₂⟩ :=
    eventually_log_pow_le_sqrt172 (n := 7) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  refine ⟨1 / 2, by norm_num, max X₂ 16, fun X hX => ?_⟩
  have hX₂' : X₂ ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hlog1, hlog7⟩ := hX₂ X hX₂'
  have hlog7' : (Real.log (X : ℝ)) ^ 7 ≤ Real.sqrt (X : ℝ) := by simpa using hlog7
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hsumℓ := sum_levelRange169_le249 X hX16
  have h1 : (∑ ℓ ∈ levelRange169 X, withinRemainderFour237 X ℓ k) ≤
      ∑ ℓ ∈ levelRange169 X, (ℓ : ℝ) / 4 :=
    Finset.sum_le_sum fun ℓ hℓ =>
      withinRemainderFour237_le237 (mem_levelRange169.mp hℓ).2.2.1 k
  have h2 : (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ) / 4) =
      (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)) / 4 := (Finset.sum_div _ _ _).symm
  have hmain : (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / 2 ≤
      (1 / 2) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    have hL5pos : (0 : ℝ) < (Real.log (X : ℝ)) ^ 5 := pow_pos hlogpos 5
    rw [le_div_iff₀ hL5pos]
    have hXle : (X : ℝ) * (Real.log (X : ℝ)) ^ 7 ≤ (X : ℝ) * Real.sqrt (X : ℝ) :=
      mul_le_mul_of_nonneg_left hlog7' hXpos.le
    have heq : (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / 2 * (Real.log (X : ℝ)) ^ 5 =
        (X : ℝ) * (Real.log (X : ℝ)) ^ 7 / 2 := by ring
    rw [heq]
    linarith
  calc (∑ ℓ ∈ levelRange169 X, withinRemainderFour237 X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X, (ℓ : ℝ) / 4 := h1
    _ = (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)) / 4 := h2
    _ ≤ (2 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) / 4 := by linarith
    _ ≤ (1 / 2) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by linarith

/-- **O2a (`a = k`):** the summed within remainder over `μ_{2ℓ}` at the twist
minimum is `O(X log²X)`, hence `O(X√X/(log X)^5)` (`log⁷ X ≤ √X` eventually). -/
theorem withinRemainder237LogFive237 (k : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRange169 X,
          withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
  obtain ⟨X₂, hX₂⟩ :=
    eventually_log_pow_le_sqrt172 (n := 7) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  refine ⟨1, by norm_num, max X₂ 16, fun X hX => ?_⟩
  have hX₂' : X₂ ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hlog1, hlog7⟩ := hX₂ X hX₂'
  have hlog7' : (Real.log (X : ℝ)) ^ 7 ≤ Real.sqrt (X : ℝ) := by simpa using hlog7
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hsumℓ := sum_levelRange169_le249 X hX16
  have h1 : (∑ ℓ ∈ levelRange169 X,
        withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      ∑ ℓ ∈ levelRange169 X, (ℓ : ℝ) / 2 :=
    Finset.sum_le_sum fun ℓ hℓ =>
      withinRemainder237_le237 (mem_levelRange169.mp hℓ).2.2.1.pos
  have h2 : (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ) / 2) =
      (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)) / 2 := (Finset.sum_div _ _ _).symm
  have hmain : (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
      (1 : ℝ) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    have hL5pos : (0 : ℝ) < (Real.log (X : ℝ)) ^ 5 := pow_pos hlogpos 5
    rw [le_div_iff₀ hL5pos, one_mul]
    have heq : (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 5 =
        (X : ℝ) * (Real.log (X : ℝ)) ^ 7 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hlog7' hXpos.le
  calc (∑ ℓ ∈ levelRange169 X, withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k))
      ≤ ∑ ℓ ∈ levelRange169 X, (ℓ : ℝ) / 2 := h1
    _ = (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)) / 2 := h2
    _ ≤ (2 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) / 2 := by linarith
    _ ≤ (1 : ℝ) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
        linarith

/-! ## O2b — each orbit aggregate is "some twist satisfies the `χ²` bound" -/

/-- **Twisted `a = 4` `χ²` aggregate**: some admissible per-prime unit twist of
`powResidueVal169` makes the summed `μ_ℓ` `χ²` at the `(log X)^5` scale. -/
def TwistedFourChiSqLogFive237 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ u : ℕ → ℕ → ℕ,
    (∀ ℓ ∈ levelRange169 X, ∀ p, Nat.Coprime (u ℓ p) (2 * ℓ)) ∧
    (∑ ℓ ∈ levelRange169 X,
      chiSqMuL226 (twistZ220 powResidueVal169 (fun p _ _ => u ℓ p))
        X ℓ (4 : ℤ) (E4' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **Twisted `a = k` `χ²` aggregate**: some admissible per-prime unit twist of
`powResidueVal169` makes the summed `μ_{2ℓ}` `χ²` at the `(log X)^5` scale. -/
def TwistedKChiSqLogFive237 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ u : ℕ → ℕ → ℕ,
    (∀ ℓ ∈ levelRange169 X, ∀ p, Nat.Coprime (u ℓ p) (2 * ℓ)) ∧
    (∑ ℓ ∈ levelRange169 X,
      chiSq221 (twistZ220 powResidueVal169 (fun p _ _ => u ℓ p))
        X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **O2b, forward (`a = 4`):** a twist bound implies the orbit bound (the
orbit aggregate is the twist-class minimum, `isLeast_twistClassFour237`). -/
theorem orbitFourLogFive237_of_twistedFourChiSqLogFive237 {k : ℤ}
    (h : TwistedFourChiSqLogFive237 k) : OrbitFourLogFive237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  obtain ⟨u, hu, hsum⟩ := hb X hX
  refine (Finset.sum_le_sum ?_).trans hsum
  intro ℓ hℓ
  have hℓp : ℓ.Prime := (mem_levelRange169.mp hℓ).2.2.1
  have hle := (isLeast_twistClassFour237 (X := X) hℓp k).2
    ⟨u ℓ, fun p => hu ℓ hℓ p, rfl⟩
  have hw : 0 ≤ withinRemainderFour237 X ℓ k := by
    unfold withinRemainderFour237
    exact Finset.sum_nonneg fun d _ =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- **O2b, backward (`a = 4`):** the orbit bound implies a twist bound (choose
the per-level minimiser; the within remainder is `O(X√X/(log X)^5)`, O2a). -/
theorem twistedFourChiSqLogFive237_of_orbitFourLogFive237 {k : ℤ}
    (h : OrbitFourLogFive237 k) : TwistedFourChiSqLogFive237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  obtain ⟨C', hC', X₁, hb'⟩ := withinRemainderFourLogFive237 k
  refine ⟨C + C', by linarith, max X₀ X₁, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX₁ : X₁ ≤ X := (le_max_right _ _).trans hX
  have hex : ∀ ℓ ∈ levelRange169 X, ∃ u : ℕ → ℕ,
      (∀ p, Nat.Coprime (u p) (2 * ℓ)) ∧
      chiSqMuL226 (twistZ220 powResidueVal169 (fun p _ _ => u p))
          X ℓ (4 : ℤ) (E4' ℓ k) =
        orbitWeightedFour237 X ℓ k + withinRemainderFour237 X ℓ k :=
    fun ℓ hℓ => exists_twist_chiRepFour225_eq_orbitFour_add_withinFour237
      (mem_levelRange169.mp hℓ).2.2.1 k
  let u : ℕ → ℕ → ℕ := fun ℓ p =>
    if h : ℓ ∈ levelRange169 X then Classical.choose (hex ℓ h) p else 1
  refine ⟨u, fun ℓ hℓ p => ?_, ?_⟩
  · have h := (Classical.choose_spec (hex ℓ hℓ)).1 p
    simpa only [u, dite_eq_left hℓ] using h
  have hper : ∀ ℓ ∈ levelRange169 X,
      chiSqMuL226 (twistZ220 powResidueVal169 (fun p _ _ => u ℓ p))
          X ℓ (4 : ℤ) (E4' ℓ k) =
        orbitWeightedFour237 X ℓ k + withinRemainderFour237 X ℓ k := by
    intro ℓ hℓ
    have huℓ : u ℓ = Classical.choose (hex ℓ hℓ) := by
      funext p
      simp only [u, dite_eq_left hℓ]
    rw [huℓ]
    exact (Classical.choose_spec (hex ℓ hℓ)).2
  calc (∑ ℓ ∈ levelRange169 X,
        chiSqMuL226 (twistZ220 powResidueVal169 (fun p _ _ => u ℓ p))
          X ℓ (4 : ℤ) (E4' ℓ k))
      = ∑ ℓ ∈ levelRange169 X,
          (orbitWeightedFour237 X ℓ k + withinRemainderFour237 X ℓ k) :=
        Finset.sum_congr rfl hper
    _ = (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) +
          ∑ ℓ ∈ levelRange169 X, withinRemainderFour237 X ℓ k := Finset.sum_add_distrib
    _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 +
          C' * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
        add_le_add (hb X hX₀) (hb' X hX₁)
    _ = (C + C') * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by ring

/-- **O2b (`a = 4`): `OrbitFourLogFive237 ↔ TwistedFourChiSqLogFive237`** --
the orbit aggregate is exactly "some twist satisfies the `χ²` bound". -/
theorem twistedFourChiSqLogFive237_iff_orbitFourLogFive237 {k : ℤ} :
    TwistedFourChiSqLogFive237 k ↔ OrbitFourLogFive237 k :=
  ⟨orbitFourLogFive237_of_twistedFourChiSqLogFive237,
    twistedFourChiSqLogFive237_of_orbitFourLogFive237⟩

/-- **Per-level attainment for `a = k`:** some admissible twist makes the
`μ_{2ℓ}` `χ²` equal to `orbit + withinRemainder`. -/
theorem exists_twist_chiSq221_eq_orbitK_add_withinK249 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) :
    ∃ u : ℕ → ℕ, (∀ p, Nat.Coprime (u p) (2 * ℓ)) ∧
      chiSq221 (twistZ220 powResidueVal169 (fun p _ _ => u p)) X ℓ k (Ek' ℓ k) =
        orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
          withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k) := by
  have hℓ : 0 < ℓ := hℓp.pos
  have hz : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 :=
    fun p hp => powResidueVal169_pow_mk221 hℓp hk hp
  refine ⟨twistU237 hℓ hz, fun p => coprime_twistU237 hℓ hz p, ?_⟩
  rw [chiSq221_twist_eq_within_add_orbit237 hℓ (fun p => coprime_twistU237 hℓ hz p) hz,
    withinOrbit_twist_eq_remainder237 hℓ hz]
  exact add_comm _ _

/-- **O2b, forward (`a = k`):** a twist bound implies the orbit bound
(`orbitWeighted237_le_chiSq221_twist237`). -/
theorem orbitKLogFive237_of_twistedKChiSqLogFive237 {k : ℤ} (hk : k ≠ 0)
    (h : TwistedKChiSqLogFive237 k) : OrbitKLogFive237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  obtain ⟨u, hu, hsum⟩ := hb X hX
  refine (Finset.sum_le_sum ?_).trans hsum
  intro ℓ hℓ
  have hℓp : ℓ.Prime := (mem_levelRange169.mp hℓ).2.2.1
  have hz : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 :=
    fun p hp => powResidueVal169_pow_mk221 hℓp hk hp
  exact orbitWeighted237_le_chiSq221_twist237 hℓp.pos (fun p => hu ℓ hℓ p) hz

/-- **O2b, backward (`a = k`):** the orbit bound implies a twist bound (choose
the per-level minimiser; the within remainder is `O(X√X/(log X)^5)`, O2a). -/
theorem twistedKChiSqLogFive237_of_orbitKLogFive237 {k : ℤ} (hk : k ≠ 0)
    (h : OrbitKLogFive237 k) : TwistedKChiSqLogFive237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  obtain ⟨C', hC', X₁, hb'⟩ := withinRemainder237LogFive237 k
  refine ⟨C + C', by linarith, max X₀ X₁, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX₁ : X₁ ≤ X := (le_max_right _ _).trans hX
  have hex : ∀ ℓ ∈ levelRange169 X, ∃ u : ℕ → ℕ,
      (∀ p, Nat.Coprime (u p) (2 * ℓ)) ∧
      chiSq221 (twistZ220 powResidueVal169 (fun p _ _ => u p))
          X ℓ k (Ek' ℓ k) =
        orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
          withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    fun ℓ hℓ => exists_twist_chiSq221_eq_orbitK_add_withinK249
      (mem_levelRange169.mp hℓ).2.2.1 hk
  let u : ℕ → ℕ → ℕ := fun ℓ p =>
    if h : ℓ ∈ levelRange169 X then Classical.choose (hex ℓ h) p else 1
  refine ⟨u, fun ℓ hℓ p => ?_, ?_⟩
  · have h := (Classical.choose_spec (hex ℓ hℓ)).1 p
    simpa only [u, dite_eq_left hℓ] using h
  have hper : ∀ ℓ ∈ levelRange169 X,
      chiSq221 (twistZ220 powResidueVal169 (fun p _ _ => u ℓ p))
          X ℓ k (Ek' ℓ k) =
        orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
          withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k) := by
    intro ℓ hℓ
    have huℓ : u ℓ = Classical.choose (hex ℓ hℓ) := by
      funext p
      simp only [u, dite_eq_left hℓ]
    rw [huℓ]
    exact (Classical.choose_spec (hex ℓ hℓ)).2
  calc (∑ ℓ ∈ levelRange169 X,
        chiSq221 (twistZ220 powResidueVal169 (fun p _ _ => u ℓ p))
          X ℓ k (Ek' ℓ k))
      = ∑ ℓ ∈ levelRange169 X,
          (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
            withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k)) :=
        Finset.sum_congr rfl hper
    _ = (∑ ℓ ∈ levelRange169 X, orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) +
          ∑ ℓ ∈ levelRange169 X,
            withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
        Finset.sum_add_distrib
    _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 +
          C' * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
        add_le_add (hb X hX₀) (hb' X hX₁)
    _ = (C + C') * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by ring

/-- **O2b (`a = k`): `OrbitKLogFive237 ↔ TwistedKChiSqLogFive237`** for
`k ≠ 0` (the root-of-unity hypothesis needs `k ≠ 0`). -/
theorem twistedKChiSqLogFive237_iff_orbitKLogFive237 {k : ℤ} (hk : k ≠ 0) :
    TwistedKChiSqLogFive237 k ↔ OrbitKLogFive237 k :=
  ⟨orbitKLogFive237_of_twistedKChiSqLogFive237 hk,
    twistedKChiSqLogFive237_of_orbitKLogFive237 hk⟩

/-! ## O4 — square-`k` propagation: sixth powers refute `OrbitKLogFive237` -/

/-- If every value on the AP finset is `1`, the class count at `v` is `N` for
`v = 1` and `0` otherwise. -/
theorem residueCount221_eq_ite249 {X ℓ : ℕ} {k : ℤ}
    (h1 : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), powResidueVal169 p ℓ k = 1) (v : ℂ) :
    residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v =
      if v = 1 then ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) else 0 := by
  by_cases hv1 : v = 1
  · rw [if_pos hv1, hv1]
    unfold residueCount221
    rw [Finset.filter_true_of_mem (fun p hp => h1 p hp)]
  · rw [if_neg hv1]
    unfold residueCount221
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hpeq
    exact hv1 (hpeq ▸ h1 p hp)

/-- If every value is `1`, the orbit count at `d` is `N` for `d = 1` and `0`
otherwise. -/
theorem orbitCount235_eq_ite249 {X ℓ : ℕ} (hℓ : 0 < ℓ) {k : ℤ}
    (h1 : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), powResidueVal169 p ℓ k = 1) (d : ℕ) :
    orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) d =
      if d = 1 then ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) else 0 := by
  have hm : 2 * ℓ ≠ 0 := by omega
  unfold orbitCount235
  rw [Finset.sum_congr rfl (fun v _ => residueCount221_eq_ite249 h1 v)]
  by_cases hd1 : d = 1
  · rw [if_pos hd1]
    rw [show (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d) = {1} by
      rw [hd1]
      exact filter_orderOf_one237 hm]
    simp
  · rw [if_neg hd1]
    apply Finset.sum_eq_zero
    intro v hv
    rw [if_neg]
    intro hv1
    have hord := (Finset.mem_filter.mp hv).2
    rw [hv1, orderOf_one] at hord
    exact hd1 hord.symm

/-- **O4 floor identity:** if every value on the AP finset is `1`, the orbit
aggregate is exact: `N²(2ℓ−1)/(2ℓ)` (`O_1 = N`, `O_d = 0` for `d ≠ 1`,
`∑_{d∣2ℓ} φ(d) = 2ℓ`). -/
theorem orbitWeighted237_eq_of_forall_powResidueVal_eq_one {X ℓ : ℕ} (hℓ : 0 < ℓ)
    {k : ℤ} (h1 : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), powResidueVal169 p ℓ k = 1) :
    orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) =
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2 * (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) := by
  set N : ℝ := ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) with hN
  set m : ℝ := 2 * (ℓ : ℝ) with hm
  have hm0 : m ≠ 0 := by rw [hm]; positivity
  have hO : ∀ d, orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) d =
      if d = 1 then N else 0 := fun d => orbitCount235_eq_ite249 hℓ h1 d
  have hsumφ : ∑ d ∈ (2 * ℓ).divisors, (Nat.totient d : ℝ) = m := by
    rw [hm, ← Nat.cast_sum, Nat.sum_totient]
    push_cast
    ring
  have h1mem : 1 ∈ (2 * ℓ).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  have hsplit : (∑ d ∈ (2 * ℓ).divisors, (1 / (Nat.totient d : ℝ)) *
        (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) d -
          (Nat.totient d : ℝ) * N / m) ^ 2) =
      (1 / (Nat.totient 1 : ℝ)) * (N - (Nat.totient 1 : ℝ) * N / m) ^ 2 +
        ∑ d ∈ (2 * ℓ).divisors.erase 1, (1 / (Nat.totient d : ℝ)) *
          (0 - (Nat.totient d : ℝ) * N / m) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1' : (1 / (Nat.totient 1 : ℝ)) *
        (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
          (Nat.totient 1 : ℝ) * N / m) ^ 2 =
        (1 / (Nat.totient 1 : ℝ)) * (N - (Nat.totient 1 : ℝ) * N / m) ^ 2 := by
      rw [hO 1, if_pos rfl]
    have hrest : (∑ d ∈ (2 * ℓ).divisors.erase 1, (1 / (Nat.totient d : ℝ)) *
          (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) d -
            (Nat.totient d : ℝ) * N / m) ^ 2) =
        ∑ d ∈ (2 * ℓ).divisors.erase 1, (1 / (Nat.totient d : ℝ)) *
          (0 - (Nat.totient d : ℝ) * N / m) ^ 2 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hO d, if_neg (Finset.ne_of_mem_erase hd)]
    rw [h1', hrest]
  have herase : (∑ d ∈ (2 * ℓ).divisors.erase 1, (1 / (Nat.totient d : ℝ)) *
        (0 - (Nat.totient d : ℝ) * N / m) ^ 2) = (m - 1) * (N / m) ^ 2 := by
    have hterm : ∀ d ∈ (2 * ℓ).divisors.erase 1,
        (1 / (Nat.totient d : ℝ)) * (0 - (Nat.totient d : ℝ) * N / m) ^ 2 =
          (Nat.totient d : ℝ) * (N / m) ^ 2 := by
      intro d hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)
      have hφ : (Nat.totient d : ℝ) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        exact (Nat.totient_pos.mpr hdpos).ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsumerase : ∑ d ∈ (2 * ℓ).divisors.erase 1, (Nat.totient d : ℝ) = m - 1 := by
      have h := Finset.add_sum_erase ((2 * ℓ).divisors)
        (fun d => (Nat.totient d : ℝ)) h1mem
      rw [hsumφ, Nat.totient_one, Nat.cast_one] at h
      linarith
    rw [hsumerase]
  unfold orbitWeighted237
  rw [hsplit, herase, Nat.totient_one, Nat.cast_one, div_one]
  simp only [one_mul]
  have hgoal : (N - N / m) ^ 2 + (m - 1) * (N / m) ^ 2 = N ^ 2 * (m - 1) / m := by
    field_simp
    ring
  rw [hgoal, hm]

/-- The spec clause 2 at `a = 1`: `powResidueVal169 p ℓ 1 = 1` when `2ℓ ∣ p − 1`. -/
theorem powResidueVal169_one237 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) : powResidueVal169 p ℓ (1 : ℤ) = 1 := by
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have ha : ((1 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_one, ← Nat.cast_one, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) h
    have h2 : 2 ≤ p := hp.two_le
    omega
  exact (powResidueVal169_spec p ℓ 1 hℓ hp hdvd ha).2.1.mpr (by
    rw [show ((1 : ℤ) : ZMod p) = 1 by norm_num]
    exact one_pow _)

/-- **O4: at every sixth power the values at `ℓ = 3` are all `1`:**
`(t^6)^((p−1)/6) = t^(p−1) = 1` in `ZMod p` (Fermat; `p ∤ t` since
`p ∉ Ek' 3 (t^6) ⊇ pf t`). -/
theorem powResidueVal169_sixth_pow237 {X : ℕ} {p : ℕ} (t : ℤ) (ht : t ≠ 0)
    (hp : p ∈ apFinset169 X 3 (Ek' 3 (t ^ 6))) :
    powResidueVal169 p 3 (t ^ 6) = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ht6 : t ^ 6 ≠ 0 := pow_ne_zero 6 ht
  have ha : (((t ^ 6 : ℤ)) : ZMod p) ≠ 0 :=
    k_intCast_ne_zero_of_not_mem_Ek' (by norm_num) ht6 hpprime hpE
  have h6dvd : 6 ∣ p - 1 := by
    have := hdvd
    norm_num at this ⊢
    exact this
  have hpt : (t : ZMod p) ≠ 0 := by
    intro h
    apply ha
    push_cast
    rw [h]
    simp
  haveI : Fact p.Prime := ⟨hpprime⟩
  have hfermat : (t : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hpt
  have hpow : ((t ^ 6 : ℤ) : ZMod p) ^ ((p - 1) / 6) = 1 := by
    push_cast
    rw [← pow_mul, Nat.mul_div_cancel' h6dvd]
    exact hfermat
  have h2 : 2 * 3 = 6 := by norm_num
  refine (powResidueVal169_spec p 3 (t ^ 6) (by norm_num) hpprime ?_ ha).2.1.mpr ?_
  · exact hdvd
  · simpa [h2] using hpow

/-- `#(apFinset X ℓ (E4' ℓ k)) ≤ #(apFinset X ℓ (Ek' ℓ k)) + #(Ek' ℓ k)`. -/
theorem card_apFinset_four_le_apFinset_k_add249 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} :
    (apFinset169 X ℓ (E4' ℓ k)).card ≤
      (apFinset169 X ℓ (Ek' ℓ k)).card + (Ek' ℓ k).card := by
  have hsub : apFinset169 X ℓ (E4' ℓ k) \ Ek' ℓ k ⊆ apFinset169 X ℓ (Ek' ℓ k) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨h2, hX, hpp, _, hdvd⟩ := mem_apFinset169.mp hp1
    exact mem_apFinset169.mpr ⟨h2, hX, hpp, hp2, hdvd⟩
  calc (apFinset169 X ℓ (E4' ℓ k)).card
      = (apFinset169 X ℓ (E4' ℓ k) \ Ek' ℓ k).card +
          (apFinset169 X ℓ (E4' ℓ k) ∩ Ek' ℓ k).card :=
        (Finset.card_sdiff_add_card_inter _ _).symm
    _ ≤ (apFinset169 X ℓ (Ek' ℓ k)).card + (Ek' ℓ k).card :=
        Nat.add_le_add (Finset.card_le_card hsub)
          (Finset.card_le_card Finset.inter_subset_right)

/-- **A linear lower bound for the `Ek'` AP count at `ℓ = 3`:** from the
`E4'` lower bound (Phase 170), the AP-card comparison and `#Ek' ≤ 2 + ω(k)`. -/
theorem apFinset169_three_Ek_sixth_card_lower249 {t : ℤ} (ht : t ≠ 0) :
    ∃ X₁ : ℕ, ∀ X ≥ X₁,
      ((49 / 200 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ≤
        ((apFinset169 X 3 (Ek' 3 (t ^ 6))).card : ℝ) := by
  obtain ⟨Xa, hA⟩ := apFinset169_three_card_lower170 (k := t ^ 6) (pow_ne_zero 6 ht)
  obtain ⟨X₂, hX₂⟩ :=
    eventually_log_pow_le_sqrt172 (n := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  set K : ℝ := 2 + (((t ^ 6).natAbs.primeFactors.card : ℕ) : ℝ) with hKdef
  obtain ⟨M, hM⟩ := exists_nat_gt ((200 * K / 49) ^ 2)
  refine ⟨max Xa (max X₂ M), fun X hX => ?_⟩
  have hXa : Xa ≤ X := (le_max_left _ _).trans hX
  have hX₂' : X₂ ≤ X := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hX
  have hXM : M ≤ X := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hX
  obtain ⟨hlog1, hlogle⟩ := hX₂ X hX₂'
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hXge : (0 : ℝ) < (X : ℝ) := by
    have : (0 : ℝ) < (M : ℝ) := by
      have : (0 : ℝ) < (200 * K / 49) ^ 2 := by positivity
      exact lt_trans this (by exact_mod_cast hM)
    exact lt_of_lt_of_le this (by exact_mod_cast hXM)
  have hsqrtpos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXge
  have hXle : Real.sqrt (X : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := by
    rw [le_div_iff₀ hlogpos]
    calc Real.sqrt (X : ℝ) * Real.log (X : ℝ)
        ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left (by simpa using hlogle) (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt hXge.le
  have hKle : K ≤ (49 / 200 : ℝ) * Real.sqrt (X : ℝ) := by
    have hpos : (0 : ℝ) ≤ 200 * K / 49 := by positivity
    have hlt : 200 * K / 49 < Real.sqrt (X : ℝ) := by
      rw [Real.lt_sqrt hpos]
      exact lt_of_lt_of_le hM (by exact_mod_cast hXM)
    linarith
  have hN : (49 / 200 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((apFinset169 X 3 (Ek' 3 (t ^ 6))).card : ℝ) := by
    have hA' := hA X hXa
    have hcard := card_apFinset_four_le_apFinset_k_add249 (X := X) (by norm_num : Nat.Prime 3)
      (k := t ^ 6)
    have hEk : ((Ek' 3 (t ^ 6)).card : ℝ) ≤ K := by
      have h := card_Ek'_le (ℓ := 3) (by norm_num) (pow_ne_zero 6 ht)
      rw [hKdef]
      exact_mod_cast h
    have h1 : (49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((apFinset169 X 3 (Ek' 3 (t ^ 6))).card : ℝ) + K := by
      have hcardR : ((apFinset169 X 3 (E4' 3 (t ^ 6))).card : ℝ) ≤
          ((apFinset169 X 3 (Ek' 3 (t ^ 6))).card : ℝ) + K := by
        have hc : ((apFinset169 X 3 (E4' 3 (t ^ 6))).card : ℝ) ≤
            ((apFinset169 X 3 (Ek' 3 (t ^ 6))).card : ℝ) +
              ((Ek' 3 (t ^ 6)).card : ℝ) := by
          exact_mod_cast hcard
        linarith
      linarith
    have hKle' : K ≤ (49 / 200 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) :=
      hKle.trans (mul_le_mul_of_nonneg_left hXle (by norm_num))
    have hmul : (49 / 100 : ℝ) * (X : ℝ) ≤
        (((apFinset169 X 3 (Ek' 3 (t ^ 6))).card : ℝ) + K) * Real.log (X : ℝ) := by
      have h := mul_le_mul_of_nonneg_right h1 (le_of_lt hlogpos)
      rwa [div_mul_cancel₀ _ hlogpos.ne'] at h
    have hKmul : K * Real.log (X : ℝ) ≤ (49 / 200 : ℝ) * (X : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hKle' (le_of_lt hlogpos)
      rwa [mul_assoc, div_mul_cancel₀ _ hlogpos.ne'] at h
    have hfinal : (49 / 200 : ℝ) * (X : ℝ) ≤
        ((apFinset169 X 3 (Ek' 3 (t ^ 6))).card : ℝ) * Real.log (X : ℝ) := by
      nlinarith [hmul, hKmul]
    exact (div_le_iff₀ hlogpos).mpr hfinal
  exact hN

/-- **O4 core:** if the `ℓ = 3` values are all `1` and the AP count is
`≥ c·X/logX`, then `OrbitKLogFive237 k` is false (the exact floor
`5N²/6` dominates `X√X/(log X)^5`). -/
theorem not_orbitKLogFive237_of_three_floor249 {k : ℤ} (hk : k ≠ 0) {c : ℝ} (hc : 0 < c)
    (hN : ∃ X₁ : ℕ, ∀ X ≥ X₁, c * (X : ℝ) / Real.log (X : ℝ) ≤
      ((apFinset169 X 3 (Ek' 3 k)).card : ℝ))
    (h1 : ∀ X : ℕ, ∀ p ∈ apFinset169 X 3 (Ek' 3 k), powResidueVal169 p 3 k = 1) :
    ¬ OrbitKLogFive237 k := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨Xa, hA⟩ := hN
  set c₀ : ℝ := c ^ 2 * (5 / 6) with hc₀def
  have hc₀pos : (0 : ℝ) < c₀ := by rw [hc₀def]; positivity
  obtain ⟨NX, hNX⟩ := exists_nat_gt ((C / c₀) ^ 2)
  set X : ℕ := max (max (max Xa X₀) 36) NX with hXdef
  have hXa : Xa ≤ X := by
    apply le_trans (le_max_left Xa X₀)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hXX₀ : X₀ ≤ X := by
    apply le_trans (le_max_right Xa X₀)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hX36 : 36 ≤ X := by
    apply le_trans (le_max_right (max Xa X₀) 36)
    exact le_max_left _ _
  have hXN : NX ≤ X := le_max_right _ _
  have hX16 : 16 ≤ X := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hSpos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXposR
  have hmem3 : 3 ∈ levelRange169 X := three_mem_levelRange237B hX36
  have hN3 : c * (X : ℝ) / Real.log (X : ℝ) ≤
      ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) := hA X hXa
  have hfloor3 : ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) ^ 2 * (5 / 6) ≤
      orbitWeighted237 powResidueVal169 X 3 k (Ek' 3 k) := by
    rw [orbitWeighted237_eq_of_forall_powResidueVal_eq_one (by norm_num : 0 < 3) (h1 X)]
    have hstep : ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) ^ 2 *
          (2 * ((3 : ℕ) : ℝ) - 1) / (2 * ((3 : ℕ) : ℝ)) =
        ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) ^ 2 * (5 / 6) := by
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3]
      ring
    rw [hstep]
  have hsumge : orbitWeighted237 powResidueVal169 X 3 k (Ek' 3 k) ≤
      ∑ ℓ ∈ levelRange169 X,
        orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    Finset.single_le_sum
      (f := fun ℓ => orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k))
      (fun ℓ _ => orbitWeighted237_nonneg _ _ _ _ _) hmem3
  have hsq : (c * (X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      ((apFinset169 X 3 (Ek' 3 k)).card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (mul_nonneg hc.le hXnn) hLpos.le) hN3 2
  have hbound := hb X hXX₀
  have hI : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    have h1' : (c * (X : ℝ) / Real.log (X : ℝ)) ^ 2 * (5 / 6) ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
      linarith [hsq, hfloor3, hsumge, hbound]
    have heq : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 =
        (c * (X : ℝ) / Real.log (X : ℝ)) ^ 2 * (5 / 6) := by
      rw [hc₀def]
      ring
    rwa [heq]
  have hI2 : c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hI (pow_nonneg hLpos.le 5)
    have e1 : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 5 =
        c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
      field_simp
    have e2 : (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) *
        (Real.log (X : ℝ)) ^ 5 = C * (X : ℝ) * Real.sqrt (X : ℝ) := by
      field_simp
    rwa [e1, e2] at hmul
  have hSX : c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ C := by
    have hSS : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt hXnn
    have h3 : (c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) *
          ((X : ℝ) * Real.sqrt (X : ℝ)) ≤
        C * ((X : ℝ) * Real.sqrt (X : ℝ)) := by
      calc (c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) *
              ((X : ℝ) * Real.sqrt (X : ℝ))
          = c₀ * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * (X : ℝ) *
              (Real.log (X : ℝ)) ^ 3 := by ring
        _ = c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by rw [hSS]; ring
        _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) := hI2
        _ = C * ((X : ℝ) * Real.sqrt (X : ℝ)) := by ring
    exact le_of_mul_le_mul_right h3 (mul_pos hXposR hSpos)
  have hNX : (NX : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXN
  have hSgt : C / c₀ < Real.sqrt (X : ℝ) := by
    rw [Real.lt_sqrt (div_nonneg hC.le hc₀pos.le)]
    linarith [hNX, hNX]
  have hL3 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog1 3
    simpa using h
  have hgt : C < c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have h1 : C < c₀ * Real.sqrt (X : ℝ) := by
      have heq : c₀ * (C / c₀) = C := mul_div_cancel₀ C hc₀pos.ne'
      calc C = c₀ * (C / c₀) := heq.symm
        _ < c₀ * Real.sqrt (X : ℝ) := mul_lt_mul_of_pos_left hSgt hc₀pos
    have h2 : c₀ * Real.sqrt (X : ℝ) * 1 ≤
        c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hL3 (mul_nonneg hc₀pos.le (Real.sqrt_nonneg _))
    linarith [h1, h2]
  linarith [hSX, hgt]

/-- **O4: `¬ OrbitKLogFive237 (t^6)` for every `t ≠ 0`** (includes `k = 1`
and `k = 4`). -/
theorem not_orbitKLogFive237_sixth_pow237 {t : ℤ} (ht : t ≠ 0) :
    ¬ OrbitKLogFive237 (t ^ 6) :=
  not_orbitKLogFive237_of_three_floor249 (pow_ne_zero 6 ht) (c := 49 / 200) (by norm_num)
    (apFinset169_three_Ek_sixth_card_lower249 ht)
    (fun _ p hp => powResidueVal169_sixth_pow237 t ht hp)

/-- **O4 at `k = 1`:** `¬ OrbitKLogFive237 1` (`1 = 1^6`). -/
theorem not_orbitKLogFive237_one : ¬ OrbitKLogFive237 (1 : ℤ) := by
  have h := not_orbitKLogFive237_sixth_pow237 (t := 1) one_ne_zero
  simpa using h

/-- **O4 propagation:** the choice-free pair is false at every sixth power. -/
theorem not_fourRepChiSq225CF_sixth_pow237 {t : ℤ} (ht : t ≠ 0) :
    ¬ FourRepChiSq225CF (t ^ 6) :=
  fun h => not_orbitKLogFive237_sixth_pow237 ht h.1

end ProofGen.Erdos479
