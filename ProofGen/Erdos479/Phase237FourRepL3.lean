module

public import ProofGen.Erdos479.Phase237RefuteFour
public import ProofGen.Erdos479.Phase237OrbitWithin
public import ProofGen.Erdos479.Phase225SignedAssembly

/-!
# Erdős 479: Phase 237 -- the exact `ℓ = 3` evaluation of the `a = 4` statistic

## Target

`research/wave3/DISC_F_shortest_path.md`, ranked target 9 ("One `a = 4`
proposition for all `k`: the `ℓ = 3` case") and
`research/wave2/DISC_B_kummer.md`, Idea 4 (`k`-independence of the `a = 4` half).

## The exact `ℓ = 3` readout

At the prime level `ℓ = 3` the repaired `a = 4` statistic of Phase 225 is
`chiRepFour225 X 3 k = ∑_{v∈μ₃}(N_v − N/3)²`, where `N_v` are the class counts
and `N = N₁ + N_ω + N_{ω²}`.  It has the exact form

`chiRepFour225 X 3 k = (3/2)(N₁ − N/3)² + (1/2)D²`,  `D = N_ω − N_{ω²}`,

proved in Phase 226 (`chiRepFour225_three_eq_adev_diff226`) and identified in
Phase 237 with the orbit and within-orbit parts of the `μ₃` Pearson statistic
(`orbitWeightedFour_three237`, `withinOrbitFour_three237`).  Here `N₁` is the
`d = 1` class count, equal to the nonexceptional split count of `M4 3 k`
(`residueCount221_powResidueVal169_one237`).

## What is proved here

1. The exact evaluation in the Phase 237 vocabulary (`orbitWeightedFour237`,
   `withinOrbitFour237`) and with `N₁` written as the `d = 1` class count and
   as the split-prime count (§1).
2. `k`-independence of the elementary counts for `k ≠ 0`, from
   `apFinset169_eq_of_subset_pair237` (§1).
3. The exact splitting of the master-scale proposition
   `FourRepChiSq225 k ↔ FourRepChiSq225Three k ∧ FourRepChiSq225Rest k`, where
   `FourRepChiSq225Three` is the exact `ℓ = 3` condition -- equivalent to
   Phase 226's `CubicChiThree226`, hence to
   `CubicAdevFourScale226 k ∧ CubicDiffFourScale226 k` -- and
   `FourRepChiSq225Rest` is the general-`ℓ` aggregate (§2, §3).
4. Both factors are fed through the level Cauchy–Schwarz arithmetic
   (`sum_sqrt_le_sqrt_card_mul221`, `dyadic_arith221`), and both are shown to
   be implied by the existing weak-scale inputs (§3, §4).

## What remains

`FourRepChiSq225Three k` (the cubic Adev/Diff rates at `ℓ = 3`) and
`FourRepChiSq225Rest k` are both open; by the splitting they are exactly the two
halves of `FourRepChiSq225`, which is one proposition for all `k ≠ 0`
(`fourRepChiSq225_iff237`).  Erdős 479 is **OPEN**; nothing here proves an
infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The exact `ℓ = 3` evaluation -/

/-- **The `ℓ = 3` readout of the Phase 237 orbit decomposition:**
`chiRepFour225 X 3 k` is the sum of its orbit and within-orbit parts. -/
theorem chiRepFour225_three_eq_withinOrbitFour_add_orbitWeightedFour237
    (X : ℕ) (k : ℤ) :
    chiRepFour225 X 3 k =
      withinOrbitFour237 X 3 k + orbitWeightedFour237 X 3 k :=
  chiRepFour225_eq_withinOrbitFour_add_orbitWeightedFour237
    (by norm_num) k X

/-- **Exact `ℓ = 3` evaluation in elementary counts:** with `N₁` the `d = 1`
class count, `N` the AP count and `D = N_ω − N_{ω²}`,
`chiRepFour225 X 3 k = (3/2)(N₁ − N/3)² + (1/2)D²`. -/
theorem chiRepFour225_three_eq_residueCount237 (X : ℕ) (k : ℤ) :
    chiRepFour225 X 3 k =
      (3 / 2) * (residueCount221 powResidueVal169 X 3 (4 : ℤ) (E4' 3 k) 1 -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        (1 / 2) * (cubeDiff225 X k) ^ 2 := by
  rw [chiRepFour225_three_eq_adev_diff226,
    ← residueCount221_three_eq_cubeCount226 (X := X) (k := k) (1 : ℂ)]

/-- **Exact `ℓ = 3` evaluation with the split-prime count:** for `k ≠ 0` the
class count `N₁` is `#(splitPrimesLe (M4 3 k) X \ E4' 3 k)`
(`residueCount221_powResidueVal169_one237`). -/
theorem chiRepFour225_three_eq_splitCount237 {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    chiRepFour225 X 3 k =
      (3 / 2) * (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        (1 / 2) * (cubeDiff225 X k) ^ 2 := by
  rw [chiRepFour225_three_eq_residueCount237,
    residueCount221_powResidueVal169_one_four237 (by norm_num) hk X]

/-- **The `ℓ = 3` AP finset is `k`-independent** for `k ≠ 0`: `E4' 3 k ⊆ {2, 3}`
and no AP prime is `2` or `3` (`apFinset169_eq_of_subset_pair237`). -/
theorem apFinset169_three_eq237 {X : ℕ} {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    apFinset169 X 3 (E4' 3 k) = apFinset169 X 3 (E4' 3 k') := by
  rw [apFinset169_eq_of_subset_pair237 (by norm_num) (E4'_subset (by norm_num) hk),
    apFinset169_eq_of_subset_pair237 (by norm_num) (E4'_subset (by norm_num) hk')]

/-- **The `ℓ = 3` fibre counts are `k`-independent** for `k ≠ 0`. -/
theorem cubeCount225_eq237 {X : ℕ} {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (v : ℂ) : cubeCount225 X k v = cubeCount225 X k' v := by
  classical
  unfold cubeCount225
  rw [apFinset169_three_eq237 hk hk']

/-- **The cube difference `D = N_ω − N_{ω²}` is `k`-independent** for
`k ≠ 0`. -/
theorem cubeDiff225_eq237 {X : ℕ} {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    cubeDiff225 X k = cubeDiff225 X k' := by
  unfold cubeDiff225
  rw [cubeCount225_eq237 hk hk' omega220, cubeCount225_eq237 hk hk' (omega220 ^ 2)]

/-! ## 2. The `ℓ = 3` summand inside the level sum -/

/-- **`3` is a level for `X ≥ 16`:** `√X ≥ 3` and `log X ≥ 1`
(`one_le_log_of_ge_sixteen221`). -/
theorem three_mem_levelRange169237 {X : ℕ} (hX : 16 ≤ X) : 3 ∈ levelRange169 X := by
  rw [mem_levelRange169]
  refine ⟨le_rfl, by omega, by norm_num, ?_⟩
  have hsqrt : (3 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h : (9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 9 ≤ X)
    have h3 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h3]
    exact Real.sqrt_le_sqrt h
  have hlog : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX
  calc (3 : ℝ) = 3 * 1 := by norm_num
    _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul hsqrt hlog (by norm_num) (Real.sqrt_nonneg _)

/-- **The `ℓ = 3` summand is at most the level sum** (all summands are
nonnegative). -/
theorem chiRepFour225_three_le_sum237 {X : ℕ} (hX : 16 ≤ X) (k : ℤ) :
    chiRepFour225 X 3 k ≤ ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k :=
  Finset.single_le_sum (f := fun ℓ => chiRepFour225 X ℓ k)
    (fun ℓ _ => chiRepFour225_nonneg X ℓ k) (three_mem_levelRange169237 hX)

/-- **The level sum splits at `ℓ = 3`.** -/
theorem sum_levelRange_eq_three_add_erase237 {X : ℕ} (hX : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) =
      chiRepFour225 X 3 k +
        ∑ ℓ ∈ (levelRange169 X).erase 3, chiRepFour225 X ℓ k := by
  have h := Finset.sum_erase_add (s := levelRange169 X)
    (f := fun ℓ => chiRepFour225 X ℓ k) (three_mem_levelRange169237 hX)
  linarith

/-! ## 3. Splitting `FourRepChiSq225` into its `ℓ = 3` and general parts -/

/-- **The `ℓ = 3` part of `FourRepChiSq225` (Phase 237; open/named):** the
exact `ℓ = 3` summand, `(3/2)(N₁ − N/3)² + (1/2)D²`, is
`O(X√X/(log X)⁶)`.  Equivalent to Phase 226's `CubicChiThree226`, hence to
`CubicAdevFourScale226 k ∧ CubicDiffFourScale226 k`. -/
def FourRepChiSq225Three (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (3 / 2) * ((cubeCount225 X k 1 : ℝ) -
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
      (1 / 2) * (cubeDiff225 X k) ^ 2 ≤
    C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **The general-`ℓ` part of `FourRepChiSq225` (Phase 237; open/named):** the
sum over all prime levels `ℓ ≠ 3` is `O(X√X/(log X)⁶)`.  A per-level uniform
version would be stronger (`UniformEquidFour229`-type); this aggregate is the
exact complement of the `ℓ = 3` summand. -/
def FourRepChiSq225Rest (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (levelRange169 X).erase 3, chiRepFour225 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Exact splitting of `FourRepChiSq225` at `ℓ = 3`:** the master-scale
`a = 4` bound is exactly the pair (exact `ℓ = 3` condition) ∧ (general `ℓ`
aggregate), using `3 ∈ levelRange169 X` for `X ≥ 16`. -/
theorem fourRepChiSq225_iff_three_and_rest237 {k : ℤ} :
    FourRepChiSq225 k ↔ FourRepChiSq225Three k ∧ FourRepChiSq225Rest k := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    constructor
    · refine ⟨C, hC, max X₀ 16, fun X hX => ?_⟩
      have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
      have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
      have hle := chiRepFour225_three_le_sum237 hX16 k
      rw [chiRepFour225_three_eq_adev_diff226] at hle
      exact le_trans hle (hb X hX₀)
    · refine ⟨C, hC, X₀, fun X hX => ?_⟩
      refine le_trans ?_ (hb X hX)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun ℓ _ _ => chiRepFour225_nonneg X ℓ k)
  · rintro ⟨⟨C₁, hC₁, X₁, hb₁⟩, ⟨C₂, hC₂, X₂, hb₂⟩⟩
    refine ⟨C₁ + C₂, by linarith, max (max X₁ X₂) 16, fun X hX => ?_⟩
    have hX₁ : X₁ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
    have hX₂ : X₂ ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
    have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
    have h1 := hb₁ X hX₁
    have h2 := hb₂ X hX₂
    have heq : (C₁ + C₂) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 =
        C₁ * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 +
        C₂ * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
    rw [heq, sum_levelRange_eq_three_add_erase237 hX16 k,
      chiRepFour225_three_eq_adev_diff226]
    linarith

/-- **`k`-independence of the general-`ℓ` aggregate:** the erase-sum is the
same for every `k ≠ 0` (`chiRepFour225_eq237` per level). -/
theorem sum_erase_three_eq237 {X : ℕ} {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    (∑ ℓ ∈ (levelRange169 X).erase 3, chiRepFour225 X ℓ k) =
      ∑ ℓ ∈ (levelRange169 X).erase 3, chiRepFour225 X ℓ k' :=
  Finset.sum_congr rfl fun _ℓ hℓ =>
    chiRepFour225_eq237
      (mem_levelRange169.mp (Finset.mem_of_mem_erase hℓ)).2.2.1 hk hk'

/-- **`k`-independence of the `ℓ = 3` condition** with the same constants. -/
theorem fourRepChiSq225Three_iff237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    FourRepChiSq225Three k ↔ FourRepChiSq225Three k' := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    have heq : ((3 / 2) * ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        (1 / 2) * (cubeDiff225 X k) ^ 2) =
      ((3 / 2) * ((cubeCount225 X k' 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k')).card : ℝ) / 3) ^ 2 +
        (1 / 2) * (cubeDiff225 X k') ^ 2) := by
      rw [← chiRepFour225_three_eq_adev_diff226 (X := X) (k := k),
        ← chiRepFour225_three_eq_adev_diff226 (X := X) (k := k')]
      exact chiRepFour225_eq237 (by norm_num) hk hk'
    rw [← heq]
    exact hb X hX
  · rintro ⟨C, hC, X₀, hb⟩
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    have heq : ((3 / 2) * ((cubeCount225 X k' 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k')).card : ℝ) / 3) ^ 2 +
        (1 / 2) * (cubeDiff225 X k') ^ 2) =
      ((3 / 2) * ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        (1 / 2) * (cubeDiff225 X k) ^ 2) := by
      rw [← chiRepFour225_three_eq_adev_diff226 (X := X) (k := k'),
        ← chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)]
      exact chiRepFour225_eq237 (by norm_num) hk' hk
    rw [← heq]
    exact hb X hX

/-- **`k`-independence of the general-`ℓ` aggregate** with the same constants. -/
theorem fourRepChiSq225Rest_iff237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    FourRepChiSq225Rest k ↔ FourRepChiSq225Rest k' := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by
      rw [← sum_erase_three_eq237 hk hk']
      exact hb X hX⟩
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by
      rw [← sum_erase_three_eq237 hk' hk]
      exact hb X hX⟩

/-- **The `ℓ = 3` condition is Phase 226's `CubicChiThree226`.** -/
theorem fourRepChiSq225Three_iff_cubicChiThree226_237 (k : ℤ) :
    FourRepChiSq225Three k ↔ CubicChiThree226 k := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by
      rw [chiRepFour225_three_eq_adev_diff226]
      exact hb X hX⟩
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by
      rw [← chiRepFour225_three_eq_adev_diff226]
      exact hb X hX⟩

/-- **The `ℓ = 3` condition is exactly the pair of Phase 226 cubic inputs**
(the `N₁`-deviation and the cube difference `D²`):
`FourRepChiSq225Three k ↔ CubicAdevFourScale226 k ∧ CubicDiffFourScale226 k`
(`cubicChiThree226_iff226`). -/
theorem fourRepChiSq225Three_iff_cubicAdevDiff226_237 (k : ℤ) :
    FourRepChiSq225Three k ↔
      CubicAdevFourScale226 k ∧ CubicDiffFourScale226 k :=
  (fourRepChiSq225Three_iff_cubicChiThree226_237 k).trans
    (cubicChiThree226_iff226 (k := k))

/-- **The weak `ℓ = 3` input implies the master-scale `ℓ = 3` condition:**
`X·log X ≤ X√X/(log X)⁶` eventually (`scale228_le_master_eventually228`).
So `FourRepChiSq225Three` is weaker than Phase 229's `CubicChiThreeWeak229`. -/
theorem fourRepChiSq225Three_of_cubicChiThreeWeak229_237 {k : ℤ}
    (h : CubicChiThreeWeak229 k) : FourRepChiSq225Three k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  obtain ⟨X₁, hX₁⟩ := scale228_le_master_eventually228
  refine ⟨C, hC, max X₀ X₁, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX₁' : X₁ ≤ X := (le_max_right _ _).trans hX
  have h2 : C * scale228 X ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have h := mul_le_mul_of_nonneg_left (hX₁ X hX₁') hC.le
    unfold scale228 at h ⊢
    calc C * ((X : ℝ) * Real.log (X : ℝ))
        ≤ C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := h
      _ = C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
  rw [← chiRepFour225_three_eq_adev_diff226]
  exact le_trans (hb X hX₀) h2

/-- **The weak summed `a = 4` input implies the general-`ℓ` aggregate:**
`SummedChiRepFour229 k → FourRepChiSq225Rest k` by the scale domination
(`scale228_le_master_eventually228`). -/
theorem fourRepChiSq225Rest_of_summedChiRepFour229_237 {k : ℤ}
    (h : SummedChiRepFour229 k) : FourRepChiSq225Rest k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  obtain ⟨X₁, hX₁⟩ := scale228_le_master_eventually228
  refine ⟨C, hC, max X₀ X₁, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX₁' : X₁ ≤ X := (le_max_right _ _).trans hX
  have hsub : (∑ ℓ ∈ (levelRange169 X).erase 3, chiRepFour225 X ℓ k) ≤
      ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun ℓ _ _ => chiRepFour225_nonneg X ℓ k)
  have h2 : C * scale228 X ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have h := mul_le_mul_of_nonneg_left (hX₁ X hX₁') hC.le
    unfold scale228 at h ⊢
    calc C * ((X : ℝ) * Real.log (X : ℝ))
        ≤ C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := h
      _ = C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
  exact le_trans hsub (le_trans (hb X hX₀) h2)

/-! ## 4. The `ℓ = 3` factor through the level Cauchy–Schwarz arithmetic -/

/-- **The `ℓ = 3` factor at the level Cauchy–Schwarz scale:** if the single
summand is `≤ C·X√X/(log X)⁶`, then `√(chiRepFour225 X 3 k) ≤
2√(2C)·X/(log X)²` (`dyadic_arith221` with level count `1`). -/
theorem sqrt_chiRepThree_le237 {X : ℕ} {C : ℝ} (hC : 0 ≤ C) (hX : 16 ≤ X)
    {k : ℤ} (h : chiRepFour225 X 3 k ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :
    Real.sqrt (chiRepFour225 X 3 k) ≤
      (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX
  have hsq : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
  have hcard : (1 : ℝ) ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have h3nn : (0 : ℝ) ≤ chiRepFour225 X 3 k := chiRepFour225_nonneg X 3 k
  have hscale : (0 : ℝ) ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) /
      (Real.log (X : ℝ)) ^ 6 :=
    div_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg X))
      (Real.sqrt_nonneg _)) (pow_nonneg (by linarith) 6)
  have hda := dyadic_arith221 (X := (X : ℝ)) (C := C) (cardR := 1)
    (sum4 := chiRepFour225 X 3 k) (sumk := 0)
    (Nat.cast_nonneg X) hC hlog1 hcard (by norm_num) h3nn (le_refl 0) h hscale
  simpa using hda

/-- **The `ℓ = 3` factor of the level Cauchy–Schwarz is `X/(log X)²`-bounded**
under `FourRepChiSq225Three`. -/
theorem fourRepChiSq225Three_sqrt237 {k : ℤ} (h : FourRepChiSq225Three k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      Real.sqrt (chiRepFour225 X 3 k) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  have h2C : (0 : ℝ) < 2 * C := by linarith
  refine ⟨2 * Real.sqrt (2 * C), mul_pos two_pos (Real.sqrt_pos.mpr h2C),
    max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have h3 : chiRepFour225 X 3 k ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    rw [chiRepFour225_three_eq_adev_diff226]
    exact hb X hX₀
  exact sqrt_chiRepThree_le237 hC.le hX16 h3

/-- **The general-`ℓ` part of the `√`-sum is `X/(log X)²`-bounded** under
`FourRepChiSq225Rest`: Cauchy–Schwarz in the level index
(`sum_sqrt_le_sqrt_card_mul221`) followed by the dyadic arithmetic
(`dyadic_arith221`, level count `card_levelRange169_le`). -/
theorem fourRepChiSq225Rest_sqrt237 {k : ℤ} (h : FourRepChiSq225Rest k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ (levelRange169 X).erase 3, Real.sqrt (chiRepFour225 X ℓ k)) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  have h2C : (0 : ℝ) < 2 * C := by linarith
  refine ⟨2 * Real.sqrt (2 * C), mul_pos two_pos (Real.sqrt_pos.mpr h2C),
    max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : (((levelRange169 X).erase 3).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    refine le_trans ?_ (card_levelRange169_le X hX16)
    exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
  have hsum : (∑ ℓ ∈ (levelRange169 X).erase 3, chiRepFour225 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := hb X hX₀
  have hsumnn : (0 : ℝ) ≤ ∑ ℓ ∈ (levelRange169 X).erase 3, chiRepFour225 X ℓ k :=
    Finset.sum_nonneg fun ℓ _ => chiRepFour225_nonneg X ℓ k
  have hscale : (0 : ℝ) ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) /
      (Real.log (X : ℝ)) ^ 6 :=
    div_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg X))
      (Real.sqrt_nonneg _)) (pow_nonneg (by linarith) 6)
  have hcs := sum_sqrt_le_sqrt_card_mul221 (s := (levelRange169 X).erase 3)
    (f := fun ℓ => chiRepFour225 X ℓ k) (fun ℓ _ => chiRepFour225_nonneg X ℓ k)
  have hda := dyadic_arith221 (X := (X : ℝ)) (C := C)
    (cardR := (((levelRange169 X).erase 3).card : ℝ))
    (sum4 := ∑ ℓ ∈ (levelRange169 X).erase 3, chiRepFour225 X ℓ k) (sumk := 0)
    (Nat.cast_nonneg X) hC.le hlog1 hcard (Nat.cast_nonneg _) hsumnn (le_refl 0)
    hsum hscale
  calc (∑ ℓ ∈ (levelRange169 X).erase 3, Real.sqrt (chiRepFour225 X ℓ k))
      ≤ Real.sqrt ((((levelRange169 X).erase 3).card : ℝ) *
          ∑ ℓ ∈ (levelRange169 X).erase 3, chiRepFour225 X ℓ k) := hcs
    _ ≤ (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        simpa using hda

end ProofGen.Erdos479
