module

public import ProofGen.Erdos479.Phase53LocalFactor

/-!
# Erdős Problem 479: Phase 239 — the base-2 Kummer tower `K2MN`

`K2MN m n k = ℚ(ζ_l, 2^{1/m}, k^{1/n})`, `l = lcm m n`, realised in the
ambient field `ℂ` next to the base-4 field
`KMN m n k = ℚ(ζ_{2l}, 4^{1/(2m)}, k^{1/(2n)})` of Phase 53
(`research/wave6/ODD_TOWER_DESIGN.md` §1, target T2).

## Targets

1. `k2MN_le_KMN239 : K2MN m n k ≤ KMN m n k` — unconditional inclusion.
2. `finrank_fcyc2_239 : [Fcyc2 : ℚ] = Nat.totient l`, with
   `Fcyc2 = ℚ(ζ_l)` inside `K2MN`.
3. `finrank_KMN_over_K2MN_le_four239 : [KMN : K2MN] ≤ 4`.
4. `finrank_KMN_over_K2MN_le_two239 (hζ : ζ_{2l} ∈ K2MN) : [KMN : K2MN] ≤ 2`.

The index bounds are proved by the two-square-root tower
`K2MN ≤ K2MN⟮β⟯ ≤ KMN` where `β = k^{1/(2n)}` satisfies `β² = k^{1/n}`
and `ζ_{2l}` satisfies `ζ_{2l}² = ζ_l`; see
`research/wave6/ODD_TOWER_DESIGN.md` §2.3.  No infinitude claim is made:
Erdős 479 is **OPEN**.

## Statement adaptations

The design memo states the index bounds with `[NumberField …]` and
nonzeroness hypotheses.  None of them is used by the tower argument, so
the theorems here are stated in the strongest (hypothesis-free) form;
the `Algebra` structure on `KMN` over `K2MN` is the canonical one induced
by the inclusion (`IntermediateField.inclusion`).  In the `≤ 2` case the
memo's hypothesis `ζ_{2l} ∈ K2MN` is kept verbatim.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField

/-! ## 1. The field `K2MN = ℚ(ζ_l, 2^{1/m}, k^{1/n})` -/

/-- The canonical `m`-th root of `2` in `ℂ`. -/
noncomputable def twoC (m : ℕ) : ℂ :=
  Complex.exp (Complex.log (2 : ℂ) / (m : ℂ))

/-- The canonical `n`-th root of `k` in `ℂ`. -/
noncomputable def kC (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.log (k : ℂ) / (n : ℂ))

/-- A primitive `l`-th root of unity, encoded from the existing `zetaC`
(`zetaC l` is a primitive `2l`-th root). -/
noncomputable def zeta2C (l : ℕ) : ℂ :=
  zetaC l ^ 2

/-- `K2MN m n k = ℚ(ζ_l, 2^{1/m}, k^{1/n})`, `l = lcm m n`. -/
noncomputable def K2MN (m n : ℕ) (k : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {zeta2C (Nat.lcm m n), twoC m, kC n k}

/-! ## 2. Glue with the base-4 generators -/

/-- `log 4 = 2 log 2` in `ℂ`. -/
theorem complex_log_four : Complex.log (4 : ℂ) = 2 * Complex.log (2 : ℂ) := by
  have h2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  have h4 : Complex.log (4 : ℂ) = (Real.log 4 : ℂ) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h2, h4, hlog]
  push_cast
  ring

/-- `α = 4^{1/(2m)}` is literally `2^{1/m}`. -/
theorem twoC_eq_alphaC (m : ℕ) : twoC m = alphaC m := by
  unfold twoC alphaC
  rw [complex_log_four]
  congr 1
  rw [show ((2 * m : ℕ) : ℂ) = 2 * (m : ℂ) by push_cast; ring]
  exact (mul_div_mul_left (Complex.log 2) (m : ℂ) (by norm_num : (2 : ℂ) ≠ 0)).symm

/-- `k^{1/n}` is the square of `k^{1/(2n)}`. -/
theorem kC_eq_betaC_sq (n : ℕ) (k : ℤ) : kC n k = betaC n k ^ 2 := by
  unfold kC betaC
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [show ((2 * n : ℕ) : ℂ) = 2 * (n : ℂ) by push_cast; ring]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring

/-- `K2MN` sits inside `KMN` (unconditional). -/
theorem k2MN_le_KMN239 (m n : ℕ) (k : ℤ) : K2MN m n k ≤ KMN m n k := by
  rw [K2MN, IntermediateField.adjoin_le_iff]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact pow_mem (IntermediateField.subset_adjoin ℚ _ (by simp)) 2
  · exact twoC_eq_alphaC m ▸ IntermediateField.subset_adjoin ℚ _ (by simp)
  · exact kC_eq_betaC_sq n k ▸ pow_mem (IntermediateField.subset_adjoin ℚ _ (by simp)) 2

/-! ## 3. Internal generators and the cyclotomic subfield `Fcyc2 = ℚ(ζ_l)` -/

/-- `ζ_l` as an element of `K2MN`. -/
noncomputable def zeta2K (m n : ℕ) (k : ℤ) : K2MN m n k :=
  ⟨zeta2C (Nat.lcm m n), IntermediateField.subset_adjoin ℚ _ (by simp)⟩

/-- `2^{1/m}` as an element of `K2MN`. -/
noncomputable def twoK (m n : ℕ) (k : ℤ) : K2MN m n k :=
  ⟨twoC m, IntermediateField.subset_adjoin ℚ _ (by simp)⟩

/-- `k^{1/n}` as an element of `K2MN`. -/
noncomputable def kK (m n : ℕ) (k : ℤ) : K2MN m n k :=
  ⟨kC n k, IntermediateField.subset_adjoin ℚ _ (by simp)⟩

/-- The cyclotomic subfield `ℚ(ζ_l)` inside `K2MN`. -/
noncomputable def Fcyc2 (m n : ℕ) (k : ℤ) : IntermediateField ℚ (K2MN m n k) :=
  IntermediateField.adjoin ℚ {zeta2K m n k}

theorem zeta2C_prim {l : ℕ} (hl : l ≠ 0) : IsPrimitiveRoot (zeta2C l) l :=
  (zetaC_prim hl).pow (by omega) (by ring)

theorem zeta2K_prim {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ) :
    IsPrimitiveRoot (zeta2K m n k) (Nat.lcm m n) := by
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hC := zeta2C_prim hl
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    simp [zeta2K, hC.pow_eq_one]
  · intro j hj
    apply hC.dvd_of_pow_eq_one
    have h := congrArg Subtype.val hj
    simpa [zeta2K] using h

theorem isCyclotomicExtension_fcyc2 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ) :
    IsCyclotomicExtension {Nat.lcm m n} ℚ (Fcyc2 m n k) := by
  have : NeZero (Nat.lcm m n) := by
    have h1 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
    exact ⟨h1⟩
  exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
    (Nat.lcm m n) ℚ (K2MN m n k) (Fcyc2 m n k) (zeta2K_prim hm hn k)).mpr rfl

/-- **[Fcyc2 : ℚ] = φ(l)** where `Fcyc2 = ℚ(ζ_l)`, `l = lcm m n`. -/
theorem finrank_fcyc2_239 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ) :
    Module.finrank ℚ (Fcyc2 m n k) = (Nat.lcm m n).totient := by
  have : IsCyclotomicExtension {Nat.lcm m n} ℚ (Fcyc2 m n k) :=
    isCyclotomicExtension_fcyc2 hm hn k
  have : NeZero (Nat.lcm m n) := ⟨by simp [Nat.lcm_eq_zero_iff, hm, hn]⟩
  exact IsCyclotomicExtension.Rat.finrank (Nat.lcm m n) (Fcyc2 m n k)

/-! ## 4. The index `[KMN : K2MN]`

`K2MN` is a subfield of `KMN`, so `KMN` is a `K2MN`-algebra through the
inclusion.  The two extra generators of `KMN` over `K2MN` are the
square roots `β = k^{1/(2n)}` (of `k^{1/n}`) and `ζ_{2l}` (of `ζ_l`),
which gives `[KMN : K2MN] ≤ 2 · 2 = 4`, and `≤ 2` once `ζ_{2l}` is
already in `K2MN`. -/

section Index

variable {m n : ℕ} {k : ℤ}

/-- The canonical `Algebra` structure of `KMN` over the subfield `K2MN`,
induced by the inclusion (local to this file). -/
noncomputable local instance algebra239 : Algebra (K2MN m n k) (KMN m n k) :=
  (IntermediateField.inclusion (k2MN_le_KMN239 m n k)).toAlgebra

/-- Compatibility of the three algebra structures `ℚ → K2MN → KMN`. -/
local instance isScalarTower239 : IsScalarTower ℚ (K2MN m n k) (KMN m n k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- `ζ_{2l}² = ζ_l` in the tower. -/
theorem zetaK_sq239 (m n : ℕ) (k : ℤ) :
    (zetaK m n k) ^ 2 = algebraMap (K2MN m n k) (KMN m n k) (zeta2K m n k) := rfl

/-- `β² = k^{1/n}` in the tower. -/
theorem betaK_sq239 (m n : ℕ) (k : ℤ) :
    (betaK m n k) ^ 2 = algebraMap (K2MN m n k) (KMN m n k) (kK m n k) := by
  apply Subtype.ext
  show (betaC n k) ^ 2 = kC n k
  exact (kC_eq_betaC_sq n k).symm

/-- `α = 4^{1/(2m)} = 2^{1/m}` lies in `K2MN`. -/
theorem alphaK_eq239 (m n : ℕ) (k : ℤ) :
    alphaK m n k = algebraMap (K2MN m n k) (KMN m n k) (twoK m n k) := by
  apply Subtype.ext
  show alphaC m = twoC m
  exact (twoC_eq_alphaC m).symm

/-- `KMN = ℚ(ζ_{2l}, α, β)` generated by the three internal elements. -/
theorem adjoin_zetaK_alphaK_betaK_eq_top239 (m n : ℕ) (k : ℤ) :
    IntermediateField.adjoin ℚ
      ({zetaK m n k, alphaK m n k, betaK m n k} : Set (KMN m n k)) = ⊤ := by
  have hmap : (IntermediateField.adjoin ℚ
      ({zetaK m n k, alphaK m n k, betaK m n k} : Set (KMN m n k))).map
        (KMN m n k).val = KMN m n k := by
    apply le_antisymm
    · intro z hz
      obtain ⟨x, -, rfl⟩ := (IntermediateField.mem_map _).mp hz
      exact x.2
    · show IntermediateField.adjoin ℚ
        ({zetaC (Nat.lcm m n), alphaC m, betaC n k} : Set ℂ) ≤ _
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      refine (IntermediateField.mem_map _).mpr ?_
      rcases hz with rfl | rfl | rfl
      · exact ⟨zetaK m n k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      · exact ⟨alphaK m n k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      · exact ⟨betaK m n k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
  rw [eq_top_iff]
  intro y _
  have hymem : (y : ℂ) ∈ (IntermediateField.adjoin ℚ
      ({zetaK m n k, alphaK m n k, betaK m n k} : Set (KMN m n k))).map
        (KMN m n k).val := by
    rw [hmap]
    exact y.2
  obtain ⟨x, hx, hval⟩ := (IntermediateField.mem_map _).mp hymem
  have hxy : x = y := Subtype.ext hval
  rw [← hxy]
  exact hx

/-- Over `K2MN`, the two generators `β` and `ζ_{2l}` already generate
`KMN` (since `α = 2^{1/m} ∈ K2MN`). -/
theorem adjoin_pair_eq_top239 (m n : ℕ) (k : ℤ) :
    IntermediateField.adjoin (K2MN m n k)
      ({betaK m n k, zetaK m n k} : Set (KMN m n k)) = ⊤ := by
  have h3 : IntermediateField.adjoin (K2MN m n k)
      ({zetaK m n k, alphaK m n k, betaK m n k} : Set (KMN m n k)) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ
      (adjoin_zetaK_alphaK_betaK_eq_top239 m n k)
  have hα : alphaK m n k ∈ IntermediateField.adjoin (K2MN m n k)
      ({betaK m n k, zetaK m n k} : Set (KMN m n k)) := by
    rw [alphaK_eq239]
    exact IntermediateField.algebraMap_mem _ _
  have hsub : ({zetaK m n k, alphaK m n k, betaK m n k} : Set (KMN m n k)) ⊆
      (IntermediateField.adjoin (K2MN m n k)
        {betaK m n k, zetaK m n k} : Set (KMN m n k)) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · exact hα
    · exact IntermediateField.subset_adjoin _ _ (by simp)
  have hle : IntermediateField.adjoin (K2MN m n k)
      ({zetaK m n k, alphaK m n k, betaK m n k} : Set (KMN m n k)) ≤
      IntermediateField.adjoin (K2MN m n k) ({betaK m n k, zetaK m n k} : Set (KMN m n k)) :=
    IntermediateField.adjoin_le_iff.mpr hsub
  have hge : IntermediateField.adjoin (K2MN m n k)
      ({betaK m n k, zetaK m n k} : Set (KMN m n k)) ≤
      IntermediateField.adjoin (K2MN m n k)
        ({zetaK m n k, alphaK m n k, betaK m n k} : Set (KMN m n k)) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · exact IntermediateField.subset_adjoin _ _ (by simp)
  exact (le_antisymm hge hle).trans h3

/-- `[K2MN⟮β⟯ : K2MN] ≤ 2`: `β` is a root of `X² - k^{1/n}`. -/
theorem finrank_adjoin_betaK_le_two239 (m n : ℕ) (k : ℤ) :
    Module.finrank (K2MN m n k)
      (IntermediateField.adjoin (K2MN m n k) {betaK m n k}) ≤ 2 := by
  have hmonic : (X ^ 2 - C (kK m n k) : (K2MN m n k)[X]).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hβ_int : IsIntegral (K2MN m n k) (betaK m n k) :=
    ⟨X ^ 2 - C (kK m n k), hmonic, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, betaK_sq239,
        sub_self]⟩
  rw [IntermediateField.adjoin.finrank hβ_int]
  have hdvd : minpoly (K2MN m n k) (betaK m n k) ∣ X ^ 2 - C (kK m n k) := by
    apply minpoly.dvd
    rw [map_sub, map_pow, aeval_X, aeval_C, betaK_sq239, sub_self]
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hmonic.ne_zero
  rwa [Polynomial.natDegree_X_pow_sub_C] at hdeg

/-- `[K2MN⟮ζ_{2l}⟯ : K2MN] ≤ 2`: `ζ_{2l}` is a root of `X² - ζ_l`. -/
theorem finrank_adjoin_zetaK_le_two239 (m n : ℕ) (k : ℤ) :
    Module.finrank (K2MN m n k)
      (IntermediateField.adjoin (K2MN m n k) {zetaK m n k}) ≤ 2 := by
  have hmonic : (X ^ 2 - C (zeta2K m n k) : (K2MN m n k)[X]).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hζ_int : IsIntegral (K2MN m n k) (zetaK m n k) :=
    ⟨X ^ 2 - C (zeta2K m n k), hmonic, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, zetaK_sq239,
        sub_self]⟩
  rw [IntermediateField.adjoin.finrank hζ_int]
  have hdvd : minpoly (K2MN m n k) (zetaK m n k) ∣ X ^ 2 - C (zeta2K m n k) := by
    apply minpoly.dvd
    rw [map_sub, map_pow, aeval_X, aeval_C, zetaK_sq239, sub_self]
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hmonic.ne_zero
  rwa [Polynomial.natDegree_X_pow_sub_C] at hdeg

/-- **[KMN : K2MN] ≤ 4** (unconditional). -/
theorem finrank_KMN_over_K2MN_le_four239 (m n : ℕ) (k : ℤ) :
    Module.finrank (K2MN m n k) (KMN m n k) ≤ 4 := by
  have hpair : ({betaK m n k} ∪ {zetaK m n k} : Set (KMN m n k)) =
      {betaK m n k, zetaK m n k} := by
    ext x
    simp [or_comm]
  have hsup : IntermediateField.adjoin (K2MN m n k) {betaK m n k} ⊔
      IntermediateField.adjoin (K2MN m n k) {zetaK m n k} = ⊤ := by
    rw [← IntermediateField.adjoin_union, hpair, adjoin_pair_eq_top239 m n k]
  have h := IntermediateField.finrank_sup_le
    (K := K2MN m n k) (L := KMN m n k)
    (IntermediateField.adjoin (K2MN m n k) {betaK m n k})
    (IntermediateField.adjoin (K2MN m n k) {zetaK m n k})
  rw [hsup, IntermediateField.finrank_top'] at h
  have h1 := finrank_adjoin_betaK_le_two239 m n k
  have h2 := finrank_adjoin_zetaK_le_two239 m n k
  calc Module.finrank (K2MN m n k) (KMN m n k)
      ≤ Module.finrank (K2MN m n k) (IntermediateField.adjoin (K2MN m n k) {betaK m n k}) *
        Module.finrank (K2MN m n k) (IntermediateField.adjoin (K2MN m n k) {zetaK m n k}) := h
    _ ≤ 2 * 2 := Nat.mul_le_mul h1 h2
    _ = 4 := by norm_num

/-- **[KMN : K2MN] ≤ 2** when `ζ_{2l} ∈ K2MN`. -/
theorem finrank_KMN_over_K2MN_le_two239 {m n : ℕ} {k : ℤ}
    (hζ : zetaC (Nat.lcm m n) ∈ K2MN m n k) :
    Module.finrank (K2MN m n k) (KMN m n k) ≤ 2 := by
  have hE2 : IntermediateField.adjoin (K2MN m n k) {zetaK m n k} ≤
      IntermediateField.adjoin (K2MN m n k) {betaK m n k} := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have : zetaK m n k = algebraMap (K2MN m n k) (KMN m n k) ⟨zetaC (Nat.lcm m n), hζ⟩ := by
      apply Subtype.ext
      rfl
    rw [this]
    exact IntermediateField.algebraMap_mem _ _
  have hpair : ({betaK m n k} ∪ {zetaK m n k} : Set (KMN m n k)) =
      {betaK m n k, zetaK m n k} := by
    ext x
    simp [or_comm]
  have hsup : IntermediateField.adjoin (K2MN m n k) {betaK m n k} ⊔
      IntermediateField.adjoin (K2MN m n k) {zetaK m n k} = ⊤ := by
    rw [← IntermediateField.adjoin_union, hpair, adjoin_pair_eq_top239 m n k]
  have hE1top : IntermediateField.adjoin (K2MN m n k) {betaK m n k} = ⊤ := by
    rw [← hsup]
    exact (sup_eq_left.mpr hE2).symm
  have hfin : Module.finrank (K2MN m n k) (KMN m n k) =
      Module.finrank (K2MN m n k)
        (IntermediateField.adjoin (K2MN m n k) {betaK m n k}) := by
    rw [← IntermediateField.finrank_top' (F := K2MN m n k) (E := KMN m n k), hE1top]
  rw [hfin]
  exact finrank_adjoin_betaK_le_two239 m n k

end Index

end ProofGen.Erdos479
