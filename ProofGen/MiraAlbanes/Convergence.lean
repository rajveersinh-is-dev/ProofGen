import ProofGen.MiraAlbanes.Defs
import ProofGen.MiraAlbanes.TensorDerivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Finset.Powerset

/-!
# Lemmas 4 and 5: Convergence of Finite-`M` Approximants and Closure on `ℍ^n`

- **Lemma 4**: Both `approxCoeff W M J` and `targetCoeff W J` are real, equal `1` at `J = ∅`,
  and satisfy `‖approxCoeff W M J - targetCoeff W J‖ ≤ (n * (n - 1) / M) * C(n, W)` for `M ≥ n`,
  hence `Tendsto (fun M => approxCoeff W M J) atTop (nhds (targetCoeff W J))`.
- **Lemma 5**: Closure of strict nonvanishing on `ℍ^n` under coefficient-wise convergence of
  multilinear polynomials with unit leading coefficient on `∏ j, t j`.
-/

noncomputable section

namespace ProofGen.MiraAlbanes

open scoped Matrix BigOperators ComplexConjugate
open Matrix Filter Topology

/-! ### Part 1: Multilinear expansion and reality of coefficients -/

lemma approxEval_eq_sum_coeffs {n M : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℂ) :
    approxEval W M t = ∑ J : Finset (Fin n), approxCoeff W M J * ∏ j ∈ Jᶜ, t j := by
  unfold approxEval approxCoeff
  simp_rw [det_diagonal_add]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.mul_sum]
  ring

lemma labellingAvgEval_eq_sum_coeffs {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℂ) :
    labellingAvgEval W t = ∑ J : Finset (Fin n), targetCoeff W J * ∏ j ∈ Jᶜ, t j := by
  unfold labellingAvgEval targetCoeff
  simp_rw [det_diagonal_add]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.mul_sum]
  ring

lemma approxCoeff_empty {n M : ℕ} (hM : 1 ≤ M) (W : Matrix (Fin n) (Fin n) ℝ) :
    approxCoeff W M ∅ = 1 := by
  unfold approxCoeff
  simp only [Matrix.det_isEmpty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  exact inv_mul_cancel₀ (pow_ne_zero n hM_ne)

lemma targetCoeff_empty {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    targetCoeff W ∅ = 1 := by
  unfold targetCoeff
  simp only [Matrix.det_isEmpty, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hne : (Nat.factorial n : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact inv_mul_cancel₀ hne

private lemma complex_im_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_insert ha, Complex.add_im, ih]

lemma isHermitian_det_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : A.det.im = 0 := by
  have hconj : star A.det = A.det := by
    calc star A.det = (starRingEnd ℂ) A.det := rfl
      _ = (A.map (starRingEnd ℂ)).det := by
          rw [RingHom.map_det]
          congr 1
      _ = (A.conjTranspose).det := by
          rw [← Matrix.det_transpose]
          rfl
      _ = A.det := by rw [hA.eq]
  exact Complex.conj_eq_iff_im.mp hconj

lemma isHermitian_submatrix {ι κ : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : κ → ι) :
    (A.submatrix f f).IsHermitian := by
  ext j k
  exact congrFun (congrFun hA (f j)) (f k)

lemma approxCoeff_im_zero {n M : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (J : Finset (Fin n)) : (approxCoeff W M J).im = 0 := by
  unfold approxCoeff
  have hreal : (((M : ℂ) ^ n)⁻¹) = ((((M : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hsum : (∑ u : Fin n → Fin M,
      ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det).im = 0 := by
    rw [complex_im_finset_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    exact isHermitian_det_im_zero
      (isHermitian_submatrix (sampledMat_isHermitian hW (signKernel_isHermitian M) u) _)
  rw [hsum, mul_zero]

lemma targetCoeff_im_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (J : Finset (Fin n)) : (targetCoeff W J).im = 0 := by
  unfold targetCoeff
  have hreal : (((Nat.factorial n : ℂ))⁻¹) = ((((Nat.factorial n : ℝ))⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hsum : (∑ σ : Equiv.Perm (Fin n),
      ((Complex.I • (skewAdj W σ).map Complex.ofRealHom).submatrix
        (Subtype.val : J → Fin n) Subtype.val).det).im = 0 := by
    rw [complex_im_finset_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    exact isHermitian_det_im_zero
      (isHermitian_submatrix (I_smul_skewAdj_isHermitian hW σ) _)
  rw [hsum, mul_zero]

/-! ### Part 2: Relative-order bijection and O(1/M) collision bound (Lemma 4) -/

/-- The unique relative-order permutation `σ : Equiv.Perm (Fin n)` induced by an injective tuple
`u : Fin n → Fin M`, defined by `σ j = #{k | u k < u j}`. -/
def relOrderPerm {n M : ℕ} (u : Fin n → Fin M) (hu : Function.Injective u) :
    Equiv.Perm (Fin n) := by
  let f : Fin n → Fin n := fun j =>
    ⟨(Finset.univ.filter fun k : Fin n => u k < u j).card, by
      have hss : (Finset.univ.filter fun k : Fin n => u k < u j) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, ?_⟩
        intro heq
        have hj : j ∈ Finset.univ.filter (fun k : Fin n => u k < u j) := by
          rw [heq]; exact Finset.mem_univ j
        exact lt_irrefl _ (Finset.mem_filter.mp hj).2
      simpa using Finset.card_lt_card hss⟩
  have hmono : ∀ j k : Fin n, u j < u k → f j < f k := by
    intro j k hjk
    change (Finset.univ.filter fun i : Fin n => u i < u j).card <
      (Finset.univ.filter fun i : Fin n => u i < u k).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_trans hi hjk
    · intro heq
      have hj : j ∈ Finset.univ.filter (fun i : Fin n => u i < u k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩
      rw [← heq] at hj
      exact lt_irrefl _ (Finset.mem_filter.mp hj).2
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    rcases lt_or_gt_of_ne (hu.ne hne) with hlt | hgt
    · exact ne_of_lt (hmono j k hlt) hjk
    · exact ne_of_gt (hmono k j hgt) hjk
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

lemma relOrderPerm_lt_iff {n M : ℕ} (u : Fin n → Fin M) (hu : Function.Injective u)
    (j k : Fin n) : relOrderPerm u hu j < relOrderPerm u hu k ↔ u j < u k := by
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have : j = k := hu heq.symm
      subst this; exact lt_irrefl _ hlt
    · have hback : relOrderPerm u hu k < relOrderPerm u hu j := by
        change (Finset.univ.filter fun i : Fin n => u i < u k).card <
          (Finset.univ.filter fun i : Fin n => u i < u j).card
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact lt_trans hi hgt
        · have hk : k ∈ Finset.univ.filter (fun i : Fin n => u i < u j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
          rw [← heq] at hk
          exact lt_irrefl _ (Finset.mem_filter.mp hk).2
      exact lt_asymm hlt hback
  · intro hlt
    change (Finset.univ.filter fun i : Fin n => u i < u j).card <
      (Finset.univ.filter fun i : Fin n => u i < u k).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_trans hi hlt
    · have hj : j ∈ Finset.univ.filter (fun i : Fin n => u i < u k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [← heq] at hj
      exact lt_irrefl _ (Finset.mem_filter.mp hj).2

lemma sampledMat_eq_I_smul_skewAdj {n M : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ j, W j j = 0) (u : Fin n → Fin M) (hu : Function.Injective u) :
    sampledMat W (signKernel M) u =
      Complex.I • (skewAdj W (relOrderPerm u hu)).map Complex.ofRealHom := by
  ext j k
  simp only [sampledMat, Matrix.of_apply, signKernel, Matrix.smul_apply, Matrix.map_apply,
    skewAdj, smul_eq_mul]
  have h1 : relOrderPerm u hu j < relOrderPerm u hu k ↔ u j < u k := relOrderPerm_lt_iff u hu j k
  have h2 : relOrderPerm u hu k < relOrderPerm u hu j ↔ u k < u j := relOrderPerm_lt_iff u hu k j
  by_cases hu1 : u j < u k
  · have hr1 : relOrderPerm u hu j < relOrderPerm u hu k := h1.mpr hu1
    simp [hu1, hr1, mul_comm]
  · by_cases hu2 : u k < u j
    · have hr1 : ¬ relOrderPerm u hu j < relOrderPerm u hu k := fun h => hu1 (h1.mp h)
      have hr2 : relOrderPerm u hu k < relOrderPerm u hu j := h2.mpr hu2
      simp [hu1, hu2, hr1, hr2, mul_comm]
    · have : u j = u k := le_antisymm (not_lt.mp hu2) (not_lt.mp hu1)
      have hjk : j = k := hu this
      subst hjk
      simp [hdiag j]

/-- Bijection between `{u : Fin n → Fin M // Function.Injective u}` and
`Equiv.Perm (Fin n) × {s : Finset (Fin M) // s.card = n}`. -/
lemma sum_injective_eq_choose_mul_sum_perm {n M : ℕ} (f : Equiv.Perm (Fin n) → ℂ) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin M => Function.Injective u),
      if h : Function.Injective u then f (relOrderPerm u h) else 0) =
    (M.choose n : ℂ) * ∑ σ : Equiv.Perm (Fin n), f σ := by
  have hcard : ∀ σ : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun u : Fin n → Fin M =>
        ∃ h : Function.Injective u, relOrderPerm u h = σ)).card = M.choose n := by
    intro σ
    rw [show M.choose n = (Finset.powersetCard n (Finset.univ : Finset (Fin M))).card by
      simp [Finset.card_powersetCard]]
    refine Finset.card_bij
      (fun u _ => Finset.univ.image u)
      (by
        intro u hu
        obtain ⟨hinj, _⟩ := (Finset.mem_filter.mp hu).2
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
      (by
        intro u₁ hu₁ u₂ hu₂ himg
        obtain ⟨h₁, hs₁⟩ := (Finset.mem_filter.mp hu₁).2
        obtain ⟨h₂, hs₂⟩ := (Finset.mem_filter.mp hu₂).2
        funext j
        -- Since u₁ and u₂ have the same image and the same relative order σ, they are equal!
        have hlt₁ : ∀ k, u₁ k < u₁ j ↔ σ k < σ j := fun k => by
          rw [← hs₁, relOrderPerm_lt_iff]
        have hlt₂ : ∀ k, u₂ k < u₂ j ↔ σ k < σ j := fun k => by
          rw [← hs₂, relOrderPerm_lt_iff]
        have hset₁ : (Finset.univ.image u₁).filter (fun x => x < u₁ j) =
            (Finset.univ.filter (fun k => σ k < σ j)).image u₁ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨k, rfl⟩, hk⟩; exact ⟨k, (hlt₁ k).mp hk, rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, (hlt₁ k).mpr hk⟩
        have hset₂ : (Finset.univ.image u₂).filter (fun x => x < u₂ j) =
            (Finset.univ.filter (fun k => σ k < σ j)).image u₂ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨k, rfl⟩, hk⟩; exact ⟨k, (hlt₂ k).mp hk, rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, (hlt₂ k).mpr hk⟩
        have hrank₁ : ((Finset.univ.image u₁).filter (fun x => x < u₁ j)).card = (σ j).val := by
          rw [hset₁, Finset.card_image_of_injective _ h₁]
          rw [← hs₁]
          have : (Finset.univ.filter (fun k => relOrderPerm u₁ h₁ k < relOrderPerm u₁ h₁ j)) =
              (Finset.univ.filter (fun k => u₁ k < u₁ j)) := by
            ext k; simp [relOrderPerm_lt_iff]
          rw [this]; rfl
        have hrank₂ : ((Finset.univ.image u₂).filter (fun x => x < u₂ j)).card = (σ j).val := by
          rw [hset₂, Finset.card_image_of_injective _ h₂]
          rw [← hs₂]
          have : (Finset.univ.filter (fun k => relOrderPerm u₂ h₂ k < relOrderPerm u₂ h₂ j)) =
              (Finset.univ.filter (fun k => u₂ k < u₂ j)) := by
            ext k; simp [relOrderPerm_lt_iff]
          rw [this]; rfl
        rw [himg] at hrank₁
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hss : ((Finset.univ.image u₂).filter (fun x => x < u₁ j)) ⊂
              ((Finset.univ.image u₂).filter (fun x => x < u₂ j)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, lt_trans hx.2 hlt⟩
            · have hmem : u₁ j ∈ (Finset.univ.image u₂).filter (fun x => x < u₂ j) := by
                refine Finset.mem_filter.mpr ⟨?_, hlt⟩
                rw [← himg]; exact Finset.mem_image_of_mem u₁ (Finset.mem_univ j)
              rw [← heq] at hmem
              exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
          have := Finset.card_lt_card hss
          omega
        · have hss : ((Finset.univ.image u₂).filter (fun x => x < u₂ j)) ⊂
              ((Finset.univ.image u₂).filter (fun x => x < u₁ j)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, lt_trans hx.2 hgt⟩
            · have hmem : u₂ j ∈ (Finset.univ.image u₂).filter (fun x => x < u₁ j) := by
                exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u₂ (Finset.mem_univ j), hgt⟩
              rw [← heq] at hmem
              exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
          have := Finset.card_lt_card hss
          omega)
      (by
        intro s hs
        rw [Finset.mem_powersetCard] at hs
        let e : Fin n ≃o s := s.orderIsoOfFin hs.2
        let u : Fin n → Fin M := fun j => (e (σ j)).1
        have hu_inj : Function.Injective u := fun j k h =>
          σ.injective (e.injective (Subtype.ext h))
        refine ⟨u, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hu_inj, ?_⟩
          ext j
          have hcard_eq : (Finset.univ.filter fun k : Fin n => u k < u j).card = (σ j).val := by
            have hiff : ∀ k : Fin n, u k < u j ↔ σ k < σ j := by
              intro k
              change (e (σ k)).1 < (e (σ j)).1 ↔ σ k < σ j
              exact e.lt_iff_lt
            simp_rw [hiff]
            have : (Finset.univ.filter fun k : Fin n => σ k < σ j).card =
                (Finset.univ.filter fun m : Fin n => m < σ j).card := by
              refine Finset.card_bij (fun k _ => σ k)
                (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
                (fun _ _ _ _ h => σ.injective h)
                (fun m hm => ⟨σ.symm m,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hm).2⟩,
                  by simp⟩)
            rw [this]
            have : (Finset.univ.filter fun m : Fin n => m < σ j) = Finset.Iio (σ j) := by
              ext m; simp
            rw [this, Fin.card_Iio]
          exact hcard_eq
        · ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, u]
          constructor
          · rintro ⟨j, rfl⟩; exact (e (σ j)).2
          · intro hx
            refine ⟨σ.symm (e.symm ⟨x, hx⟩), ?_⟩
            simp)
  -- Now group the sum by relOrderPerm
  rw [Finset.mul_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun u : Fin n → Fin M => Function.Injective u))
    (t := Finset.univ)
    (g := fun u : Fin n → Fin M =>
      if h : Function.Injective u then relOrderPerm u h else Equiv.refl (Fin n))
    (f := fun u : Fin n → Fin M =>
      if h : Function.Injective u then f (relOrderPerm u h) else 0)
    (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hfilt :
      (Finset.univ.filter (fun u : Fin n → Fin M => Function.Injective u)).filter
        (fun u => (if h : Function.Injective u then relOrderPerm u h else Equiv.refl (Fin n)) = σ) =
      Finset.univ.filter (fun u : Fin n → Fin M => ∃ h : Function.Injective u, relOrderPerm u h = σ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, heq⟩; exact ⟨h, by simpa [h] using heq⟩
    · rintro ⟨h, heq⟩; exact ⟨h, by simpa [h] using heq⟩
  rw [hfilt]
  have hconst : ∀ u ∈ Finset.univ.filter (fun u : Fin n → Fin M =>
      ∃ h : Function.Injective u, relOrderPerm u h = σ),
      (if h : Function.Injective u then f (relOrderPerm u h) else 0) = f σ := by
    intro u hu
    obtain ⟨h, heq⟩ := (Finset.mem_filter.mp hu).2
    simp [h, heq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard σ]

/-- Upper bound on the number of non-injective tuples `u : Fin n → Fin M`. -/
lemma card_non_injective_le (n M : ℕ) :
    (Finset.univ.filter (fun u : Fin n → Fin M => ¬ Function.Injective u)).card ≤
      n.choose 2 * M ^ (n - 1) := by
  let badPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hsub :
      (Finset.univ.filter (fun u : Fin n → Fin M => ¬ Function.Injective u)) ⊆
        badPairs.biUnion (fun p => Finset.univ.filter fun u : Fin n → Fin M => u p.1 = u p.2) := by
    intro u hu
    have hni := (Finset.mem_filter.mp hu).2
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨j, k, heq, hne⟩ := hni
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    · exact ⟨(k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
  calc (Finset.univ.filter (fun u : Fin n → Fin M => ¬ Function.Injective u)).card
      ≤ (badPairs.biUnion (fun p => Finset.univ.filter fun u : Fin n → Fin M => u p.1 = u p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ badPairs, (Finset.univ.filter fun u : Fin n → Fin M => u p.1 = u p.2).card :=
        Finset.card_biUnion_le
    _ = ∑ _p ∈ badPairs, M ^ (n - 1) := by
        refine Finset.sum_congr rfl fun ⟨j, k⟩ hp => ?_
        have hne : j ≠ k := ne_of_lt (Finset.mem_filter.mp hp).2
        let e : {u : Fin n → Fin M // u j = u k} ≃ ({i : Fin n // i ≠ k} → Fin M) :=
          { toFun := fun u i => u.1 i.1
            invFun := fun w => ⟨fun i => if hi : i = k then w ⟨j, hne⟩ else w ⟨i, hi⟩,
              by simp [hne]⟩
            left_inv := fun u => by
              apply Subtype.ext; funext i
              by_cases hi : i = k
              · subst hi; simp [u.2]
              · simp [hi]
            right_inv := fun w => by
              funext ⟨i, hi⟩; simp [hi] }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
        congr 1
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have : Fintype.card {i : Fin n // i = k} = 1 := Fintype.card_unique
        rw [this]
    _ = badPairs.card * M ^ (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = n.choose 2 * M ^ (n - 1) := by
        congr 1
        have : badPairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
          refine Finset.card_bij
            (fun (p : Fin n × Fin n) _ => ({p.1, p.2} : Finset (Fin n)))
            (fun p hp => by
              have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
              simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt hlt)])
            (by
              intro p₁ hp₁ p₂ hp₂ heq
              have h₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
              have h₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
              have h1m : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by
                rw [← heq]; simp
              have h2m : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by
                rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
              rcases h1m with h1a | h1b <;> rcases h2m with h2a | h2b
              · exact absurd (h1a.trans h2a.symm) (ne_of_lt h₁)
              · exact Prod.ext h1a h2b
              · exact absurd (lt_trans (h1b ▸ h₁) (h2a ▸ h₂)) (lt_irrefl _)
              · exact absurd (h1b.trans h2b.symm) (ne_of_lt h₁))
            (fun s hs => by
              rw [Finset.mem_powersetCard] at hs
              obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
              rcases lt_or_gt_of_ne hab with hlt | hgt
              · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
              · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩)
        rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Simple Leibniz bound on the determinant of a complex matrix. -/
lemma norm_det_le_of_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  calc ‖∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm ι, ‖(Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul, norm_prod]
        have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        calc ∏ i : ι, ‖A (σ i) i‖
            ≤ ∏ _i : ι, B := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA (σ i) i)
          _ = B ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
    _ = (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- A clean uniform bound `C(n, W) = n! * B^n` for entry bound `B ≥ 1`. -/
def detBound (n : ℕ) (B : ℝ) : ℝ :=
  (Nat.factorial n : ℝ) * B ^ n

/-- **Lemma 4 (Explicit `O(1/M)` Coefficient Convergence)**.
For any `n ≥ 1`, real symmetric zero-diagonal `W`, any `B ≥ 1` bounding `|W j k|`,
every `M ≥ n`, and every `J : Finset (Fin n)`:
`‖approxCoeff W M J - targetCoeff W J‖ ≤ (n * (n - 1) / M) * (n! * B^n)`. -/
theorem lemma4_approxCoeff_sub_targetCoeff_le {n M : ℕ} (hMn : n ≤ M)
    {W : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ j, W j j = 0)
    {B : ℝ} (hB1 : 1 ≤ B) (hW_bd : ∀ j k, |W j k| ≤ B) (J : Finset (Fin n)) :
    ‖approxCoeff W M J - targetCoeff W J‖ ≤
      ((n * (n - 1) : ℝ) / M) * detBound n B := by
  by_cases hn0 : n = 0
  · subst hn0
    have hJ : J = ∅ := Finset.eq_empty_of_isEmpty J
    subst hJ
    simp [approxCoeff, targetCoeff, detBound]
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero hn0) hMn
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hM_pos)
  have hM_rpos : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  -- Split sum over u into injective and non-injective tuples
  let injSet : Finset (Fin n → Fin M) := Finset.univ.filter Function.Injective
  let colSet : Finset (Fin n → Fin M) := Finset.univ.filter fun u => ¬ Function.Injective u
  have hsplit :
      approxCoeff W M J =
        ((M : ℂ) ^ n)⁻¹ * (∑ u ∈ injSet,
          ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det) +
        ((M : ℂ) ^ n)⁻¹ * (∑ u ∈ colSet,
          ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det) := by
    unfold approxCoeff
    rw [← mul_add, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    refine Finset.sum_congr (by ext u; simp [injSet, colSet]; tauto) (fun _ _ => rfl)
  -- Express injective sum in terms of targetCoeff
  have hinj_sum :
      (∑ u ∈ injSet,
        ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det) =
      (M.choose n : ℂ) * (Nat.factorial n : ℂ) * targetCoeff W J := by
    have heq :
        (∑ u ∈ injSet,
          ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det) =
        ∑ u ∈ injSet,
          if h : Function.Injective u then
            ((Complex.I • (skewAdj W (relOrderPerm u h)).map Complex.ofRealHom).submatrix
              (Subtype.val : J → Fin n) Subtype.val).det
          else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have h := (Finset.mem_filter.mp hu).2
      rw [dite_eq_left h, sampledMat_eq_I_smul_skewAdj hdiag u h]
    rw [heq, show injSet = Finset.univ.filter (fun u : Fin n → Fin M => Function.Injective u) from rfl,
      sum_injective_eq_choose_mul_sum_perm
        (fun σ => ((Complex.I • (skewAdj W σ).map Complex.ofRealHom).submatrix
          (Subtype.val : J → Fin n) Subtype.val).det)]
    unfold targetCoeff
    have hfn : (Nat.factorial n : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hfn]
  -- Card identity: |injSet| + |colSet| = M^n
  have hcard_inj : injSet.card = M.choose n * Nat.factorial n := by
    have h := sum_injective_eq_choose_mul_sum_perm (n := n) (M := M) (fun _ => (1 : ℂ))
    have h1 : (∑ u ∈ injSet, if _h : Function.Injective u then (1 : ℂ) else 0) = (injSet.card : ℂ) := by
      have : ∀ u ∈ injSet, (if _h : Function.Injective u then (1 : ℂ) else 0) = 1 :=
        fun u hu => dite_eq_left (Finset.mem_filter.mp hu).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : (M.choose n : ℂ) * (∑ _σ : Equiv.Perm (Fin n), (1 : ℂ)) =
        ((M.choose n * Nat.factorial n : ℕ) : ℂ) := by
      simp [Fintype.card_perm]
    rw [show Finset.univ.filter (fun u : Fin n → Fin M => Function.Injective u) = injSet from rfl] at h
    rw [h1, h2] at h
    exact_mod_cast h
  have hcard_add : (injSet.card : ℂ) + (colSet.card : ℂ) = (M : ℂ) ^ n := by
    norm_cast
    have hdisj : Disjoint injSet colSet :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : injSet ∪ colSet = Finset.univ := by
      ext u; simp [injSet, colSet]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  -- Rewrite approxCoeff - targetCoeff
  have hdiff :
      approxCoeff W M J - targetCoeff W J =
        -(((colSet.card : ℂ) / (M : ℂ) ^ n) * targetCoeff W J) +
        ((M : ℂ) ^ n)⁻¹ * (∑ u ∈ colSet,
          ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det) := by
    rw [hsplit, hinj_sum]
    have hratio : ((M.choose n : ℂ) * (Nat.factorial n : ℂ)) = (M : ℂ) ^ n - (colSet.card : ℂ) := by
      have hcard_inj_c : (injSet.card : ℂ) = (M.choose n : ℂ) * (Nat.factorial n : ℂ) := by
        exact_mod_cast hcard_inj
      rw [← hcard_add, add_sub_cancel_right]
      exact hcard_inj_c.symm
    have hMn_ne : (M : ℂ) ^ n ≠ 0 := pow_ne_zero n hM_ne
    rw [hratio]
    field_simp [hMn_ne]
    ring
  -- Entry bounds for sampledMat and I • skewAdj
  have hK_norm : ∀ r s : Fin M, ‖signKernel M r s‖ ≤ 1 := by
    intro r s
    simp only [signKernel, Matrix.of_apply]
    split_ifs <;> simp
  have hdet_u_bd : ∀ u : Fin n → Fin M,
      ‖((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det‖ ≤
        detBound n B := by
    intro u
    have h1 := norm_det_le_of_entry_le
      ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val)
      hB0 (fun j k => by
        simp only [Matrix.submatrix_apply, sampledMat, Matrix.of_apply, norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        calc |W j.1 k.1| * ‖signKernel M (u j.1) (u k.1)‖
            ≤ B * 1 := mul_le_mul (hW_bd j.1 k.1) (hK_norm _ _) (norm_nonneg _) hB0
          _ = B := mul_one B)
    have hcard_J : Fintype.card J ≤ n := by
      have := Finset.card_le_univ J
      simpa [Fintype.card_coe, Fintype.card_fin] using this
    calc _ ≤ (Nat.factorial (Fintype.card J) : ℝ) * B ^ Fintype.card J := h1
      _ ≤ (Nat.factorial n : ℝ) * B ^ n := by
          exact mul_le_mul
            (by exact_mod_cast Nat.factorial_le hcard_J)
            (pow_le_pow_right₀ hB1 hcard_J)
            (pow_nonneg hB0 _) (by positivity)
  have htarget_bd : ‖targetCoeff W J‖ ≤ detBound n B := by
    unfold targetCoeff
    rw [norm_mul, norm_inv]
    have hfn : ‖(Nat.factorial n : ℂ)‖ = (Nat.factorial n : ℝ) := by simp
    rw [hfn]
    have hsum_bd : ‖∑ σ : Equiv.Perm (Fin n),
        ((Complex.I • (skewAdj W σ).map Complex.ofRealHom).submatrix
          (Subtype.val : J → Fin n) Subtype.val).det‖ ≤
        (Nat.factorial n : ℝ) * detBound n B := by
      calc _ ≤ ∑ σ : Equiv.Perm (Fin n),
              ‖((Complex.I • (skewAdj W σ).map Complex.ofRealHom).submatrix
                (Subtype.val : J → Fin n) Subtype.val).det‖ := norm_sum_le _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin n), detBound n B := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have h1 := norm_det_le_of_entry_le
              ((Complex.I • (skewAdj W σ).map Complex.ofRealHom).submatrix
                (Subtype.val : J → Fin n) Subtype.val)
              hB0 (fun j k => by
                simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.map_apply,
                  smul_eq_mul, norm_mul, Complex.norm_I, one_mul, Complex.ofRealHom_eq_coe,
                  Complex.norm_real, Real.norm_eq_abs, skewAdj, Matrix.of_apply]
                split_ifs
                · exact hW_bd j.1 k.1
                · rw [abs_neg]; exact hW_bd j.1 k.1
                · rw [abs_zero]; exact hB0)
            have hcard_J : Fintype.card J ≤ n := by
              have := Finset.card_le_univ J
              simpa [Fintype.card_coe, Fintype.card_fin] using this
            calc _ ≤ (Nat.factorial (Fintype.card J) : ℝ) * B ^ Fintype.card J := h1
              _ ≤ detBound n B :=
                  mul_le_mul
                    (by exact_mod_cast Nat.factorial_le hcard_J)
                    (pow_le_pow_right₀ hB1 hcard_J)
                    (pow_nonneg hB0 _) (by positivity)
        _ = (Nat.factorial n : ℝ) * detBound n B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
            simp [Fintype.card_fin]
    calc (Nat.factorial n : ℝ)⁻¹ * _
        ≤ (Nat.factorial n : ℝ)⁻¹ * ((Nat.factorial n : ℝ) * detBound n B) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = detBound n B := by
          have : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
          field_simp [this]
  -- Apply triangle inequality
  have hcol_le : (colSet.card : ℝ) ≤ (n * (n - 1) : ℝ) / 2 * (M : ℝ) ^ (n - 1) := by
    have hnat : colSet.card ≤ n.choose 2 * M ^ (n - 1) := card_non_injective_le n M
    have hchoose : (n.choose 2 : ℝ) = (n * (n - 1) : ℝ) / 2 := by
      have h2 : (n.choose 2 : ℝ) = ((n * (n - 1) / 2 : ℕ) : ℝ) := by
        rw [Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      have hmul : (n * (n - 1) / 2 : ℕ) * 2 = n * (n - 1) := Nat.div_mul_cancel hdvd
      have hmul_r : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Nat.cast_mul, hmul]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hR : ((n * (n - 1) : ℕ) : ℝ) = (n * (n - 1) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hn1]
        simp
      rw [h2, ← hR, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
      exact hmul_r
    calc (colSet.card : ℝ)
        ≤ (n.choose 2 : ℝ) * (M : ℝ) ^ (n - 1) := by exact_mod_cast hnat
      _ = (n * (n - 1) : ℝ) / 2 * (M : ℝ) ^ (n - 1) := by rw [hchoose]
  have hdetBound_nn : 0 ≤ detBound n B := by unfold detBound; positivity
  rw [hdiff]
  calc ‖-(((colSet.card : ℂ) / (M : ℂ) ^ n) * targetCoeff W J) +
          ((M : ℂ) ^ n)⁻¹ * (∑ u ∈ colSet,
            ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det)‖
      ≤ ‖-(((colSet.card : ℂ) / (M : ℂ) ^ n) * targetCoeff W J)‖ +
        ‖((M : ℂ) ^ n)⁻¹ * (∑ u ∈ colSet,
          ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det)‖ :=
        norm_add_le _ _
    _ ≤ ((colSet.card : ℝ) / (M : ℝ) ^ n) * detBound n B +
        ((colSet.card : ℝ) / (M : ℝ) ^ n) * detBound n B := by
        apply add_le_add
        · rw [norm_neg, norm_mul, norm_div]
          simp only [Complex.norm_natCast, norm_pow]
          exact mul_le_mul_of_nonneg_left htarget_bd (by positivity)
        · rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
          have hsum : ‖∑ u ∈ colSet,
              ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det‖ ≤
              (colSet.card : ℝ) * detBound n B := by
            calc _ ≤ ∑ u ∈ colSet,
                    ‖((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _u ∈ colSet, detBound n B := Finset.sum_le_sum fun u _ => hdet_u_bd u
              _ = (colSet.card : ℝ) * detBound n B := by rw [Finset.sum_const, nsmul_eq_mul]
          calc ((M : ℝ) ^ n)⁻¹ * _
              ≤ ((M : ℝ) ^ n)⁻¹ * ((colSet.card : ℝ) * detBound n B) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = ((colSet.card : ℝ) / (M : ℝ) ^ n) * detBound n B := by ring
    _ = 2 * ((colSet.card : ℝ) / (M : ℝ) ^ n) * detBound n B := by ring
    _ ≤ 2 * (((n * (n - 1) : ℝ) / 2 * (M : ℝ) ^ (n - 1)) / (M : ℝ) ^ n) * detBound n B := by
        apply mul_le_mul_of_nonneg_right _ hdetBound_nn
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_right hcol_le (by positivity)
    _ = ((n * (n - 1) : ℝ) / M) * detBound n B := by
        have hpow : (M : ℝ) ^ n = (M : ℝ) ^ (n - 1) * (M : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
        rw [hpow]
        have hM1 : (M : ℝ) ^ (n - 1) ≠ 0 := by positivity
        have hM2 : (M : ℝ) ≠ 0 := ne_of_gt hM_rpos
        field_simp [hM1, hM2]

/-- **Lemma 4 (Coefficient Convergence Corollary)**. -/
theorem lemma4_tendsto_approxCoeff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ j, W j j = 0) (J : Finset (Fin n)) :
    Tendsto (fun M => approxCoeff W M J) atTop (nhds (targetCoeff W J)) := by
  let B : ℝ := max 1 (Finset.univ.fold max 0 (fun p : Fin n × Fin n => |W p.1 p.2|))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hW_bd : ∀ j k, |W j k| ≤ B := by
    intro j k
    refine le_trans ?_ (le_max_right 1 _)
    have hmem : ∀ (s : Finset (Fin n × Fin n)) (p : Fin n × Fin n), p ∈ s →
        |W p.1 p.2| ≤ s.fold max 0 (fun p : Fin n × Fin n => |W p.1 p.2|) := by
      intro s p hp
      induction s using Finset.cons_induction with
      | empty => exact absurd hp (Finset.notMem_empty _)
      | cons a s ha ih =>
        rw [Finset.fold_cons]
        rcases Finset.mem_cons.mp hp with rfl | hps
        · exact le_max_left _ _
        · exact le_trans (ih hps) (le_max_right _ _)
    exact hmem Finset.univ (j, k) (Finset.mem_univ _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero'
    (g := fun M : ℕ => ((n * (n - 1) : ℝ) * detBound n B) * ((M : ℝ)⁻¹))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop n] with M hMn
    calc ‖approxCoeff W M J - targetCoeff W J‖
        ≤ ((n * (n - 1) : ℝ) / (M : ℝ)) * detBound n B :=
          lemma4_approxCoeff_sub_targetCoeff_le hMn hdiag hB1 hW_bd J
      _ = ((n * (n - 1) : ℝ) * detBound n B) * ((M : ℝ)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
  · have hlim : Tendsto (fun M : ℕ => ((n * (n - 1) : ℝ) * detBound n B) * ((M : ℝ)⁻¹))
        atTop (nhds (((n * (n - 1) : ℝ) * detBound n B) * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
    rw [mul_zero] at hlim
    refine hlim.congr fun M => by ring

/-! ### Part 3: Lemma 5 (Closure Under Coefficient Convergence on `ℍ^n`) -/

/-- Univariate slice `f(ζ) = ∑ J, C (c J) * ∏ j ∈ Jᶜ, (C (t⁰ j) + X)`. -/
def diagLinePoly {n : ℕ} (c : Finset (Fin n) → ℂ) (t₀ : Fin n → ℂ) : Polynomial ℂ :=
  ∑ J : Finset (Fin n), Polynomial.C (c J) * ∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X)

private lemma poly_eval_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (z : R) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, Polynomial.eval_add, ih]

private lemma poly_coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, Polynomial.coeff_add, ih]

lemma eval_diagLinePoly {n : ℕ} (c : Finset (Fin n) → ℂ) (t₀ : Fin n → ℂ) (ζ : ℂ) :
    (diagLinePoly c t₀).eval ζ =
      ∑ J : Finset (Fin n), c J * ∏ j ∈ Jᶜ, (t₀ j + ζ) := by
  unfold diagLinePoly
  rw [poly_eval_finset_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]

lemma diagLinePoly_monic {n : ℕ} (hn : 1 ≤ n) {c : Finset (Fin n) → ℂ} (hc : c ∅ = 1)
    (t₀ : Fin n → ℂ) :
    (diagLinePoly c t₀).Monic ∧ (diagLinePoly c t₀).natDegree = n := by
  unfold diagLinePoly
  have hterm_deg : ∀ J : Finset (Fin n),
      (Polynomial.C (c J) * ∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).natDegree ≤ Jᶜ.card := by
    intro J
    calc _ ≤ (Polynomial.C (c J)).natDegree + (∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).natDegree :=
          Polynomial.natDegree_mul_le
      _ = (∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).natDegree := by simp
      _ ≤ ∑ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ Jᶜ, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [add_comm]
          exact Polynomial.natDegree_X_add_C (t₀ j) |>.le
      _ = Jᶜ.card := by simp
  have hrest_deg :
      (∑ J ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        Polynomial.C (c J) * ∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).natDegree < n := by
    have hlt_n : ∀ J ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        (Polynomial.C (c J) * ∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).natDegree ≤ n - 1 := by
      intro J hJ
      have hne : J ≠ ∅ := (Finset.mem_erase.mp hJ).1
      have hpos : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hc : Jᶜ.card = n - J.card := by rw [Finset.card_compl, Fintype.card_fin]
      exact le_trans (hterm_deg J) (by omega)
    have hle : (∑ J ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        Polynomial.C (c J) * ∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).natDegree ≤ n - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ hlt_n
    omega
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun J : Finset (Fin n) => Polynomial.C (c J) * ∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X))
    (Finset.mem_univ ∅)).symm
  rw [hsplit]
  have hlead_monic :
      (Polynomial.C (c ∅) * ∏ j ∈ (∅ : Finset (Fin n))ᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).Monic := by
    rw [hc, map_one, one_mul]
    refine Polynomial.monic_prod_of_monic _ _ fun j _ => ?_
    rw [add_comm]
    exact Polynomial.monic_X_add_C _
  have hlead_deg :
      (Polynomial.C (c ∅) * ∏ j ∈ (∅ : Finset (Fin n))ᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).natDegree = n := by
    rw [hc, map_one, one_mul]
    have hmon : ∀ j ∈ (∅ : Finset (Fin n))ᶜ, (Polynomial.C (t₀ j) + Polynomial.X).Monic := by
      intro j _; rw [add_comm]; exact Polynomial.monic_X_add_C _
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
    have : ∀ j : Fin n, (Polynomial.C (t₀ j) + Polynomial.X).natDegree = 1 := fun j => by
      rw [add_comm]; exact Polynomial.natDegree_X_add_C _
    simp [this]
  have hdeg_lt :
      (∑ J ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        Polynomial.C (c J) * ∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).natDegree <
      (Polynomial.C (c ∅) * ∏ j ∈ (∅ : Finset (Fin n))ᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).natDegree := by
    omega
  constructor
  · exact hlead_monic.add_of_left (by
      exact Polynomial.degree_lt_degree hdeg_lt)
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt, hlead_deg]

/-- Cauchy root bound: for a monic polynomial `p` of degree `n` with `∀ r < n, ‖p.coeff r‖ ≤ B`
(`0 < B`), `p` has no roots with `‖ζ‖ > 2 + B`. -/
lemma monic_eval_ne_zero_of_norm_gt {p : Polynomial ℂ} {n : ℕ} (hmon : p.Monic)
    (hdeg : p.natDegree = n) {B : ℝ} (hB : 0 < B) (hbd : ∀ r < n, ‖p.coeff r‖ ≤ B)
    {ζ : ℂ} (hζ : 2 + B < ‖ζ‖) : p.eval ζ ≠ 0 := by
  have hζ_gt1 : 1 < ‖ζ‖ := by linarith
  have hsub_pos : 0 < ‖ζ‖ - 1 := by linarith
  have htail : ‖∑ r ∈ Finset.range n, p.coeff r * ζ ^ r‖ < ‖ζ‖ ^ n := by
    calc ‖∑ r ∈ Finset.range n, p.coeff r * ζ ^ r‖
        ≤ ∑ r ∈ Finset.range n, ‖p.coeff r * ζ ^ r‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range n, B * ‖ζ‖ ^ r := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (hbd r (Finset.mem_range.mp hr)) (by positivity)
      _ = B * ∑ r ∈ Finset.range n, ‖ζ‖ ^ r := by rw [← Finset.mul_sum]
      _ = B * ((‖ζ‖ ^ n - 1) / (‖ζ‖ - 1)) := by
          rw [geom_sum_eq (ne_of_gt hζ_gt1)]
      _ < ‖ζ‖ ^ n := by
          have hpow_ge : 1 ≤ ‖ζ‖ ^ n := one_le_pow₀ (le_of_lt hζ_gt1)
          have hfrac : B * ((‖ζ‖ ^ n - 1) / (‖ζ‖ - 1)) ≤ ‖ζ‖ ^ n - 1 := by
            rw [mul_div_assoc', div_le_iff₀ hsub_pos]
            nlinarith
          linarith
  have heval : p.eval ζ = ζ ^ n + ∑ r ∈ Finset.range n, p.coeff r * ζ ^ r := by
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm]
    congr 1
    have : p.coeff n = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    simp [this]
  intro hzero
  rw [heval] at hzero
  have : ‖ζ ^ n‖ = ‖-(∑ r ∈ Finset.range n, p.coeff r * ζ ^ r)‖ := by
    congr 1; exact eq_neg_of_add_eq_zero_left hzero
  rw [norm_neg, norm_pow] at this
  linarith

set_option maxHeartbeats 3000000 in
/-- **Lemma 5 (Closure Under Coefficient Convergence on `ℍ^n`)**. -/
theorem lemma5_closure_upperHalf {n : ℕ} (hn : 1 ≤ n)
    (cM : ℕ → Finset (Fin n) → ℂ) (c : Finset (Fin n) → ℂ)
    (hcM_empty : ∀ M, cM M ∅ = 1) (hc_empty : c ∅ = 1)
    (hconv : ∀ J : Finset (Fin n), Tendsto (fun M => cM M J) atTop (nhds (c J)))
    (hnz : ∀ (M : ℕ) (t : Fin n → ℂ), InUpperHalfVec t →
      (∑ J : Finset (Fin n), cM M J * ∏ j ∈ Jᶜ, t j) ≠ 0)
    (t₀ : Fin n → ℂ) (ht₀ : InUpperHalfVec t₀) :
    (∑ J : Finset (Fin n), c J * ∏ j ∈ Jᶜ, t₀ j) ≠ 0 := by
  let δ : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => (t₀ j).im)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact (Finset.lt_inf'_iff _).2 fun j _ => ht₀ j
  have hδ_le : ∀ j : Fin n, δ ≤ (t₀ j).im := fun j =>
    Finset.inf'_le _ (Finset.mem_univ j)
  let fM : ℕ → Polynomial ℂ := fun M => diagLinePoly (cM M) t₀
  let f : Polynomial ℂ := diagLinePoly c t₀
  have hfM_mon : ∀ M, (fM M).Monic ∧ (fM M).natDegree = n := fun M =>
    diagLinePoly_monic hn (hcM_empty M) t₀
  have hf_mon : f.Monic ∧ f.natDegree = n := diagLinePoly_monic hn hc_empty t₀
  -- Coefficient-wise convergence of fM → f
  have hcoeff_conv : ∀ r : ℕ, Tendsto (fun M => (fM M).coeff r) atTop (nhds (f.coeff r)) := by
    intro r
    simp only [fM, f, diagLinePoly]
    simp_rw [poly_coeff_finset_sum, Polynomial.coeff_C_mul]
    have hsum_lim : ∀ (s : Finset (Finset (Fin n))),
        Tendsto (fun M => ∑ J ∈ s, cM M J * (∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).coeff r)
          atTop (nhds (∑ J ∈ s, c J * (∏ j ∈ Jᶜ, (Polynomial.C (t₀ j) + Polynomial.X)).coeff r)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using tendsto_const_nhds
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        exact ((hconv a).mul_const _).add ih
    exact hsum_lim Finset.univ
  -- Uniform bound B > 0 on all coefficients of degree < n across all M
  have hcoeff_bd : ∃ B : ℝ, 0 < B ∧ ∀ (M r : ℕ), r < n → ‖(fM M).coeff r‖ ≤ B := by
    have hsingle : ∀ r : ℕ, ∃ Br : ℝ, 0 < Br ∧ ∀ M : ℕ, ‖(fM M).coeff r‖ ≤ Br := by
      intro r
      have hnorm : Tendsto (fun M => ‖(fM M).coeff r‖) atTop (nhds ‖f.coeff r‖) :=
        (hcoeff_conv r).norm
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm 1 zero_lt_one
      let initMax : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        (fun M => ‖(fM M).coeff r‖)
      refine ⟨max (max initMax (‖f.coeff r‖ + 1)) 1, by positivity, fun M => ?_⟩
      by_cases hMN : M ≤ N
      · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
        exact Finset.le_sup' (fun k => ‖(fM k).coeff r‖) (Finset.mem_range.mpr (by omega))
      · have hd := hN M (by omega)
        rw [Real.dist_eq] at hd
        have : ‖(fM M).coeff r‖ ≤ ‖f.coeff r‖ + 1 := by linarith [(abs_lt.mp hd).2]
        exact le_trans this (le_trans (le_max_right _ _) (le_max_left _ _))
    choose Br hBr_pos hBr_le using hsingle
    let B : ℝ := (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩ Br
    refine ⟨B, ?_, fun M r hr => ?_⟩
    · exact lt_of_lt_of_le (hBr_pos 0) (Finset.le_sup' Br (Finset.mem_range.mpr hn))
    · exact le_trans (hBr_le r M) (Finset.le_sup' Br (Finset.mem_range.mpr hr))
  obtain ⟨B, hB_pos, hB_le⟩ := hcoeff_bd
  let R : ℝ := 2 + B
  let K : Set ℂ := Metric.closedBall 0 R ∩ {ζ : ℂ | ζ.im ≤ -δ}
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_right
      (isClosed_le Complex.continuous_im continuous_const)
  -- Every root of fM M lies in K
  have hroots_in_K : ∀ (M : ℕ) (ζ : ℂ), (fM M).eval ζ = 0 → ζ ∈ K := by
    intro M ζ hzero
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      exact monic_eval_ne_zero_of_norm_gt (hfM_mon M).1 (hfM_mon M).2 hB_pos (hB_le M) hgt hzero
    · by_contra hgt
      have hgt' : -δ < ζ.im := lt_of_not_ge hgt
      have ht : InUpperHalfVec (fun j => t₀ j + ζ) := fun j => by
        simp only [InUpperHalf, Complex.add_im]
        linarith [hδ_le j]
      rw [show (fM M).eval ζ = ∑ J : Finset (Fin n), cM M J * ∏ j ∈ Jᶜ, (t₀ j + ζ) from
        eval_diagLinePoly (cM M) t₀ ζ] at hzero
      exact hnz M (fun j => t₀ j + ζ) ht hzero
  -- Enumerate the n roots of each fM M as a function rM M : Fin n → ℂ
  have hsplits : ∀ M, (fM M).Splits := fun M => IsAlgClosed.splits (fM M)
  have hlen : ∀ M, (fM M).roots.toList.length = n := by
    intro M
    rw [Multiset.length_toList, (hsplits M).natDegree_eq_card_roots.symm, (hfM_mon M).2]
  let rM : ℕ → Fin n → ℂ := fun M i => (fM M).roots.toList.get ⟨i.1, by rw [hlen M]; exact i.2⟩
  have hrM_mem : ∀ M, rM M ∈ Set.pi Set.univ (fun _ : Fin n => K) := by
    intro M i _
    have hmem_list : rM M i ∈ (fM M).roots.toList := List.get_mem _ _
    have hmem_roots : rM M i ∈ (fM M).roots := Multiset.mem_toList.mp hmem_list
    have hne : fM M ≠ 0 := (hfM_mon M).1.ne_zero
    exact hroots_in_K M (rM M i) ((Polynomial.mem_roots hne).mp hmem_roots)
  have hfactor : ∀ (M : ℕ) (ζ : ℂ), (fM M).eval ζ = ∏ i : Fin n, (ζ - rM M i) := by
    intro M ζ
    have hf_eq := (hsplits M).eq_prod_roots
    conv_lhs => rw [hf_eq, (hfM_mon M).1.leadingCoeff, map_one, one_mul]
    rw [Polynomial.eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have hlist :
        ((fM M).roots.toList.map (fun r => ζ - r)).prod =
          ∏ i : Fin n, (ζ - rM M i) := by
      have : (fM M).roots.toList.map (fun r => ζ - r) =
          List.ofFn (fun i : Fin n => ζ - rM M i) := by
        apply List.ext_getElem
        · simp [hlen M]
        · intro i h1 h2
          simp [rM]
      rw [this, List.prod_ofFn]
    have hcoe : ((fM M).roots.map (fun r => ζ - r)).prod =
        ((fM M).roots.toList.map (fun r => ζ - r)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact hcoe.trans hlist
  -- Apply compactness on K^n to extract a convergent subsequence
  have hKn_compact : IsCompact (Set.pi Set.univ (fun _ : Fin n => K)) :=
    isCompact_univ_pi (fun _ => hK_compact)
  obtain ⟨r, hr_mem, φ, hφ_mono, hφ_tendsto⟩ := hKn_compact.tendsto_subseq hrM_mem
  -- Pass to the limit at ζ = 0
  have heval_conv : Tendsto (fun k => (fM (φ k)).eval 0) atTop (nhds (f.eval 0)) := by
    have : ∀ M, (fM M).eval 0 = (fM M).coeff 0 := fun M =>
      (Polynomial.coeff_zero_eq_eval_zero (fM M)).symm
    simp_rw [this]
    have h0 : f.eval 0 = f.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero f).symm
    rw [h0]
    exact (hcoeff_conv 0).comp hφ_mono.tendsto_atTop
  have hprod_conv : Tendsto (fun k => ∏ i : Fin n, ((0 : ℂ) - rM (φ k) i)) atTop
      (nhds (∏ i : Fin n, ((0 : ℂ) - r i))) := by
    refine tendsto_finsetProd Finset.univ fun i _ => ?_
    exact tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hφ_tendsto) i)
  have hprod_eq : f.eval 0 = ∏ i : Fin n, ((0 : ℂ) - r i) := by
    have heq_fn : (fun k => (fM (φ k)).eval 0) = fun k => ∏ i : Fin n, ((0 : ℂ) - rM (φ k) i) :=
      funext fun k => hfactor (φ k) 0
    rw [heq_fn] at heval_conv
    exact tendsto_nhds_unique heval_conv hprod_conv
  have hf0 : f.eval 0 = ∑ J : Finset (Fin n), c J * ∏ j ∈ Jᶜ, t₀ j := by
    simpa using eval_diagLinePoly c t₀ 0
  rw [← hf0, hprod_eq]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have hi_im : (r i).im ≤ -δ := (hr_mem i (Set.mem_univ i)).2
  intro hzero
  have hri : r i = 0 := by simpa using hzero.symm
  rw [hri, Complex.zero_im] at hi_im
  linarith

end ProofGen.MiraAlbanes
