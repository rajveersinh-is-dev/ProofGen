module

public import ProofGen.Erdos479.Phase57Conductor

/-!
# Erdős Problem 479: Phase 58 — Splitting Assembly Infrastructure

Towards `splitCompletely (KMN m n k) p ↔ Level(p)` (Phase 46 audit
§3.5 assembly): the intermediate field `Fα = ℚ(ζ, α)` inside
`K_{m,n}`, its integral generators `α ∈ 𝓞Fα`, `β ∈ 𝓞K_{m,n}` with
power laws `α^(2m) = 4`, `β^(2n) = k`, primitive generation at both
Lemma R steps, and the resulting conductor bounds. The cyclotomic
step and tower assembly remain for the next phase.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- `Fα = Fcyc(α)` inside `K_{m,n}`. -/
noncomputable def Falpha (m n : ℕ) (k : ℤ) : IntermediateField (Fcyc m n k) (KMN m n k) :=
  IntermediateField.adjoin _ {alphaK m n k}

/-- `α` as an element of `Fα`. -/
noncomputable def alphaFa (m n : ℕ) (k : ℤ) : (Falpha m n k) :=
  ⟨alphaK m n k, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

/-- Number field instance for `Fcyc` (from finrank). -/
theorem numberField_fcyc {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ) :
    NumberField (Fcyc m n k) := by
  haveI : FiniteDimensional ℚ (Fcyc m n k) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ((zetaK_prim hm hn k).isIntegral (by
        have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
        omega)).tower_top)
  exact NumberField.of_module_finite ℚ _

/-- Number field instance for `Falpha`. -/
theorem numberField_falpha {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    NumberField (Falpha m n k) := by
  haveI : NumberField (KMN m n k) := numberField_KMN hm hn hk
  exact NumberField.of_module_finite ℚ _

/-- Integrality transport along an intermediate-field subtype. -/
theorem isIntegral_subtype_val {K L : Type*} [Field K] [Field L] [Algebra K L]
    {F : IntermediateField K L} {x : F} (hx : IsIntegral ℤ (x : L)) :
    IsIntegral ℤ x := by
  obtain ⟨p, hpmonic, hp⟩ := hx
  refine ⟨p, hpmonic, ?_⟩
  apply Subtype.ext
  change algebraMap F L (Polynomial.aeval x p) = algebraMap F L 0
  rw [← Polynomial.aeval_algebraMap_apply]
  exact hp

/-- `αK` is integral over `ℤ` in `K_{m,n}` (root of `X^(2m) - 4`). -/
theorem isIntegral_alphaK_int {m n : ℕ} (hm : m ≠ 0) (k : ℤ) :
    IsIntegral ℤ (alphaK m n k) := by
  refine ⟨X ^ (2 * m) - C (4 : ℤ), Polynomial.monic_X_pow_sub_C _ (by positivity), ?_⟩
  apply Subtype.ext
  change algebraMap (KMN m n k) ℂ
      (Polynomial.aeval (alphaK m n k) (X ^ (2 * m) - C (4 : ℤ))) =
    algebraMap (KMN m n k) ℂ 0
  rw [← Polynomial.aeval_algebraMap_apply]
  show Polynomial.aeval (alphaC m) (X ^ (2 * m) - C (4 : ℤ)) = 0
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, alphaC_pow hm]
  simp

/-- `βK` is integral over `ℤ` in `K_{m,n}` (root of `X^(2n) - k`). -/
theorem isIntegral_betaK_int {m n : ℕ} (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    IsIntegral ℤ (betaK m n k) := by
  refine ⟨X ^ (2 * n) - C k, Polynomial.monic_X_pow_sub_C _ (by positivity), ?_⟩
  apply Subtype.ext
  change algebraMap (KMN m n k) ℂ
      (Polynomial.aeval (betaK m n k) (X ^ (2 * n) - C k)) =
    algebraMap (KMN m n k) ℂ 0
  rw [← Polynomial.aeval_algebraMap_apply]
  show Polynomial.aeval (betaC n k) (X ^ (2 * n) - C k) = 0
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, betaC_pow hn hk]
  simp

/-- `α` is integral over `ℤ` in `Fα`. -/
theorem isIntegral_alphaFa (m n : ℕ) (hm : m ≠ 0) (k : ℤ) :
    IsIntegral ℤ (alphaFa m n k) :=
  isIntegral_subtype_val (isIntegral_alphaK_int hm k)

/-- `α` as an element of `𝓞Fα`. -/
noncomputable def alphaO (m n : ℕ) (k : ℤ) (hm : m ≠ 0) [NumberField (Falpha m n k)] :
    𝓞 (Falpha m n k) :=
  ⟨alphaFa m n k, isIntegral_alphaFa m n hm k⟩

/-- `β` as an element of `𝓞K_{m,n}`. -/
noncomputable def betaO (m n : ℕ) (k : ℤ) (hn : n ≠ 0) (hk : k ≠ 0)
    [NumberField (KMN m n k)] : 𝓞 (KMN m n k) :=
  ⟨betaK m n k, isIntegral_betaK_int hn hk⟩

/-- Power law in `K_{m,n}`: `αK^(2m) = 4`. -/
theorem alphaK_pow {m n : ℕ} (hm : m ≠ 0) (k : ℤ) : (alphaK m n k) ^ (2 * m) = 4 := by
  apply Subtype.ext
  show (alphaC m) ^ (2 * m) = ((4 : (KMN m n k)) : ℂ)
  rw [alphaC_pow hm]
  rfl

/-- Power law in `K_{m,n}`: `βK^(2n) = k`. -/
theorem betaK_pow {m n : ℕ} (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    (betaK m n k) ^ (2 * n) = (k : (KMN m n k)) := by
  apply Subtype.ext
  show (betaC n k) ^ (2 * n) = ((k : (KMN m n k)) : ℂ)
  rw [betaC_pow hn hk]
  simp

/-- **Power law (α-step):** `α^(2m) = 4` in `𝓞Fα`. -/
theorem alphaO_pow {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ)
    [NumberField (Fcyc m n k)] [NumberField (Falpha m n k)] :
    (alphaO m n k hm) ^ (2 * m) =
      algebraMap (𝓞 (Fcyc m n k)) (𝓞 (Falpha m n k)) 4 := by
  apply Subtype.ext
  apply Subtype.ext
  show ((alphaK m n k) ^ (2 * m) : (KMN m n k)) =
    algebraMap (Falpha m n k) (KMN m n k)
      ((algebraMap (𝓞 (Fcyc m n k)) (𝓞 (Falpha m n k)) 4 : 𝓞 (Falpha m n k)) :
        (Falpha m n k))
  rw [alphaK_pow hm k]
  apply Subtype.ext
  rfl

/-- **Power law (β-step):** `β^(2n) = k` in `𝓞K_{m,n}`. -/
theorem betaO_pow {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (Falpha m n k)]
    [NumberField (KMN m n k)] :
    (betaO m n k hn hk) ^ (2 * n) =
      algebraMap (𝓞 (Falpha m n k)) (𝓞 (KMN m n k)) (k : 𝓞 (Falpha m n k)) := by
  apply Subtype.ext
  show ((betaK m n k) ^ (2 * n) : (KMN m n k)) =
    algebraMap (Falpha m n k) (KMN m n k) ((k : 𝓞 (Falpha m n k)) : (Falpha m n k))
  rw [betaK_pow hn hk]
  simp [NumberField.RingOfIntegers.coe_eq_algebraMap,
    IsScalarTower.algebraMap_apply]

/-- `KMN` as a `ℚ`-subalgebra is generated by the three roots. -/
theorem KMN_toSubalgebra {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    (KMN m n k).toSubalgebra =
      Algebra.adjoin ℚ {zetaC (Nat.lcm m n), alphaC m, betaC n k} := by
  rw [KMN, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact (isIntegral_zetaC (by simp [Nat.lcm_eq_zero_iff, hm, hn])).isAlgebraic
    · exact (isIntegral_alphaC hm).isAlgebraic
    · exact (isIntegral_betaC hn hk).isAlgebraic)]

/-- **Generation (α-step):** `Fα = Fcyc(α)` in `Fα`. -/
theorem adjoin_alphaFa_eq_top (m n : ℕ) (hm : m ≠ 0) (k : ℤ) :
    IntermediateField.adjoin (Fcyc m n k) {alphaFa m n k} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hαK_alg : IsAlgebraic (Fcyc m n k) (alphaK m n k) := by
    have h1 : IsIntegral ℚ (alphaK m n k) := (isIntegral_alphaK_int hm k).tower_top
    have h2 : IsIntegral (Fcyc m n k) (alphaK m n k) := h1.tower_top
    exact h2.isAlgebraic
  have hy : (y : KMN m n k) ∈ Algebra.adjoin (Fcyc m n k) {alphaK m n k} := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hαK_alg)]
    exact (IntermediateField.mem_toSubalgebra _ _).mpr y.2
  have key : ∀ z ∈ Algebra.adjoin (Fcyc m n k) {alphaK m n k},
      ∃ w ∈ Algebra.adjoin (Fcyc m n k) {alphaFa m n k}, (w : KMN m n k) = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      exact ⟨alphaFa m n k, Algebra.subset_adjoin (Set.mem_singleton _), by
        cases hz
        rfl⟩
    | algebraMap r =>
      exact ⟨algebraMap (Fcyc m n k) (Falpha m n k) r, Subalgebra.algebraMap_mem _ r, by
        simp [IsScalarTower.algebraMap_apply]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨wx, hwx, hx⟩ := ihx
      obtain ⟨wy, hwy, hy⟩ := ihy
      exact ⟨wx + wy, add_mem hwx hwy, by simp [hx, hy]⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨wx, hwx, hx⟩ := ihx
      obtain ⟨wy, hwy, hy⟩ := ihy
      exact ⟨wx * wy, mul_mem hwx hwy, by simp [hx, hy]⟩
  obtain ⟨w, hw, hwz⟩ := key _ hy
  have hwy : w = y := Subtype.ext hwz
  rw [← hwy]
  have hαFa_alg : IsAlgebraic (Fcyc m n k) (alphaFa m n k) := by
    have h1 : IsIntegral ℚ (alphaFa m n k) := (isIntegral_alphaFa m n hm k).tower_top
    have h2 : IsIntegral (Fcyc m n k) (alphaFa m n k) := h1.tower_top
    exact h2.isAlgebraic
  rw [← IntermediateField.mem_toSubalgebra]
  show w ∈ (IntermediateField.adjoin (Fcyc m n k) {alphaFa m n k}).toSubalgebra
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact hαFa_alg)]
  exact hw

set_option maxHeartbeats 1600000 in
/-- **Generation (β-step):** `K_{m,n} = Fα(β)` in `K_{m,n}`. -/
theorem adjoin_betaK_eq_top {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    IntermediateField.adjoin (Falpha m n k) {betaK m n k} = ⊤ := by
  -- Algebraic facts for subalgebra conversions.
  have hαK_alg : IsAlgebraic (Fcyc m n k) (alphaK m n k) := by
    have h1 : IsIntegral ℚ (alphaK m n k) := (isIntegral_alphaK_int hm k).tower_top
    have h2 : IsIntegral (Fcyc m n k) (alphaK m n k) := h1.tower_top
    exact h2.isAlgebraic
  have hβK_alg : IsAlgebraic (Falpha m n k) (betaK m n k) := by
    have h1 : IsIntegral ℚ (betaK m n k) := (isIntegral_betaK_int hn hk).tower_top
    have h2 : IsIntegral (Falpha m n k) (betaK m n k) := h1.tower_top
    exact h2.isAlgebraic
  -- First: `adjoin ℚ {ζK, αK, βK} = ⊤` in `K_{m,n}`, via `map` along `val`.
  have htop : IntermediateField.adjoin ℚ
      {zetaK m n k, alphaK m n k, betaK m n k} = ⊤ := by
    have hmap : (IntermediateField.adjoin ℚ
        {zetaK m n k, alphaK m n k, betaK m n k}).map (KMN m n k).val =
        KMN m n k := by
      apply le_antisymm
      · intro z hz
        obtain ⟨x, -, rfl⟩ := (IntermediateField.mem_map _).mp hz
        exact x.2
      · show IntermediateField.adjoin ℚ {zetaC (Nat.lcm m n), alphaC m, betaC n k} ≤ _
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
        {zetaK m n k, alphaK m n k, betaK m n k}).map (KMN m n k).val := by
      rw [hmap]
      exact y.2
    obtain ⟨x, hx, hval⟩ := (IntermediateField.mem_map _).mp hymem
    have : x = y := Subtype.ext hval
    rw [← this]
    exact hx
  -- The three generators lie in `adjoin (Fα) {βK}`, via subalgebra conversions.
  have hζK : zetaK m n k ∈ Falpha m n k := by
    have h : zetaK m n k ∈ Algebra.adjoin (Fcyc m n k) {alphaK m n k} := by
      have h2 := Subalgebra.algebraMap_mem (Algebra.adjoin (Fcyc m n k) {alphaK m n k})
        ⟨zetaK m n k, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
      rwa [IntermediateField.algebraMap_apply] at h2
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hαK_alg)] at h
    exact (IntermediateField.mem_toSubalgebra _ _).mp h
  have hαK : alphaK m n k ∈ Falpha m n k := by
    have h : alphaK m n k ∈ Algebra.adjoin (Fcyc m n k) {alphaK m n k} :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hαK_alg)] at h
    exact (IntermediateField.mem_toSubalgebra _ _).mp h
  have hgen : ∀ z ∈ ({zetaK m n k, alphaK m n k, betaK m n k} : Set (KMN m n k)),
      z ∈ (IntermediateField.adjoin (Falpha m n k) {betaK m n k}).restrictScalars ℚ := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hmem : ∀ w : KMN m n k, w ∈ Algebra.adjoin (Falpha m n k) {betaK m n k} →
        w ∈ IntermediateField.adjoin (Falpha m n k) {betaK m n k} := by
      intro w hw
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact hβK_alg)] at hw
      exact (IntermediateField.mem_toSubalgebra _ _).mp hw
    rcases hx with rfl | rfl | rfl
    · exact hmem _ (by
        have h2 := Subalgebra.algebraMap_mem
          (Algebra.adjoin (Falpha m n k) {betaK m n k}) ⟨zetaK m n k, hζK⟩
        rwa [IntermediateField.algebraMap_apply] at h2)
    · exact hmem _ (by
        have h2 := Subalgebra.algebraMap_mem
          (Algebra.adjoin (Falpha m n k) {betaK m n k}) ⟨alphaK m n k, hαK⟩
        rwa [IntermediateField.algebraMap_apply] at h2)
    · exact hmem _ (Algebra.subset_adjoin (Set.mem_singleton _))
  have hle : IntermediateField.adjoin ℚ {zetaK m n k, alphaK m n k, betaK m n k} ≤
      (IntermediateField.adjoin (Falpha m n k) {betaK m n k}).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr hgen
  rw [htop] at hle
  rw [eq_top_iff]
  intro y _
  have : y ∈ (IntermediateField.adjoin (Falpha m n k) {betaK m n k}).restrictScalars ℚ :=
    hle (IntermediateField.mem_top)
  exact this

end ProofGen.Erdos479
