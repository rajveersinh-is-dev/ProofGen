module

public import ProofGen.Erdos479.Phase239K2MN
public import ProofGen.Erdos479.Phase60Assembly

/-!
# Erdős Problem 479: Phase 240 — Splitting characterisation for the base-2 tower `K2MN`

Base-2 analogue of `splitCompletely_KMN_iff_level`
(`Phase60Assembly.lean:126`): for `K2MN m n k = ℚ(ζ_l, 2^{1/m}, k^{1/n})`,
`l = lcm m n`, and all but finitely many primes `p`,

`p` splits completely in `K2MN m n k` iff
`p` is prime, `m ∣ p-1`, `n ∣ p-1`, `2^((p-1)/m) = 1` and `k^((p-1)/n) = 1`
in `ZMod p`.

The proof is the exact base-2 replay of the base-4 chain
(Phases 56–60) along the tower
`ℚ ⊆ Fcyc2 = ℚ(ζ_l) ⊆ Falpha2 = Fcyc2(2^{1/m}) ⊆ K2MN = Falpha2(k^{1/n})`:

1. cyclotomic step: `p` splits in `Fcyc2` iff `l ∣ p-1`
   (`forall_ramificationInertia_fcyc2_iff`, port of Phase 59);
2. α-step: Lemma R at `a = 2`, `N = m` over `Fcyc2`
   (`twoO_pow : (2^{1/m})^m = 2`);
3. β-step: Lemma R at `a = k`, `N = n` over `Falpha2`
   (`kO_pow : (k^{1/n})^n = k`);
4. tower assembly (`tower_inertiaDeg_eq_one_two`,
   `tower_ramificationIdx_eq_one_two`) and discriminant control in the
   reverse direction.

No infinitude claim is made: Erdős 479 is **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-! ## 1. Root power laws for the base-2 generators -/

/-- `(2^{1/m})^m = 2` in `ℂ`. -/
theorem twoC_pow {m : ℕ} (hm : m ≠ 0) : twoC m ^ m = 2 :=
  exp_log_div_pow (a := (2 : ℂ)) (by norm_num) (N := m) hm

/-- `(k^{1/n})^n = k` in `ℂ`. -/
theorem kC_pow {n : ℕ} (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) : kC n k ^ n = (k : ℂ) :=
  exp_log_div_pow (a := (k : ℂ)) (by exact_mod_cast hk) (N := n) hn

/-- `(2^{1/m})^m = 2` in `K2MN`. -/
theorem twoK_pow {m n : ℕ} (hm : m ≠ 0) (k : ℤ) : (twoK m n k) ^ m = 2 := by
  apply Subtype.ext
  show (twoC m) ^ m = ((2 : K2MN m n k) : ℂ)
  rw [twoC_pow hm]
  rfl

/-- `(k^{1/n})^n = k` in `K2MN`. -/
theorem kK_pow {m n : ℕ} (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) : (kK m n k) ^ n = k := by
  apply Subtype.ext
  show (kC n k) ^ n = ((k : K2MN m n k) : ℂ)
  rw [kC_pow hn hk]
  simp

/-! ## 2. Integral generators `2^{1/m}` and `k^{1/n}`

`twoK` is a root of `X^m - 2` and `kK` a root of `X^n - k`; both are
therefore integral over `ℤ`, giving elements `twoO`, `kO` of the
rings of integers with power laws `twoO^m = 2`, `kO^n = k`. -/

/-- `2^{1/m}` is integral over `ℤ` in `K2MN` (root of `X^m - 2`). -/
theorem isIntegral_twoK_int {m n : ℕ} (hm : m ≠ 0) (k : ℤ) :
    IsIntegral ℤ (twoK m n k) := by
  refine ⟨X ^ m - C (2 : ℤ), Polynomial.monic_X_pow_sub_C _ hm, ?_⟩
  apply Subtype.ext
  change algebraMap (K2MN m n k) ℂ
      (Polynomial.aeval (twoK m n k) (X ^ m - C (2 : ℤ))) =
    algebraMap (K2MN m n k) ℂ 0
  rw [← Polynomial.aeval_algebraMap_apply]
  show Polynomial.aeval (twoC m) (X ^ m - C (2 : ℤ)) = 0
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, twoC_pow hm]
  simp

/-- `k^{1/n}` is integral over `ℤ` in `K2MN` (root of `X^n - k`). -/
theorem isIntegral_kK_int {m n : ℕ} (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    IsIntegral ℤ (kK m n k) := by
  refine ⟨X ^ n - C k, Polynomial.monic_X_pow_sub_C _ hn, ?_⟩
  apply Subtype.ext
  change algebraMap (K2MN m n k) ℂ
      (Polynomial.aeval (kK m n k) (X ^ n - C k)) =
    algebraMap (K2MN m n k) ℂ 0
  rw [← Polynomial.aeval_algebraMap_apply]
  show Polynomial.aeval (kC n k) (X ^ n - C k) = 0
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, kC_pow hn hk]
  simp

/-- `Fα₂ = Fcyc2(2^{1/m})` inside `K2MN`. -/
noncomputable def Falpha2 (m n : ℕ) (k : ℤ) : IntermediateField (Fcyc2 m n k) (K2MN m n k) :=
  IntermediateField.adjoin _ {twoK m n k}

/-- `2^{1/m}` as an element of `Fα₂`. -/
noncomputable def twoFa (m n : ℕ) (k : ℤ) : (Falpha2 m n k) :=
  ⟨twoK m n k, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

/-- `2^{1/m}` is integral over `ℤ` in `Fα₂`. -/
theorem isIntegral_twoFa (m n : ℕ) (hm : m ≠ 0) (k : ℤ) :
    IsIntegral ℤ (twoFa m n k) :=
  isIntegral_subtype_val (isIntegral_twoK_int hm k)

/-- `2^{1/m}` as an element of `𝓞 Fα₂`. -/
noncomputable def twoO (m n : ℕ) (k : ℤ) (hm : m ≠ 0) [NumberField (Falpha2 m n k)] :
    𝓞 (Falpha2 m n k) :=
  ⟨twoFa m n k, isIntegral_twoFa m n hm k⟩

/-- `k^{1/n}` as an element of `𝓞 K2MN`. -/
noncomputable def kO (m n : ℕ) (k : ℤ) (hn : n ≠ 0) (hk : k ≠ 0)
    [NumberField (K2MN m n k)] : 𝓞 (K2MN m n k) :=
  ⟨kK m n k, isIntegral_kK_int hn hk⟩

/-- **Power law (α-step):** `(2^{1/m})^m = 2` in `𝓞 Fα₂`. -/
theorem twoO_pow {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ)
    [NumberField (Fcyc2 m n k)] [NumberField (Falpha2 m n k)] :
    (twoO m n k hm) ^ m =
      algebraMap (𝓞 (Fcyc2 m n k)) (𝓞 (Falpha2 m n k)) 2 := by
  apply Subtype.ext
  apply Subtype.ext
  show ((twoK m n k) ^ m : (K2MN m n k)) =
    algebraMap (Falpha2 m n k) (K2MN m n k)
      ((algebraMap (𝓞 (Fcyc2 m n k)) (𝓞 (Falpha2 m n k)) 2 : 𝓞 (Falpha2 m n k)) :
        (Falpha2 m n k))
  rw [twoK_pow hm k]
  apply Subtype.ext
  rfl

/-- **Power law (β-step):** `(k^{1/n})^n = k` in `𝓞 K2MN`. -/
theorem kO_pow {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc2 m n k)] [NumberField (Falpha2 m n k)]
    [NumberField (K2MN m n k)] :
    (kO m n k hn hk) ^ n =
      algebraMap (𝓞 (Falpha2 m n k)) (𝓞 (K2MN m n k)) (k : 𝓞 (Falpha2 m n k)) := by
  apply Subtype.ext
  show ((kK m n k) ^ n : (K2MN m n k)) =
    algebraMap (Falpha2 m n k) (K2MN m n k) ((k : 𝓞 (Falpha2 m n k)) : (Falpha2 m n k))
  rw [kK_pow hn hk]
  simp [NumberField.RingOfIntegers.coe_eq_algebraMap,
    IsScalarTower.algebraMap_apply]

/-! ## 3. Number field instances for `Fcyc2` and `Fα₂` -/

/-- Number field instance for `Fcyc2` (from finrank). -/
theorem numberField_fcyc2 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ) :
    NumberField (Fcyc2 m n k) := by
  haveI : FiniteDimensional ℚ (Fcyc2 m n k) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ((zeta2K_prim hm hn k).isIntegral (by
        have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
        omega)).tower_top)
  exact NumberField.of_module_finite ℚ _

/-- Number field instance for `Fα₂`. -/
theorem numberField_falpha2 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (K2MN m n k)] : NumberField (Falpha2 m n k) :=
  NumberField.of_module_finite ℚ _

/-! ## 4. The internal generators generate the whole field

`K2MN = ℚ(ζ_l, 2^{1/m}, k^{1/n})` by definition, and the tower is
`K2MN = Fα₂(k^{1/n})` with `Fα₂ = Fcyc2(2^{1/m})`. -/

/-- The three internal generators generate `K2MN` over `ℚ`. -/
theorem adjoin_zeta2K_twoK_kK_eq_top (m n : ℕ) (k : ℤ) :
    IntermediateField.adjoin ℚ
      ({zeta2K m n k, twoK m n k, kK m n k} : Set (K2MN m n k)) = ⊤ := by
  have hmap : (IntermediateField.adjoin ℚ
      ({zeta2K m n k, twoK m n k, kK m n k} : Set (K2MN m n k))).map
        (K2MN m n k).val = K2MN m n k := by
    apply le_antisymm
    · intro z hz
      obtain ⟨x, -, rfl⟩ := (IntermediateField.mem_map _).mp hz
      exact x.2
    · show IntermediateField.adjoin ℚ
        ({zeta2C (Nat.lcm m n), twoC m, kC n k} : Set ℂ) ≤ _
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      refine (IntermediateField.mem_map _).mpr ?_
      rcases hz with rfl | rfl | rfl
      · exact ⟨zeta2K m n k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      · exact ⟨twoK m n k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      · exact ⟨kK m n k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
  rw [eq_top_iff]
  intro y _
  have hymem : (y : ℂ) ∈ (IntermediateField.adjoin ℚ
      ({zeta2K m n k, twoK m n k, kK m n k} : Set (K2MN m n k))).map
        (K2MN m n k).val := by
    rw [hmap]
    exact y.2
  obtain ⟨x, hx, hval⟩ := (IntermediateField.mem_map _).mp hymem
  have hxy : x = y := Subtype.ext hval
  rw [← hxy]
  exact hx

/-- **Generation (α-step):** `Fα₂ = Fcyc2(2^{1/m})` in `Fα₂`. -/
theorem adjoin_twoFa_eq_top (m n : ℕ) (hm : m ≠ 0) (k : ℤ) :
    IntermediateField.adjoin (Fcyc2 m n k) {twoFa m n k} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have htwoK_alg : IsAlgebraic (Fcyc2 m n k) (twoK m n k) := by
    have h1 : IsIntegral ℚ (twoK m n k) := (isIntegral_twoK_int hm k).tower_top
    have h2 : IsIntegral (Fcyc2 m n k) (twoK m n k) := h1.tower_top
    exact h2.isAlgebraic
  have hy : (y : K2MN m n k) ∈ Algebra.adjoin (Fcyc2 m n k) {twoK m n k} := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact htwoK_alg)]
    exact (IntermediateField.mem_toSubalgebra _ _).mpr y.2
  have key : ∀ z ∈ Algebra.adjoin (Fcyc2 m n k) {twoK m n k},
      ∃ w ∈ Algebra.adjoin (Fcyc2 m n k) {twoFa m n k}, (w : K2MN m n k) = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      exact ⟨twoFa m n k, Algebra.subset_adjoin (Set.mem_singleton _), by
        cases hz
        rfl⟩
    | algebraMap r =>
      exact ⟨algebraMap (Fcyc2 m n k) (Falpha2 m n k) r, Subalgebra.algebraMap_mem _ r, by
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
  have htwoFa_alg : IsAlgebraic (Fcyc2 m n k) (twoFa m n k) := by
    have h1 : IsIntegral ℚ (twoFa m n k) := (isIntegral_twoFa m n hm k).tower_top
    have h2 : IsIntegral (Fcyc2 m n k) (twoFa m n k) := h1.tower_top
    exact h2.isAlgebraic
  rw [← IntermediateField.mem_toSubalgebra]
  show w ∈ (IntermediateField.adjoin (Fcyc2 m n k) {twoFa m n k}).toSubalgebra
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact htwoFa_alg)]
  exact hw

set_option maxHeartbeats 1600000 in
/-- **Generation (β-step):** `K2MN = Fα₂(k^{1/n})` in `K2MN`. -/
theorem adjoin_kK_eq_top {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    IntermediateField.adjoin (Falpha2 m n k) {kK m n k} = ⊤ := by
  -- Algebraic facts for subalgebra conversions.
  have htwoK_alg : IsAlgebraic (Fcyc2 m n k) (twoK m n k) := by
    have h1 : IsIntegral ℚ (twoK m n k) := (isIntegral_twoK_int hm k).tower_top
    have h2 : IsIntegral (Fcyc2 m n k) (twoK m n k) := h1.tower_top
    exact h2.isAlgebraic
  have hkK_alg : IsAlgebraic (Falpha2 m n k) (kK m n k) := by
    have h1 : IsIntegral ℚ (kK m n k) := (isIntegral_kK_int hn hk).tower_top
    have h2 : IsIntegral (Falpha2 m n k) (kK m n k) := h1.tower_top
    exact h2.isAlgebraic
  have htop : IntermediateField.adjoin ℚ
      ({zeta2K m n k, twoK m n k, kK m n k} : Set (K2MN m n k)) = ⊤ :=
    adjoin_zeta2K_twoK_kK_eq_top m n k
  -- The three generators lie in `adjoin (Fα₂) {kK}`.
  have hζK : zeta2K m n k ∈ Falpha2 m n k := by
    have h : zeta2K m n k ∈ Algebra.adjoin (Fcyc2 m n k) {twoK m n k} := by
      have h2 := Subalgebra.algebraMap_mem (Algebra.adjoin (Fcyc2 m n k) {twoK m n k})
        ⟨zeta2K m n k, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
      rwa [IntermediateField.algebraMap_apply] at h2
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact htwoK_alg)] at h
    exact (IntermediateField.mem_toSubalgebra _ _).mp h
  have htwoK : twoK m n k ∈ Falpha2 m n k := by
    have h : twoK m n k ∈ Algebra.adjoin (Fcyc2 m n k) {twoK m n k} :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact htwoK_alg)] at h
    exact (IntermediateField.mem_toSubalgebra _ _).mp h
  have hgen : ∀ z ∈ ({zeta2K m n k, twoK m n k, kK m n k} : Set (K2MN m n k)),
      z ∈ (IntermediateField.adjoin (Falpha2 m n k) {kK m n k}).restrictScalars ℚ := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hmem : ∀ w : K2MN m n k, w ∈ Algebra.adjoin (Falpha2 m n k) {kK m n k} →
        w ∈ IntermediateField.adjoin (Falpha2 m n k) {kK m n k} := by
      intro w hw
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact hkK_alg)] at hw
      exact (IntermediateField.mem_toSubalgebra _ _).mp hw
    rcases hx with rfl | rfl | rfl
    · exact hmem _ (by
        have h2 := Subalgebra.algebraMap_mem
          (Algebra.adjoin (Falpha2 m n k) {kK m n k}) ⟨zeta2K m n k, hζK⟩
        rwa [IntermediateField.algebraMap_apply] at h2)
    · exact hmem _ (by
        have h2 := Subalgebra.algebraMap_mem
          (Algebra.adjoin (Falpha2 m n k) {kK m n k}) ⟨twoK m n k, htwoK⟩
        rwa [IntermediateField.algebraMap_apply] at h2)
    · exact hmem _ (Algebra.subset_adjoin (Set.mem_singleton _))
  have hle : IntermediateField.adjoin ℚ {zeta2K m n k, twoK m n k, kK m n k} ≤
      (IntermediateField.adjoin (Falpha2 m n k) {kK m n k}).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr hgen
  rw [htop] at hle
  rw [eq_top_iff]
  intro y _
  have : y ∈ (IntermediateField.adjoin (Falpha2 m n k) {kK m n k}).restrictScalars ℚ :=
    hle (IntermediateField.mem_top)
  exact this

/-! ## 5. Cyclotomic step for `Fcyc2 = ℚ(ζ_l)`

Port of `forall_ramificationInertia_fcyc_iff` (`Phase59Cyclotomic.lean:40`)
with `2l → l`. -/

/-- **Cyclotomic step.** For `Fcyc2 = ℚ(ζ_l)` and `p ∤ l`: every prime
over `p` has `e = f = 1` iff `l ∣ p - 1`. -/
theorem forall_ramificationInertia_fcyc2_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (k : ℤ) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ Nat.lcm m n) :
    (∀ 𝔓 : Ideal (𝓞 (Fcyc2 m n k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1) ↔
      Nat.lcm m n ∣ p - 1 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (Nat.lcm m n) := ⟨by
    simp [Nat.lcm_eq_zero_iff, hm, hn]⟩
  haveI : IsCyclotomicExtension {Nat.lcm m n} ℚ (Fcyc2 m n k) :=
    isCyclotomicExtension_fcyc2 hm hn k
  haveI : NumberField (Fcyc2 m n k) := numberField_fcyc2 hm hn k
  constructor
  · intro hall
    haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
        (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
    obtain ⟨𝔓, h𝔓max, h𝔓lie⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Fcyc2 m n k))
        (Ideal.span {(p : ℤ)})
    haveI := h𝔓max
    haveI := h𝔓lie
    have hf1 := (hall 𝔓 h𝔓max.isPrime h𝔓lie).2
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p (Fcyc2 m n k) 𝔓 hpN] at hf1
    exact (orderOf_zmod_eq_one_iff hp hpN).mp hf1
  · intro h 𝔓 hprime hlie
    haveI := hprime
    haveI := hlie
    refine ⟨IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p (Fcyc2 m n k)
      𝔓 hpN, ?_⟩
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p (Fcyc2 m n k) 𝔓 hpN]
    exact (orderOf_zmod_eq_one_iff hp hpN).mpr h

/-! ## 6. Tower chains for `ℚ ⊆ Fcyc2 ⊆ Fα₂ ⊆ K2MN`

Port of `tower_inertiaDeg_eq_one` / `tower_ramificationIdx_eq_one`
(`Phase60Assembly.lean:61/92`) with `2l → l`; the generic step lemmas
`inertiaDeg_eq_one_and_eq_one_of_tower` /
`ramificationIdx_eq_one_and_eq_one_of_tower` (`Phase59Cyclotomic.lean`)
are reused verbatim. -/

/-- Tower chain (`f`): total inertia degree `1` at `𝔭` forces `1`
at every step of `ℚ ⊆ Fcyc2 ⊆ Fα₂ ⊆ K2MN`. -/
theorem tower_inertiaDeg_eq_one_two {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hk : k ≠ 0) [NumberField (Fcyc2 m n k)] [NumberField (Falpha2 m n k)]
    [NumberField (K2MN m n k)] {p : ℕ}
    (𝔭 : Ideal (𝓞 (K2MN m n k))) [𝔭.IsPrime]
    [𝔭.LiesOver (Ideal.span {(p : ℤ)})] (hf : 𝔭.inertiaDeg ℤ = 1) :
    (𝔭.under (𝓞 (Fcyc2 m n k))).inertiaDeg ℤ = 1 ∧
      (𝔭.under (𝓞 (Falpha2 m n k))).inertiaDeg ℤ = 1 ∧
      (𝔭.under (𝓞 (Falpha2 m n k))).inertiaDeg (𝓞 (Fcyc2 m n k)) = 1 ∧
      𝔭.inertiaDeg (𝓞 (Falpha2 m n k)) = 1 ∧
      𝔭.inertiaDeg (𝓞 (Fcyc2 m n k)) = 1 := by
  haveI := numberField_fcyc2 hm hn k
  haveI := numberField_falpha2 hm hn hk
  haveI : (𝔭.under (𝓞 (Falpha2 m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff, Ideal.under_under]
    exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (K2MN m n k)) (P := 𝔭)
      (p := Ideal.span {(p : ℤ)})
  obtain ⟨h1, h2⟩ :=
    inertiaDeg_eq_one_and_eq_one_of_tower (F := Falpha2 m n k) (E := K2MN m n k)
      (p := p) 𝔭 hf
  obtain ⟨h3, h4⟩ :=
    inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc2 m n k) (E := Falpha2 m n k) (p := p)
      (𝔭.under (𝓞 (Falpha2 m n k))) h1
  rw [Ideal.under_under] at h3
  have ht : 𝔭.inertiaDeg ℤ =
      (𝔭.under (𝓞 (Fcyc2 m n k))).inertiaDeg ℤ * 𝔭.inertiaDeg (𝓞 (Fcyc2 m n k)) :=
    Ideal.inertiaDeg_tower (𝔭.under (𝓞 (Fcyc2 m n k))) 𝔭
  rw [hf, h3, one_mul] at ht
  exact ⟨h3, h1, h4, h2, ht.symm⟩

/-- Tower chain (`e`): total ramification index `1` at `𝔭` forces
`1` at every step. -/
theorem tower_ramificationIdx_eq_one_two {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hk : k ≠ 0) [NumberField (Fcyc2 m n k)] [NumberField (Falpha2 m n k)]
    [NumberField (K2MN m n k)] {p : ℕ}
    (𝔭 : Ideal (𝓞 (K2MN m n k))) [𝔭.IsPrime]
    [𝔭.LiesOver (Ideal.span {(p : ℤ)})] (he : 𝔭.ramificationIdx ℤ = 1) :
    (𝔭.under (𝓞 (Fcyc2 m n k))).ramificationIdx ℤ = 1 ∧
      (𝔭.under (𝓞 (Falpha2 m n k))).ramificationIdx ℤ = 1 ∧
      (𝔭.under (𝓞 (Falpha2 m n k))).ramificationIdx (𝓞 (Fcyc2 m n k)) = 1 ∧
      𝔭.ramificationIdx (𝓞 (Falpha2 m n k)) = 1 ∧
      𝔭.ramificationIdx (𝓞 (Fcyc2 m n k)) = 1 := by
  haveI := numberField_fcyc2 hm hn k
  haveI := numberField_falpha2 hm hn hk
  haveI : (𝔭.under (𝓞 (Falpha2 m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff, Ideal.under_under]
    exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (K2MN m n k)) (P := 𝔭)
      (p := Ideal.span {(p : ℤ)})
  obtain ⟨h1, h2⟩ :=
    ramificationIdx_eq_one_and_eq_one_of_tower (F := Falpha2 m n k) (E := K2MN m n k)
      (p := p) 𝔭 he
  obtain ⟨h3, h4⟩ :=
    ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc2 m n k) (E := Falpha2 m n k)
      (p := p) (𝔭.under (𝓞 (Falpha2 m n k))) h1
  rw [Ideal.under_under] at h3
  exact ⟨h3, h1, h4, h2, by
    have ht : 𝔭.ramificationIdx ℤ =
        (𝔭.under (𝓞 (Fcyc2 m n k))).ramificationIdx ℤ *
          𝔭.ramificationIdx (𝓞 (Fcyc2 m n k)) :=
      Ideal.ramificationIdx_tower (𝔭.under (𝓞 (Fcyc2 m n k))) 𝔭
    rw [he, h3, one_mul] at ht
    exact ht.symm⟩

/-! ## 7. Splitting assembly -/

/-- The per-prime level predicate for the base-2 tower (the base-2
analogue of `levelPred`, `Phase60Assembly.lean:28`): `p` prime,
`m, n ∣ p - 1`, and the `m`-th root of `2` resp. `n`-th root of `k`
exist in `ZMod p` (expressed by the power criterion). -/
def levelPred2 (m n : ℕ) (k : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ m ∣ p - 1 ∧ n ∣ p - 1 ∧
    (2 : ZMod p) ^ ((p - 1) / m) = 1 ∧
    (k : ZMod p) ^ ((p - 1) / n) = 1

/-- **Splitting assembly (base 2).** Up to the finitely many exceptional
primes dividing the two conductor norms (and the discriminant),
`K2MN m n k` splits completely at `p` iff the level conditions hold. -/
theorem splitCompletely_K2MN_iff_level240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) [NumberField (Fcyc2 m n k)] [NumberField (Falpha2 m n k)]
    [NumberField (K2MN m n k)] :
    ∃ dα : 𝓞 (Fcyc2 m n k), ∃ dβ : 𝓞 (Falpha2 m n k), dα ≠ 0 ∧ dβ ≠ 0 ∧
      ∀ {p : ℕ} (hp : p.Prime), ¬ p ∣ 2 * Nat.lcm m n → ¬ p ∣ k.natAbs →
        ¬ p ∣ (Algebra.norm ℤ dα).natAbs → ¬ p ∣ (Algebra.norm ℤ dβ).natAbs →
        ¬ (p : ℤ) ∣ NumberField.discr (K2MN m n k) →
        (splitCompletely (K2MN m n k) p ↔ levelPred2 m n k p) := by
  classical
  obtain ⟨dα, hdα0, hdαbound⟩ := exists_conductor_bound (F := Fcyc2 m n k)
    (E := Falpha2 m n k) (x := twoO m n k hm) (adjoin_twoFa_eq_top m n hm k)
  obtain ⟨dβ, hdβ0, hdβbound⟩ := exists_conductor_bound (F := Falpha2 m n k)
    (E := K2MN m n k) (x := kO m n k hn hk) (adjoin_kK_eq_top hm hn hk)
  refine ⟨dα, dβ, hdα0, hdβ0, ?_⟩
  intro p hp hp2l hpk hdαp hdβp hdiscr
  haveI : Fact p.Prime := ⟨hp⟩
  haveI hspanmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hp2ne : p ≠ 2 := by
    intro h
    apply hp2l
    rw [h]
    exact dvd_mul_right 2 _
  have hp2 : ¬ p ∣ 2 := by
    intro hdvd
    apply hp2l
    rw [mul_comm]
    exact dvd_mul_of_dvd_right hdvd _
  have hpl : ¬ p ∣ Nat.lcm m n := by
    intro hdvd
    exact hp2l (dvd_mul_of_dvd_right hdvd 2)
  have h2ne : (2 : ZMod p) ≠ 0 :=
    fun h0 => hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  have hkne : ((k : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp (by simpa using h0)
    exact hpk (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd)
  constructor
  · -- Forward: splitting ⟹ level.
    intro hsplit
    have hsplitAll : ∀ (Q : Ideal (𝓞 (K2MN m n k))), Q.IsPrime →
        ((p : 𝓞 (K2MN m n k))) ∈ Q →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := hsplit.2
    have hsplit_ef : ∀ (Q : Ideal (𝓞 (K2MN m n k))), Q.IsPrime →
        Q.LiesOver (Ideal.span {(p : ℤ)}) →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := fun Q hQ hQL =>
      hsplitAll Q hQ ((mem_liesOver_span_iff (K2MN m n k) hp hQ).mp hQL)
    -- Cyclotomic step (all primes over `p` in `Fcyc2`).
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc2 m n k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have h𝔓ne : 𝔓 ≠ ⊥ := by
        have hmem_p : ((p : ℕ) : 𝓞 (Fcyc2 m n k)) ∈ 𝔓 :=
          (mem_liesOver_span_iff (Fcyc2 m n k) hp hprime).mp hlie
        intro hb
        rw [hb] at hmem_p
        exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
      haveI : 𝔓.IsMaximal := hprime.isMaximal h𝔓ne
      obtain ⟨Q, hQmax, hQlie⟩ :=
        Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (K2MN m n k)) 𝔓
      haveI := hQmax
      haveI := hQlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc2 m n k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc2 m n k)) (B := 𝓞 (K2MN m n k)) (P := Q)
            (p := 𝔓),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Fcyc2 m n k)) (P := 𝔓)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hQmax.isPrime hQspan
      have hfchain := tower_inertiaDeg_eq_one_two hm hn hk (p := p) Q hfQ
      have hechain := tower_ramificationIdx_eq_one_two hm hn hk (p := p) Q heQ
      have hunder : Q.under (𝓞 (Fcyc2 m n k)) = 𝔓 :=
        (Ideal.LiesOver.over (A := 𝓞 (Fcyc2 m n k)) (B := 𝓞 (K2MN m n k)) (P := Q)
          (p := 𝔓)).symm
      rw [hunder] at hfchain hechain
      exact ⟨hechain.1, hfchain.1⟩
    have hl : Nat.lcm m n ∣ p - 1 :=
      (forall_ramificationInertia_fcyc2_iff hm hn k hp hpl).mp hcyc
    -- A fixed prime `Q₀` over `p` and its steps `𝔓₀`, `𝔓₂₀`.
    obtain ⟨Q₀, hQ₀max, hQ₀lie⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (K2MN m n k))
        (Ideal.span {(p : ℤ)})
    haveI := hQ₀max
    haveI := hQ₀lie
    obtain ⟨heQ₀, hfQ₀⟩ := hsplit_ef Q₀ hQ₀max.isPrime hQ₀lie
    have hfchain0 := tower_inertiaDeg_eq_one_two hm hn hk (p := p) Q₀ hfQ₀
    have hechain0 := tower_ramificationIdx_eq_one_two hm hn hk (p := p) Q₀ heQ₀
    haveI h𝔓₀lie : (Q₀.under (𝓞 (Fcyc2 m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (K2MN m n k)) (P := Q₀)
        (p := Ideal.span {(p : ℤ)})
    haveI h𝔓₂₀lie : (Q₀.under (𝓞 (Falpha2 m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (K2MN m n k)) (P := Q₀)
        (p := Ideal.span {(p : ℤ)})
    -- α-step over `𝔓₀`.
    have hαstep : ∀ 𝔭α : Ideal (𝓞 (Falpha2 m n k)), 𝔭α.IsPrime →
        𝔭α.LiesOver (Q₀.under (𝓞 (Fcyc2 m n k))) →
        𝔭α.ramificationIdx (𝓞 (Fcyc2 m n k)) = 1 ∧
          𝔭α.inertiaDeg (𝓞 (Fcyc2 m n k)) = 1 := by
      intro 𝔭α hprime hlie
      haveI := hprime
      haveI := hlie
      have hne : 𝔭α ≠ ⊥ := by
        intro hb
        have h2 : 𝔭α.under (𝓞 (Fcyc2 m n k)) = ⊥ := by simp [hb]
        rw [← Ideal.LiesOver.over (A := 𝓞 (Fcyc2 m n k)) (B := 𝓞 (Falpha2 m n k))
          (P := 𝔭α) (p := Q₀.under (𝓞 (Fcyc2 m n k)))] at h2
        have hmem_p : ((p : ℕ) : 𝓞 (Fcyc2 m n k)) ∈ Q₀.under (𝓞 (Fcyc2 m n k)) :=
          (mem_liesOver_span_iff (Fcyc2 m n k) hp inferInstance).mp h𝔓₀lie
        rw [h2] at hmem_p
        exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
      haveI : 𝔭α.IsMaximal := hprime.isMaximal hne
      obtain ⟨Q, hQmax, hQlie⟩ :=
        Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (K2MN m n k)) 𝔭α
      haveI := hQmax
      haveI := hQlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Falpha2 m n k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Falpha2 m n k)) (B := 𝓞 (K2MN m n k)) (P := Q)
            (p := 𝔭α),
          ← Ideal.under_under (B := 𝓞 (Fcyc2 m n k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc2 m n k)) (B := 𝓞 (Falpha2 m n k))
            (P := 𝔭α) (p := Q₀.under (𝓞 (Fcyc2 m n k))),
          Ideal.under_under (B := 𝓞 (Fcyc2 m n k)),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (K2MN m n k)) (P := Q₀)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hQmax.isPrime hQspan
      have hfchain := tower_inertiaDeg_eq_one_two hm hn hk (p := p) Q hfQ
      have hechain := tower_ramificationIdx_eq_one_two hm hn hk (p := p) Q heQ
      have hunder : Q.under (𝓞 (Falpha2 m n k)) = 𝔭α :=
        (Ideal.LiesOver.over (A := 𝓞 (Falpha2 m n k)) (B := 𝓞 (K2MN m n k)) (P := Q)
          (p := 𝔭α)).symm
      rw [hunder] at hfchain hechain
      exact ⟨hechain.2.2.1, hfchain.2.2.1⟩
    have hm_dvd : m ∣ p - 1 :=
      dvd_trans (Nat.dvd_lcm_left m n) hl
    have hn_dvd : n ∣ p - 1 :=
      dvd_trans (Nat.dvd_lcm_right m n) hl
    have hrootα : ∃ r : 𝓞 (Fcyc2 m n k) ⧸ (Q₀.under (𝓞 (Fcyc2 m n k))),
        r ^ m = Ideal.Quotient.mk (Q₀.under (𝓞 (Fcyc2 m n k)))
          (2 : 𝓞 (Fcyc2 m n k)) := by
      haveI : (Q₀.under (𝓞 (Fcyc2 m n k))).IsPrime := inferInstance
      have hcond := hdαbound hp h𝔓₀lie hdαp
      have ha2 : ((2 : ℤ) : 𝓞 (Fcyc2 m n k)) ∉ Q₀.under (𝓞 (Fcyc2 m n k)) :=
        intCast_not_mem_of_not_dvd (by simpa using hp2) h𝔓₀lie
      have ha2' : (2 : 𝓞 (Fcyc2 m n k)) ∉ Q₀.under (𝓞 (Fcyc2 m n k)) := by
        simpa using ha2
      exact (lemmaR hp (twoO_pow hm hn k) (Nat.pos_of_ne_zero hm)
        (fun h => hpl (dvd_trans h (Nat.dvd_lcm_left m n)))
        hm_dvd h𝔓₀lie hfchain0.1 hcond ha2').mp hαstep
    obtain ⟨eα⟩ := quotientEquivZModOfInertiaDegEqOne hp h𝔓₀lie hfchain0.1
    have hrootαZ : ∃ r : ZMod p, r ^ m = (2 : ZMod p) :=
      exists_pow_of_equiv' eα (by simp only [map_ofNat]) hrootα
    have hpow2 : (2 : ZMod p) ^ ((p - 1) / m) = 1 :=
      (exists_pow_zmod_iff hp hm hm_dvd h2ne).mp hrootαZ
    -- β-step over `𝔓₂₀`.
    have hβstep : ∀ Q : Ideal (𝓞 (K2MN m n k)), Q.IsPrime →
        Q.LiesOver (Q₀.under (𝓞 (Falpha2 m n k))) →
        Q.ramificationIdx (𝓞 (Falpha2 m n k)) = 1 ∧
          Q.inertiaDeg (𝓞 (Falpha2 m n k)) = 1 := by
      intro Q hprime hlie
      haveI := hprime
      haveI := hlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Falpha2 m n k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Falpha2 m n k)) (B := 𝓞 (K2MN m n k)) (P := Q)
            (p := Q₀.under (𝓞 (Falpha2 m n k))),
          Ideal.under_under (B := 𝓞 (Falpha2 m n k)),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (K2MN m n k)) (P := Q₀)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hprime hQspan
      have hfchain := tower_inertiaDeg_eq_one_two hm hn hk (p := p) Q hfQ
      have hechain := tower_ramificationIdx_eq_one_two hm hn hk (p := p) Q heQ
      exact ⟨hechain.2.2.2.1, hfchain.2.2.2.1⟩
    have hrootβ : ∃ r : 𝓞 (Falpha2 m n k) ⧸ (Q₀.under (𝓞 (Falpha2 m n k))),
        r ^ n = Ideal.Quotient.mk (Q₀.under (𝓞 (Falpha2 m n k)))
          (k : 𝓞 (Falpha2 m n k)) := by
      haveI : (Q₀.under (𝓞 (Falpha2 m n k))).IsPrime := inferInstance
      have hcond := hdβbound hp h𝔓₂₀lie hdβp
      have hak : (k : 𝓞 (Falpha2 m n k)) ∉ Q₀.under (𝓞 (Falpha2 m n k)) :=
        intCast_not_mem_of_not_dvd hpk h𝔓₂₀lie
      exact (lemmaR hp (kO_pow hm hn hk) (Nat.pos_of_ne_zero hn)
        (fun h => hpl (dvd_trans h (Nat.dvd_lcm_right m n)))
        hn_dvd h𝔓₂₀lie hfchain0.2.1 hcond hak).mp hβstep
    obtain ⟨eβ⟩ := quotientEquivZModOfInertiaDegEqOne hp h𝔓₂₀lie hfchain0.2.1
    have hrootβZ : ∃ r : ZMod p, r ^ n = ((k : ℤ) : ZMod p) :=
      exists_pow_of_equiv' eβ (by simp only [map_intCast]) hrootβ
    have hpowk : ((k : ℤ) : ZMod p) ^ ((p - 1) / n) = 1 :=
      (exists_pow_zmod_iff hp hn hn_dvd hkne).mp hrootβZ
    exact ⟨hp, hm_dvd, hn_dvd, hpow2, hpowk⟩
  · -- Reverse: level ⟹ splitting.
    intro hlevel
    obtain ⟨-, hmt, hnt, hpow2, hpowk⟩ := hlevel
    have hl : Nat.lcm m n ∣ p - 1 := Nat.lcm_dvd hmt hnt
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc2 m n k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
      (forall_ramificationInertia_fcyc2_iff hm hn k hp hpl).mpr hl
    have hm_dvd : m ∣ p - 1 :=
      dvd_trans (Nat.dvd_lcm_left m n) hl
    have hn_dvd : n ∣ p - 1 :=
      dvd_trans (Nat.dvd_lcm_right m n) hl
    have hαall : ∀ (𝔓 : Ideal (𝓞 (Fcyc2 m n k))), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ 𝔭α : Ideal (𝓞 (Falpha2 m n k)), 𝔭α.IsPrime →
          𝔭α.LiesOver 𝔓 →
          𝔭α.ramificationIdx (𝓞 (Fcyc2 m n k)) = 1 ∧
            𝔭α.inertiaDeg (𝓞 (Fcyc2 m n k)) = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have hf𝔓 : 𝔓.inertiaDeg ℤ = 1 := (hcyc 𝔓 hprime hlie).2
      have hcond := hdαbound hp hlie hdαp
      have ha2 : ((2 : ℤ) : 𝓞 (Fcyc2 m n k)) ∉ 𝔓 :=
        intCast_not_mem_of_not_dvd (by simpa using hp2) hlie
      have ha2' : (2 : 𝓞 (Fcyc2 m n k)) ∉ 𝔓 := by simpa using ha2
      have hroot2Z : ∃ r : ZMod p, r ^ m = (2 : ZMod p) :=
        (exists_pow_zmod_iff hp hm hm_dvd h2ne).mpr hpow2
      obtain ⟨eα⟩ := quotientEquivZModOfInertiaDegEqOne hp hlie hf𝔓
      have hroot2 : ∃ r : 𝓞 (Fcyc2 m n k) ⧸ 𝔓,
          r ^ m = Ideal.Quotient.mk 𝔓 (2 : 𝓞 (Fcyc2 m n k)) :=
        exists_pow_of_equiv eα (by simp only [map_ofNat]) hroot2Z
      exact (lemmaR hp (twoO_pow hm hn k) (Nat.pos_of_ne_zero hm)
        (fun h => hpl (dvd_trans h (Nat.dvd_lcm_left m n)))
        hm_dvd hlie hf𝔓 hcond ha2').mpr hroot2
    have hf₂ : ∀ (𝔓₂ : Ideal (𝓞 (Falpha2 m n k))), 𝔓₂.IsPrime →
        𝔓₂.LiesOver (Ideal.span {(p : ℤ)}) → 𝔓₂.inertiaDeg ℤ = 1 := by
      intro 𝔓₂ hprime hlie
      haveI := hprime
      haveI := hlie
      haveI h𝔓lie : (𝔓₂.under (𝓞 (Fcyc2 m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, Ideal.under_under]
        exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Falpha2 m n k)) (P := 𝔓₂)
          (p := Ideal.span {(p : ℤ)})
      have ht : 𝔓₂.inertiaDeg ℤ =
          (𝔓₂.under (𝓞 (Fcyc2 m n k))).inertiaDeg ℤ *
            𝔓₂.inertiaDeg (𝓞 (Fcyc2 m n k)) :=
        Ideal.inertiaDeg_tower (𝔓₂.under (𝓞 (Fcyc2 m n k))) 𝔓₂
      rw [(hcyc _ inferInstance h𝔓lie).2,
        (hαall _ inferInstance h𝔓lie 𝔓₂ hprime inferInstance).2, mul_one] at ht
      exact ht
    have hβall : ∀ (𝔓₂ : Ideal (𝓞 (Falpha2 m n k))), 𝔓₂.IsPrime →
        𝔓₂.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ Q : Ideal (𝓞 (K2MN m n k)), Q.IsPrime →
          Q.LiesOver 𝔓₂ →
          Q.ramificationIdx (𝓞 (Falpha2 m n k)) = 1 ∧
            Q.inertiaDeg (𝓞 (Falpha2 m n k)) = 1 := by
      intro 𝔓₂ hprime hlie
      haveI := hprime
      haveI := hlie
      have hf𝔓₂ : 𝔓₂.inertiaDeg ℤ = 1 := hf₂ 𝔓₂ hprime hlie
      have hcond := hdβbound hp hlie hdβp
      have hak : (k : 𝓞 (Falpha2 m n k)) ∉ 𝔓₂ :=
        intCast_not_mem_of_not_dvd hpk hlie
      have hrootβZ : ∃ r : ZMod p, r ^ n = ((k : ℤ) : ZMod p) :=
        (exists_pow_zmod_iff hp hn hn_dvd hkne).mpr hpowk
      obtain ⟨eβ⟩ := quotientEquivZModOfInertiaDegEqOne hp hlie hf𝔓₂
      have hrootβ : ∃ r : 𝓞 (Falpha2 m n k) ⧸ 𝔓₂,
          r ^ n = Ideal.Quotient.mk 𝔓₂ (k : 𝓞 (Falpha2 m n k)) :=
        exists_pow_of_equiv eβ (by simp only [map_intCast]) hrootβZ
      exact (lemmaR hp (kO_pow hm hn hk) (Nat.pos_of_ne_zero hn)
        (fun h => hpl (dvd_trans h (Nat.dvd_lcm_right m n)))
        hn_dvd hlie hf𝔓₂ hcond hak).mpr hrootβ
    refine ⟨hp, fun Q hprime hmem => ?_⟩
    haveI := hprime
    have hQlie : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
      (mem_liesOver_span_iff (K2MN m n k) hp hprime).mpr hmem
    haveI := hQlie
    haveI h𝔓₂₀lie : (Q.under (𝓞 (Falpha2 m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (K2MN m n k)) (P := Q)
        (p := Ideal.span {(p : ℤ)})
    have hfQ : Q.inertiaDeg ℤ = 1 := by
      have ht : Q.inertiaDeg ℤ =
          (Q.under (𝓞 (Falpha2 m n k))).inertiaDeg ℤ *
            Q.inertiaDeg (𝓞 (Falpha2 m n k)) :=
        Ideal.inertiaDeg_tower (Q.under (𝓞 (Falpha2 m n k))) Q
      rw [hf₂ _ inferInstance h𝔓₂₀lie,
        (hβall _ inferInstance h𝔓₂₀lie Q hprime inferInstance).2, mul_one] at ht
      exact ht
    have hne : Q ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hmem
      exact (Nat.cast_ne_zero.mpr hp.pos.ne') hmem
    haveI : NeZero Q := ⟨hne⟩
    have hepos : 0 < Q.ramificationIdx ℤ := Q.ramificationIdx_pos ℤ
    have hnotge : ¬ 2 ≤ Q.ramificationIdx ℤ := fun hge =>
      hdiscr (dvd_discr_of_two_le_ramificationIdx (K2MN m n k) hp hprime hmem hge)
    exact ⟨by omega, hfQ⟩

end ProofGen.Erdos479

