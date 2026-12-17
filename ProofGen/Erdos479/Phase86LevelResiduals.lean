module

public import ProofGen.Erdos479.Phase85TwoPartAll
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-! # Erdős Problem 479: Phase 86 — Level-≥3 residuals discharged

Phase 85 left two named residuals in the negative-square branch of
`PowTwoArith85` at levels `≥ 3` (`NegSq85_three` at `|sqfRat s| = 2`,
`16 ∣ 2l`, and the inline level-`≥ 4` disjunction).  This phase
closes both, giving a fully arithmetic `2^j`-power criterion
`PowTwoArith86` for all `j` and the uniform headline
`finrank_KMN_eq_arithComplete_final` with **no** residual predicates
and no `s₂` case split.

## Main ingredients

* **Primitive-root maximality (T1).** A primitive `2^t`-th root
  (`t ≥ 2`) in `ℚ(ζ_N)` forces `2^t ∣ N`.  Proof by ramification: the `2`-adic
  ramification index in `ℚ(η)` (`η` primitive `2^t`-th) is `2^{t-1}`
  (`IsCyclotomicExtension.Rat.ramificationIdx_eq`), it divides the
  index in `ℚ(ζ_N)`, which is `2^{s-1}` for `s = v₂(N) ≥ 1`
  (resp. `1` if `s = 0`); hence `t ≤ s`.
* **Descent at level `L` (T3 core).** There is no `x ∈ ℚ(ζ_{2^L m})`
  (`m` odd) with `x^{2^L} = -r⁴`, `0 ≠ r ∈ ℚ`, for any `L ≥ 2`.
  Base `L = 2`: `x/r` is a primitive `8`-th root, contradicting
  (T1).  Base `L = 3`: Phase 85's descent lemma.  Step: write
  `x = A + βξ` over `E = ℚ(ζ_{2^{L-1}m})` (`ξ = ζ^m` primitive
  `2^L`-th root, `ξ ∉ E` by (T1)); the coefficients of
  `(x²)^{2^k}` over `E` (`coeffPair86`) either vanish at the first
  step, forcing `x` (or `x²`) into `E` and contradicting the
  induction hypothesis at `L - 1`, or vanish later, forcing
  `ξ ∈ E`, contradiction.
* **Eighth-root impossibility at `|sqfRat| = 2` (T2).** No
  `y ∈ ℚ(ζ_{2^L m})` with `y⁸ = -B²`, `|sqfRat B| = 2`, for any
  `L ≥ 3` (in particular when `16 ∣ 2l`).  Induction on `L`: base
  `L = 3` is Phase 84; the step writes `y = A + βξ` over
  `ℚ(ζ_{2^{L-1}m})`, `y² ∈ ℚ(i)` kills the `ξ`-coefficient, the
  `β = 0` branch is the induction hypothesis, and the `A = 0`
  branch raises `β⁸ = -B²ξ^{-8}` to a `2`-power, landing exactly
  on the descent lemma at level `L - 1` (the boundary case
  `L = 4` is the integer fourth-power obstruction, Phase 72).

From these, the level-`L ≥ 3` negative-square classification
(`x^{2^L} = -s²` forces `|sqfRat s| = 1`, `s = ±r²`, `2^{L+1} ∣ 2l`
and `r` a `2^{L-2}`-th power in `Fcyc`, via a Galois conjugate
`σ(x)/x` being a primitive `2^L`-th root plus (T1) applied to the
descent lemma) gives `PowTwoArith86`, and
`d2arithAll86 = d2arithAll` recovers Phase 85's headline.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField Topology

/-! ## Coefficient recursion for iterated squaring over `E⟮ξ⟯` -/

/-- Coefficients of iterated squares: if `w = C₀ + D₀·ξ` with
`ξ² ∈ E`, then `w^(2^n) = C_n + D_n·ξ` for the pair produced by
this recursion. -/
def coeffPair86 (ξ : ℂ) (P0 : ℂ × ℂ) : ℕ → ℂ × ℂ
  | 0 => P0
  | (n + 1) =>
      ((coeffPair86 ξ P0 n).1 ^ 2 + (coeffPair86 ξ P0 n).2 ^ 2 * ξ ^ 2,
        2 * (coeffPair86 ξ P0 n).1 * (coeffPair86 ξ P0 n).2)

/-- The coefficients stay in the base field. -/
theorem coeffPair86_mem86 {E : IntermediateField ℚ ℂ} {ξ c0 d0 : ℂ}
    (hξ2 : ξ ^ 2 ∈ E) (hc0 : c0 ∈ E) (hd0 : d0 ∈ E) (n : ℕ) :
    (coeffPair86 ξ (c0, d0) n).1 ∈ E ∧ (coeffPair86 ξ (c0, d0) n).2 ∈ E := by
  induction n with
  | zero => exact ⟨hc0, hd0⟩
  | succ n ih =>
      refine ⟨?_, ?_⟩
      · show (coeffPair86 ξ (c0, d0) n).1 ^ 2 +
            (coeffPair86 ξ (c0, d0) n).2 ^ 2 * ξ ^ 2 ∈ E
        exact add_mem (pow_mem ih.1 2) (mul_mem (pow_mem ih.2 2) hξ2)
      · show 2 * (coeffPair86 ξ (c0, d0) n).1 * (coeffPair86 ξ (c0, d0) n).2 ∈ E
        have h2 : (2 : ℂ) ∈ E := by
          have h : ((2 : ℤ) : ℂ) ∈ E := IntermediateField.intCast_mem _ _
          simpa using h
        exact mul_mem (mul_mem h2 ih.1) ih.2

/-- The representation formula for iterated squares. -/
theorem coeffPair86_repr86 {ξ w c0 d0 : ℂ} (hw : w = c0 + d0 * ξ)
    (hξ : ξ * ξ = ξ ^ 2) (n : ℕ) :
    w ^ (2 ^ n) = (coeffPair86 ξ (c0, d0) n).1 + (coeffPair86 ξ (c0, d0) n).2 * ξ := by
  induction n with
  | zero =>
      simp only [pow_zero, pow_one]
      exact hw
  | succ n ih =>
      have hpow : w ^ (2 ^ (n + 1)) = (w ^ (2 ^ n)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow, ih]
      show ((coeffPair86 ξ (c0, d0) n).1 + (coeffPair86 ξ (c0, d0) n).2 * ξ) ^ 2 =
        ((coeffPair86 ξ (c0, d0) n).1 ^ 2 +
          (coeffPair86 ξ (c0, d0) n).2 ^ 2 * ξ ^ 2) +
          (2 * (coeffPair86 ξ (c0, d0) n).1 * (coeffPair86 ξ (c0, d0) n).2) * ξ
      linear_combination ((coeffPair86 ξ (c0, d0) n).2 *
        (coeffPair86 ξ (c0, d0) n).2) * hξ

/-- Vanishing propagation for the `ξ`-coefficient: if `D_k = 0`,
then either `D₀ = 0` already, or some earlier coefficient pair
satisfies `P² + Q²ξ² = 0` with `P, Q ∈ E`, `Q ≠ 0`. -/
theorem coeffPair86_D_eq_zero86 {E : IntermediateField ℚ ℂ} {ξ A B : ℂ}
    (hξ2 : ξ ^ 2 ∈ E) (hA : A ∈ E) (hB : B ∈ E) : ∀ k : ℕ,
    (coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) k).2 = 0 →
      2 * A * B = 0 ∨ ∃ P Q : ℂ, P ∈ E ∧ Q ∈ E ∧ Q ≠ 0 ∧ P ^ 2 + Q ^ 2 * ξ ^ 2 = 0 := by
  have hC0 : A ^ 2 + B ^ 2 * ξ ^ 2 ∈ E :=
    add_mem (pow_mem hA 2) (mul_mem (pow_mem hB 2) hξ2)
  have hD0 : 2 * A * B ∈ E := by
    have h2 : (2 : ℂ) ∈ E := by
      have h : ((2 : ℤ) : ℂ) ∈ E := IntermediateField.intCast_mem _ _
      simpa using h
    exact mul_mem (mul_mem h2 hA) hB
  intro k
  induction k with
  | zero =>
      intro h
      exact Or.inl h
  | succ k ih =>
      intro h
      have h2 : 2 * (coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) k).1 *
          (coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) k).2 = 0 := h
      rcases mul_eq_zero.mp h2 with h20 | hDk
      · rcases mul_eq_zero.mp h20 with h2' | hCk
        · simp at h2'
        · -- `C_k = 0`.
          rcases k with _ | j
          · -- `k = 0`: `A² + B²ξ² = 0`.
            by_cases hB0 : B = 0
            · exact Or.inl (by rw [hB0]; ring)
            · exact Or.inr ⟨A, B, hA, hB, hB0, hCk⟩
          · -- `k = j+1`: `C_{j+1} = C_j² + D_j²ξ² = 0`.
            by_cases hDj : (coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) j).2 = 0
            · have hDk1 : (coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) (j + 1)).2 = 0 := by
                show 2 * (coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) j).1 *
                  (coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) j).2 = 0
                rw [hDj]; ring
              exact ih hDk1
            · have hmem := coeffPair86_mem86 hξ2 hC0 hD0 j
              exact Or.inr ⟨(coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) j).1,
                (coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) j).2,
                hmem.1, hmem.2, hDj, hCk⟩
      · exact ih hDk

/-! ## `K_N = E⟮ξ⟯` for the quadratic step `ζ_{2^t m} / ζ_{2^{t-1} m}` -/

/-- **Quadratic-step generation.** Let `ζ` be a primitive
`2^t·m`-th root (`m` odd) and `E = ℚ⟮ζ²⟯ = ℚ(ζ_{2^{t-1}m})`.
Then every element of `ℚ⟮ζ⟯` lies in `E⟮ζ^m⟯`
(`ζ = (ζ²)^a·(ζ^m)^b` by Bézout `2a + mb = 1`). -/
theorem mem_adjoin_pow_top86 {t m : ℕ} (hm0 : m ≠ 0) (hmodd : Odd m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 ^ t * m))
    {y : ℂ} (hy : y ∈ cycloAdj ζ) :
    y ∈ IntermediateField.adjoin (cycloAdj (ζ ^ 2)) {ζ ^ m} := by
  classical
  have h2ndvd : ¬ 2 ∣ m := by
    obtain ⟨r', hr'⟩ := hmodd
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    omega
  have h2cop : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2ndvd
  set E : IntermediateField ℚ ℂ := cycloAdj (ζ ^ 2) with hEdef
  set ξ : ℂ := ζ ^ m with hξdef
  have hζne : ζ ≠ 0 := by
    intro h0
    have h1 := hζ.pow_eq_one
    rw [h0, zero_pow (mul_ne_zero (pow_ne_zero t (by norm_num)) hm0)] at h1
    exact zero_ne_one h1
  have hF0le : ∀ w ∈ E, w ∈ IntermediateField.adjoin E {ξ} := by
    intro w hw
    have h := IntermediateField.algebraMap_mem
      (IntermediateField.adjoin E {ξ}) (⟨w, hw⟩ : ↥E)
    simpa using h
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, 2 * a + (m : ℤ) * b = 1 := by
    refine ⟨Nat.gcdA 2 m, Nat.gcdB 2 m, ?_⟩
    have h := Nat.gcd_eq_gcd_ab 2 m
    rw [h2cop] at h
    simpa using h.symm
  have e1 : (ζ ^ (2 : ℕ)) ^ a = ζ ^ ((2 : ℤ) * a) := by
    rw [← zpow_natCast ζ (2 : ℕ), ← zpow_mul]
    congr 1
  have e2 : ξ ^ b = ζ ^ (((m : ℕ) : ℤ) * b) := by
    rw [hξdef, ← zpow_natCast ζ m, ← zpow_mul]
  have hζexpr : ζ = (ζ ^ 2) ^ a * ξ ^ b := by
    calc ζ = ζ ^ ((2 : ℤ) * a + (m : ℤ) * b) := by rw [hab]; simp
      _ = ζ ^ ((2 : ℤ) * a) * ζ ^ (((m : ℕ) : ℤ) * b) :=
          zpow_add₀ hζne _ _
      _ = (ζ ^ 2) ^ a * ξ ^ b := by rw [← e1, ← e2]
  have hζmemAdj : ζ ∈ IntermediateField.adjoin E {ξ} := by
    rw [hζexpr]
    exact mul_mem
      (zpow_mem (hF0le _ (IntermediateField.subset_adjoin ℚ _
        (Set.mem_singleton _))) a)
      (zpow_mem (IntermediateField.subset_adjoin E _
        (Set.mem_singleton _)) b)
  have key : ∀ w ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ),
      w ∈ IntermediateField.adjoin E {ξ} := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw =>
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact hζmemAdj
    | algebraMap r =>
        apply hF0le
        simp
    | add w z _ _ ihw ihz => exact add_mem ihw ihz
    | inv w _ ihw => exact inv_mem ihw
    | mul w z _ _ ihw ihz => exact mul_mem ihw ihz
  exact key y hy

/-! ## (T1) Primitive-root maximality via ramification -/

/-- **Primitive-root maximality.** If `η ∈ ℚ(ζ_N)` is a primitive
`2^t`-th root (`t ≥ 2`), then `2^t ∣ N`.  The `2`-adic
ramification index in `ℚ⟮η⟯` is `2^{t-1}` and divides that in
`ℚ(ζ_N)`, which is `2^{v₂(N)-1}` (or `1` when `2 ∤ N`); hence
`t ≤ v₂(N)`. -/
theorem two_pow_dvd_of_isPrimitiveRoot_mem_cycloAdj86 {N t : ℕ} (hN : N ≠ 0)
    (ht : 2 ≤ t) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {η : ℂ}
    (hηmem : η ∈ cycloAdj ζ) (hη : IsPrimitiveRoot η (2 ^ t)) :
    2 ^ t ∣ N := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : NeZero N := ⟨hN⟩
  haveI : NeZero (2 ^ (k + 2)) := ⟨pow_ne_zero _ (by norm_num)⟩
  set K' := IntermediateField.adjoin ℚ {η} with hK'def
  set L' := cycloAdj ζ with hL'def
  have hle : K' ≤ L' :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hηmem)
  haveI : NumberField K' :=
    numberField_adjoin_singleton_of_isIntegral
      ((hη.isIntegral (by positivity)).tower_top)
  haveI : NumberField L' :=
    numberField_adjoin_singleton_of_isIntegral
      (IsIntegral.tower_top (hζ.isIntegral (Nat.pos_of_ne_zero hN)))
  haveI : IsCyclotomicExtension {2 ^ (k + 2)} ℚ K' :=
    hη.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
  haveI : IsCyclotomicExtension {N} ℚ L' :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      N ℚ ℂ (cycloAdj ζ) hζ).mpr rfl
  -- Tower algebras `ℤ → 𝓞K' → 𝓞L'` (Phase 71 pattern).
  letI : Algebra K' L' :=
    RingHom.toAlgebra (IntermediateField.inclusion hle).toRingHom
  letI : Algebra (𝓞 K') (𝓞 L') :=
    RingHom.toAlgebra
      (((IntermediateField.inclusion hle).restrictScalars ℤ).mapIntegralClosure).toRingHom
  have hmapIC : ∀ z : 𝓞 K', ((algebraMap (𝓞 K') (𝓞 L') z : 𝓞 L') : ℂ) =
      ((z : 𝓞 K') : ℂ) := by
    intro z
    have hz : ((algebraMap (𝓞 K') (𝓞 L') z : 𝓞 L') : L') =
        IntermediateField.inclusion hle (z : K') := by
      show ((((IntermediateField.inclusion hle).restrictScalars ℤ).mapIntegralClosure z :
        𝓞 L') : L') = _
      exact AlgHom.coe_mapIntegralClosure _ z
    calc ((algebraMap (𝓞 K') (𝓞 L') z : 𝓞 L') : ℂ)
        = ((IntermediateField.inclusion hle (z : K') : L') : ℂ) :=
          congrArg (fun y : L' => (y : ℂ)) hz
      _ = ((z : K') : ℂ) := IntermediateField.coe_inclusion hle _
  haveI : IsScalarTower ℤ (𝓞 K') (𝓞 L') :=
    IsScalarTower.of_algebraMap_eq (R := ℤ) (S := 𝓞 K') (A := 𝓞 L') (fun n => by
      simp only [algebraMap_int_eq, eq_intCast, map_intCast])
  haveI : IsScalarTower ℤ K' L' :=
    IsScalarTower.of_algebraMap_eq (R := ℤ) (S := K') (A := L') (fun n => by
      simp only [algebraMap_int_eq, eq_intCast, map_intCast])
  have hinjIC : Function.Injective (algebraMap (𝓞 K') (𝓞 L')) := by
    intro x y h
    have h3 : ((algebraMap (𝓞 K') (𝓞 L') x : 𝓞 L') : ℂ) =
        ((algebraMap (𝓞 K') (𝓞 L') y : 𝓞 L') : ℂ) := by rw [h]
    rw [hmapIC x, hmapIC y] at h3
    exact Subtype.ext (Subtype.ext h3)
  haveI : FaithfulSMul (𝓞 K') (𝓞 L') :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K') (𝓞 L')).mpr hinjIC
  haveI : Algebra.IsIntegral (𝓞 K') (𝓞 L') :=
    Algebra.IsIntegral.tower_top (R := ℤ) (S := 𝓞 K') (T := 𝓞 L')
  haveI : Module.IsTorsionFree (𝓞 K') (𝓞 L') := by
    refine ⟨fun {r} hr x y hxy => ?_⟩
    have hxy' : r • x = r • y := hxy
    have hr0 : r ≠ 0 := isRegular_iff_ne_zero.mp hr
    have hrK : ((r : 𝓞 K') : ℂ) ≠ 0 :=
      fun h => hr0 (Subtype.ext (Subtype.ext h))
    apply Subtype.ext
    apply Subtype.ext
    have h2 : ((r • x : 𝓞 L') : ℂ) = ((r • y : 𝓞 L') : ℂ) := by rw [hxy']
    have h5 : ∀ z : 𝓞 L', ((r • z : 𝓞 L') : ℂ) =
        ((r : 𝓞 K') : ℂ) * ((z : 𝓞 L') : ℂ) := by
      intro z
      rw [Algebra.smul_def]
      push_cast
      rw [hmapIC]
    rw [h5 x, h5 y] at h2
    exact mul_left_cancel₀ hrK h2
  -- A prime of `𝓞K'` above `2`, lifted to `𝓞L'`.
  haveI : (Ideal.span {((2 : ℤ))}).IsMaximal :=
    ((Ideal.span_singleton_prime (by norm_num)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)).isMaximal (by norm_num)
  obtain ⟨P, hPmax, hPlie⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K')
      (Ideal.span {((2 : ℤ))})
  haveI : P.IsMaximal := hPmax
  haveI : P.IsPrime := hPmax.isPrime
  haveI : P.LiesOver (Ideal.span {((2 : ℤ))}) := hPlie
  obtain ⟨Q, -, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (𝓞 L'))
      (by simp [← RingHom.ker_eq_comap_bot])
  haveI : Q.IsPrime := hQprime
  haveI : Q.LiesOver P := (Ideal.liesOver_iff _ _).mpr hQunder.symm
  haveI : Q.LiesOver (Ideal.span {((2 : ℤ))}) := Ideal.LiesOver.trans Q P _
  have heP : P.ramificationIdx ℤ = 2 ^ (k + 1) := by
    rw [IsCyclotomicExtension.Rat.ramificationIdx_eq (p := 2) (k := k + 1) (m := 1)
      (2 ^ (k + 2)) K' P (show 2 ^ (k + 2) = 2 ^ ((k + 1) + 1) * 1 by ring) (by norm_num)]
    simp
  have htower := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K') (T := 𝓞 L')
    (q := P) (r := Q)
  rw [heP] at htower
  by_cases h2N : 2 ∣ N
  · have hfact : 1 ≤ N.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN).mp
        (by simpa using h2N)
    obtain ⟨k', hk'⟩ : ∃ k', N.factorization 2 = k' + 1 :=
      ⟨N.factorization 2 - 1, by omega⟩
    have hnform : N = 2 ^ (k' + 1) * oddPart N := by
      rw [← hk']
      exact two_pow_mul_oddPart.symm
    have heQ : Q.ramificationIdx ℤ = 2 ^ k' := by
      rw [IsCyclotomicExtension.Rat.ramificationIdx_eq (p := 2) (k := k') (m := oddPart N)
        N L' Q hnform (not_two_dvd_oddPart hN)]
      simp
    rw [heQ] at htower
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ k' := ⟨Q.ramificationIdx (𝓞 K'), htower⟩
    have hle2 : k + 1 ≤ k' :=
      (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hdvd
    exact dvd_trans (pow_dvd_pow 2 (by omega : k + 2 ≤ k' + 1))
      ⟨oddPart N, hnform⟩
  · have heQ : Q.ramificationIdx ℤ = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd 2 L' Q h2N
    rw [heQ] at htower
    have h2k : 2 ^ (k + 1) = 1 := Nat.dvd_one.mp ⟨Q.ramificationIdx (𝓞 K'), htower⟩
    have hgt : 1 < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
    omega

/-- `¬ 2 ∣ m` for odd `m`. -/
theorem not_two_dvd_of_odd86 {m : ℕ} (h : Odd m) : ¬ 2 ∣ m := by
  obtain ⟨a, ha⟩ := h
  rintro ⟨c, hc⟩
  omega

/-- An element whose fourth power is `-1` is a primitive `8`-th
root. -/
theorem isPrimitiveRoot_eight_of_pow_four_eq_neg_one86 {η : ℂ} (h : η ^ 4 = -1) :
    IsPrimitiveRoot η 8 := by
  have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  apply isPrimitiveRoot_of_sq_eq_pm_I
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← pow_mul, h, hIsq])

/-! ## Descent at level `L`: no `x^(2^L) = -r⁴` in `ℚ(ζ_{2^L m})` -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Descent lemma (all levels).** For `L ≥ 2`, `m` odd, `ζ` a
primitive `2^L·m`-th root and `0 ≠ r ∈ ℚ`, there is no
`x ∈ ℚ⟮ζ⟯` with `x^(2^L) = -r⁴`.  See the file header. -/
theorem false_of_pow_two_pow_neg_rpow_four_mem_cycloAdj86 :
    ∀ L : ℕ, 2 ≤ L → ∀ {m : ℕ}, m ≠ 0 → Odd m → ∀ {ζ : ℂ},
      IsPrimitiveRoot ζ (2 ^ L * m) → ∀ {r : ℚ}, r ≠ 0 → ∀ {x : ℂ},
      x ∈ cycloAdj ζ → x ^ (2 ^ L) = -(((r : ℚ) : ℂ)) ^ 4 → False := by
  intro L
  induction L with
  | zero =>
      intro hL
      omega
  | succ L ih =>
      intro hL m hm0 hmodd ζ hζ r hr x hx hxL
      have hrC : (((r : ℚ) : ℂ)) ≠ 0 := by exact_mod_cast hr
      have hratmem : ∀ F : IntermediateField ℚ ℂ, ((r : ℚ) : ℂ) ∈ F := fun F => by
        simpa using IntermediateField.algebraMap_mem F r
      rcases L with _ | _ | _ | S
      · omega
      · -- Level `2`: `x/r` would be a primitive `8`-th root in `ℚ(ζ_{4m})`.
        have hx4 : x ^ 4 = -(((r : ℚ) : ℂ)) ^ 4 := hxL
        set η : ℂ := x / ((r : ℚ) : ℂ) with hηdef
        have hηmem : η ∈ cycloAdj ζ := div_mem hx (hratmem _)
        have hη4 : η ^ 4 = -1 := by
          rw [hηdef, div_pow, hx4, neg_div, div_self (pow_ne_zero 4 hrC)]
        have hηprim : IsPrimitiveRoot η 8 :=
          isPrimitiveRoot_eight_of_pow_four_eq_neg_one86 hη4
        have h8 : 2 ^ 3 ∣ 2 ^ 2 * m :=
          two_pow_dvd_of_isPrimitiveRoot_mem_cycloAdj86
            (mul_ne_zero (pow_ne_zero 2 (by norm_num)) hm0) (t := 3) (by norm_num)
            hζ hηmem hηprim
        obtain ⟨c, hc⟩ := h8
        have h2m : 2 ∣ m := ⟨c, by omega⟩
        exact not_two_dvd_of_odd86 hmodd h2m
      · -- Level `3`: `x² = r·η` with `η` a primitive `8`-th root (Phase 85).
        have hx8 : x ^ 8 = -(((r : ℚ) : ℂ)) ^ 4 := hxL
        set η : ℂ := x ^ 2 / ((r : ℚ) : ℂ) with hηdef
        have hη4 : η ^ 4 = -1 := by
          rw [hηdef, div_pow]
          have e1 : (x ^ 2) ^ 4 = x ^ 8 := by rw [← pow_mul]
          have e2 : (((r : ℚ) : ℂ)) ^ 4 = (((r : ℚ) : ℂ)) ^ 4 := rfl
          rw [e1, hx8, neg_div, div_self (pow_ne_zero 4 hrC)]
        have hηprim : IsPrimitiveRoot η 8 :=
          isPrimitiveRoot_eight_of_pow_four_eq_neg_one86 hη4
        have hx2eq : x ^ 2 = ((r : ℚ) : ℂ) * η := by
          rw [mul_comm (((r : ℚ) : ℂ)) η, hηdef, div_mul_cancel₀ _ hrC]
        exact false_of_sq_eq_rat_mul_prim8_mem_cycloAdj85 hm0 hmodd hζ hx hr
          hηprim hx2eq
      · -- Step: level `S + 4`, induction hypothesis at level `S + 3`.
        set T := S + 3 with hTdef
        have hTge : 3 ≤ T := by omega
        set E : IntermediateField ℚ ℂ := cycloAdj (ζ ^ 2) with hEdef
        set ξ : ℂ := ζ ^ m with hξdef
        have hζ2prim : IsPrimitiveRoot (ζ ^ 2) (2 ^ T * m) :=
          hζ.pow (Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero hm0))
            (by rw [pow_succ]; ring)
        have hξprim : IsPrimitiveRoot ξ (2 ^ (T + 1)) := by
          rw [hξdef]
          exact hζ.pow (Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero hm0))
            (by ring)
        have hξne : ξ ≠ 0 := by
          intro h0
          have h1 := hξprim.pow_eq_one
          rw [h0, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))] at h1
          exact zero_ne_one h1
        have hξ2eq : ξ ^ 2 = (ζ ^ 2) ^ m := by
          rw [hξdef, ← pow_mul, ← pow_mul, mul_comm m 2]
        have hξ2E : ξ ^ 2 ∈ E := by
          rw [hξ2eq]
          exact pow_mem (IntermediateField.subset_adjoin ℚ _
            (Set.mem_singleton _)) m
        have hξnotE : ξ ∉ E := by
          intro hmem
          have hdvd := two_pow_dvd_of_isPrimitiveRoot_mem_cycloAdj86
            (mul_ne_zero (pow_ne_zero T (by norm_num)) hm0) (t := T + 1) (by omega)
            hζ2prim hmem hξprim
          obtain ⟨c, hc⟩ := hdvd
          have hc2 : m = 2 * c := by
            have h1 : 2 ^ T * m = 2 ^ T * (2 * c) := by
              rw [hc, pow_succ]; ring
            exact Nat.mul_left_cancel (pow_pos (by norm_num) T) h1
          exact not_two_dvd_of_odd86 hmodd ⟨c, hc2⟩
        -- `i ∈ E` via a primitive `4`-th root in `E`.
        have hpowT4 : (2 : ℕ) ^ T = 4 * 2 ^ (T - 2) := by
          have hTe : T = (T - 2) + 2 := by omega
          conv_lhs => rw [hTe]
          rw [pow_add]; ring
        have hρ4prim : IsPrimitiveRoot ((ζ ^ 2) ^ (2 ^ (T - 2) * m)) 4 :=
          hζ2prim.pow (Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero hm0))
            (by rw [hpowT4]; ring)
        have hρ4mem : (ζ ^ 2) ^ (2 ^ (T - 2) * m) ∈ E :=
          pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) _
        have hρ42 : ((ζ ^ 2) ^ (2 ^ (T - 2) * m)) ^ 2 = -1 :=
          prim_four_sq_eq_neg_one hρ4prim
        have hIE : Complex.I ∈ E := by
          have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (show ((ζ ^ 2) ^ (2 ^ (T - 2) * m)) ^ 2 = (Complex.I) ^ 2 from
              hρ42.trans hIsq.symm) with h | h
          · rw [← h]; exact hρ4mem
          · have hIeq : Complex.I = -((ζ ^ 2) ^ (2 ^ (T - 2) * m)) := by
              rw [h]; simp
            rw [hIeq]; exact neg_mem hρ4mem
        -- `η₃ = x^{2^{T-1}}/r`, a primitive `8`-th root in `K`, lies in `E`.
        set z : ℂ := x ^ (2 ^ (T - 1)) with hzdef
        set η3 : ℂ := z / ((r : ℚ) : ℂ) with hη3def
        have hexp4 : (2 : ℕ) ^ (T - 1) * 4 = 2 ^ (T + 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
          congr 1
        have hz4 : z ^ 4 = -(((r : ℚ) : ℂ)) ^ 4 := by
          rw [hzdef, ← pow_mul, hexp4]
          exact hxL
        have hη34 : η3 ^ 4 = -1 := by
          rw [hη3def, div_pow, hz4, neg_div, div_self (pow_ne_zero 4 hrC)]
        have hη3prim : IsPrimitiveRoot η3 8 :=
          isPrimitiveRoot_eight_of_pow_four_eq_neg_one86 hη34
        have hpowT8 : (2 : ℕ) ^ T = 8 * 2 ^ (T - 3) := by
          have hTe : T = (T - 3) + 3 := by omega
          conv_lhs => rw [hTe]
          rw [pow_add]; ring
        have hρ8prim : IsPrimitiveRoot ((ζ ^ 2) ^ (2 ^ (T - 3) * m)) 8 :=
          hζ2prim.pow (Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero hm0))
            (by rw [hpowT8]; ring)
        have hρ8mem : (ζ ^ 2) ^ (2 ^ (T - 3) * m) ∈ E :=
          pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) _
        have hη3E : η3 ∈ E := by
          obtain ⟨j, -, hj⟩ := hρ8prim.eq_pow_of_pow_eq_one hη3prim.pow_eq_one
          rw [← hj]
          exact pow_mem hρ8mem j
        have hzE : z ∈ E := by
          have hzeq : z = ((r : ℚ) : ℂ) * η3 := by
            rw [mul_comm (((r : ℚ) : ℂ)) η3, hη3def, div_mul_cancel₀ _ hrC]
          rw [hzeq]
          exact mul_mem (hratmem E) hη3E
        -- Representation of `x` over `E`.
        have hxAdj : x ∈ IntermediateField.adjoin E {ξ} :=
          mem_adjoin_pow_top86 hm0 hmodd hζ hx
        obtain ⟨A, B, hA, hB, hxrep⟩ :=
          exists_add_mul_of_mem_adjoin_of_sq_mem (F0 := E) (c := ξ ^ 2) hξ2E rfl hxAdj
        have hξξ : ξ * ξ = ξ ^ 2 := (pow_two ξ).symm
        have hwrep : x ^ 2 = (A ^ 2 + B ^ 2 * ξ ^ 2) + (2 * A * B) * ξ := by
          have h1 : (A + B * ξ) ^ 2 = (A ^ 2 + B ^ 2 * ξ ^ 2) + (2 * A * B) * ξ := by
            linear_combination (B * B) * hξξ
          rw [hxrep]
          exact h1
        have hC0mem : A ^ 2 + B ^ 2 * ξ ^ 2 ∈ E :=
          add_mem (pow_mem hA 2) (mul_mem (pow_mem hB 2) hξ2E)
        have hD0mem : 2 * A * B ∈ E := by
          have h2mem : (2 : ℂ) ∈ E := by
            have h : ((2 : ℤ) : ℂ) ∈ E := IntermediateField.intCast_mem _ _
            simpa using h
          exact mul_mem (mul_mem h2mem hA) hB
        obtain ⟨hCnE, hDnE⟩ := coeffPair86_mem86 hξ2E hC0mem hD0mem (T - 2)
        have hrep := coeffPair86_repr86 hwrep hξξ (T - 2)
        have hval : (x ^ 2) ^ (2 ^ (T - 2)) = z := by
          rw [hzdef, ← pow_mul]
          congr 1
          rw [← pow_succ']
          congr 1
        have hsum : ((coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) (T - 2)).1 - z) +
            (coeffPair86 ξ (A ^ 2 + B ^ 2 * ξ ^ 2, 2 * A * B) (T - 2)).2 * ξ = 0 := by
          linear_combination -hrep + hval
        obtain ⟨hDn0, -⟩ :=
          eq_zero_of_add_mul_eq_zero_of_not_mem hξnotE (sub_mem hCnE hzE) hDnE hsum
        rcases coeffPair86_D_eq_zero86 hξ2E hA hB (T - 2) hDn0 with hD0 | hPQ
        · -- `2AB = 0`: descent to `E` contradicts `ih`.
          have hAB : A = 0 ∨ B = 0 := by
            rcases mul_eq_zero.mp hD0 with h | h
            · rcases mul_eq_zero.mp h with h2 | hA0
              · simp at h2
              · exact Or.inl hA0
            · exact Or.inr h
          rcases hAB with hA0 | hB0
          · have hxeq : x = B * ξ := by rw [hxrep, hA0]; simp
            have hxpow : x ^ (2 ^ (T + 1)) = B ^ (2 ^ (T + 1)) := by
              rw [hxeq, mul_pow, hξprim.pow_eq_one, mul_one]
            exact ih (by omega) hm0 hmodd hζ2prim hr (pow_mem hB 2) (by
              rw [← pow_mul, ← pow_succ', ← hxpow]
              exact hxL)
          · have hxeq : x = A := by rw [hxrep, hB0]; simp
            have hxE : x ∈ E := hxeq.symm ▸ hA
            exact ih (by omega) hm0 hmodd hζ2prim hr (pow_mem hxE 2) (by
              rw [← pow_mul, ← pow_succ']
              exact hxL)
        · -- `∃ P Q`: then `ξ ∈ E`, contradiction.
          obtain ⟨P, Q, hPE, hQE, hQne, hPQ⟩ := hPQ
          have htE : P / Q ∈ E := div_mem hPE hQE
          have hP2 : P ^ 2 = -(Q ^ 2 * ξ ^ 2) := by linear_combination hPQ
          have ht2 : (P / Q) ^ 2 = -ξ ^ 2 := by
            rw [div_pow, hP2, neg_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hQne)]
          have hrat : (P / Q / ξ) ^ 2 = -1 := by
            rw [div_pow, ht2, neg_div, div_self (pow_ne_zero 2 hξne)]
          have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (show (P / Q / ξ) ^ 2 = (Complex.I) ^ 2 from hrat.trans hIsq.symm) with h | h
          · have h1 : P / Q = Complex.I * ξ := (div_eq_iff hξne).mp h
            have hξeq : ξ = (P / Q) / Complex.I := by
              rw [eq_div_iff (show (Complex.I : ℂ) ≠ 0 by simp), h1]
              ring
            exact hξnotE (by rw [hξeq]; exact div_mem htE hIE)
          · have h1 : P / Q = (-Complex.I) * ξ := (div_eq_iff hξne).mp h
            have hξeq : ξ = (P / Q) / (-Complex.I) := by
              rw [eq_div_iff (show (-Complex.I : ℂ) ≠ 0 by simp), h1]
              ring
            exact hξnotE (by rw [hξeq]; exact div_mem htE (neg_mem hIE))

/-! ## Level-`3` impossibility at `|sqfRat| = 2` (all `2`-power levels) -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Eighth-root impossibility at `|sqfRat B| = 2`.** For `L ≥ 3`,
`m` odd, `ζ` a primitive `2^L·m`-th root and `|sqfRat B| = 2`,
there is no `y ∈ ℚ⟮ζ⟯` with `y⁸ = -B²` (in particular when
`16 ∣ 2^L m`).  Base `L = 3` is Phase 84; the step uses
`y⁴ ∈ ℚ(i)` coefficient comparison over `ℚ(ζ_{2^{L-1}m})` and,
in the `A = 0` branch, the descent lemma at level `L - 1`
(boundary `L = 4`: integer fourth-power obstruction). -/
theorem false_of_pow_eight_neg_sq_two_mem_cycloAdj86 :
    ∀ L : ℕ, 3 ≤ L → ∀ {m : ℕ}, m ≠ 0 → Odd m → ∀ {ζ : ℂ},
      IsPrimitiveRoot ζ (2 ^ L * m) → ∀ {B : ℚ}, B ≠ 0 →
      (sqfRat B).natAbs = 2 → ∀ {y : ℂ},
      y ∈ cycloAdj ζ → y ^ 8 = -(((B : ℚ) : ℂ)) ^ 2 → False := by
  intro L
  induction L with
  | zero =>
      intro hL
      omega
  | succ L ih =>
      intro hL m hm0 hmodd ζ hζ B hB hd y hy hy8
      have hBC : (((B : ℚ) : ℂ)) ≠ 0 := by exact_mod_cast hB
      have hratmem : ∀ F : IntermediateField ℚ ℂ, ((B : ℚ) : ℂ) ∈ F := fun F => by
        simpa using IntermediateField.algebraMap_mem F B
      rcases L with _ | _ | _ | S
      · omega
      · omega
      · -- Level `3`: Phase 84.
        exact false_of_pow_eight_neg_sq_mem_cycloAdj hm0 hmodd hζ hB (Or.inr hd) hy hy8
      · -- Step: level `S + 4`, induction hypothesis at `T = S + 3`.
        set T := S + 3 with hTdef
        have hTge : 3 ≤ T := by omega
        set E : IntermediateField ℚ ℂ := cycloAdj (ζ ^ 2) with hEdef
        set ξ : ℂ := ζ ^ m with hξdef
        have hζ2prim : IsPrimitiveRoot (ζ ^ 2) (2 ^ T * m) :=
          hζ.pow (Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero hm0))
            (by rw [pow_succ]; ring)
        have hξprim : IsPrimitiveRoot ξ (2 ^ (T + 1)) := by
          rw [hξdef]
          exact hζ.pow (Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero hm0))
            (by ring)
        have hξne : ξ ≠ 0 := by
          intro h0
          have h1 := hξprim.pow_eq_one
          rw [h0, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))] at h1
          exact zero_ne_one h1
        have hξ2eq : ξ ^ 2 = (ζ ^ 2) ^ m := by
          rw [hξdef, ← pow_mul, ← pow_mul, mul_comm m 2]
        have hξ2E : ξ ^ 2 ∈ E := by
          rw [hξ2eq]
          exact pow_mem (IntermediateField.subset_adjoin ℚ _
            (Set.mem_singleton _)) m
        have hξnotE : ξ ∉ E := by
          intro hmem
          have hdvd := two_pow_dvd_of_isPrimitiveRoot_mem_cycloAdj86
            (mul_ne_zero (pow_ne_zero T (by norm_num)) hm0) (t := T + 1) (by omega)
            hζ2prim hmem hξprim
          obtain ⟨c, hc⟩ := hdvd
          have hc2 : m = 2 * c := by
            have h1 : 2 ^ T * m = 2 ^ T * (2 * c) := by
              rw [hc, pow_succ]; ring
            exact Nat.mul_left_cancel (pow_pos (by norm_num) T) h1
          exact not_two_dvd_of_odd86 hmodd ⟨c, hc2⟩
        -- `i ∈ E` via a primitive `4`-th root in `E`.
        have hpowT4 : (2 : ℕ) ^ T = 4 * 2 ^ (T - 2) := by
          have hTe : T = (T - 2) + 2 := by omega
          conv_lhs => rw [hTe]
          rw [pow_add]; ring
        have hρ4prim : IsPrimitiveRoot ((ζ ^ 2) ^ (2 ^ (T - 2) * m)) 4 :=
          hζ2prim.pow (Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero hm0))
            (by rw [hpowT4]; ring)
        have hρ4mem : (ζ ^ 2) ^ (2 ^ (T - 2) * m) ∈ E :=
          pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) _
        have hρ42 : ((ζ ^ 2) ^ (2 ^ (T - 2) * m)) ^ 2 = -1 :=
          prim_four_sq_eq_neg_one hρ4prim
        have hIE : Complex.I ∈ E := by
          have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (show ((ζ ^ 2) ^ (2 ^ (T - 2) * m)) ^ 2 = (Complex.I) ^ 2 from
              hρ42.trans hIsq.symm) with h | h
          · rw [← h]; exact hρ4mem
          · have hIeq : Complex.I = -((ζ ^ 2) ^ (2 ^ (T - 2) * m)) := by
              rw [h]; simp
            rw [hIeq]; exact neg_mem hρ4mem
        -- `y⁴ = ±B·i ∈ E`.
        have hy42 : (y ^ 4) ^ 2 = -((B : ℚ) : ℂ) ^ 2 := by
          rw [← pow_mul]
          exact hy8
        have hBI2 : (((B : ℚ) : ℂ) * Complex.I) ^ 2 = -((B : ℚ) : ℂ) ^ 2 := by
          rw [mul_pow]
          have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
          rw [hIsq]; ring
        have hy4E : y ^ 4 ∈ E := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (y ^ 4) ^ 2 =
              (((B : ℚ) : ℂ) * Complex.I) ^ 2 from hy42.trans hBI2.symm) with h | h
          · rw [h]
            exact mul_mem (hratmem E) hIE
          · have heq : y ^ 4 = -(((B : ℚ) : ℂ) * Complex.I) := by linear_combination h
            rw [heq]
            exact neg_mem (mul_mem (hratmem E) hIE)
        -- Representation of `y` over `E`, and of `y²`.
        have hyAdj : y ∈ IntermediateField.adjoin E {ξ} :=
          mem_adjoin_pow_top86 hm0 hmodd hζ hy
        obtain ⟨A, β, hA, hβ, hyrep⟩ :=
          exists_add_mul_of_mem_adjoin_of_sq_mem (F0 := E) (c := ξ ^ 2) hξ2E rfl hyAdj
        have hξξ : ξ * ξ = ξ ^ 2 := (pow_two ξ).symm
        have hy2rep : y ^ 2 = (A ^ 2 + β ^ 2 * ξ ^ 2) + (2 * A * β) * ξ := by
          have h1 : (A + β * ξ) ^ 2 = (A ^ 2 + β ^ 2 * ξ ^ 2) + (2 * A * β) * ξ := by
            linear_combination (β * β) * hξξ
          rw [hyrep]
          exact h1
        have hC0mem : A ^ 2 + β ^ 2 * ξ ^ 2 ∈ E :=
          add_mem (pow_mem hA 2) (mul_mem (pow_mem hβ 2) hξ2E)
        have hD0mem : 2 * A * β ∈ E := by
          have h2mem : (2 : ℂ) ∈ E := by
            have h : ((2 : ℤ) : ℂ) ∈ E := IntermediateField.intCast_mem _ _
            simpa using h
          exact mul_mem (mul_mem h2mem hA) hβ
        have hexp : (y ^ 2) ^ 2 =
            ((A ^ 2 + β ^ 2 * ξ ^ 2) ^ 2 + (2 * A * β) ^ 2 * ξ ^ 2) +
              (2 * (A ^ 2 + β ^ 2 * ξ ^ 2) * (2 * A * β)) * ξ := by
          have h1 : ((A ^ 2 + β ^ 2 * ξ ^ 2) + (2 * A * β) * ξ) ^ 2 =
              ((A ^ 2 + β ^ 2 * ξ ^ 2) ^ 2 + (2 * A * β) ^ 2 * ξ ^ 2) +
                (2 * (A ^ 2 + β ^ 2 * ξ ^ 2) * (2 * A * β)) * ξ := by
            linear_combination ((2 * A * β) * (2 * A * β)) * hξξ
          rw [hy2rep]
          exact h1
        have hy4eq : (y ^ 2) ^ 2 = y ^ 4 := by rw [← pow_mul]
        have hAmem : ((A ^ 2 + β ^ 2 * ξ ^ 2) ^ 2 + (2 * A * β) ^ 2 * ξ ^ 2 - y ^ 4) ∈ E :=
          sub_mem (add_mem (pow_mem hC0mem 2) (mul_mem (pow_mem hD0mem 2) hξ2E)) hy4E
        have hBmem : (2 * (A ^ 2 + β ^ 2 * ξ ^ 2) * (2 * A * β)) ∈ E :=
          mul_mem (mul_mem (by
            have h2mem : (2 : ℂ) ∈ E := by
              have h : ((2 : ℤ) : ℂ) ∈ E := IntermediateField.intCast_mem _ _
              simpa using h
            exact h2mem) hC0mem) hD0mem
        have hsum : ((A ^ 2 + β ^ 2 * ξ ^ 2) ^ 2 + (2 * A * β) ^ 2 * ξ ^ 2 - y ^ 4) +
            (2 * (A ^ 2 + β ^ 2 * ξ ^ 2) * (2 * A * β)) * ξ = 0 := by
          linear_combination -hexp + hy4eq
        obtain ⟨hBCD0, -⟩ :=
          eq_zero_of_add_mul_eq_zero_of_not_mem hξnotE hAmem hBmem hsum
        have hCD : (A ^ 2 + β ^ 2 * ξ ^ 2) = 0 ∨ (2 * A * β) = 0 := by
          rcases mul_eq_zero.mp hBCD0 with h | h
          · rcases mul_eq_zero.mp h with h2 | hC
            · simp at h2
            · exact Or.inl hC
          · exact Or.inr h
        rcases hCD with hC0 | hD0
        · -- `C₀ = 0`: `ξ ∈ E` (or `y = 0`), contradiction.
          by_cases hβ0 : β = 0
          · have hA0 : A = 0 := by
              rw [hβ0] at hC0
              simp at hC0
              exact hC0
            have hy0 : y = 0 := by rw [hyrep, hA0, hβ0]; simp
            rw [hy0] at hy8
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hy8
            have h1 : (((B : ℚ) : ℂ)) ^ 2 = 0 := by linear_combination hy8
            exact pow_ne_zero 2 hBC h1
          · have htE : A / β ∈ E := div_mem hA hβ
            have ht2 : (A / β) ^ 2 = -ξ ^ 2 := by
              have hA2 : A ^ 2 = -(β ^ 2 * ξ ^ 2) := by linear_combination hC0
              rw [div_pow, hA2, neg_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hβ0)]
            have hrat : (A / β / ξ) ^ 2 = -1 := by
              rw [div_pow, ht2, neg_div, div_self (pow_ne_zero 2 hξne)]
            have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp
              (show (A / β / ξ) ^ 2 = (Complex.I) ^ 2 from hrat.trans hIsq.symm) with h | h
            · have h1 : A / β = Complex.I * ξ := (div_eq_iff hξne).mp h
              have hξeq : ξ = (A / β) / Complex.I := by
                rw [eq_div_iff (show (Complex.I : ℂ) ≠ 0 by simp), h1]
                ring
              exact hξnotE (by rw [hξeq]; exact div_mem htE hIE)
            · have h1 : A / β = (-Complex.I) * ξ := (div_eq_iff hξne).mp h
              have hξeq : ξ = (A / β) / (-Complex.I) := by
                rw [eq_div_iff (show (-Complex.I : ℂ) ≠ 0 by simp), h1]
                ring
              exact hξnotE (by rw [hξeq]; exact div_mem htE (neg_mem hIE))
        · -- `2Aβ = 0`: `β = 0` is `ih`; `A = 0` raises to the descent lemma.
          have hAB : A = 0 ∨ β = 0 := by
            rcases mul_eq_zero.mp hD0 with h | h
            · rcases mul_eq_zero.mp h with h2 | hA0
              · simp at h2
              · exact Or.inl hA0
            · exact Or.inr h
          rcases hAB with hA0 | hβ0
          · have hyeq : y = β * ξ := by rw [hyrep, hA0]; simp
            have hβ8 : β ^ 8 * ξ ^ 8 = -(((B : ℚ) : ℂ)) ^ 2 := by
              have e : (β * ξ) ^ 8 = -(((B : ℚ) : ℂ)) ^ 2 := hyeq.symm ▸ hy8
              rwa [mul_pow] at e
            by_cases hT3 : T = 3
            · -- Boundary: `β⁴ = ±B`, integer fourth-power obstruction.
              have hξ8 : ξ ^ 8 = -1 := by
                have h := prim_two_pow_succ_pow_eq_neg_one85 hξprim
                rw [hT3] at h
                exact h
              rw [hξ8] at hβ8
              have hβ82 : β ^ 8 = (((B : ℚ) : ℂ)) ^ 2 := by linear_combination -hβ8
              have hclear : ∀ c : ℚ, c ≠ 0 → β ^ 4 = ((c : ℚ) : ℂ) →
                  (sqfRat c).natAbs = 2 → False := by
                intro c hc0 hβc hdc
                obtain ⟨t, ht0, hcdecomp⟩ := exists_sqfRat_decomp hc0
                have hsqfc : sqfRat c = 2 ∨ sqfRat c = -2 := by
                  have hsq : (sqfRat c) ^ 2 = (2 : ℤ) ^ 2 := by
                    rw [show (sqfRat c) ^ 2 = (((sqfRat c).natAbs : ℤ)) ^ 2 from by
                      rw [Int.natCast_natAbs, sq_abs], hdc]
                    norm_num
                  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
                  · exact Or.inl h
                  · exact Or.inr (by linear_combination h)
                have hsqfne : sqfRat c ≠ 0 := by
                  rcases hsqfc with h | h <;> rw [h] <;> norm_num
                set k : ℤ := sqfRat c * (t.num * (t.den : ℤ)) ^ 2 with hkdef
                have htden : ((t.den : ℚ)) ≠ 0 := by
                  exact_mod_cast t.den_ne_zero
                have hnum0 : t.num ≠ 0 := Rat.num_ne_zero.mpr ht0
                have hkQ : ((k : ℤ) : ℚ) = c * ((t.den : ℚ)) ^ 4 := by
                  have ht2 : t ^ 2 = ((t.num : ℚ)) ^ 2 / ((t.den : ℚ)) ^ 2 := by
                    rw [← div_pow, Rat.num_div_den]
                  rw [hkdef]
                  push_cast
                  conv_rhs => rw [hcdecomp]
                  rw [ht2]
                  field_simp
                have hk0 : k ≠ 0 := by
                  rw [hkdef]
                  exact mul_ne_zero hsqfne (pow_ne_zero 2
                    (mul_ne_zero hnum0 (by exact_mod_cast t.den_ne_zero)))
                have hsqfIntk : sqfInt k = sqfRat c := by
                  have hkQ2 : ((k : ℤ) : ℚ) =
                      ((sqfRat c : ℤ) : ℚ) * (((t.num * (t.den : ℤ) : ℤ) : ℚ)) ^ 2 := by
                    rw [hkdef]; push_cast; ring
                  have h1 : sqfRat c = sqfRat (((k : ℤ)) : ℚ) :=
                    eq_sqfRat_of_decomp (by exact_mod_cast hk0) (squarefree_sqfRat c)
                      (show (((t.num * (t.den : ℤ) : ℤ) : ℚ)) ≠ 0 from by
                        exact_mod_cast mul_ne_zero hnum0
                          (by exact_mod_cast t.den_ne_zero)) hkQ2
                  rw [sqfRat_intCast] at h1
                  exact h1.symm
                set yβ : ℂ := β * ((t.den : ℚ) : ℂ) with hyβdef
                have hyβmem : yβ ∈ cycloAdj (ζ ^ 2) :=
                  mul_mem hβ (by
                    simpa using IntermediateField.algebraMap_mem
                      (cycloAdj (ζ ^ 2)) ((t.den : ℚ)))
                have hyβ4 : yβ ^ 4 = ((k : ℤ) : ℂ) := by
                  rw [hyβdef, mul_pow, hβc]
                  exact_mod_cast hkQ.symm
                exact false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one
                  (mul_ne_zero (pow_ne_zero T (by norm_num)) hm0) hζ2prim hk0
                  hyβmem hyβ4
                  (by rw [hsqfIntk]; rcases hsqfc with h | h <;> rw [h] <;> norm_num)
                  (by rw [hsqfIntk]; rcases hsqfc with h | h <;> rw [h] <;> norm_num)
              have hβ42 : (β ^ 4) ^ 2 = (((B : ℚ) : ℂ)) ^ 2 := by
                rw [← pow_mul]
                exact hβ82
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ42 with h | h
              · exact hclear B hB h hd
              · have hβc : β ^ 4 = (((-B : ℚ)) : ℂ) := by
                  rw [h]; simp
                exact hclear (-B) (neg_ne_zero.mpr hB) hβc (by
                  rw [sqfRat_neg hB, Int.natAbs_neg]; exact hd)
            · -- `T ≥ 4`: raise `β⁸ξ⁸ = -B²` to `2^{T-3}`; descent at `T`.
              have hT4 : 4 ≤ T := by omega
              have hexp83 : (8 : ℕ) * 2 ^ (T - 3) = 2 ^ T := by
                rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add,
                  show 3 + (T - 3) = T by omega]
              have hraise : (β ^ 8 * ξ ^ 8) ^ (2 ^ (T - 3)) =
                  (-(((B : ℚ) : ℂ)) ^ 2) ^ (2 ^ (T - 3)) := by rw [hβ8]
              rw [mul_pow] at hraise
              have eβ : (β ^ 8) ^ (2 ^ (T - 3)) = β ^ (2 ^ T) := by
                rw [← pow_mul, hexp83]
              have eξ : (ξ ^ 8) ^ (2 ^ (T - 3)) = -1 := by
                rw [← pow_mul, hexp83]
                exact prim_two_pow_succ_pow_eq_neg_one85 hξprim
              have eRHS : (-(((B : ℚ) : ℂ)) ^ 2) ^ (2 ^ (T - 3)) =
                  (((B : ℚ) : ℂ)) ^ (2 ^ (T - 2)) := by
                have hEven : Even (2 ^ (T - 3)) :=
                  ⟨2 ^ (T - 4), by
                    rw [show T - 3 = (T - 4) + 1 by omega, pow_succ]; ring⟩
                rw [hEven.neg_pow, ← pow_mul,
                  show 2 * 2 ^ (T - 3) = 2 ^ (T - 2) by
                    rw [← pow_succ', show T - 3 + 1 = T - 2 by omega]]
              rw [eβ, eξ, eRHS] at hraise
              have hcast : (((B ^ (2 ^ (T - 4)) : ℚ) : ℂ)) ^ 4 =
                  (((B : ℚ) : ℂ)) ^ (2 ^ (T - 2)) := by
                push_cast
                rw [← pow_mul,
                  show 2 ^ (T - 4) * 4 = 2 ^ (T - 2) by
                    rw [show T - 2 = (T - 4) + 2 by omega, pow_add]
                    norm_num]
              have hβeq : β ^ (2 ^ T) =
                  -((((B ^ (2 ^ (T - 4)) : ℚ)) : ℂ)) ^ 4 := by
                rw [hcast]
                linear_combination -hraise
              exact false_of_pow_two_pow_neg_rpow_four_mem_cycloAdj86 T (by omega)
                hm0 hmodd hζ2prim (pow_ne_zero _ hB) hβ hβeq
          · have hyeq : y = A := by rw [hyrep, hβ0]; simp
            have hyE : y ∈ E := hyeq.symm ▸ hA
            exact ih (by omega) hm0 hmodd hζ2prim hB hd hyE hy8

/-! ## Level-`L ≥ 3` negative-square classification -/

/-- If `ρ^{2^{L-1}} = -1` (`L ≥ 1`), then `ρ` is a primitive
`2^L`-th root. -/
theorem isPrimitiveRoot_two_pow_of_pow_eq_neg_one86 {ρ : ℂ} {L : ℕ} (hL : 1 ≤ L)
    (h : ρ ^ (2 ^ (L - 1)) = -1) : IsPrimitiveRoot ρ (2 ^ L) := by
  have h2L : ρ ^ (2 ^ L) = 1 := by
    have e : (2 : ℕ) ^ L = 2 ^ (L - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hL]
    rw [e, pow_mul, h]
    norm_num
  have hdvdL : orderOf ρ ∣ 2 ^ L := orderOf_dvd_of_pow_eq_one h2L
  have hnotdvd : ¬ orderOf ρ ∣ 2 ^ (L - 1) := by
    intro hdvd
    have h1 : ρ ^ (2 ^ (L - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    rw [h] at h1
    norm_num at h1
  obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvdL
  have hjL : j = L := by
    by_contra hjne
    have hjle' : j ≤ L - 1 := by omega
    exact hnotdvd (hj.symm ▸ pow_dvd_pow 2 hjle')
  rw [hjL] at hj
  exact IsPrimitiveRoot.iff_orderOf.mpr hj

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Galois ratio.** If `x^{2^L} = -s²` in `ℚ(ζ_N)` (`L ≥ 2`),
then `2^L ∣ N`: conjugation negating `ι = x^{2^{L-1}}/s` gives
`ρ = σ(x)/x` with `ρ^{2^{L-1}} = -1`, a primitive `2^L`-th
root, and (T1) applies. -/
theorem two_pow_dvd_of_pow_two_pow_neg_sq_mem_cycloAdj86 {N L : ℕ} (hN : N ≠ 0)
    (hL : 2 ≤ L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {s : ℚ} (hs : s ≠ 0)
    {x : ℂ} (hx : x ∈ cycloAdj ζ)
    (hxL : x ^ (2 ^ L) = -(((s : ℚ) : ℂ)) ^ 2) :
    2 ^ L ∣ N := by
  classical
  have hsC : (((s : ℚ) : ℂ)) ≠ 0 := by exact_mod_cast hs
  have hsmem : ((s : ℚ) : ℂ) ∈ cycloAdj ζ := by
    simpa using IntermediateField.algebraMap_mem (cycloAdj ζ) s
  set ι : ℂ := x ^ (2 ^ (L - 1)) / ((s : ℚ) : ℂ) with hιdef
  have hιmem : ι ∈ cycloAdj ζ := div_mem (pow_mem hx _) hsmem
  have hιs : x ^ (2 ^ (L - 1)) = ι * ((s : ℚ) : ℂ) := by
    rw [hιdef, div_mul_cancel₀ _ hsC]
  have hι2 : ι ^ 2 = -1 := by
    rw [hιdef, div_pow]
    have e1 : (x ^ (2 ^ (L - 1))) ^ 2 = x ^ (2 ^ L) := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L)]
    rw [e1, hxL, neg_div, div_self (pow_ne_zero 2 hsC)]
  have hι0 : ι ≠ 0 := by
    intro h0
    rw [h0] at hι2
    simp at hι2
  have : NeZero N := ⟨hN⟩
  have : IsCyclotomicExtension {N} ℚ ↥(cycloAdj ζ) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      N ℚ ℂ (cycloAdj ζ) hζ).mpr rfl
  have : IsAbelianGalois ℚ ↥(cycloAdj ζ) :=
    IsCyclotomicExtension.isAbelianGalois {N} ℚ _
  obtain ⟨σ, hσ⟩ := exists_gal_neg_of_sq_eq_mem_cycloAdj hN hζ
    squarefree_neg_one_int (by norm_num) hιmem (by simp [hι2])
  set ρ : ℂ := ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) / x with hρdef
  have hρmem : ρ ∈ cycloAdj ζ := div_mem (σ ⟨x, hx⟩).2 hx
  have hσxpow : ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) ^ (2 ^ (L - 1)) =
      ((σ ⟨x ^ (2 ^ (L - 1)), pow_mem hx _⟩ : ↥(cycloAdj ζ)) : ℂ) := by
    have hwsub : (⟨x, hx⟩ : ↥(cycloAdj ζ)) ^ (2 ^ (L - 1)) =
        ⟨x ^ (2 ^ (L - 1)), pow_mem hx _⟩ := by
      apply Subtype.ext
      simp
    have h := congrArg (fun w : ↥(cycloAdj ζ) => ((w : ℂ)))
      (map_pow σ (⟨x, hx⟩ : ↥(cycloAdj ζ)) (2 ^ (L - 1)))
    rw [hwsub] at h
    simpa using h.symm
  have hσw : ((σ ⟨x ^ (2 ^ (L - 1)), pow_mem hx _⟩ : ↥(cycloAdj ζ)) : ℂ) =
      -ι * ((s : ℚ) : ℂ) := by
    have hwsub : (⟨x ^ (2 ^ (L - 1)), pow_mem hx _⟩ : ↥(cycloAdj ζ)) =
        ⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) s := by
      apply Subtype.ext
      simp only [IntermediateField.coe_mul, IntermediateField.coe_algebraMap_apply]
      simp [hιdef, div_mul_cancel₀ _ hsC]
    have hsub : σ ⟨x ^ (2 ^ (L - 1)), pow_mem hx _⟩ =
        -⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) s := by
      calc σ ⟨x ^ (2 ^ (L - 1)), pow_mem hx _⟩ =
            σ (⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) s) := by rw [hwsub]
        _ = σ ⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) s := by
            rw [map_mul, AlgEquiv.commutes]
        _ = -⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) s := by rw [hσ]
    have h2 := congrArg (fun w : ↥(cycloAdj ζ) => ((w : ℂ))) hsub
    simpa using h2
  have hρpow : ρ ^ (2 ^ (L - 1)) = -1 := by
    have e1 : ρ ^ (2 ^ (L - 1)) =
        ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) ^ (2 ^ (L - 1)) / x ^ (2 ^ (L - 1)) := by
      rw [hρdef, div_pow]
    rw [e1, hσxpow, hσw, hιs, neg_mul, neg_div,
      div_self (mul_ne_zero hι0 hsC)]
  have hρprim : IsPrimitiveRoot ρ (2 ^ L) :=
    isPrimitiveRoot_two_pow_of_pow_eq_neg_one86 (by omega) hρpow
  exact two_pow_dvd_of_isPrimitiveRoot_mem_cycloAdj86 hN (t := L) hL hζ hρmem hρprim

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Level-`L ≥ 3` negative-square classification (in `ℚ(ζ_N)`).**
`x^{2^L} = -s²` solvable iff `|sqfRat s| = 1` (say `s = ±r²`),
`2^{L+1} ∣ N`, and `r` is a `2^{L-2}`-th power in `ℚ(ζ_N)`.
The `|sqfRat s| = 2` case is NoEight; the `2^{L+1} ∣ N`
necessity is the descent lemma; extraction of the
`2^{L-2}`-th root of `r` is `x/ξ` for a primitive `2^{L+1}`-th
root `ξ` with `ξ^{2^{L-2}} = x^{2^{L-2}}/r`. -/
theorem pow_two_pow_neg_sq_iff86_cycloAdj {N L : ℕ} (hN : N ≠ 0) (hL : 3 ≤ L)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {s : ℚ} (hs : s ≠ 0) :
    (∃ x ∈ cycloAdj ζ, x ^ (2 ^ L) = -(((s : ℚ) : ℂ)) ^ 2) ↔
      ∃ r : ℚ, (s = r ^ 2 ∨ s = -(r ^ 2)) ∧ 2 ^ (L + 1) ∣ N ∧
        ∃ u ∈ cycloAdj ζ, u ^ (2 ^ (L - 2)) = ((r : ℚ) : ℂ) := by
  classical
  have hsC : (((s : ℚ) : ℂ)) ≠ 0 := by exact_mod_cast hs
  have hratmem : ∀ (F : IntermediateField ℚ ℂ) (q : ℚ), ((q : ℚ) : ℂ) ∈ F :=
    fun F q => by simpa using IntermediateField.algebraMap_mem F q
  have hexp4 : (2 : ℕ) ^ (L - 2) * 4 = 2 ^ L := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, show (L - 2) + 2 = L by omega]
  constructor
  · rintro ⟨x, hx, hxL⟩
    have hy8mem : x ^ (2 ^ (L - 3)) ∈ cycloAdj ζ := pow_mem hx _
    have hy8 : (x ^ (2 ^ (L - 3))) ^ 8 = -(((s : ℚ) : ℂ)) ^ 2 := by
      rw [← pow_mul,
        show (2 : ℕ) ^ (L - 3) * 8 = 2 ^ L by
          rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add,
            show (L - 3) + 3 = L by omega]]
      exact hxL
    have h8dvd : 8 ∣ N :=
      eight_dvd_of_pow_eight_neg_sq_mem_cycloAdj85 hN hζ hs hy8mem hy8
    have hd12 := sqfRat_natAbs_eq_one_or_two_of_pow_eight_neg_sq_cycloAdj
      hN hζ h8dvd hs hy8mem hy8
    rcases hd12 with hd1 | hd2
    · -- `|sqfRat s| = 1`: `s = ±r²`.
      have hsq : (sqfRat s) ^ 2 = (1 : ℤ) ^ 2 := by
        rw [show (sqfRat s) ^ 2 = (((sqfRat s).natAbs : ℤ)) ^ 2 from by
          rw [Int.natCast_natAbs, sq_abs], hd1]
        norm_num
      have hpm : sqfRat s = 1 ∨ sqfRat s = -1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact Or.inl h
        · exact Or.inr (by linear_combination h)
      obtain ⟨r, hr0, hdecomp⟩ := exists_sqfRat_decomp hs
      have hs_cases : s = r ^ 2 ∨ s = -(r ^ 2) := by
        rcases hpm with h | h
        · left
          rw [hdecomp, h]; simp
        · right
          rw [hdecomp, h]; simp
      have hs2 : s ^ 2 = r ^ 4 := by
        rcases hs_cases with h | h <;> rw [h]
        · rw [← pow_mul]
        · rw [neg_sq, ← pow_mul]
      have hxLr : x ^ (2 ^ L) = -(((r : ℚ) : ℂ)) ^ 4 := by
        have hcast : (((s : ℚ) : ℂ)) ^ 2 = (((r : ℚ) : ℂ)) ^ 4 := by
          exact_mod_cast hs2
        rw [hxL, hcast]
      have hrC : (((r : ℚ) : ℂ)) ≠ 0 := by exact_mod_cast hr0
      -- `2^{L+1} ∣ N` by the descent lemma.
      have h2Ldvd : 2 ^ L ∣ N :=
        two_pow_dvd_of_pow_two_pow_neg_sq_mem_cycloAdj86 hN (by omega) hζ hs hx hxL
      have h2L1dvd : 2 ^ (L + 1) ∣ N := by
        by_contra hnot
        have hv1 : L ≤ N.factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN).mp h2Ldvd
        have hv2 : ¬ L + 1 ≤ N.factorization 2 :=
          fun hle => hnot ((Nat.Prime.pow_dvd_iff_le_factorization
            Nat.prime_two hN).mpr hle)
        have hvL : N.factorization 2 = L := by omega
        have hm0' : oddPart N ≠ 0 := (oddPart_pos (Nat.pos_of_ne_zero hN)).ne'
        have hmodd' : Odd (oddPart N) := by
          rcases Nat.even_or_odd (oddPart N) with hev | hod
          · exact absurd (even_iff_two_dvd.mp hev) (not_two_dvd_oddPart hN)
          · exact hod
        have hNform : N = 2 ^ L * oddPart N := by
          rw [← hvL]
          exact two_pow_mul_oddPart.symm
        have hζ' : IsPrimitiveRoot ζ (2 ^ L * oddPart N) := by
          rw [← hNform]; exact hζ
        exact false_of_pow_two_pow_neg_rpow_four_mem_cycloAdj86 L (by omega)
          hm0' hmodd' hζ' hr0 hx hxLr
      refine ⟨r, hs_cases, h2L1dvd, ?_⟩
      -- Extract `u` with `u^{2^{L-2}} = r`.
      set ξ0 : ℂ := ζ ^ (N / 2 ^ (L + 1)) with hξ0def
      have hξ0prim : IsPrimitiveRoot ξ0 (2 ^ (L + 1)) :=
        hζ.pow (by omega) (Nat.div_mul_cancel h2L1dvd).symm
      have hξ0mem : ξ0 ∈ cycloAdj ζ :=
        pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) _
      set η3 : ℂ := x ^ (2 ^ (L - 2)) / ((r : ℚ) : ℂ) with hη3def
      have hη3mem : η3 ∈ cycloAdj ζ := div_mem (pow_mem hx _) (hratmem _ _)
      have hη34 : η3 ^ 4 = -1 := by
        rw [hη3def, div_pow]
        have e : (x ^ (2 ^ (L - 2))) ^ 4 = x ^ (2 ^ L) := by
          rw [← pow_mul, hexp4]
        rw [e, hxLr, neg_div, div_self (pow_ne_zero 4 hrC)]
      have hη3prim : IsPrimitiveRoot η3 8 :=
        isPrimitiveRoot_eight_of_pow_four_eq_neg_one86 hη34
      have hη3ne : η3 ≠ 0 := by
        intro h0
        rw [h0] at hη34
        simp at hη34
      set ξ8 : ℂ := ξ0 ^ (2 ^ (L - 2)) with hξ8def
      have hξ8prim : IsPrimitiveRoot ξ8 8 := by
        rw [hξ8def]
        exact hξ0prim.pow (by positivity) (by
          rw [show L + 1 = (L - 2) + 3 by omega, pow_add]; norm_num)
      have hx2eq : x ^ (2 ^ (L - 2)) = ((r : ℚ) : ℂ) * η3 := by
        rw [mul_comm (((r : ℚ) : ℂ)) η3, hη3def, div_mul_cancel₀ _ hrC]
      obtain ⟨j, hj8, hj⟩ := hξ8prim.eq_pow_of_pow_eq_one hη3prim.pow_eq_one
      have hξpow_of : ∀ j : ℕ, (ξ0 ^ j) ^ (2 ^ (L - 2)) = ξ8 ^ j := by
        intro j
        rw [← pow_mul, mul_comm j _, pow_mul]
      interval_cases j
      · exfalso
        have h1 : η3 = 1 := by rw [← hj]; simp
        rw [h1] at hη34
        norm_num at hη34
      · refine ⟨x / ξ0, div_mem hx hξ0mem, ?_⟩
        have hξpow : ξ0 ^ (2 ^ (L - 2)) = η3 := by
          have h := hξpow_of 1
          simpa using h.trans hj
        rw [div_pow, hξpow, hx2eq, mul_div_cancel_right₀ _ hη3ne]
      · exfalso
        have h1 : η3 ^ 4 = 1 := by
          rw [← hj, ← pow_mul, show (2 : ℕ) * 4 = 8 from rfl]
          exact hξ8prim.pow_eq_one
        rw [h1] at hη34
        norm_num at hη34
      · refine ⟨x / ξ0 ^ 3, div_mem hx (pow_mem hξ0mem 3), ?_⟩
        have hξpow : (ξ0 ^ 3) ^ (2 ^ (L - 2)) = η3 := (hξpow_of 3).trans hj
        rw [div_pow, hξpow, hx2eq, mul_div_cancel_right₀ _ hη3ne]
      · exfalso
        have h1 : η3 ^ 4 = 1 := by
          rw [← hj, ← pow_mul, show (4 : ℕ) * 4 = 8 * 2 from rfl, pow_mul,
            hξ8prim.pow_eq_one]
          simp
        rw [h1] at hη34
        norm_num at hη34
      · refine ⟨x / ξ0 ^ 5, div_mem hx (pow_mem hξ0mem 5), ?_⟩
        have hξpow : (ξ0 ^ 5) ^ (2 ^ (L - 2)) = η3 := (hξpow_of 5).trans hj
        rw [div_pow, hξpow, hx2eq, mul_div_cancel_right₀ _ hη3ne]
      · exfalso
        have h1 : η3 ^ 4 = 1 := by
          rw [← hj, ← pow_mul, show (6 : ℕ) * 4 = 8 * 3 from rfl, pow_mul,
            hξ8prim.pow_eq_one]
          simp
        rw [h1] at hη34
        norm_num at hη34
      · refine ⟨x / ξ0 ^ 7, div_mem hx (pow_mem hξ0mem 7), ?_⟩
        have hξpow : (ξ0 ^ 7) ^ (2 ^ (L - 2)) = η3 := (hξpow_of 7).trans hj
        rw [div_pow, hξpow, hx2eq, mul_div_cancel_right₀ _ hη3ne]
    · -- `|sqfRat s| = 2`: NoEight.
      exfalso
      have hv3 : 3 ≤ N.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN).mp h8dvd
      have hm0' : oddPart N ≠ 0 := (oddPart_pos (Nat.pos_of_ne_zero hN)).ne'
      have hmodd' : Odd (oddPart N) := by
        rcases Nat.even_or_odd (oddPart N) with hev | hod
        · exact absurd (even_iff_two_dvd.mp hev) (not_two_dvd_oddPart hN)
        · exact hod
      have hNform : N = 2 ^ (N.factorization 2) * oddPart N :=
        two_pow_mul_oddPart.symm
      have hζ' : IsPrimitiveRoot ζ (2 ^ (N.factorization 2) * oddPart N) := by
        rw [← hNform]; exact hζ
      exact false_of_pow_eight_neg_sq_two_mem_cycloAdj86 _ hv3 hm0' hmodd' hζ' hs hd2
        hy8mem hy8
  · rintro ⟨r, hs_cases, h2L1dvd, u, humem, hu_eq⟩
    have hs2 : s ^ 2 = r ^ 4 := by
      rcases hs_cases with h | h <;> rw [h]
      · rw [← pow_mul]
      · rw [neg_sq, ← pow_mul]
    set ξ0 : ℂ := ζ ^ (N / 2 ^ (L + 1)) with hξ0def
    have hξ0prim : IsPrimitiveRoot ξ0 (2 ^ (L + 1)) :=
      hζ.pow (by omega) (Nat.div_mul_cancel h2L1dvd).symm
    have hξ0mem : ξ0 ∈ cycloAdj ζ :=
      pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) _
    have hξ0pow : ξ0 ^ (2 ^ L) = -1 :=
      prim_two_pow_succ_pow_eq_neg_one85 hξ0prim
    refine ⟨u * ξ0, mul_mem humem hξ0mem, ?_⟩
    have huL : u ^ (2 ^ L) = (((r : ℚ) : ℂ)) ^ 4 := by
      have e : u ^ (2 ^ L) = (u ^ (2 ^ (L - 2))) ^ 4 := by
        rw [← pow_mul, hexp4]
      rw [e, hu_eq]
    rw [mul_pow, huL, hξ0pow]
    have hcast : (((s : ℚ) : ℂ)) ^ 2 = (((r : ℚ) : ℂ)) ^ 4 := by
      exact_mod_cast hs2
    rw [hcast]
    ring

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Level-`L ≥ 3` negative-square classification (in `Fcyc`).**
`-s²` is a `2^L`-th power in `Fcyc` iff `s = ±r²`,
`2^{L+1} ∣ 2l`, and `r` is a `2^{L-2}`-th power in `Fcyc`
(no residual case). -/
theorem exists_pow_two_pow_neg_sq_iff86 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} {s : ℚ} (hs : s ≠ 0) {L : ℕ} (hL : 3 ≤ L) :
    (∃ x : Fcyc m n k0, x ^ (2 ^ L) = algebraMap ℚ (Fcyc m n k0) (-(s ^ 2))) ↔
      ∃ r : ℚ, (s = r ^ 2 ∨ s = -(r ^ 2)) ∧ 2 ^ (L + 1) ∣ 2 * Nat.lcm m n ∧
        ∃ u : Fcyc m n k0, u ^ (2 ^ (L - 2)) = algebraMap ℚ (Fcyc m n k0) r := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hN : 2 * Nat.lcm m n ≠ 0 := by omega
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hymem, hy⟩ := exists_pow_mem_cycloAdj_of_fcyc ⟨x, hx⟩
    have hy' : y ^ (2 ^ L) = -(((s : ℚ) : ℂ)) ^ 2 := by
      rw [hy]; simp
    obtain ⟨r, hsr, h2dvd, uC, huCmem, huC⟩ :=
      (pow_two_pow_neg_sq_iff86_cycloAdj hN hL (zetaC_prim hl_ne) hs).mp
        ⟨y, hymem, hy'⟩
    refine ⟨r, hsr, h2dvd, ?_⟩
    obtain ⟨u, hu⟩ := exists_fcyc_val_eq_of_mem_cycloAdj huCmem
    refine ⟨u, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, hu, IntermediateField.coe_algebraMap_apply]
    rw [huC]
    simp
  · rintro ⟨r, hsr, h2dvd, u, hu⟩
    have huCmem : (((u : KMN m n k0) : ℂ)) ∈ cycloAdj (zetaC (Nat.lcm m n)) :=
      coe_mem_cycloAdj_zetaC_of_mem_fcyc u.2
    have huC : (((u : KMN m n k0) : ℂ)) ^ (2 ^ (L - 2)) = ((r : ℚ) : ℂ) := by
      have h2 := congrArg (fun w : Fcyc m n k0 => (((w : KMN m n k0) : ℂ))) hu
      simp only [IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply] at h2
      simpa using h2
    obtain ⟨xC, hxCmem, hxC⟩ :=
      (pow_two_pow_neg_sq_iff86_cycloAdj hN hL (zetaC_prim hl_ne) hs).mpr
        ⟨r, hsr, h2dvd, ((u : KMN m n k0) : ℂ), huCmem, huC⟩
    obtain ⟨x, hxval⟩ := exists_fcyc_val_eq_of_mem_cycloAdj hxCmem
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, hxval, IntermediateField.coe_algebraMap_apply]
    rw [hxC]
    simp

/-- **Level-`3` residual discharged:** if `|sqfRat s| = 2` then
`-s²` is not an eighth power in `Fcyc` (for every `s₂`, in
particular when `16 ∣ 2l`). -/
theorem not_exists_pow_eight_neg_sq_of_sqfNatAbs_eq_two86 {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k0 : ℤ} {s : ℚ} (hs : s ≠ 0) (hd : (sqfRat s).natAbs = 2) :
    ¬ ∃ x : Fcyc m n k0, x ^ 8 = algebraMap ℚ (Fcyc m n k0) (-(s ^ 2)) := by
  rintro ⟨x, hx⟩
  obtain ⟨r, hsr, -, -⟩ :=
    (exists_pow_two_pow_neg_sq_iff86 hm hn hs (L := 3) (by norm_num)).mp ⟨x, hx⟩
  have hr0 : r ≠ 0 := by
    intro h0
    apply hs
    rcases hsr with h | h <;> rw [h, h0] <;> simp
  have hsqf : sqfRat s = 1 ∨ sqfRat s = -1 := by
    rcases hsr with h | h
    · exact Or.inl (by rw [h]; exact sqfRat_sq hr0)
    · exact Or.inr (by
        rw [h, sqfRat_neg (pow_ne_zero 2 hr0), sqfRat_sq hr0])
  rcases hsqf with h | h <;> rw [h] at hd <;> norm_num at hd

/-! ## The residual-free recursive criterion -/

/-- **General `2^j`-power criterion (residual-free form).** Same
recursion as Phase 85's `PowTwoArith85`, but the level-`≥ 3`
negative-square branch is only the explicit condition
(`s = ±r²`, `2^{L+1} ∣ 2l`, `r` a `2^{L-2}`-th power): the
residuals are discharged by `exists_pow_two_pow_neg_sq_iff86`. -/
def PowTwoArith86 (m n : ℕ) (k : ℤ) : ℕ → ℚ → Prop
  | 0, _ => True
  | 1, a => ttest83 m n a
  | (j + 2), a =>
      (∃ s : ℚ, a = s ^ 2 ∧
        (PowTwoArith86 m n k (j + 1) s ∨ PowTwoArith86 m n k (j + 1) (-s))) ∨
      (∃ s : ℚ, a = -(s ^ 2) ∧ (match j with
        | 0 => NegSq85_two m n s
        | (j' + 1) =>
            ∃ r : ℚ, (s = r ^ 2 ∨ s = -(r ^ 2)) ∧
              2 ^ (j' + 4) ∣ 2 * Nat.lcm m n ∧
              PowTwoArith86 m n k (j' + 1) r))

theorem powTwoArith86_zero (m n : ℕ) (k : ℤ) (a : ℚ) :
    PowTwoArith86 m n k 0 a ↔ True := Iff.rfl

theorem powTwoArith86_one (m n : ℕ) (k : ℤ) (a : ℚ) :
    PowTwoArith86 m n k 1 a ↔ ttest83 m n a := Iff.rfl

/-- Level `j+2` unfolding of `PowTwoArith86`. -/
theorem powTwoArith86_succ_succ (m n : ℕ) (k : ℤ) (j : ℕ) (a : ℚ) :
    PowTwoArith86 m n k (j + 2) a ↔
      (∃ s : ℚ, a = s ^ 2 ∧
        (PowTwoArith86 m n k (j + 1) s ∨ PowTwoArith86 m n k (j + 1) (-s))) ∨
      (∃ s : ℚ, a = -(s ^ 2) ∧ (match j with
        | 0 => NegSq85_two m n s
        | (j' + 1) =>
            ∃ r : ℚ, (s = r ^ 2 ∨ s = -(r ^ 2)) ∧
              2 ^ (j' + 4) ∣ 2 * Nat.lcm m n ∧
              PowTwoArith86 m n k (j' + 1) r)) := by
  rw [PowTwoArith86.eq_3]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **General `2^j`-power criterion, residual-free.** For every
`j` and every `0 ≠ a ∈ ℚ`, `a` is a `2^j`-th power in `Fcyc`
iff `PowTwoArith86 m n k j a` (fully arithmetic, no residuals). -/
theorem exists_pow_two_pow_rat_iff_powTwoArith86 {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k0 : ℤ} {a : ℚ} (ha : a ≠ 0) (j : ℕ) :
    (∃ x : Fcyc m n k0, x ^ (2 ^ j) = algebraMap ℚ (Fcyc m n k0) a) ↔
      PowTwoArith86 m n k0 j a := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have step : ∀ j : ℕ,
      (∀ b : ℚ, b ≠ 0 →
        ((∃ x : Fcyc m n k0, x ^ (2 ^ j) = algebraMap ℚ (Fcyc m n k0) b) ↔
          PowTwoArith86 m n k0 j b)) →
      (∀ b : ℚ, b ≠ 0 →
        ((∃ x : Fcyc m n k0, x ^ (2 ^ (j + 1)) = algebraMap ℚ (Fcyc m n k0) b) ↔
          PowTwoArith86 m n k0 (j + 1) b)) →
      ∀ b : ℚ, b ≠ 0 →
        ((∃ x : Fcyc m n k0, x ^ (2 ^ (j + 2)) = algebraMap ℚ (Fcyc m n k0) b) ↔
          PowTwoArith86 m n k0 (j + 2) b) := by
    intro j IHj IHj1 a ha
    rw [powTwoArith86_succ_succ]
    by_cases h1 : sqfRat a = 1
    · -- `d = 1` branch (complete by recursion + IH).
      obtain ⟨s₀, hs₀, hdec⟩ := exists_sqfRat_decomp ha
      have haeq : a = s₀ ^ 2 := by rw [hdec, h1]; simp
      have hrec : (∃ x : Fcyc m n k0, x ^ (2 ^ (j + 2)) =
            algebraMap ℚ (Fcyc m n k0) a) ↔
          (∃ x : Fcyc m n k0, x ^ (2 ^ (j + 1)) =
            algebraMap ℚ (Fcyc m n k0) s₀) ∨
          (∃ x : Fcyc m n k0, x ^ (2 ^ (j + 1)) =
            algebraMap ℚ (Fcyc m n k0) (-s₀)) := by
        have h := exists_pow_two_pow_succ_eq_sq_iff (F := Fcyc m n k0)
          (b := algebraMap ℚ (Fcyc m n k0) s₀) (j + 1)
        rw [haeq, map_pow, map_neg]
        exact h
      constructor
      · intro h
        refine Or.inl ⟨s₀, haeq, ?_⟩
        rcases hrec.mp h with h2 | h2
        · exact Or.inl ((IHj1 s₀ hs₀).mp h2)
        · exact Or.inr ((IHj1 (-s₀) (neg_ne_zero.mpr hs₀)).mp h2)
      · rintro (⟨s', hs', hP⟩ | ⟨s', hs', -⟩)
        · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
          have hsq2 : s' ^ 2 = s₀ ^ 2 := by rw [← hs']; exact haeq
          have hss : s' = s₀ ∨ s' = -s₀ :=
            sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
          have htr : PowTwoArith86 m n k0 (j + 1) s₀ ∨
              PowTwoArith86 m n k0 (j + 1) (-s₀) := by
            rcases hP with hP | hP <;> rcases hss with hss | hss
            · rw [hss] at hP; exact Or.inl hP
            · rw [hss] at hP; exact Or.inr hP
            · rw [hss] at hP; exact Or.inr hP
            · rw [hss] at hP
              exact Or.inl (by simpa using hP)
          rcases htr with h2 | h2
          · exact hrec.mpr (Or.inl ((IHj1 s₀ hs₀).mpr h2))
          · exact hrec.mpr (Or.inr ((IHj1 (-s₀) (neg_ne_zero.mpr hs₀)).mpr h2))
        · exfalso
          have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
          have hsqfa : sqfRat a = -1 := by
            rw [hs']; exact sqfRat_neg_sq85 hs'0
          rw [h1] at hsqfa
          norm_num at hsqfa
    · by_cases hm1 : sqfRat a = -1
      · -- `d = -1` branch, by level.
        obtain ⟨s₀, hs₀, hdec⟩ := exists_sqfRat_decomp ha
        have haeq : a = -(s₀ ^ 2) := by rw [hdec, hm1]; simp
        rcases j with _ | j'
        · -- Level `2` (Phase 83, via Phase 85).
          show (∃ x : Fcyc m n k0, x ^ (2 ^ (0 + 2)) =
              algebraMap ℚ (Fcyc m n k0) a) ↔
            (∃ s : ℚ, a = s ^ 2 ∧
              (PowTwoArith86 m n k0 1 s ∨ PowTwoArith86 m n k0 1 (-s))) ∨
            (∃ s : ℚ, a = -(s ^ 2) ∧ NegSq85_two m n s)
          constructor
          · intro h
            obtain ⟨x, hx⟩ := h
            refine Or.inr ⟨s₀, haeq, ?_⟩
            apply (exists_pow_four_neg_sq_iff85 hm hn hs₀).mp
            refine ⟨x, ?_⟩
            rwa [haeq] at hx
          · rintro (⟨s', hs', -⟩ | ⟨s', hs', hM⟩)
            · exfalso
              have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
              have hsqfa : sqfRat a = 1 := by
                rw [hs']; exact sqfRat_sq hs'0
              rw [hm1] at hsqfa
              norm_num at hsqfa
            · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
              have hsq2 : s' ^ 2 = s₀ ^ 2 := by
                have h1' : (-(s' ^ 2) : ℚ) = -(s₀ ^ 2) := by
                  rw [← hs', haeq]
                exact neg_inj.mp h1'
              have hss : s' = s₀ ∨ s' = -s₀ :=
                sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
              have hM0 : NegSq85_two m n s₀ := by
                rcases hss with hss | hss
                · rwa [hss] at hM
                · rw [hss] at hM
                  exact (negSq85_two_neg m n s₀).mp hM
              obtain ⟨x, hx⟩ :=
                (exists_pow_four_neg_sq_iff85 hm hn hs₀).mpr hM0
              exact ⟨x, by rw [haeq]; exact hx⟩
        · -- Level `≥ 3`: the classification of this phase.
          show (∃ x : Fcyc m n k0, x ^ (2 ^ (j' + 1 + 2)) =
              algebraMap ℚ (Fcyc m n k0) a) ↔
            (∃ s : ℚ, a = s ^ 2 ∧
              (PowTwoArith86 m n k0 (j' + 1 + 1) s ∨
                PowTwoArith86 m n k0 (j' + 1 + 1) (-s))) ∨
            (∃ s : ℚ, a = -(s ^ 2) ∧
              ∃ r : ℚ, (s = r ^ 2 ∨ s = -(r ^ 2)) ∧
                2 ^ (j' + 4) ∣ 2 * Nat.lcm m n ∧
                PowTwoArith86 m n k0 (j' + 1) r)
          constructor
          · intro h
            obtain ⟨x, hx⟩ := h
            have hx' : x ^ (2 ^ (j' + 3)) =
                algebraMap ℚ (Fcyc m n k0) (-(s₀ ^ 2)) := by
              rwa [haeq] at hx
            obtain ⟨r, hsr, h2dvd, u, hu⟩ :=
              (exists_pow_two_pow_neg_sq_iff86 hm hn hs₀ (L := j' + 3)
                (by omega)).mp ⟨x, hx'⟩
            have hr0 : r ≠ 0 := by
              intro h0
              apply hs₀
              rcases hsr with h | h <;> rw [h, h0] <;> simp
            exact Or.inr ⟨s₀, haeq, r, hsr, h2dvd, (IHj r hr0).mp ⟨u, hu⟩⟩
          · rintro (⟨s', hs', -⟩ | ⟨s', hs', hM⟩)
            · exfalso
              have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
              have hsqfa : sqfRat a = 1 := by
                rw [hs']; exact sqfRat_sq hs'0
              rw [hm1] at hsqfa
              norm_num at hsqfa
            · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
              have hsq2 : s' ^ 2 = s₀ ^ 2 := by
                have h1' : (-(s' ^ 2) : ℚ) = -(s₀ ^ 2) := by
                  rw [← hs', haeq]
                exact neg_inj.mp h1'
              have hss : s' = s₀ ∨ s' = -s₀ :=
                sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
              have hM0 : ∃ r : ℚ, (s₀ = r ^ 2 ∨ s₀ = -(r ^ 2)) ∧
                  2 ^ (j' + 4) ∣ 2 * Nat.lcm m n ∧
                  PowTwoArith86 m n k0 (j' + 1) r := by
                rcases hss with hss | hss
                · rwa [hss] at hM
                · rw [hss] at hM
                  obtain ⟨r, hor, h2dvd, hP⟩ := hM
                  refine ⟨r, ?_, h2dvd, hP⟩
                  rcases hor with h | h
                  · right; linear_combination -h
                  · left; linear_combination -h
              obtain ⟨r, hsr, h2dvd, hP⟩ := hM0
              have hr0 : r ≠ 0 := by
                intro h0
                apply hs₀
                rcases hsr with h | h <;> rw [h, h0] <;> simp
              obtain ⟨u, hu⟩ := (IHj r hr0).mpr hP
              obtain ⟨x, hx⟩ :=
                (exists_pow_two_pow_neg_sq_iff86 hm hn hs₀ (L := j' + 3)
                  (by omega)).mpr ⟨r, hsr, h2dvd, u, hu⟩
              exact ⟨x, by rw [haeq]; exact hx⟩
      · -- `sqfRat a ∉ {±1}`: both sides false.
        constructor
        · intro h
          rcases sqfRat_eq_pm_one_of_exists_pow_two_pow hm hn ha (by omega) h
            with h1' | h1'
          · exact absurd h1' h1
          · exact absurd h1' hm1
        · rintro (⟨s', hs', -⟩ | ⟨s', hs', -⟩)
          · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
            have hsqfa : sqfRat a = 1 := by
              rw [hs']; exact sqfRat_sq hs'0
            exact absurd hsqfa h1
          · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
            have hsqfa : sqfRat a = -1 := by
              rw [hs']; exact sqfRat_neg_sq85 hs'0
            exact absurd hsqfa hm1
  have hmain : ∀ j : ℕ,
      (∀ b : ℚ, b ≠ 0 →
        ((∃ x : Fcyc m n k0, x ^ (2 ^ j) = algebraMap ℚ (Fcyc m n k0) b) ↔
          PowTwoArith86 m n k0 j b)) ∧
      (∀ b : ℚ, b ≠ 0 →
        ((∃ x : Fcyc m n k0, x ^ (2 ^ (j + 1)) = algebraMap ℚ (Fcyc m n k0) b) ↔
          PowTwoArith86 m n k0 (j + 1) b)) := by
    intro j
    induction j with
    | zero =>
        refine ⟨?_, ?_⟩
        · intro b _
          rw [powTwoArith86_zero]
          exact ⟨fun _ => trivial, fun _ =>
            ⟨algebraMap ℚ (Fcyc m n k0) b, by simp⟩⟩
        · intro b hb
          rw [powTwoArith86_one]
          exact exists_sq_fcyc_iff_sqfRat hm hn hb
    | succ j IH => exact ⟨IH.2, step j IH.1 IH.2⟩
  exact (hmain j).1 a ha

/-! ## Regressions at levels `2` and `3` -/

/-- Level `2` agrees with Phase 83's `pow2Arith83`. -/
theorem powTwoArith86_two_iff_pow2Arith83 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} {a : ℚ} (ha : a ≠ 0) :
    PowTwoArith86 m n k 2 a ↔ pow2Arith83 m n a := by
  rw [← exists_pow_two_pow_rat_iff_powTwoArith86 hm hn ha 2]
  show (∃ x : Fcyc m n k, x ^ 4 = algebraMap ℚ (Fcyc m n k) a) ↔
    pow2Arith83 m n a
  exact exists_pow_four_rat_iff_pow2Arith hm hn ha

/-- Level `3` at `s₂ = 3` agrees with Phase 84's complete
`powThreeArith84`. -/
theorem powTwoArith86_three_iff_powThreeArith84_of_factorization_two_eq_three
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} {a : ℚ} (ha : a ≠ 0)
    (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) :
    PowTwoArith86 m n k 3 a ↔ powThreeArith84 m n k a := by
  have h8 := dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
    hm hn hs3
  rw [← exists_pow_two_pow_rat_iff_powTwoArith86 hm hn ha 3]
  show (∃ x : Fcyc m n k, x ^ 8 = algebraMap ℚ (Fcyc m n k) a) ↔
    powThreeArith84 m n k a
  exact exists_pow_eight_rat_iff_powThreeArith84 hm hn h8.1 h8.2 ha

/-- Regression: `PowTwoArith86` agrees with `PowTwoArith85` on
nonzero radicands (both classify the same existential). -/
theorem powTwoArith86_iff_powTwoArith85 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} {a : ℚ} (ha : a ≠ 0) (j : ℕ) :
    PowTwoArith86 m n k j a ↔ PowTwoArith85 m n k j a := by
  rw [← exists_pow_two_pow_rat_iff_powTwoArith86 hm hn ha j,
    ← exists_pow_two_pow_rat_iff_powTwoArith85 hm hn ha j]

/-! ## `d2arithAll86` and the final headline -/

/-- **The residual-free all-`s₂` arithmetic `2`-part:** Phase
81's two orders with `PowTwoArith86` tests.  No residuals, no
`s₂` case split. -/
noncomputable def d2arithAll86 (m n : ℕ) (k : ℤ) : ℕ :=
  sInf {t : ℕ | 0 < t ∧ PowTwoArith86 m n k ((2 * Nat.lcm m n).factorization 2)
      (((4 : ℚ) ^ (Nat.lcm m n / m)) ^ t)} *
    sInf {t : ℕ | 0 < t ∧ ∃ i : ℕ,
      i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧
        PowTwoArith86 m n k ((2 * Nat.lcm m n).factorization 2)
          ((((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t /
            ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i)}

/-- **Final headline, all `m, n`, no residuals:** `[K_{m,n} : ℚ] =
φ(2l) · oddPart(m) · oddPart(n) · d2arithAll86` via Phase 81's
two-step formula and the residual-free `2^j` criterion. -/
theorem finrank_KMN_eq_arithComplete_final {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arithAll86 m n k := by
  classical
  have hkQ : ((k : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hk
  have h4neQ : ((4 : ℚ) ^ (Nat.lcm m n / m)) ≠ 0 := by positivity
  have h4neF : algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4neQ
  have hset1 : {t : ℕ | 0 < t ∧ ∃ x : Fcyc m n k,
        x ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) =
          (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ t} =
      {t : ℕ | 0 < t ∧ PowTwoArith86 m n k ((2 * Nat.lcm m n).factorization 2)
        (((4 : ℚ) ^ (Nat.lcm m n / m)) ^ t)} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, x, hx⟩
      refine ⟨ht, ?_⟩
      apply (exists_pow_two_pow_rat_iff_powTwoArith86 hm hn
        (pow_ne_zero _ h4neQ) _).mp
      refine ⟨x, ?_⟩
      rwa [map_pow]
    · rintro ⟨ht, hP⟩
      refine ⟨ht, ?_⟩
      obtain ⟨x, hx⟩ := (exists_pow_two_pow_rat_iff_powTwoArith86 hm hn
        (pow_ne_zero _ h4neQ) _).mpr hP
      refine ⟨x, ?_⟩
      rwa [map_pow] at hx
  have hset2 : {t : ℕ | 0 < t ∧ ∃ i : ℕ,
        i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧ ∃ c : Fcyc m n k,
          (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ t =
            c ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) *
              (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i} =
      {t : ℕ | 0 < t ∧ ∃ i : ℕ,
        i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧
          PowTwoArith86 m n k ((2 * Nat.lcm m n).factorization 2)
            ((((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t /
              ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i)} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, i, hi, c, hc⟩
      refine ⟨ht, i, hi, ?_⟩
      have hne : ((((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t /
          ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hkQ)) (pow_ne_zero _ h4neQ)
      have hne2 : (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i ≠ 0 :=
        pow_ne_zero _ h4neF
      apply (exists_pow_two_pow_rat_iff_powTwoArith86 hm hn hne _).mp
      refine ⟨c, ?_⟩
      rw [map_div₀,
        map_pow (algebraMap ℚ (Fcyc m n k)) (((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) t,
        map_pow (algebraMap ℚ (Fcyc m n k)) ((4 : ℚ) ^ (Nat.lcm m n / m)) i, hc]
      field_simp
    · rintro ⟨ht, i, hi, hP⟩
      refine ⟨ht, i, hi, ?_⟩
      have hne : ((((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t /
          ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hkQ)) (pow_ne_zero _ h4neQ)
      have hne2 : (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i ≠ 0 :=
        pow_ne_zero _ h4neF
      obtain ⟨c, hc⟩ := (exists_pow_two_pow_rat_iff_powTwoArith86 hm hn hne _).mpr hP
      refine ⟨c, ?_⟩
      rw [hc, map_div₀,
        map_pow (algebraMap ℚ (Fcyc m n k)) (((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) t,
        map_pow (algebraMap ℚ (Fcyc m n k)) ((4 : ℚ) ^ (Nat.lcm m n / m)) i,
        div_mul_cancel₀ _ hne2]
  rw [finrank_KMN_eq_general hm hn hk hr, finrank_twoStep_general hm hn hk]
  unfold d2arithAll86
  rw [hset1, hset2]

/-- Regression: `d2arithAll86 = d2arithAll` (Phase 85), by
cancellation against the two headlines. -/
theorem d2arithAll86_eq_d2arithAll {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    d2arithAll86 m n k = d2arithAll m n k := by
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have heq : (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arithAll86 m n k =
      (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arithAll m n k :=
    (finrank_KMN_eq_arithComplete_final hm hn hk hr).symm.trans
      (finrank_KMN_eq_arithComplete_all hm hn hk hr)
  have hpos : (2 * Nat.lcm m n).totient * oddPart m * oddPart n ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (mul_ne_zero (by norm_num) hl_ne))).ne'
      (oddPart_pos (Nat.pos_of_ne_zero hm)).ne')
      (oddPart_pos (Nat.pos_of_ne_zero hn)).ne'
  exact mul_left_cancel₀ hpos heq

end ProofGen.Erdos479
