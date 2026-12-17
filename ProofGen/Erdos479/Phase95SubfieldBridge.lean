module

public import ProofGen.Erdos479.Phase80AvgUB
public import ProofGen.Erdos479.Phase60Assembly
public import ProofGen.Erdos479.Phase65Assembly2
public import ProofGen.Erdos479.Phase67OddProduct
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Erdős Problem 479: Phase 95 — Subfield Bridge + Sufficiency Reduction

The Phase 94 scout route for the averaged upper bound: at an odd
prime level `ℓ`, the bad-prime conditions defining `bad4SetFour` /
`badkSetFour` (Phase 41) are exactly complete-splitting conditions in
the two one-step subfields

- `M4 ℓ k = ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})` (the `Falpha` of `K_{ℓ,1}`, Phase 58),
- `Mk ℓ k = ℚ(ζ_{2ℓ}, k^{1/(2ℓ)})` (one Kummer step over `Fcyc` inside
  `K_{1,ℓ}`),

outside explicit finite exceptional sets `E4 ℓ k`, `Ek ℓ k` (prime
divisors of `2ℓ · |Norm(conductors)| · |discr|`).  Both fields are
Galois over `ℚ` of degree `≥ ℓ(ℓ-1)` (the latter under the
non-`ℓ`-th-power hypothesis on `k`, automatic for `ℓ > |k|`).

This file proves the subfield splitting characterizations (one-step
adaptations of the Phase 60 two-step assembly), the degree lower
bounds, and the sufficiency reduction
`UBAveragedHypFour_of_uniform`: the averaged hypothesis
`UBAveragedHypFour k` (Phase 80) follows from a uniform prime-ideal
upper bound over the two subfield families
(`UniformPrimeIdealUpperHypFour`, named and open) plus a logarithmic
bound on the exceptional sets (`ExceptionBoundHypFour`, named and
open).  No infinitude is claimed; both named hypotheses stay open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- The `4`-subfield at odd prime level: `ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})`,
as the `Falpha` of `K_{ℓ,1}` (Phase 58). -/
noncomputable abbrev M4 (ℓ : ℕ) (k : ℤ) : Type :=
  Falpha ℓ 1 k

/-- The `k`-subfield at level `ℓ`: `ℚ(ζ_{2ℓ}, k^{1/(2ℓ)})`, one
Kummer step over `Fcyc 1 ℓ k` inside `K_{1,ℓ}`. -/
noncomputable abbrev Mk (ℓ : ℕ) (k : ℤ) : Type :=
  IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}

/-- `β` as an element of `Mk`. -/
noncomputable def betaMk (ℓ : ℕ) (k : ℤ) : Mk ℓ k :=
  ⟨betaK 1 ℓ k, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

/-- `K_{m,n}` is finite-dimensional over `ℚ` for all parameters
(including the degenerate `m = 0` / `n = 0` / `k = 0` cases, where
the corresponding generator equals `1`). -/
theorem finiteDimensional_KMN_all (m n : ℕ) (k : ℤ) :
    FiniteDimensional ℚ (KMN m n k) := by
  apply IntermediateField.finiteDimensional_adjoin
  intro x hx
  simp only [KMN, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · by_cases h : Nat.lcm m n = 0
    · have h1 : zetaC (Nat.lcm m n) = 1 := by rw [h]; simp [zetaC]
      rw [h1]; exact isIntegral_one
    · exact isIntegral_zetaC h
  · by_cases h : m = 0
    · have h1 : alphaC m = 1 := by rw [h]; simp [alphaC]
      rw [h1]; exact isIntegral_one
    · exact isIntegral_alphaC h
  · by_cases h : n = 0
    · have h1 : betaC n k = 1 := by rw [h]; simp [betaC]
      rw [h1]; exact isIntegral_one
    · by_cases hk : k = 0
      · have h1 : betaC n k = 1 := by rw [hk]; simp [betaC]
        rw [h1]; exact isIntegral_one
      · exact isIntegral_betaC h hk

/-- A `ℚ`-subfield of `K_{m,n}` is finite-dimensional over `ℚ`. -/
theorem finiteDimensional_subfield_KMN {m n : ℕ} {k : ℤ}
    (F : IntermediateField ℚ (KMN m n k)) : FiniteDimensional ℚ F := by
  haveI := finiteDimensional_KMN_all m n k
  exact FiniteDimensional.of_injective (F.val.toLinearMap) (by
    intro a b hab
    exact Subtype.ext hab)

/-- Number-field instance for `Fcyc` at all parameters (proof by the
finite-dimensionality above; for `m, n ≠ 0` this agrees with
`numberField_fcyc` by proof irrelevance). -/
instance numberField_fcyc_all (m n : ℕ) (k : ℤ) : NumberField (Fcyc m n k) := by
  haveI := finiteDimensional_subfield_KMN (Fcyc m n k)
  exact NumberField.of_module_finite ℚ _

/-- Number-field instance for `M4`. -/
instance numberField_M4_all (ℓ : ℕ) (k : ℤ) : NumberField (M4 ℓ k) := by
  haveI hfin : FiniteDimensional ℚ (KMN ℓ 1 k) := finiteDimensional_KMN_all ℓ 1 k
  haveI : FiniteDimensional ℚ (M4 ℓ k) :=
    FiniteDimensional.of_injective
      ((Falpha ℓ 1 k).val.restrictScalars ℚ).toLinearMap (by
        intro a b hab
        exact Subtype.ext hab)
  exact NumberField.of_module_finite ℚ _

/-- Number-field instance for `Mk`. -/
instance numberField_Mk_all (ℓ : ℕ) (k : ℤ) : NumberField (Mk ℓ k) := by
  haveI hfin : FiniteDimensional ℚ (KMN 1 ℓ k) := finiteDimensional_KMN_all 1 ℓ k
  haveI : FiniteDimensional ℚ (Mk ℓ k) :=
    FiniteDimensional.of_injective
      (((IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).val).restrictScalars ℚ).toLinearMap (by
        intro a b hab
        exact Subtype.ext hab)
  exact NumberField.of_module_finite ℚ _

/-- A primitive root in an ambient field descends to any intermediate
field containing it (subtype form). -/
theorem isPrimitiveRoot_subtype {L F : Type*} [Field L] [Field F] [Algebra F L]
    {E : IntermediateField F L} {x : E} {N : ℕ} (hx : IsPrimitiveRoot (x : L) N) :
    IsPrimitiveRoot x N := by
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    simp [hx.pow_eq_one]
  · intro l hl
    apply hx.dvd_of_pow_eq_one
    have h := congrArg (fun y : E => (y : L)) hl
    simpa using h

/-- Power law in `M4`: `α^(2ℓ) = 4` over `Fcyc`. -/
theorem alphaFa_pow_two_mul {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k : ℤ) :
    (alphaFa ℓ 1 k) ^ (2 * ℓ) =
      algebraMap (Fcyc ℓ 1 k) (Falpha ℓ 1 k) 4 := by
  apply Subtype.ext
  simp only [IntermediateField.coe_pow]
  show (alphaK ℓ 1 k) ^ (2 * ℓ) = algebraMap (Fcyc ℓ 1 k) (KMN ℓ 1 k) 4
  rw [alphaK_pow hℓ k, map_ofNat]

/-- `β` is integral over `ℤ` in `Mk`. -/
theorem isIntegral_betaMk {ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    IsIntegral ℤ (betaMk ℓ k) :=
  isIntegral_subtype_val (isIntegral_betaK_int hℓ hk)

/-- `β` as an element of `𝓞Mk`. -/
noncomputable def betaOMk (ℓ : ℕ) (k : ℤ) (hℓ : ℓ ≠ 0) (hk : k ≠ 0) : 𝓞 (Mk ℓ k) :=
  ⟨betaMk ℓ k, isIntegral_betaMk hℓ hk⟩

/-- Power law in `Mk` at field level: `β^(2ℓ) = k` over `Fcyc`. -/
theorem betaMk_pow_two_mul {ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    (betaMk ℓ k) ^ (2 * ℓ) =
      algebraMap (Fcyc 1 ℓ k) (Mk ℓ k) (k : Fcyc 1 ℓ k) := by
  apply Subtype.ext
  simp [betaMk, betaK_pow hℓ hk]

/-- **Power law (β-step in `Mk`):** `β^(2ℓ) = k` in `𝓞Mk`. -/
theorem betaOMk_pow {ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    (betaOMk ℓ k hℓ hk) ^ (2 * ℓ) =
      algebraMap (𝓞 (Fcyc 1 ℓ k)) (𝓞 (Mk ℓ k)) (k : 𝓞 (Fcyc 1 ℓ k)) := by
  apply Subtype.ext
  apply Subtype.ext
  show (betaK 1 ℓ k) ^ (2 * ℓ) = _
  rw [betaK_pow hℓ hk]
  simp only [NumberField.RingOfIntegers.coe_eq_algebraMap,
    IntermediateField.coe_algebraMap_apply, map_intCast]
  rfl

/-- **Generation (β-step in `Mk`):** `Mk = Fcyc⟮β⟯`. -/
theorem adjoin_betaMk_eq_top {ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    IntermediateField.adjoin (Fcyc 1 ℓ k) {betaMk ℓ k} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hβK_alg : IsAlgebraic (Fcyc 1 ℓ k) (betaK 1 ℓ k) := by
    have h1 : IsIntegral ℚ (betaK 1 ℓ k) := (isIntegral_betaK_int hℓ hk).tower_top
    have h2 : IsIntegral (Fcyc 1 ℓ k) (betaK 1 ℓ k) := h1.tower_top
    exact h2.isAlgebraic
  have hy : (y : KMN 1 ℓ k) ∈ Algebra.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k} := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hβK_alg)]
    exact (IntermediateField.mem_toSubalgebra _ _).mpr y.2
  have key : ∀ z ∈ Algebra.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k},
      ∃ w ∈ Algebra.adjoin (Fcyc 1 ℓ k) {betaMk ℓ k}, (w : KMN 1 ℓ k) = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      exact ⟨betaMk ℓ k, Algebra.subset_adjoin (Set.mem_singleton _), by
        cases hz
        rfl⟩
    | algebraMap r =>
      exact ⟨algebraMap (Fcyc 1 ℓ k) (Mk ℓ k) r, Subalgebra.algebraMap_mem _ r, by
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
  have hβMk_alg : IsAlgebraic (Fcyc 1 ℓ k) (betaMk ℓ k) := by
    have h1 : IsIntegral ℚ (betaMk ℓ k) := (isIntegral_betaMk hℓ hk).tower_top
    have h2 : IsIntegral (Fcyc 1 ℓ k) (betaMk ℓ k) := h1.tower_top
    exact h2.isAlgebraic
  rw [← IntermediateField.mem_toSubalgebra]
  show w ∈ (IntermediateField.adjoin (Fcyc 1 ℓ k) {betaMk ℓ k}).toSubalgebra
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact hβMk_alg)]
  exact hw

/-- `φ(2ℓ) = ℓ - 1` for an odd prime `ℓ`. -/
theorem totient_two_mul_eq_sub_one {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    (2 * ℓ).totient = ℓ - 1 := by
  have hcop : Nat.Coprime 2 ℓ :=
    (Nat.coprime_primes (by norm_num) hℓ).mpr (by omega)
  rw [Nat.totient_mul hcop, Nat.totient_two, Nat.totient_prime hℓ, one_mul]

/-- `4` is not an `ℓ`-th power in `Fcyc ℓ 1 k` for an odd prime
`ℓ ≥ 3` (G6 descent to `ℚ`, then the `2`-adic valuation). -/
theorem not_exists_pow_four_fcyc {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    ¬ ∃ x : Fcyc ℓ 1 k, x ^ ℓ = (4 : Fcyc ℓ 1 k) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : IsCyclotomicExtension {2 * Nat.lcm ℓ 1} ℚ (Fcyc ℓ 1 k) :=
    isCyclotomicExtension_fcyc hℓ0 one_ne_zero k
  rintro ⟨x, hx⟩
  have hx' : ∃ x : Fcyc ℓ 1 k, x ^ ℓ = algebraMap ℚ (Fcyc ℓ 1 k) (4 : ℚ) :=
    ⟨x, by rw [hx]; simp⟩
  obtain ⟨y, hy⟩ := exists_pow_eq_of_cyclotomic (N := 2 * Nat.lcm ℓ 1) hℓ (by omega)
    (by rw [Nat.lcm_one_right]; exact dvd_mul_left ℓ 2)
    (by positivity) (by norm_num) hx'
  have hle1 : ℓ ∣ 1 := by
    have hiff := exists_pow_four_pow_iff hℓ (by omega) (e := 1)
    rw [pow_one] at hiff
    exact hiff.mp ⟨y, hy⟩
  have h1 := Nat.le_of_dvd one_pos hle1
  have h2 := hℓ.two_le
  omega

/-- `k` is not an `ℓ`-th power in `Fcyc 1 ℓ k` if it is not one in
`ℚ` (G6 descent). -/
theorem not_exists_pow_k_fcyc {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (hkpow : ∀ t : ℚ, t ^ ℓ ≠ (k : ℚ)) :
    ¬ ∃ x : Fcyc 1 ℓ k, x ^ ℓ = algebraMap ℚ (Fcyc 1 ℓ k) (k : ℚ) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : IsCyclotomicExtension {2 * Nat.lcm 1 ℓ} ℚ (Fcyc 1 ℓ k) :=
    isCyclotomicExtension_fcyc one_ne_zero hℓ0 k
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := exists_pow_eq_of_cyclotomic (N := 2 * Nat.lcm 1 ℓ) hℓ (by omega)
    (by rw [Nat.lcm_one_left]; exact dvd_mul_left ℓ 2)
    (by positivity) (by exact_mod_cast hk) ⟨x, hx⟩
  exact hkpow y hy

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Degree bound for `M4`:** `ℓ(ℓ-1) ≤ [M4 : ℚ]` for an odd prime
`ℓ ≥ 3`.  Via `[Fcyc⟮α²⟯ : Fcyc] = ℓ` (`finrank_adjoin_prime_pow_order`,
Phase 65) since `4` is not an `ℓ`-th power in `Fcyc`. -/
theorem le_finrank_M4 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) :
    ℓ * (ℓ - 1) ≤ Module.finrank ℚ (M4 ℓ k) := by
  show ℓ * (ℓ - 1) ≤ Module.finrank ℚ (Falpha ℓ 1 k)
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : NumberField (Fcyc ℓ 1 k) := numberField_fcyc hℓ0 one_ne_zero k
  -- primitive ℓ-th root in Fcyc: ζ²
  set zF : Fcyc ℓ 1 k :=
    ⟨zetaK ℓ 1 k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ with hzF
  have hzprim : IsPrimitiveRoot zF (2 * Nat.lcm ℓ 1) :=
    isPrimitiveRoot_subtype (zetaK_prim hℓ0 one_ne_zero k)
  have hη : IsPrimitiveRoot (zF ^ 2) ℓ :=
    hzprim.pow (by rw [Nat.lcm_one_right]; omega) (by rw [Nat.lcm_one_right])
  set y : Falpha ℓ 1 k := alphaFa ℓ 1 k ^ 2 with hydef
  have hy_pow : y ^ ℓ = algebraMap (Fcyc ℓ 1 k) (Falpha ℓ 1 k) (4 : Fcyc ℓ 1 k) := by
    rw [hydef, ← pow_mul]
    exact alphaFa_pow_two_mul hℓ0 k
  have hy_int : IsIntegral (Fcyc ℓ 1 k) y := by
    have h1 : IsIntegral ℤ (alphaFa ℓ 1 k ^ 2) := (isIntegral_alphaFa ℓ 1 hℓ0 k).pow 2
    exact h1.tower_top
  have hfin_y : Module.finrank (Fcyc ℓ 1 k)
      (IntermediateField.adjoin (Fcyc ℓ 1 k) {y}) = ℓ := by
    rw [finrank_adjoin_prime_pow_order hℓ (by norm_num : (4 : Fcyc ℓ 1 k) ≠ 0)
      (zF ^ 2) hη hy_int hy_pow,
      if_neg (not_exists_pow_four_fcyc hℓ h3 k)]
  have hle_y : ℓ ≤ Module.finrank (Fcyc ℓ 1 k) (Falpha ℓ 1 k) := by
    calc ℓ = Module.finrank (Fcyc ℓ 1 k)
          (IntermediateField.adjoin (Fcyc ℓ 1 k) {y}) := hfin_y.symm
      _ ≤ Module.finrank (Fcyc ℓ 1 k) (Falpha ℓ 1 k) :=
        LinearMap.finrank_le_finrank_of_injective
          (f := (IntermediateField.adjoin (Fcyc ℓ 1 k) {y}).val.toLinearMap) (by
            intro a b hab
            exact Subtype.ext hab)
  have hfcyc : Module.finrank ℚ (Fcyc ℓ 1 k) = ℓ - 1 := by
    rw [finrank_fcyc hℓ0 one_ne_zero k, Nat.lcm_one_right]
    exact totient_two_mul_eq_sub_one hℓ h3
  have htower : Module.finrank ℚ (Falpha ℓ 1 k) =
      Module.finrank ℚ (Fcyc ℓ 1 k) * Module.finrank (Fcyc ℓ 1 k) (Falpha ℓ 1 k) :=
    (Module.finrank_mul_finrank ℚ (Fcyc ℓ 1 k) (Falpha ℓ 1 k)).symm
  rw [htower, hfcyc, mul_comm ℓ (ℓ - 1)]
  exact Nat.mul_le_mul_left _ hle_y

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Degree bound for `Mk`:** `ℓ(ℓ-1) ≤ [Mk : ℚ]` for an odd prime
`ℓ ≥ 3`, under the hypothesis that `k` is not an `ℓ`-th power in
`ℚ`.  Via `[Fcyc⟮β²⟯ : Fcyc] = ℓ` and G6 descent. -/
theorem le_finrank_Mk {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0)
    (hkpow : ∀ t : ℚ, t ^ ℓ ≠ (k : ℚ)) :
    ℓ * (ℓ - 1) ≤ Module.finrank ℚ (Mk ℓ k) := by
  show ℓ * (ℓ - 1) ≤ Module.finrank ℚ
    (IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k})
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : NumberField (Fcyc 1 ℓ k) := numberField_fcyc one_ne_zero hℓ0 k
  haveI : IsCyclotomicExtension {2 * Nat.lcm 1 ℓ} ℚ (Fcyc 1 ℓ k) :=
    isCyclotomicExtension_fcyc one_ne_zero hℓ0 k
  set zF : Fcyc 1 ℓ k :=
    ⟨zetaK 1 ℓ k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ with hzF
  have hzprim : IsPrimitiveRoot zF (2 * Nat.lcm 1 ℓ) :=
    isPrimitiveRoot_subtype (zetaK_prim one_ne_zero hℓ0 k)
  have hη : IsPrimitiveRoot (zF ^ 2) ℓ :=
    hzprim.pow (by rw [Nat.lcm_one_left]; omega) (by rw [Nat.lcm_one_left])
  set y : Mk ℓ k := betaMk ℓ k ^ 2 with hydef
  have hy_pow : y ^ ℓ = algebraMap (Fcyc 1 ℓ k) (Mk ℓ k) (k : Fcyc 1 ℓ k) := by
    rw [hydef, ← pow_mul]
    exact betaMk_pow_two_mul hℓ0 hk
  have hy_int : IsIntegral (Fcyc 1 ℓ k) y := by
    have h1 : IsIntegral ℤ (betaMk ℓ k ^ 2) := (isIntegral_betaMk hℓ0 hk).pow 2
    exact h1.tower_top
  have hnotpow : ¬ ∃ x : Fcyc 1 ℓ k, x ^ ℓ = (k : Fcyc 1 ℓ k) := by
    intro h
    apply not_exists_pow_k_fcyc hℓ h3 hk hkpow
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by rw [hx]; simp⟩
  have hfin_y : Module.finrank (Fcyc 1 ℓ k)
      (IntermediateField.adjoin (Fcyc 1 ℓ k) {y}) = ℓ := by
    rw [finrank_adjoin_prime_pow_order hℓ
      (by exact_mod_cast hk : (k : Fcyc 1 ℓ k) ≠ 0)
      (zF ^ 2) hη hy_int hy_pow, if_neg hnotpow]
  have hle_y : ℓ ≤ Module.finrank (Fcyc 1 ℓ k) (Mk ℓ k) := by
    calc ℓ = Module.finrank (Fcyc 1 ℓ k)
          (IntermediateField.adjoin (Fcyc 1 ℓ k) {y}) := hfin_y.symm
      _ ≤ Module.finrank (Fcyc 1 ℓ k) (Mk ℓ k) :=
        LinearMap.finrank_le_finrank_of_injective
          (f := (IntermediateField.adjoin (Fcyc 1 ℓ k) {y}).val.toLinearMap) (by
            intro a b hab
            exact Subtype.ext hab)
  have hfcyc : Module.finrank ℚ (Fcyc 1 ℓ k) = ℓ - 1 := by
    rw [finrank_fcyc one_ne_zero hℓ0 k, Nat.lcm_one_left]
    exact totient_two_mul_eq_sub_one hℓ h3
  have htower : Module.finrank ℚ (Mk ℓ k) =
      Module.finrank ℚ (Fcyc 1 ℓ k) * Module.finrank (Fcyc 1 ℓ k) (Mk ℓ k) :=
    (Module.finrank_mul_finrank ℚ (Fcyc 1 ℓ k) (Mk ℓ k)).symm
  rw [htower, hfcyc, mul_comm ℓ (ℓ - 1)]
  exact Nat.mul_le_mul_left _ hle_y

/-- If `x^N = a` in the ambient field and a primitive `N`-th root of
unity together with an `N`-th root of `a` lie in the target field,
then the minimal polynomial of `x` splits over the target. -/
theorem splits_minpoly_map_of_pow {L E : Type*} [Field L] [Field E]
    [Algebra ℚ L] [Algebra ℚ E] {x : L} {N : ℕ} {a : ℚ} (hN : N ≠ 0)
    (hint : IsIntegral ℚ x) (hxN : x ^ N = algebraMap ℚ L a)
    {ω r : E} (hω : IsPrimitiveRoot ω N) (hr : r ^ N = algebraMap ℚ E a) :
    ((minpoly ℚ x).map (algebraMap ℚ E)).Splits := by
  have hdvd : minpoly ℚ x ∣ X ^ N - C a := by
    apply minpoly.dvd ℚ x
    rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, hxN, sub_self]
  have hdvdE : (minpoly ℚ x).map (algebraMap ℚ E) ∣
      X ^ N - C (algebraMap ℚ E a) := by
    obtain ⟨g, hg⟩ := hdvd
    have hmap : ((X ^ N - C a).map (algebraMap ℚ E)) =
        X ^ N - C (algebraMap ℚ E a) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    refine ⟨g.map (algebraMap ℚ E), ?_⟩
    rw [← hmap, hg, Polynomial.map_mul]
  exact Splits.of_dvd (X_pow_sub_C_splits_of_isPrimitiveRoot hω hr)
    (Polynomial.monic_X_pow_sub_C _ hN).ne_zero hdvdE

/-- The canonical `ℚ`-algebra equivalence between an intermediate
field and its restriction of scalars to `ℚ`. -/
noncomputable def restrictScalarsAlgEquiv {L F : Type*} [Field L] [Field F]
    [Algebra F L] [Algebra ℚ F] [Algebra ℚ L] [IsScalarTower ℚ F L]
    (E : IntermediateField F L) : (E.restrictScalars ℚ) ≃ₐ[ℚ] E where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_add' x y := rfl
  map_mul' x y := rfl
  commutes' r := by
    apply Subtype.ext
    simp [IsScalarTower.algebraMap_apply]

/-- `Falpha` restricted to `ℚ` is `ℚ(ζ_{2ℓ}, α)` inside `K_{ℓ,1}`. -/
theorem restrictScalars_falpha_eq (ℓ : ℕ) (k : ℤ) :
    (Falpha ℓ 1 k).restrictScalars ℚ =
      IntermediateField.adjoin ℚ {zetaK ℓ 1 k, alphaK ℓ 1 k} := by
  show (IntermediateField.adjoin (Fcyc ℓ 1 k) {alphaK ℓ 1 k}).restrictScalars ℚ = _
  rw [IntermediateField.restrictScalars_adjoin]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    apply Set.union_subset
    · intro x hx
      have hmono : IntermediateField.adjoin ℚ {zetaK ℓ 1 k} ≤
          IntermediateField.adjoin ℚ {zetaK ℓ 1 k, alphaK ℓ 1 k} :=
        IntermediateField.adjoin.mono ℚ _ _
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      exact hmono hx
    · exact Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin ℚ _ (by simp))
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_union_left _
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)))
    · exact IntermediateField.subset_adjoin ℚ _
        (Set.mem_union_right _ (Set.mem_singleton _))

/-- The `β`-step field restricted to `ℚ` is `ℚ(ζ_{2ℓ}, β)` inside
`K_{1,ℓ}`. -/
theorem restrictScalars_mkField_eq (ℓ : ℕ) (k : ℤ) :
    (IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).restrictScalars ℚ =
      IntermediateField.adjoin ℚ {zetaK 1 ℓ k, betaK 1 ℓ k} := by
  rw [IntermediateField.restrictScalars_adjoin]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    apply Set.union_subset
    · intro x hx
      have hmono : IntermediateField.adjoin ℚ {zetaK 1 ℓ k} ≤
          IntermediateField.adjoin ℚ {zetaK 1 ℓ k, betaK 1 ℓ k} :=
        IntermediateField.adjoin.mono ℚ _ _
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      exact hmono hx
    · exact Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin ℚ _ (by simp))
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_union_left _
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)))
    · exact IntermediateField.subset_adjoin ℚ _
        (Set.mem_union_right _ (Set.mem_singleton _))

set_option maxHeartbeats 1600000 in
/-- **`M4` is Galois over `ℚ`:** all conjugates of `ζ_{2ℓ}` and `α`
are root-of-unity multiples staying inside `M4`. -/
theorem isGalois_M4 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    IsGalois ℚ (M4 ℓ k) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have hzprimC : IsPrimitiveRoot (zetaC ℓ) (2 * ℓ) := zetaC_prim hℓ0
  have hE'' : ((Falpha ℓ 1 k).restrictScalars ℚ).map (KMN ℓ 1 k).val =
      IntermediateField.adjoin ℚ {zetaC ℓ, alphaC ℓ} := by
    rw [restrictScalars_falpha_eq, IntermediateField.adjoin_map]
    congr 1
    simp [zetaK, alphaK, Nat.lcm_one_right]
  haveI : FiniteDimensional ℚ ((Falpha ℓ 1 k).restrictScalars ℚ) :=
    finiteDimensional_subfield_KMN _
  haveI : FiniteDimensional ℚ
      (((Falpha ℓ 1 k).restrictScalars ℚ).map (KMN ℓ 1 k).val) :=
    LinearEquiv.finiteDimensional
      (IntermediateField.equivMap _ (KMN ℓ 1 k).val).toLinearEquiv
  set zE : (((Falpha ℓ 1 k).restrictScalars ℚ).map (KMN ℓ 1 k).val) :=
    ⟨zetaC ℓ, by
      rw [hE'']
      exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩ with hzEdef
  have hzEprim : IsPrimitiveRoot zE (2 * ℓ) := isPrimitiveRoot_subtype hzprimC
  set αE : (((Falpha ℓ 1 k).restrictScalars ℚ).map (KMN ℓ 1 k).val) :=
    ⟨alphaC ℓ, by
      rw [hE'']
      exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩ with hαEdef
  have hαEpow : αE ^ (2 * ℓ) =
      algebraMap ℚ (((Falpha ℓ 1 k).restrictScalars ℚ).map (KMN ℓ 1 k).val) (4 : ℚ) := by
    apply Subtype.ext
    simp only [hαEdef, IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply]
    show (alphaC ℓ) ^ (2 * ℓ) = algebraMap ℚ ℂ (4 : ℚ)
    rw [alphaC_pow hℓ0]
    simp
  have hgal'' : IsGalois ℚ (((Falpha ℓ 1 k).restrictScalars ℚ).map (KMN ℓ 1 k).val) :=
    isGalois_of_splits hE'' (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨isIntegral_zetaC hℓ0, splits_minpoly_map_of_pow (by omega)
          (isIntegral_zetaC hℓ0)
          (by simp [hzprimC.pow_eq_one] :
            (zetaC ℓ) ^ (2 * ℓ) = algebraMap ℚ ℂ (1 : ℚ))
          hzEprim (by simp :
            (1 : (((Falpha ℓ 1 k).restrictScalars ℚ).map (KMN ℓ 1 k).val)) ^ (2 * ℓ) =
            algebraMap ℚ _ (1 : ℚ))⟩
      · exact ⟨isIntegral_alphaC hℓ0, splits_minpoly_map_of_pow (by omega)
          (isIntegral_alphaC hℓ0)
          (by simp [alphaC_pow hℓ0] :
            (alphaC ℓ) ^ (2 * ℓ) = algebraMap ℚ ℂ (4 : ℚ))
          hzEprim hαEpow⟩)
  haveI := hgal''
  haveI := IsGalois.of_algEquiv
    (IntermediateField.equivMap ((Falpha ℓ 1 k).restrictScalars ℚ) (KMN ℓ 1 k).val).symm
  exact IsGalois.of_algEquiv (restrictScalarsAlgEquiv (Falpha ℓ 1 k))

set_option maxHeartbeats 1600000 in
/-- **`Mk` is Galois over `ℚ`** (for `k ≠ 0`): all conjugates of
`ζ_{2ℓ}` and `β` stay inside `Mk`. -/
theorem isGalois_Mk {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    IsGalois ℚ (Mk ℓ k) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have hzprimC : IsPrimitiveRoot (zetaC ℓ) (2 * ℓ) := zetaC_prim hℓ0
  have hE'' : ((IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).restrictScalars ℚ).map
        (KMN 1 ℓ k).val =
      IntermediateField.adjoin ℚ {zetaC ℓ, betaC ℓ k} := by
    rw [restrictScalars_mkField_eq, IntermediateField.adjoin_map]
    congr 1
    simp [zetaK, betaK, Nat.lcm_one_left]
  haveI : FiniteDimensional ℚ
      ((IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).restrictScalars ℚ) :=
    finiteDimensional_subfield_KMN _
  haveI : FiniteDimensional ℚ
      (((IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).restrictScalars ℚ).map
        (KMN 1 ℓ k).val) :=
    LinearEquiv.finiteDimensional
      (IntermediateField.equivMap _ (KMN 1 ℓ k).val).toLinearEquiv
  set zE : ((((IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).restrictScalars ℚ).map
        (KMN 1 ℓ k).val)) :=
    ⟨zetaC ℓ, by
      rw [hE'']
      exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩ with hzEdef
  have hzEprim : IsPrimitiveRoot zE (2 * ℓ) := isPrimitiveRoot_subtype hzprimC
  set βE : ((((IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).restrictScalars ℚ).map
        (KMN 1 ℓ k).val)) :=
    ⟨betaC ℓ k, by
      rw [hE'']
      exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩ with hβEdef
  have hβEpow : βE ^ (2 * ℓ) =
      algebraMap ℚ ((((IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).restrictScalars ℚ).map
        (KMN 1 ℓ k).val)) ((k : ℤ) : ℚ) := by
    apply Subtype.ext
    simp only [hβEdef, IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply]
    show (betaC ℓ k) ^ (2 * ℓ) = algebraMap ℚ ℂ ((k : ℤ) : ℚ)
    rw [betaC_pow hℓ0 hk]
    simp
  have hgal'' : IsGalois ℚ
      (((IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).restrictScalars ℚ).map
        (KMN 1 ℓ k).val) :=
    isGalois_of_splits hE'' (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨isIntegral_zetaC hℓ0, splits_minpoly_map_of_pow (by omega)
          (isIntegral_zetaC hℓ0)
          (by simp [hzprimC.pow_eq_one] :
            (zetaC ℓ) ^ (2 * ℓ) = algebraMap ℚ ℂ (1 : ℚ))
          hzEprim (by simp :
            (1 : ((((IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).restrictScalars ℚ).map
              (KMN 1 ℓ k).val))) ^ (2 * ℓ) =
            algebraMap ℚ _ (1 : ℚ))⟩
      · exact ⟨isIntegral_betaC hℓ0 hk, splits_minpoly_map_of_pow (by omega)
          (isIntegral_betaC hℓ0 hk)
          (by simp [betaC_pow hℓ0 hk] :
            (betaC ℓ k) ^ (2 * ℓ) = algebraMap ℚ ℂ ((k : ℤ) : ℚ))
          hzEprim hβEpow⟩)
  haveI := hgal''
  haveI := IsGalois.of_algEquiv
    (IntermediateField.equivMap
      ((IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}).restrictScalars ℚ)
      (KMN 1 ℓ k).val).symm
  exact IsGalois.of_algEquiv
    (restrictScalarsAlgEquiv (IntermediateField.adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k}))

/-- Conductor denominator for the `M4` step (Phase 57): a fixed
nonzero `d ∈ 𝓞 (Fcyc ℓ 1 k)` whose norm controls the exceptional
primes of the `α`-step. -/
noncomputable def conductorM4 (ℓ : ℕ) (k : ℤ) : 𝓞 (Fcyc ℓ 1 k) :=
  if h : ℓ ≠ 0 then
    Classical.choose (exists_conductor_bound (F := Fcyc ℓ 1 k) (E := Falpha ℓ 1 k)
      (x := alphaO ℓ 1 k h) (adjoin_alphaFa_eq_top ℓ 1 h k))
  else 0

/-- Specification of `conductorM4`. -/
theorem conductorM4_spec {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k : ℤ) :
    conductorM4 ℓ k ≠ 0 ∧ ∀ {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 (Fcyc ℓ 1 k))}
      [P.IsPrime] (hP : P.LiesOver (Ideal.span {(p : ℤ)})),
      ¬ p ∣ (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs →
      (conductor (𝓞 (Fcyc ℓ 1 k)) (alphaO ℓ 1 k hℓ)).comap
        (algebraMap (𝓞 (Fcyc ℓ 1 k)) (𝓞 (Falpha ℓ 1 k))) ⊔ P = ⊤ := by
  have hex := exists_conductor_bound (F := Fcyc ℓ 1 k) (E := Falpha ℓ 1 k)
    (x := alphaO ℓ 1 k hℓ) (adjoin_alphaFa_eq_top ℓ 1 hℓ k)
  rw [conductorM4, dif_pos hℓ]
  exact Classical.choose_spec hex

/-- Conductor denominator for the `Mk` step (Phase 57). -/
noncomputable def conductorMk (ℓ : ℕ) (k : ℤ) : 𝓞 (Fcyc 1 ℓ k) :=
  if h : ℓ ≠ 0 ∧ k ≠ 0 then
    Classical.choose (exists_conductor_bound (F := Fcyc 1 ℓ k) (E := Mk ℓ k)
      (x := betaOMk ℓ k h.1 h.2) (adjoin_betaMk_eq_top h.1 h.2))
  else 0

/-- Specification of `conductorMk`. -/
theorem conductorMk_spec {ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    conductorMk ℓ k ≠ 0 ∧ ∀ {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 (Fcyc 1 ℓ k))}
      [P.IsPrime] (hP : P.LiesOver (Ideal.span {(p : ℤ)})),
      ¬ p ∣ (Algebra.norm ℤ (conductorMk ℓ k)).natAbs →
      (conductor (𝓞 (Fcyc 1 ℓ k)) (betaOMk ℓ k hℓ hk)).comap
        (algebraMap (𝓞 (Fcyc 1 ℓ k)) (𝓞 (Mk ℓ k))) ⊔ P = ⊤ := by
  have hex := exists_conductor_bound (F := Fcyc 1 ℓ k) (E := Mk ℓ k)
    (x := betaOMk ℓ k hℓ hk) (adjoin_betaMk_eq_top hℓ hk)
  rw [conductorMk, dif_pos ⟨hℓ, hk⟩]
  exact Classical.choose_spec hex

/-- Exceptional primes for the `M4` splitting characterization:
prime divisors of `2ℓ · |Norm dα| · |discr M4|`. -/
noncomputable def E4 (ℓ : ℕ) (k : ℤ) : Finset ℕ :=
  ((2 * ℓ) * (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs *
    (NumberField.discr (Falpha ℓ 1 k)).natAbs).primeFactors

/-- Exceptional primes for the `Mk` splitting characterization:
prime divisors of `2ℓ · |Norm dβ| · |discr Mk| · |k|`. -/
noncomputable def Ek (ℓ : ℕ) (k : ℤ) : Finset ℕ :=
  ((2 * ℓ) * (Algebra.norm ℤ (conductorMk ℓ k)).natAbs *
    (NumberField.discr (Mk ℓ k)).natAbs * k.natAbs).primeFactors

/-- The `M4` exception integer is nonzero. -/
theorem excInt4_ne_zero {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k : ℤ) :
    (2 * ℓ) * (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs *
      (NumberField.discr (Falpha ℓ 1 k)).natAbs ≠ 0 := by
  refine Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) hℓ) ?_) ?_
  · exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (conductorM4_spec hℓ k).1)
  · exact Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)

/-- The `Mk` exception integer is nonzero (for `k ≠ 0`). -/
theorem excIntk_ne_zero {ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    (2 * ℓ) * (Algebra.norm ℤ (conductorMk ℓ k)).natAbs *
      (NumberField.discr (Mk ℓ k)).natAbs * k.natAbs ≠ 0 := by
  refine Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero
    (Nat.mul_ne_zero (by norm_num) hℓ) ?_) ?_) ?_
  · exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (conductorMk_spec hℓ hk).1)
  · exact Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)
  · exact Int.natAbs_ne_zero.mpr hk

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **One-step splitting for `M4`.** Outside the explicit exceptional
set `E4 ℓ k`, `M4 ℓ k` splits completely at `p` iff the level
conditions `ℓ ∣ (p-1)/2 ∧ 4^{(p-1)/(2ℓ)} = 1` hold (one-step
adaptation of the Phase 60 assembly). -/
theorem splitCompletely_M4_iff {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    ∀ p : ℕ, p.Prime → p ∉ E4 ℓ k →
      (splitCompletely (M4 ℓ k) p ↔
        ℓ ∣ (p - 1) / 2 ∧ (4 : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1) := by
  classical
  intro p hp hpE
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hN4 : (2 * ℓ) * (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs *
      (NumberField.discr (Falpha ℓ 1 k)).natAbs ≠ 0 := excInt4_ne_zero hℓ0 k
  have hmem_of_dvd : p ∣ (2 * ℓ) * (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs *
        (NumberField.discr (Falpha ℓ 1 k)).natAbs → p ∈ E4 ℓ k := by
    intro ha
    rw [E4, Nat.mem_primeFactors]
    exact ⟨hp, ha, hN4⟩
  have hp2l : ¬ p ∣ 2 * ℓ := fun h => hpE (hmem_of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))
  have hdαp : ¬ p ∣ (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have hdiscrN : ¬ p ∣ (NumberField.discr (Falpha ℓ 1 k)).natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_right h _))
  have hdiscr : ¬ (p : ℤ) ∣ NumberField.discr (Falpha ℓ 1 k) := by
    intro hd
    exact hdiscrN (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hp2ne : p ≠ 2 := by
    intro h
    apply hp2l
    rw [h]
    exact dvd_mul_right 2 _
  have hp4 : ¬ p ∣ 4 := by
    intro hdvd
    apply hp2l
    have hp2 : p = 2 := by
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have hge := hp.two_le
      interval_cases p
      · rfl
      · norm_num at hdvd
      · norm_num at hp
    rw [hp2]
    exact dvd_mul_right 2 _
  have h4ne : (4 : ZMod p) ≠ 0 :=
    fun h0 => hp4 ((ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0))
  have h2dvdp1 : 2 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2ne
    exact ⟨c, by omega⟩
  have ht_eq : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2dvdp1
  constructor
  · -- Forward: splitting ⟹ level conditions.
    intro hsplit
    have hsplitAll : ∀ (Q : Ideal (𝓞 (M4 ℓ k))), Q.IsPrime →
        ((p : 𝓞 (M4 ℓ k))) ∈ Q →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := hsplit.2
    have hsplit_ef : ∀ (Q : Ideal (𝓞 (M4 ℓ k))), Q.IsPrime →
        Q.LiesOver (Ideal.span {(p : ℤ)}) →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := fun Q hQ hQL =>
      hsplitAll Q hQ ((mem_liesOver_span_iff (M4 ℓ k) hp hQ).mp hQL)
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc ℓ 1 k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have h𝔓ne : 𝔓 ≠ ⊥ := by
        have hmem_p : ((p : ℕ) : 𝓞 (Fcyc ℓ 1 k)) ∈ 𝔓 :=
          (mem_liesOver_span_iff (Fcyc ℓ 1 k) hp hprime).mp hlie
        intro hb
        rw [hb] at hmem_p
        exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
      haveI : 𝔓.IsMaximal := hprime.isMaximal h𝔓ne
      obtain ⟨Q, hQmax, hQlie⟩ :=
        Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Falpha ℓ 1 k)) 𝔓
      haveI := hQmax
      haveI := hQlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc ℓ 1 k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc ℓ 1 k)) (B := 𝓞 (Falpha ℓ 1 k)) (P := Q)
            (p := 𝔓),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Fcyc ℓ 1 k)) (P := 𝔓)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hQmax.isPrime hQspan
      have hfchain := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
        (E := Falpha ℓ 1 k) (p := p) Q hfQ
      have hechain := ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
        (E := Falpha ℓ 1 k) (p := p) Q heQ
      have hunder : Q.under (𝓞 (Fcyc ℓ 1 k)) = 𝔓 :=
        (Ideal.LiesOver.over (A := 𝓞 (Fcyc ℓ 1 k)) (B := 𝓞 (Falpha ℓ 1 k)) (P := Q)
          (p := 𝔓)).symm
      rw [hunder] at hfchain hechain
      exact ⟨hechain.1, hfchain.1⟩
    have h2l : 2 * ℓ ∣ p - 1 := by
      have h := (forall_ramificationInertia_fcyc_iff hℓ0 one_ne_zero k hp
        (by simpa using hp2l)).mp hcyc
      rwa [Nat.lcm_one_right] at h
    obtain ⟨Q₀, hQ₀max, hQ₀lie⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Falpha ℓ 1 k))
        (Ideal.span {(p : ℤ)})
    haveI := hQ₀max
    haveI := hQ₀lie
    obtain ⟨heQ₀, hfQ₀⟩ := hsplit_ef Q₀ hQ₀max.isPrime hQ₀lie
    have hfchain0 := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
      (E := Falpha ℓ 1 k) (p := p) Q₀ hfQ₀
    haveI h𝔓₀lie : (Q₀.under (𝓞 (Fcyc ℓ 1 k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Falpha ℓ 1 k)) (P := Q₀)
        (p := Ideal.span {(p : ℤ)})
    have hαstep : ∀ 𝔭α : Ideal (𝓞 (Falpha ℓ 1 k)), 𝔭α.IsPrime →
        𝔭α.LiesOver (Q₀.under (𝓞 (Fcyc ℓ 1 k))) →
        𝔭α.ramificationIdx (𝓞 (Fcyc ℓ 1 k)) = 1 ∧
          𝔭α.inertiaDeg (𝓞 (Fcyc ℓ 1 k)) = 1 := by
      intro 𝔭α hprime hlie
      haveI := hprime
      haveI := hlie
      haveI h𝔭span : 𝔭α.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc ℓ 1 k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc ℓ 1 k)) (B := 𝓞 (Falpha ℓ 1 k))
            (P := 𝔭α) (p := Q₀.under (𝓞 (Fcyc ℓ 1 k))),
          Ideal.under_under (B := 𝓞 (Fcyc ℓ 1 k)),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Falpha ℓ 1 k)) (P := Q₀)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨he𝔭, hf𝔭⟩ := hsplit_ef 𝔭α hprime h𝔭span
      exact ⟨(ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
          (E := Falpha ℓ 1 k) (p := p) 𝔭α he𝔭).2,
        (inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
          (E := Falpha ℓ 1 k) (p := p) 𝔭α hf𝔭).2⟩
    have hrootα : ∃ r : 𝓞 (Fcyc ℓ 1 k) ⧸ (Q₀.under (𝓞 (Fcyc ℓ 1 k))),
        r ^ (2 * ℓ) = Ideal.Quotient.mk (Q₀.under (𝓞 (Fcyc ℓ 1 k)))
          (4 : 𝓞 (Fcyc ℓ 1 k)) := by
      haveI : (Q₀.under (𝓞 (Fcyc ℓ 1 k))).IsPrime := inferInstance
      have hcond := (conductorM4_spec hℓ0 k).2 hp h𝔓₀lie hdαp
      have ha4 : ((4 : ℤ) : 𝓞 (Fcyc ℓ 1 k)) ∉ Q₀.under (𝓞 (Fcyc ℓ 1 k)) :=
        intCast_not_mem_of_not_dvd (by simpa using hp4) h𝔓₀lie
      have ha4' : (4 : 𝓞 (Fcyc ℓ 1 k)) ∉ Q₀.under (𝓞 (Fcyc ℓ 1 k)) := by
        simpa using ha4
      exact (lemmaR hp (alphaO_pow hℓ0 one_ne_zero k) (by positivity)
        hp2l h2l h𝔓₀lie hfchain0.1 hcond ha4').mp hαstep
    obtain ⟨eα⟩ := quotientEquivZModOfInertiaDegEqOne hp h𝔓₀lie hfchain0.1
    have hrootαZ : ∃ r : ZMod p, r ^ (2 * ℓ) = (4 : ZMod p) :=
      exists_pow_of_equiv' eα (by simp only [map_ofNat]) hrootα
    have hpow4 : (4 : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 :=
      (exists_pow_zmod_iff hp (by positivity) h2l h4ne).mp hrootαZ
    refine ⟨?_, by rw [Nat.div_div_eq_div_mul]; exact hpow4⟩
    obtain ⟨c, hc⟩ := h2l
    have hcc : 2 * ((p - 1) / 2) = 2 * (ℓ * c) := by
      rw [ht_eq, hc]; ring
    exact ⟨c, Nat.mul_left_cancel (by norm_num) hcc⟩
  · -- Reverse: level conditions ⟹ splitting.
    intro hlevel
    obtain ⟨hmt, hpow4'⟩ := hlevel
    rw [Nat.div_div_eq_div_mul] at hpow4'
    have h2l : 2 * ℓ ∣ p - 1 := by
      obtain ⟨c, hc⟩ := hmt
      refine ⟨c, ?_⟩
      rw [← ht_eq, hc]; ring
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc ℓ 1 k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
      (forall_ramificationInertia_fcyc_iff hℓ0 one_ne_zero k hp
        (by simpa using hp2l)).mpr (by rwa [Nat.lcm_one_right])
    have hαall : ∀ (𝔓 : Ideal (𝓞 (Fcyc ℓ 1 k))), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ 𝔭α : Ideal (𝓞 (Falpha ℓ 1 k)), 𝔭α.IsPrime →
          𝔭α.LiesOver 𝔓 →
          𝔭α.ramificationIdx (𝓞 (Fcyc ℓ 1 k)) = 1 ∧
            𝔭α.inertiaDeg (𝓞 (Fcyc ℓ 1 k)) = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have hf𝔓 : 𝔓.inertiaDeg ℤ = 1 := (hcyc 𝔓 hprime hlie).2
      have hcond := (conductorM4_spec hℓ0 k).2 hp hlie hdαp
      have ha4 : ((4 : ℤ) : 𝓞 (Fcyc ℓ 1 k)) ∉ 𝔓 :=
        intCast_not_mem_of_not_dvd (by simpa using hp4) hlie
      have ha4' : (4 : 𝓞 (Fcyc ℓ 1 k)) ∉ 𝔓 := by simpa using ha4
      have hrootαZ : ∃ r : ZMod p, r ^ (2 * ℓ) = (4 : ZMod p) :=
        (exists_pow_zmod_iff hp (by positivity) h2l h4ne).mpr hpow4'
      obtain ⟨eα⟩ := quotientEquivZModOfInertiaDegEqOne hp hlie hf𝔓
      have hrootα : ∃ r : 𝓞 (Fcyc ℓ 1 k) ⧸ 𝔓,
          r ^ (2 * ℓ) = Ideal.Quotient.mk 𝔓 (4 : 𝓞 (Fcyc ℓ 1 k)) :=
        exists_pow_of_equiv eα (by simp only [map_ofNat]) hrootαZ
      exact (lemmaR hp (alphaO_pow hℓ0 one_ne_zero k) (by positivity)
        hp2l h2l hlie hf𝔓 hcond ha4').mpr hrootα
    refine ⟨hp, fun Q hprime hmem => ?_⟩
    haveI := hprime
    have hQlie : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
      (mem_liesOver_span_iff (M4 ℓ k) hp hprime).mpr hmem
    haveI := hQlie
    haveI h𝔓₀lie : (Q.under (𝓞 (Fcyc ℓ 1 k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (M4 ℓ k)) (P := Q)
        (p := Ideal.span {(p : ℤ)})
    have hfQ : Q.inertiaDeg ℤ = 1 := by
      have ht : Q.inertiaDeg ℤ =
          (Q.under (𝓞 (Fcyc ℓ 1 k))).inertiaDeg ℤ *
            Q.inertiaDeg (𝓞 (Fcyc ℓ 1 k)) :=
        Ideal.inertiaDeg_tower (Q.under (𝓞 (Fcyc ℓ 1 k))) Q
      rw [(hcyc _ inferInstance h𝔓₀lie).2,
        (hαall _ inferInstance h𝔓₀lie Q hprime inferInstance).2, mul_one] at ht
      exact ht
    have hne : Q ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hmem
      exact (Nat.cast_ne_zero.mpr hp.pos.ne') hmem
    haveI : NeZero Q := ⟨hne⟩
    have hepos : 0 < Q.ramificationIdx ℤ := Q.ramificationIdx_pos ℤ
    have hnotge : ¬ 2 ≤ Q.ramificationIdx ℤ := fun hge =>
      hdiscr (dvd_discr_of_two_le_ramificationIdx (M4 ℓ k) hp hprime hmem hge)
    exact ⟨by omega, hfQ⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **One-step splitting for `Mk`.** Outside the explicit exceptional
set `Ek ℓ k`, `Mk ℓ k` splits completely at `p` iff
`ℓ ∣ (p-1)/2 ∧ k^{(p-1)/(2ℓ)} = 1` (one-step adaptation of the
Phase 60 assembly, without the `α`-step). -/
theorem splitCompletely_Mk_iff {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    ∀ p : ℕ, p.Prime → p ∉ Ek ℓ k →
      (splitCompletely (Mk ℓ k) p ↔
        ℓ ∣ (p - 1) / 2 ∧ ((k : ℤ) : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1) := by
  classical
  intro p hp hpE
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hNk : (2 * ℓ) * (Algebra.norm ℤ (conductorMk ℓ k)).natAbs *
      (NumberField.discr (Mk ℓ k)).natAbs * k.natAbs ≠ 0 := excIntk_ne_zero hℓ0 hk
  have hmem_of_dvd : p ∣ (2 * ℓ) * (Algebra.norm ℤ (conductorMk ℓ k)).natAbs *
        (NumberField.discr (Mk ℓ k)).natAbs * k.natAbs → p ∈ Ek ℓ k := by
    intro ha
    rw [Ek, Nat.mem_primeFactors]
    exact ⟨hp, ha, hNk⟩
  have hp2l : ¬ p ∣ 2 * ℓ := fun h => hpE (hmem_of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _))
  have hdβp : ¬ p ∣ (Algebra.norm ℤ (conductorMk ℓ k)).natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have hdiscrN : ¬ p ∣ (NumberField.discr (Mk ℓ k)).natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have hpk : ¬ p ∣ k.natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_right h _))
  have hdiscr : ¬ (p : ℤ) ∣ NumberField.discr (Mk ℓ k) := by
    intro hd
    exact hdiscrN (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hp2ne : p ≠ 2 := by
    intro h
    apply hp2l
    rw [h]
    exact dvd_mul_right 2 _
  have hkne : ((k : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp (by simpa using h0)
    exact hpk (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd)
  have h2dvdp1 : 2 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2ne
    exact ⟨c, by omega⟩
  have ht_eq : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2dvdp1
  constructor
  · -- Forward: splitting ⟹ level conditions.
    intro hsplit
    have hsplitAll : ∀ (Q : Ideal (𝓞 (Mk ℓ k))), Q.IsPrime →
        ((p : 𝓞 (Mk ℓ k))) ∈ Q →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := hsplit.2
    have hsplit_ef : ∀ (Q : Ideal (𝓞 (Mk ℓ k))), Q.IsPrime →
        Q.LiesOver (Ideal.span {(p : ℤ)}) →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := fun Q hQ hQL =>
      hsplitAll Q hQ ((mem_liesOver_span_iff (Mk ℓ k) hp hQ).mp hQL)
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc 1 ℓ k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have h𝔓ne : 𝔓 ≠ ⊥ := by
        have hmem_p : ((p : ℕ) : 𝓞 (Fcyc 1 ℓ k)) ∈ 𝔓 :=
          (mem_liesOver_span_iff (Fcyc 1 ℓ k) hp hprime).mp hlie
        intro hb
        rw [hb] at hmem_p
        exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
      haveI : 𝔓.IsMaximal := hprime.isMaximal h𝔓ne
      obtain ⟨Q, hQmax, hQlie⟩ :=
        Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Mk ℓ k)) 𝔓
      haveI := hQmax
      haveI := hQlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc 1 ℓ k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc 1 ℓ k)) (B := 𝓞 (Mk ℓ k)) (P := Q)
            (p := 𝔓),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Fcyc 1 ℓ k)) (P := 𝔓)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hQmax.isPrime hQspan
      have hfchain := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
        (E := Mk ℓ k) (p := p) Q hfQ
      have hechain := ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
        (E := Mk ℓ k) (p := p) Q heQ
      have hunder : Q.under (𝓞 (Fcyc 1 ℓ k)) = 𝔓 :=
        (Ideal.LiesOver.over (A := 𝓞 (Fcyc 1 ℓ k)) (B := 𝓞 (Mk ℓ k)) (P := Q)
          (p := 𝔓)).symm
      rw [hunder] at hfchain hechain
      exact ⟨hechain.1, hfchain.1⟩
    have h2l : 2 * ℓ ∣ p - 1 := by
      have h := (forall_ramificationInertia_fcyc_iff one_ne_zero hℓ0 k hp
        (by simpa using hp2l)).mp hcyc
      rwa [Nat.lcm_one_left] at h
    obtain ⟨Q₀, hQ₀max, hQ₀lie⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Mk ℓ k))
        (Ideal.span {(p : ℤ)})
    haveI := hQ₀max
    haveI := hQ₀lie
    obtain ⟨heQ₀, hfQ₀⟩ := hsplit_ef Q₀ hQ₀max.isPrime hQ₀lie
    have hfchain0 := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
      (E := Mk ℓ k) (p := p) Q₀ hfQ₀
    haveI h𝔓₀lie : (Q₀.under (𝓞 (Fcyc 1 ℓ k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Mk ℓ k)) (P := Q₀)
        (p := Ideal.span {(p : ℤ)})
    have hβstep : ∀ Q : Ideal (𝓞 (Mk ℓ k)), Q.IsPrime →
        Q.LiesOver (Q₀.under (𝓞 (Fcyc 1 ℓ k))) →
        Q.ramificationIdx (𝓞 (Fcyc 1 ℓ k)) = 1 ∧
          Q.inertiaDeg (𝓞 (Fcyc 1 ℓ k)) = 1 := by
      intro Q hprime hlie
      haveI := hprime
      haveI := hlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc 1 ℓ k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc 1 ℓ k)) (B := 𝓞 (Mk ℓ k))
            (P := Q) (p := Q₀.under (𝓞 (Fcyc 1 ℓ k))),
          Ideal.under_under (B := 𝓞 (Fcyc 1 ℓ k)),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Mk ℓ k)) (P := Q₀)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hprime hQspan
      exact ⟨(ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
          (E := Mk ℓ k) (p := p) Q heQ).2,
        (inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
          (E := Mk ℓ k) (p := p) Q hfQ).2⟩
    have hrootβ : ∃ r : 𝓞 (Fcyc 1 ℓ k) ⧸ (Q₀.under (𝓞 (Fcyc 1 ℓ k))),
        r ^ (2 * ℓ) = Ideal.Quotient.mk (Q₀.under (𝓞 (Fcyc 1 ℓ k)))
          (k : 𝓞 (Fcyc 1 ℓ k)) := by
      haveI : (Q₀.under (𝓞 (Fcyc 1 ℓ k))).IsPrime := inferInstance
      have hcond := (conductorMk_spec hℓ0 hk).2 hp h𝔓₀lie hdβp
      have hak : (k : 𝓞 (Fcyc 1 ℓ k)) ∉ Q₀.under (𝓞 (Fcyc 1 ℓ k)) :=
        intCast_not_mem_of_not_dvd hpk h𝔓₀lie
      exact (lemmaR hp (betaOMk_pow hℓ0 hk) (by positivity)
        hp2l h2l h𝔓₀lie hfchain0.1 hcond hak).mp hβstep
    obtain ⟨eβ⟩ := quotientEquivZModOfInertiaDegEqOne hp h𝔓₀lie hfchain0.1
    have hrootβZ : ∃ r : ZMod p, r ^ (2 * ℓ) = ((k : ℤ) : ZMod p) :=
      exists_pow_of_equiv' eβ (by simp only [map_intCast]) hrootβ
    have hpowk : ((k : ℤ) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 :=
      (exists_pow_zmod_iff hp (by positivity) h2l hkne).mp hrootβZ
    refine ⟨?_, by rw [Nat.div_div_eq_div_mul]; exact hpowk⟩
    obtain ⟨c, hc⟩ := h2l
    have hcc : 2 * ((p - 1) / 2) = 2 * (ℓ * c) := by
      rw [ht_eq, hc]; ring
    exact ⟨c, Nat.mul_left_cancel (by norm_num) hcc⟩
  · -- Reverse: level conditions ⟹ splitting.
    intro hlevel
    obtain ⟨hmt, hpowk'⟩ := hlevel
    rw [Nat.div_div_eq_div_mul] at hpowk'
    have h2l : 2 * ℓ ∣ p - 1 := by
      obtain ⟨c, hc⟩ := hmt
      refine ⟨c, ?_⟩
      rw [← ht_eq, hc]; ring
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc 1 ℓ k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
      (forall_ramificationInertia_fcyc_iff one_ne_zero hℓ0 k hp
        (by simpa using hp2l)).mpr (by rwa [Nat.lcm_one_left])
    have hβall : ∀ (𝔓 : Ideal (𝓞 (Fcyc 1 ℓ k))), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ Q : Ideal (𝓞 (Mk ℓ k)), Q.IsPrime →
          Q.LiesOver 𝔓 →
          Q.ramificationIdx (𝓞 (Fcyc 1 ℓ k)) = 1 ∧
            Q.inertiaDeg (𝓞 (Fcyc 1 ℓ k)) = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have hf𝔓 : 𝔓.inertiaDeg ℤ = 1 := (hcyc 𝔓 hprime hlie).2
      have hcond := (conductorMk_spec hℓ0 hk).2 hp hlie hdβp
      have hak : (k : 𝓞 (Fcyc 1 ℓ k)) ∉ 𝔓 :=
        intCast_not_mem_of_not_dvd hpk hlie
      have hrootβZ : ∃ r : ZMod p, r ^ (2 * ℓ) = ((k : ℤ) : ZMod p) :=
        (exists_pow_zmod_iff hp (by positivity) h2l hkne).mpr hpowk'
      obtain ⟨eβ⟩ := quotientEquivZModOfInertiaDegEqOne hp hlie hf𝔓
      have hrootβ : ∃ r : 𝓞 (Fcyc 1 ℓ k) ⧸ 𝔓,
          r ^ (2 * ℓ) = Ideal.Quotient.mk 𝔓 (k : 𝓞 (Fcyc 1 ℓ k)) :=
        exists_pow_of_equiv eβ (by simp only [map_intCast]) hrootβZ
      exact (lemmaR hp (betaOMk_pow hℓ0 hk) (by positivity)
        hp2l h2l hlie hf𝔓 hcond hak).mpr hrootβ
    refine ⟨hp, fun Q hprime hmem => ?_⟩
    haveI := hprime
    have hQlie : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
      (mem_liesOver_span_iff (Mk ℓ k) hp hprime).mpr hmem
    haveI := hQlie
    haveI h𝔓₀lie : (Q.under (𝓞 (Fcyc 1 ℓ k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Mk ℓ k)) (P := Q)
        (p := Ideal.span {(p : ℤ)})
    have hfQ : Q.inertiaDeg ℤ = 1 := by
      have ht : Q.inertiaDeg ℤ =
          (Q.under (𝓞 (Fcyc 1 ℓ k))).inertiaDeg ℤ *
            Q.inertiaDeg (𝓞 (Fcyc 1 ℓ k)) :=
        Ideal.inertiaDeg_tower (Q.under (𝓞 (Fcyc 1 ℓ k))) Q
      rw [(hcyc _ inferInstance h𝔓₀lie).2,
        (hβall _ inferInstance h𝔓₀lie Q hprime inferInstance).2, mul_one] at ht
      exact ht
    have hne : Q ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hmem
      exact (Nat.cast_ne_zero.mpr hp.pos.ne') hmem
    haveI : NeZero Q := ⟨hne⟩
    have hepos : 0 < Q.ramificationIdx ℤ := Q.ramificationIdx_pos ℤ
    have hnotge : ¬ 2 ≤ Q.ramificationIdx ℤ := fun hge =>
      hdiscr (dvd_discr_of_two_le_ramificationIdx (Mk ℓ k) hp hprime hmem hge)
    exact ⟨by omega, hfQ⟩

/-- **Bridge (`4`-side):** the bad-`4` primes at level `ℓ` are
split primes of `M4` up to the explicit exceptional set `E4`. -/
theorem card_bad4SetFour_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (bad4SetFour k X ℓ).card ≤ (splitPrimesLe (M4 ℓ k) X).card + (E4 ℓ k).card := by
  classical
  have hsub : bad4SetFour k X ℓ ⊆ splitPrimesLe (M4 ℓ k) X ∪ E4 ℓ k := by
    intro p hp
    simp only [bad4SetFour, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp3, hpX⟩, hpprime, hℓdvd, hpow⟩ := hp
    by_cases hpE : p ∈ E4 ℓ k
    · exact Finset.mem_union_right _ hpE
    · refine Finset.mem_union_left _ ?_
      show p ∈ (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ splitCompletely (M4 ℓ k) p)
      refine Finset.mem_filter.mpr ⟨?_, hpprime, ?_⟩
      · exact Finset.mem_Ioc.mpr ⟨by omega, hpX⟩
      · exact (splitCompletely_M4_iff hℓ hk p hpprime hpE).mpr ⟨hℓdvd, hpow⟩
  calc (bad4SetFour k X ℓ).card ≤ (splitPrimesLe (M4 ℓ k) X ∪ E4 ℓ k).card :=
        Finset.card_le_card hsub
    _ ≤ (splitPrimesLe (M4 ℓ k) X).card + (E4 ℓ k).card := Finset.card_union_le _ _

/-- **Bridge (`k`-side):** the bad-`k` primes at level `ℓ` are
split primes of `Mk` up to the explicit exceptional set `Ek`. -/
theorem card_badkSetFour_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (badkSetFour k X ℓ).card ≤ (splitPrimesLe (Mk ℓ k) X).card + (Ek ℓ k).card := by
  classical
  have hsub : badkSetFour k X ℓ ⊆ splitPrimesLe (Mk ℓ k) X ∪ Ek ℓ k := by
    intro p hp
    simp only [badkSetFour, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp3, hpX⟩, hpprime, hℓdvd, hpow⟩ := hp
    by_cases hpE : p ∈ Ek ℓ k
    · exact Finset.mem_union_right _ hpE
    · refine Finset.mem_union_left _ ?_
      show p ∈ (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ splitCompletely (Mk ℓ k) p)
      refine Finset.mem_filter.mpr ⟨?_, hpprime, ?_⟩
      · exact Finset.mem_Ioc.mpr ⟨by omega, hpX⟩
      · exact (splitCompletely_Mk_iff hℓ hk p hpprime hpE).mpr ⟨hℓdvd, hpow⟩
  calc (badkSetFour k X ℓ).card ≤ (splitPrimesLe (Mk ℓ k) X ∪ Ek ℓ k).card :=
        Finset.card_le_card hsub
    _ ≤ (splitPrimesLe (Mk ℓ k) X).card + (Ek ℓ k).card := Finset.card_union_le _ _

/-- **Counting:** `#{p ≤ X split in K} · [K:ℚ] ≤ #{𝔭 : N𝔭 ≤ X}`
(disjoint fibers over split primes, each of cardinality `[K:ℚ]`
by `card_fiber_eq_of_split`, Phase 45). -/
theorem card_splitPrimesLe_mul_finrank_le {K : Type*} [Field K] [NumberField K]
    (X : ℕ) :
    (splitPrimesLe K X).card * Module.finrank ℚ K ≤ (primeIdealsLe K X).card := by
  classical
  have hdisj : ((splitPrimesLe K X : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun p => (primeIdealsLe K X).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p)) := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro 𝔭 h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact hpq (e1.symm.trans e2)
  calc (splitPrimesLe K X).card * Module.finrank ℚ K
      = ∑ p ∈ splitPrimesLe K X, Module.finrank ℚ K := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ p ∈ splitPrimesLe K X,
          ((primeIdealsLe K X).filter
            (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p)).card := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
        obtain ⟨⟨-, hpX⟩, hpprime, hsplit⟩ := hp
        exact (card_fiber_eq_of_split K hpprime hpX hsplit).symm
    _ = ((splitPrimesLe K X).biUnion
          (fun p => (primeIdealsLe K X).filter
            (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (primeIdealsLe K X).card := by
        apply Finset.card_le_card
        intro 𝔭 h𝔭
        rw [Finset.mem_biUnion] at h𝔭
        obtain ⟨p, -, hp𝔭⟩ := h𝔭
        exact (Finset.mem_filter.mp hp𝔭).1

/-- **Uniform prime-ideal upper-bound hypothesis** (named, open):
prime ideals of norm `≤ X` in both subfield families are
`O(X / log X)` uniformly in the level `ℓ ≤ √X · log X`. -/
def UniformPrimeIdealUpperHypFour (k : ℤ) : Prop :=
  ∃ C, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X ≥ X₀ → ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) →
    ((primeIdealsLe (M4 ℓ k) X).card : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ) ∧
    ((primeIdealsLe (Mk ℓ k) X).card : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ)

/-- **Exceptional-set bound hypothesis** (named, open): the
explicit exceptional finsets `E4`, `Ek` have cardinality
`O(1 + log ℓ)`. -/
def ExceptionBoundHypFour (k : ℤ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (((E4 ℓ k).card + (Ek ℓ k).card : ℕ) : ℝ) ≤ C * (1 + Real.log (ℓ : ℝ))

/-- If `t^ℓ = k` in `ℚ` with `k ∉ {0, 1, -1}`, then `ℓ ≤ |k|`:
the denominator of `t` must be `1` (coprimality), so `|k| = |num|^ℓ`
with `|num| ≥ 2`. -/
theorem le_natAbs_of_pow_eq {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {ℓ : ℕ} {t : ℚ} (ht : t ^ ℓ = (k : ℚ)) : ℓ ≤ k.natAbs := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · simp at ht
    have h1 : k = 1 := by exact_mod_cast ht.symm
    exact absurd h1 hk1
  · have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, zero_pow hℓpos.ne'] at ht
      exact hk0 (by exact_mod_cast ht.symm)
    have hnum_eq : (t.num) ^ ℓ = k * (t.den : ℤ) ^ ℓ := by
      have htd : ((t.num : ℚ) / (t.den : ℚ)) = t := Rat.num_div_den t
      have h := ht
      rw [← htd, div_pow] at h
      have h' : (t.num : ℚ) ^ ℓ = (k : ℚ) * (t.den : ℚ) ^ ℓ := by
        rw [div_eq_iff (pow_ne_zero ℓ (by exact_mod_cast t.den_nz : (t.den : ℚ) ≠ 0))] at h
        exact h
      exact_mod_cast h'
    have hcop : Nat.Coprime t.den (t.num.natAbs ^ ℓ) :=
      (Rat.reduced t).symm.pow_right ℓ
    have hden_dvd_nat : t.den ∣ t.num.natAbs ^ ℓ := by
      have h1 : (t.den : ℤ) ∣ (t.num) ^ ℓ := by
        rw [hnum_eq]
        exact dvd_trans (dvd_pow_self (t.den : ℤ) hℓpos.ne') (dvd_mul_left _ _)
      have h2 := Int.natAbs_dvd_natAbs.mpr h1
      simpa using h2
    have hden1 : t.den = 1 := hcop.eq_one_of_dvd hden_dvd_nat
    have hnum_abs : k.natAbs = t.num.natAbs ^ ℓ := by
      have h2 : (t.num) ^ ℓ = k := by
        rw [hnum_eq, hden1]
        simp
      have h3 := congrArg Int.natAbs h2
      simpa using h3.symm
    have hnum_ne : t.num ≠ 0 := Rat.num_ne_zero.mpr ht0
    have hnum_ge : 2 ≤ t.num.natAbs := by
      by_contra hlt
      push_neg at hlt
      have h1 : t.num.natAbs = 1 := by
        have hpos : 0 < t.num.natAbs := Int.natAbs_pos.mpr hnum_ne
        omega
      rw [h1, one_pow] at hnum_abs
      rw [Int.natAbs_eq_iff] at hnum_abs
      rcases hnum_abs with h | h
      · exact hk1 (by exact_mod_cast h)
      · exact hkm1 (by exact_mod_cast h)
    calc ℓ ≤ 2 ^ ℓ := Nat.lt_two_pow_self.le
      _ ≤ t.num.natAbs ^ ℓ := Nat.pow_le_pow_left hnum_ge ℓ
      _ = k.natAbs := hnum_abs.symm

/-- `1 ≤ log X` for `X ≥ 3`. -/
theorem one_le_log_of_three_le {X : ℕ} (hX : 3 ≤ X) :
    (1 : ℝ) ≤ Real.log (X : ℝ) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < X))]
  have h := Real.exp_one_lt_d9
  have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  linarith

/-- `2 ≤ √X · log X` for `X ≥ 16`. -/
theorem sqrt_mul_log_ge_two {X : ℕ} (hX : 16 ≤ X) :
    (2 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hlog : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_three_le (by omega)
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ X)
    have h := Real.sqrt_le_sqrt h4
    rwa [show (4 : ℝ) = 2 ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  calc (2 : ℝ) = 2 * 1 := by norm_num
    _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul hsqrt hlog (by norm_num) (Real.sqrt_nonneg _)

/-- `1 + log(√X · log X) ≤ 3 log X` for `X ≥ 3`. -/
theorem one_add_log_sqrt_mul_log_le {X : ℕ} (hX : 3 ≤ X) :
    1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) ≤
      3 * Real.log (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_three_le hX
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsqrt_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    calc Real.sqrt (X : ℝ) = Real.sqrt (X : ℝ) * 1 := by ring
      _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hX1) (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ X))
  have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (X : ℝ) by exact_mod_cast (by omega : 0 < X))
    linarith
  have hprod_pos : (0 : ℝ) < Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X))) hlogpos
  have hprod_le : Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) * (X : ℝ) :=
    mul_le_mul hsqrt_le hlog_le hlogpos.le (by exact_mod_cast Nat.zero_le X)
  have hlogprod : Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) ≤
      2 * Real.log (X : ℝ) := by
    have hle := Real.log_le_log hprod_pos hprod_le
    rw [show ((X : ℝ) * (X : ℝ)) = (X : ℝ) ^ 2 from by ring, Real.log_pow] at hle
    push_cast at hle
    exact hle
  linarith

/-- `π(X) ≥ X / (2 log X)` eventually (weak PNT,
`Nat.isEquivalent_primeCounting`), with threshold `≥ 16`. -/
theorem exists_forall_primeCounting_ge : ∃ X₁ : ℕ, ∀ X ≥ X₁,
    16 ≤ X ∧ (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (Nat.primeCounting X : ℝ) := by
  have htend0 : Filter.Tendsto (fun X : ℕ => (Nat.primeCounting ⌊(X : ℝ)⌋₊ : ℝ) /
      ((X : ℝ) / Real.log (X : ℝ))) Filter.atTop (nhds 1) := by
    have h := (Nat.isEquivalent_primeCounting).comp_tendsto tendsto_natCast_atTop_atTop
    rw [Asymptotics.isEquivalent_iff_tendsto_one] at h
    · exact h
    · filter_upwards [Filter.eventually_ge_atTop 3] with X hX
      have hlog : 0 < Real.log (X : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      exact div_ne_zero (by exact_mod_cast (by omega : X ≠ 0)) hlog.ne'
  have htend : Filter.Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) /
      ((X : ℝ) / Real.log (X : ℝ))) Filter.atTop (nhds 1) :=
    htend0.congr' (Filter.Eventually.of_forall fun X => by simp)
  have hev := (htend.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).and
    (Filter.eventually_ge_atTop 16)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X₁, fun X hX => ?_⟩
  obtain ⟨hratio, hX16⟩ := hX₁ X hX
  have hlog : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpos : (0 : ℝ) < (X : ℝ) / Real.log (X : ℝ) :=
    div_pos (by exact_mod_cast (by omega : 0 < X)) hlog
  have h := (lt_div_iff₀ hpos).mp hratio
  refine ⟨hX16, ?_⟩
  have heq : (X : ℝ) / (2 * Real.log (X : ℝ)) =
      (1 / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
    field_simp
  rw [heq]
  exact h.le

/-- `(log X)^3 ≤ ε' · √X` eventually (from
`Asymptotics.isLittleO_log_rpow_atTop` at exponent `1/6`). -/
theorem eventually_log_cube_le {ε' : ℝ} (hε' : 0 < ε') :
    ∃ X₂ : ℕ, ∀ X ≥ X₂, (1 : ℝ) ≤ Real.log (X : ℝ) ∧
      (Real.log (X : ℝ)) ^ 3 ≤ ε' * Real.sqrt (X : ℝ) := by
  have ho : (fun x : ℝ => (Real.log x) ^ 3) =o[Filter.atTop]
      (fun x => Real.sqrt x) := by
    have h := (isLittleO_log_rpow_atTop
      (show (0 : ℝ) < 1 / 6 by norm_num)).pow (n := 3) (by norm_num)
    refine h.congr' Filter.EventuallyEq.rfl
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun x hx => ?_)
    show (x ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt x
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
    norm_num
  have hboundℕ : ∀ᶠ X : ℕ in Filter.atTop,
      ‖(Real.log (X : ℝ)) ^ 3‖ ≤ ε' * ‖Real.sqrt (X : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually (ho.bound hε')
  have hev := hboundℕ.and ((Filter.eventually_ge_atTop 3).mono fun X hX =>
    one_le_log_of_three_le hX)
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X₂, fun X hX => ?_⟩
  obtain ⟨hb, hlog1⟩ := hX₂ X hX
  refine ⟨hlog1, ?_⟩
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlognn 3),
    abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  exact hb

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Sufficiency reduction:** the uniform prime-ideal upper bound
`UniformPrimeIdealUpperHypFour` plus the exceptional-set bound
`ExceptionBoundHypFour` imply the averaged upper-bound hypothesis
`UBAveragedHypFour` (Phase 80).  The bad sum at level `ℓ` is at most
`4C(X/log X)/ℓ² + CE(1 + log ℓ)` (bridge + counting + degree);
summing `ℓ > y₀` with `Σ 1/ℓ² ≤ 1/y₀` and `π(X) ≥ X/(2 log X)`
gives `≤ ε·π(X)` for `y₀` large (also `y₀ > |k|`, where the `Mk`
degree bound applies since `k` is then not an `ℓ`-th power in `ℚ`)
and `X` large (the `√X log X`-range exceptional term is
`o(π(X))`). -/
theorem UBAveragedHypFour_of_uniform {k : ℤ}
    (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hU : UniformPrimeIdealUpperHypFour k) (hE : ExceptionBoundHypFour k) :
    UBAveragedHypFour k := by
  classical
  obtain ⟨C, hC, X₀u, hU⟩ := hU
  obtain ⟨CE, hCE, hExc⟩ := hE
  intro ε hε
  set y₀ : ℕ := max (max k.natAbs 3) (⌈16 * C / ε⌉₊ + 1) with hy₀def
  have hy₀3 : 3 ≤ y₀ := le_trans (le_max_right k.natAbs 3) (le_max_left _ _)
  have hy₀1 : 1 ≤ y₀ := by omega
  have hy₀natAbs : k.natAbs ≤ y₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy₀pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have hCε : C / (y₀ : ℝ) ≤ ε / 16 := by
    have hgt : (16 * C / ε) < (y₀ : ℝ) := by
      have h1 : (16 * C / ε) ≤ (⌈16 * C / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈16 * C / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) := by
        rw [hy₀def]
        exact_mod_cast le_max_right _ _
      have h3 : (16 * C / ε) < ((⌈16 * C / ε⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1]
      linarith [h2, h3]
    have hlt : C / (y₀ : ℝ) < ε / 16 := by
      rw [div_lt_iff₀ hy₀pos]
      have h4 : 16 * C < (y₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
      nlinarith [h4]
    exact hlt.le
  obtain ⟨X₁, hX₁⟩ := exists_forall_primeCounting_ge
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, ∀ X ≥ X₂, (1 : ℝ) ≤ Real.log (X : ℝ) ∧
      (Real.log (X : ℝ)) ^ 3 ≤
        (if CE = 0 then (1 : ℝ) else ε / (24 * CE)) * Real.sqrt (X : ℝ) := by
    by_cases hCE0 : CE = 0
    · rw [if_pos hCE0]
      exact eventually_log_cube_le (by norm_num)
    · rw [if_neg hCE0]
      have hCEpos : (0 : ℝ) < CE := lt_of_le_of_ne hCE (Ne.symm hCE0)
      exact eventually_log_cube_le (by positivity)
  refine ⟨y₀, max X₀u (max X₁ X₂), hy₀1, fun X hX => ?_⟩
  have hXu : X₀u ≤ X := le_trans (le_max_left _ _) hX
  have hX1' : X₁ ≤ X := le_trans (le_max_left X₁ X₂)
    (le_trans (le_max_right X₀u _) hX)
  have hX2' : X₂ ≤ X := le_trans (le_max_right X₁ X₂)
    (le_trans (le_max_right X₀u _) hX)
  obtain ⟨hX16, hπX⟩ := hX₁ X hX1'
  obtain ⟨hlog1, hlogcube⟩ := hX₂ X hX2'
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsqrtlog2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    sqrt_mul_log_ge_two hX16
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hXlog_le : (X : ℝ) / Real.log (X : ℝ) ≤ 2 * (Nat.primeCounting X : ℝ) := by
    have heq : (X : ℝ) / (2 * Real.log (X : ℝ)) =
        (1 / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp
    rw [heq] at hπX
    linarith
  set S := (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)) with hSdef
  have hA_nonneg : (0 : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (mul_nonneg hC.le (by exact_mod_cast Nat.zero_le X)) hlogX.le
  have hper : ∀ ℓ ∈ S, (badFour k X ℓ : ℝ) ≤
      (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) +
        CE * (1 + Real.log (ℓ : ℝ)) := by
    intro ℓ hℓS
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓS
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓS
    have hℓ3 : 3 ≤ ℓ := by omega
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓprime.pos
    have hkpowℓ : ∀ t : ℚ, t ^ ℓ ≠ (k : ℚ) := by
      intro t ht
      have hle := le_natAbs_of_pow_eq hk hk1 hkm1 ht
      omega
    have hd4 : ((ℓ : ℝ) ^ 2) / 2 ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
      have h := le_finrank_M4 hℓprime hℓ3 hk
      have hcast : (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
        have h1 : ((ℓ * (ℓ - 1) : ℕ) : ℝ) ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
          exact_mod_cast h
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h1
        exact h1
      have hℓR2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
      nlinarith [hcast, mul_nonneg hℓR.le (by linarith : (0 : ℝ) ≤ (ℓ : ℝ) - 2)]
    have hdK : ((ℓ : ℝ) ^ 2) / 2 ≤ (Module.finrank ℚ (Mk ℓ k) : ℝ) := by
      have h := le_finrank_Mk hℓprime hℓ3 hk hkpowℓ
      have hcast : (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ (Module.finrank ℚ (Mk ℓ k) : ℝ) := by
        have h1 : ((ℓ * (ℓ - 1) : ℕ) : ℝ) ≤ (Module.finrank ℚ (Mk ℓ k) : ℝ) := by
          exact_mod_cast h
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h1
        exact h1
      have hℓR2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
      nlinarith [hcast, mul_nonneg hℓR.le (by linarith : (0 : ℝ) ≤ (ℓ : ℝ) - 2)]
    have hsplit4 : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) ≤
        2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 := by
      have hcnt4 : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) *
            (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤
          C * (X : ℝ) / Real.log (X : ℝ) := by
        have h1 := card_splitPrimesLe_mul_finrank_le (K := M4 ℓ k) X
        have h2 := (hU X hXu ℓ hℓprime hℓ3 hℓZ).1
        have h1R : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) *
              (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤
            ((primeIdealsLe (M4 ℓ k) X).card : ℝ) := by
          exact_mod_cast h1
        exact le_trans h1R h2
      have hdpos : (0 : ℝ) < (Module.finrank ℚ (M4 ℓ k) : ℝ) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 2) hd4
      have hepos : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 2 := by positivity
      calc ((splitPrimesLe (M4 ℓ k) X).card : ℝ)
          ≤ (C * (X : ℝ) / Real.log (X : ℝ)) / (Module.finrank ℚ (M4 ℓ k) : ℝ) :=
            (le_div_iff₀ hdpos).mpr hcnt4
        _ ≤ (C * (X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2 / 2) := by
            rw [div_le_div_iff₀ hdpos hepos]
            exact mul_le_mul_of_nonneg_left hd4 hA_nonneg
        _ = 2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 := by
            rw [div_div_eq_mul_div]
            ring
    have hsplitk : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) ≤
        2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 := by
      have hcntk : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) *
            (Module.finrank ℚ (Mk ℓ k) : ℝ) ≤
          C * (X : ℝ) / Real.log (X : ℝ) := by
        have h1 := card_splitPrimesLe_mul_finrank_le (K := Mk ℓ k) X
        have h2 := (hU X hXu ℓ hℓprime hℓ3 hℓZ).2
        have h1R : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) *
              (Module.finrank ℚ (Mk ℓ k) : ℝ) ≤
            ((primeIdealsLe (Mk ℓ k) X).card : ℝ) := by
          exact_mod_cast h1
        exact le_trans h1R h2
      have hdpos : (0 : ℝ) < (Module.finrank ℚ (Mk ℓ k) : ℝ) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 2) hdK
      have hepos : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 2 := by positivity
      calc ((splitPrimesLe (Mk ℓ k) X).card : ℝ)
          ≤ (C * (X : ℝ) / Real.log (X : ℝ)) / (Module.finrank ℚ (Mk ℓ k) : ℝ) :=
            (le_div_iff₀ hdpos).mpr hcntk
        _ ≤ (C * (X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2 / 2) := by
            rw [div_le_div_iff₀ hdpos hepos]
            exact mul_le_mul_of_nonneg_left hdK hA_nonneg
        _ = 2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 := by
            rw [div_div_eq_mul_div]
            ring
    have e1 : ((bad4SetFour k X ℓ).card : ℝ) ≤
        2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 + ((E4 ℓ k).card : ℝ) := by
      have h1R : ((bad4SetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (M4 ℓ k) X).card : ℝ) + ((E4 ℓ k).card : ℝ) := by
        exact_mod_cast card_bad4SetFour_le hℓprime hk X
      linarith [hsplit4, h1R]
    have e2 : ((badkSetFour k X ℓ).card : ℝ) ≤
        2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 + ((Ek ℓ k).card : ℝ) := by
      have h1R : ((badkSetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (Mk ℓ k) X).card : ℝ) + ((Ek ℓ k).card : ℝ) := by
        exact_mod_cast card_badkSetFour_le hℓprime hk X
      linarith [hsplitk, h1R]
    have e3 : ((E4 ℓ k).card : ℝ) + ((Ek ℓ k).card : ℝ) ≤
        CE * (1 + Real.log (ℓ : ℝ)) := by
      exact_mod_cast hExc ℓ hℓprime hℓ3
    rw [badFour]
    push_cast
    have h4A : (2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2) +
          (2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2) =
        (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) := by ring
    linarith [e1, e2, e3, h4A]
  have hsum1 : (∑ ℓ ∈ S, (badFour k X ℓ : ℝ)) ≤
      (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) +
        ∑ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hper
  have hinv : (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤ 1 / (y₀ : ℝ) := by
    rw [hSdef]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ℓ _ _ => by positivity)) ?_
    exact sum_inv_sq_le hy₀1
  have hfirst : (4 * (C * (X : ℝ) / Real.log (X : ℝ))) *
        (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤
      (ε / 2) * (Nat.primeCounting X : ℝ) := by
    have hle : (4 * (C * (X : ℝ) / Real.log (X : ℝ))) *
          (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤
        (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (y₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    refine le_trans hle ?_
    calc (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (y₀ : ℝ))
        = 4 * (C / (y₀ : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ 4 * (C / (y₀ : ℝ)) * (2 * (Nat.primeCounting X : ℝ)) :=
          mul_le_mul_of_nonneg_left hXlog_le (by positivity)
      _ = 8 * (C / (y₀ : ℝ)) * (Nat.primeCounting X : ℝ) := by ring
      _ ≤ 8 * (ε / 16) * (Nat.primeCounting X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCε (by norm_num)) hπnn
      _ = (ε / 2) * (Nat.primeCounting X : ℝ) := by ring
  have hScard : (S.card : ℝ) ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have hsub : S ⊆ Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1) := by
      intro ℓ hℓ
      rw [hSdef, Finset.mem_filter] at hℓ
      obtain ⟨-, -, hℓZ⟩ := hℓ
      rw [Finset.mem_range]
      have hle : ℓ ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ := by
        have h1 : (ℓ : ℝ) ≤ (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℝ) :=
          le_trans hℓZ (Nat.le_ceil _)
        exact_mod_cast h1
      omega
    have hcard1 : S.card ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := by
      calc S.card ≤ (Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1)).card :=
            Finset.card_le_card hsub
        _ = ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := Finset.card_range _
    have hceil : ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℕ) : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 1 := by
      have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) from
        mul_nonneg (Real.sqrt_nonneg _) hlogX.le)
      linarith [h.le]
    have hcard1R : (S.card : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 2 := by
      have h1 : (S.card : ℝ) ≤
          ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard1
      push_cast at h1
      linarith [h1, hceil]
    linarith [hcard1R, hsqrtlog2]
  have hexcsum_le : (∑ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ))) ≤
      (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
        (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)))) := by
    have hterm : ∀ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ)) ≤
        CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) := by
      intro ℓ hℓ
      rw [hSdef, Finset.mem_filter] at hℓ
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.2.1.pos
      exact mul_le_mul_of_nonneg_left (by
        have hle := Real.log_le_log hℓpos hℓ.2.2
        linarith) hCE
    calc (∑ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ)))
        ≤ S.card • (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)))) :=
          Finset.sum_le_card_nsmul S _ _ hterm
      _ = (S.card : ℝ) *
            (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)))) := by
          rw [nsmul_eq_mul]
      _ ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
            (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)))) :=
          mul_le_mul_of_nonneg_right hScard (by
            have h1 : (0 : ℝ) ≤
                1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
              have h2 : (0 : ℝ) ≤
                  Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
                Real.log_nonneg (by linarith [hsqrtlog2])
              linarith
            exact mul_nonneg hCE h1)
  have hexc_final : (∑ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ))) ≤
      (ε / 2) * (Nat.primeCounting X : ℝ) := by
    refine le_trans hexcsum_le ?_
    by_cases hCE0 : CE = 0
    · rw [hCE0]
      simp only [zero_mul, mul_zero]
      exact mul_nonneg (by linarith [hε.le]) hπnn
    · have hCEpos : (0 : ℝ) < CE := lt_of_le_of_ne hCE (Ne.symm hCE0)
      have hlogcube' := hlogcube
      rw [if_neg hCE0] at hlogcube'
      have h1L : 1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) ≤
          3 * Real.log (X : ℝ) :=
        one_add_log_sqrt_mul_log_le (by omega)
      have hsnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
      have hkey : (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
            (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ))))
          ≤ 6 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) := by
        calc (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
              (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ))))
            ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
                (CE * (3 * Real.log (X : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1L hCE) (by positivity)
          _ = 6 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) := by ring
      refine le_trans hkey ?_
      have hs2 : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) :=
        Real.sq_sqrt (by exact_mod_cast Nat.zero_le X)
      have hstep : (6 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ)) ≤
          (ε / 2) * ((X : ℝ) / (2 * Real.log (X : ℝ))) := by
        have heq2 : (ε / 2) * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
            ((ε / 2) * (X : ℝ)) / (2 * Real.log (X : ℝ)) := by ring
        rw [heq2, le_div_iff₀ (by linarith [hlogX] : (0 : ℝ) < 2 * Real.log (X : ℝ))]
        have h12 : 6 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) *
              (2 * Real.log (X : ℝ)) =
            12 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by ring
        rw [h12]
        calc 12 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ)
            ≤ 12 * CE * ((ε / (24 * CE)) * Real.sqrt (X : ℝ)) *
                Real.sqrt (X : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogcube'
                  (mul_nonneg (by norm_num) hCE)) hsnn
          _ = (ε / 2) * (X : ℝ) := by
              have heq3 : 12 * CE * ((ε / (24 * CE)) * Real.sqrt (X : ℝ)) *
                    Real.sqrt (X : ℝ) =
                  (ε / 2) * (Real.sqrt (X : ℝ)) ^ 2 := by
                field_simp
                ring
              rw [heq3, hs2]
      exact le_trans hstep (mul_le_mul_of_nonneg_left hπX (by linarith [hε.le]))
  calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
      ≤ (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) +
          ∑ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ)) := hsum1
    _ ≤ (ε / 2) * (Nat.primeCounting X : ℝ) +
          (ε / 2) * (Nat.primeCounting X : ℝ) := add_le_add hfirst hexc_final
    _ = ε * (Nat.primeCounting X : ℝ) := by ring

end ProofGen.Erdos479
