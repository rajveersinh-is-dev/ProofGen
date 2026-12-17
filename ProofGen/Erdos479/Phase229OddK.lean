module

public import ProofGen.Erdos479.Phase227FourCubic
public import ProofGen.Erdos479.Phase128SplitChar
public import ProofGen.Erdos479.Phase187SquarefreeCriterion
public import ProofGen.Erdos479.Phase22SignedEquid
public import ProofGen.Erdos479.WeakenedReductions

/-!
# Erdős Problem 479: Phase 229 — The Odd-`k` (Base-2) Track

Task (Phase229OddK, Kummer round 11): build the base-2 analogue of the
base-4 (`M4`) Kummer brick for odd `k`, where every `n ∈ A k` is odd and
the criterion is base 2 (`odd_of_mem_A_of_odd`, `LocalObstructions.lean:30`;
`odd_k_solutionSet_infinite_iff`, `WeakenedReductions.lean:301`).

## Inventory: base-2 vs base-4 in the tree (before this phase)

Base-2 (parity-free / `k ≠ 1` only):

* `odd_of_mem_A_of_odd` (`LocalObstructions.lean:30`): odd `k ⇒ n ∈ A k ⇒ Odd n`.
* `odd_k_solutionSet_infinite_iff` (`WeakenedReductions.lean:301`) and
  `odd_k_NAPUnbounded_iff_infinite` (`Phase7MonomialAndAlignment.lean:232`).
* Squarefree criterion, all bases/parities (`Phase187SquarefreeCriterion.lean:46`,
  two-prime form `:106`); its even specialization `two_mul_odd_two_prime_dvd_iff`
  (`:138`) is the base-4 form `4^q ≡ k (mod p)`.
* `ReciprocalTwoPrimeSupply` (`Phase15OddSupply.lean:190`) and
  `reciprocalTwoPrimeSupply_implies_solutionSet_infinite` (`:289`, needs `k ≠ 1`).
* Signed chain base 2: `omegaTwo`/`mainTwo`/`nuSumTwo`
  (`Phase16HDBridgeTwo.lean:181,206,214`), `SignedEquidHypTwo`
  (`Phase22SignedEquid.lean:101`), `solutionSet_infinite_of_tendsto_nuSumTwo`
  (`:94`, needs only `k ≠ 1`).

Base-4 (needs `Even k` or the `4`-radicand):

* `solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_signedEquidFour`
  (`Phase22SignedEquid.lean:53`): the anchor `2pq ∈ A k` needs `Even k`.
* `M4 ℓ k = ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})` split characterisation
  (`splitCompletely_M4_iff_twoMul`, `Phase128SplitChar.lean:101`):
  `2ℓ ∣ p−1 ∧ 4^{(p−1)/(2ℓ)} = 1`; degree `ℓ(ℓ−1)`
  (`finrank_M4_eq_mul_sub_one227`, `Phase227FourCubic.lean:111`).
* Sector/δ machinery (`SectorSplitHypFour`, Phase 74/75) and the
  `fourMuLChiSq226` statistic (Phases 226/227) are base-4 only.

Missing before this phase: a base-2 Kummer field `ℚ(ζ_ℓ, 2^{1/ℓ})` with
its degree and split characterisation.  That is §§1–3 below.  §4 adds the
odd-`k` anchor (reciprocal pairs, all `k`) and thin wrappers recording the
base-2 inventory in Lean.  No infinitude is claimed; `SignedEquidHypTwo`,
`ReciprocalTwoPrimeSupply` and the `omegaTwo ≥ 1` eventual input remain
open/named exactly as in Phases 15–22.

## What is proved

* **§1 (exception check).** `2` is not an `ℓ`-th power in `ℚ` for an odd
  prime `ℓ` (`exists_pow_two_rat_iff229`, via `padicValRat` at `2`:
  `v₂(2) = 1` is not divisible by `ℓ`), hence not in any `ℚ(ζ_N)` with
  `ℓ ∣ N` by G6 descent (`not_exists_pow_two_fcyc229`).  There is no
  exceptional odd prime `ℓ`: the would-be exception `2 = a^ℓ` in
  `ℚ(ζ_ℓ)` does not occur.
* **§2 (Tier A finrank).** With `M2 ℓ := ℚ(ζ_ℓ, 2^{1/ℓ})` realised inside
  the common ambient `KMN ℓ ℓ 2` as `Fcyc⟮(2^{1/(2ℓ)})²⟯`
  (`M2field229`), `[M2 ℓ : ℚ] = ℓ(ℓ−1)` for every prime `ℓ ≥ 3`
  (`finrank_M2_eq229`), mirroring Phase 227 with `α^ℓ = 2` in `Fcyc` and
  primitive `ℓ`-th root `ζ_{2ℓ}²`.
* **§2 (comparison with base 4).** In the same ambient,
  `M2field229 ℓ = Falpha ℓ ℓ 2` (`M2field_eq_falpha229`): the generators
  `4^{1/(2ℓ)}` and `(2^{1/(2ℓ)})²` differ by a `2ℓ`-th root of unity in
  `Fcyc`.  So the base-4 field (common-ambient incarnation) is not a
  proper subfield of the base-2 field: `[M2 : M4] = 1`, not `≤ 2` with
  inequality possibly strict.  Both degrees are `ℓ(ℓ−1)`, matching
  Phase 227's `M4 ℓ k` degree.
* **§3 (Tier A split characterisation).** Outside the explicit finite
  exception finset `E2exc229 ℓ` (prime divisors of
  `2ℓ · |Norm conductor| · |discr M2 ℓ|`), a prime `p` splits completely
  in `M2 ℓ` iff `ℓ ∣ p−1 ∧ 2^{(p−1)/ℓ} = 1` in `ZMod p`
  (`splitCompletely_M2_iff229`), proved directly by Lemma R at the
  `β²`-step (no transport across field equivalences).  The base-2
  condition is purely arithmetically equivalent to the base-4 condition
  `2ℓ ∣ p−1 ∧ 4^{(p−1)/(2ℓ)} = 1` for odd `p`
  (`splitCond_two_iff_splitCond_four229`).  Honest gap: unlike Phase 97's
  `E4' ⊆ {2, ℓ}`, `E2exc229` is not reduced to `{2, ℓ}` here (the
  conductor/discriminant are not computed explicitly for `M2`).
* **§4 (odd-`k` anchor).** `pq ∈ A k` for every `k` from a base-2
  reciprocal pair `p ∣ 2^q − k`, `q ∣ 2^p − k` (`mem_A_mul_of_reciprocal229`,
  via Phase 187), and its supply corollary; plus odd-`k` wrappers of the
  Phase 22 base-2 signed chain.
* **§5 (Tier B density).** `M2 ℓ` is Galois over `ℚ`
  (`isGalois_M2_229`, via the common-ambient `Falpha`), PIT holds
  unconditionally at fixed `ℓ` (`primeIdealTheoremHyp_M2_229`), and the
  split density is `1/(ℓ(ℓ−1))` (`tendsto_splitM2_mul_log_div229`,
  Phase 45 isolation + PNT; qualitative, no uniformity in `ℓ`).

Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-! ## 1. `2` is not an `ℓ`-th power in `ℚ(ζ_N)` for odd prime `ℓ` -/

/-- `v₂(2) = 1` in `ℚ`, via `padicValRat` as a factorisation difference. -/
theorem padicValRat_two229 : padicValRat 2 (2 : ℚ) = 1 := by
  rw [padicValRat_eq_factorization_sub Nat.prime_two]
  norm_num [Nat.Prime.factorization_self Nat.prime_two]

/-- `2^e` is an `ℓ`-th power in `ℚ` (odd prime `ℓ`) iff `ℓ ∣ e`.
Base-2 analogue of Phase 67's `exists_pow_four_pow_iff`. -/
theorem exists_pow_two_rat_iff229 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓodd : ℓ ≠ 2) {e : ℕ} :
    (∃ x : ℚ, x ^ ℓ = (2 : ℚ) ^ e) ↔ ℓ ∣ e := by
  constructor
  · rintro ⟨x, hx⟩
    have h2 := (exists_pow_rat_iff_forall_dvd hℓ hℓodd
      (show (2 : ℚ) ^ e ≠ 0 by positivity)).mp ⟨x, hx⟩ 2 Nat.prime_two
    rw [padicValRat.pow, padicValRat_two229, mul_one] at h2
    exact Int.natCast_dvd_natCast.mp (by simpa using h2)
  · intro hle
    obtain ⟨f, hf⟩ := hle
    refine ⟨(2 : ℚ) ^ f, ?_⟩
    rw [hf, ← pow_mul, mul_comm f ℓ]

/-- `2` is not an `ℓ`-th power in `ℚ` for an odd prime `ℓ ≥ 3`:
the `v₂` obstruction `ℓ ∤ 1`. -/
theorem not_exists_pow_two_rat229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    ¬ ∃ x : ℚ, x ^ ℓ = (2 : ℚ) := by
  intro h
  have hdvd : ℓ ∣ 1 := (exists_pow_two_rat_iff229 hℓ (by omega)).mp
    (by simpa using h)
  have hle := Nat.le_of_dvd one_pos hdvd
  have h2 := hℓ.two_le
  omega

/-- `2` is not an `ℓ`-th power in `Fcyc m n k = ℚ(ζ_{2·lcm(m,n)})` when
`ℓ ∣ 2·lcm(m,n)`: G6 descent (`exists_pow_eq_of_cyclotomic`, Phase 62)
plus the rational obstruction.  This discharges the exception feared in
the task: `2 = a^ℓ` in `ℚ(ζ_ℓ)` never happens for odd prime `ℓ`. -/
theorem not_exists_pow_two_fcyc229 {ℓ m n : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ) (hdvd : ℓ ∣ 2 * Nat.lcm m n) :
    ¬ ∃ x : Fcyc m n k, x ^ ℓ = (2 : Fcyc m n k) := by
  haveI : IsCyclotomicExtension {2 * Nat.lcm m n} ℚ (Fcyc m n k) :=
    isCyclotomicExtension_fcyc hm hn k
  have hlcm : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  rintro ⟨x, hx⟩
  have hx' : ∃ x : Fcyc m n k, x ^ ℓ = algebraMap ℚ (Fcyc m n k) (2 : ℚ) :=
    ⟨x, by rw [hx]; simp⟩
  obtain ⟨y, hy⟩ := exists_pow_eq_of_cyclotomic (N := 2 * Nat.lcm m n) hℓ (by omega)
    hdvd (by omega) (by norm_num) hx'
  exact not_exists_pow_two_rat229 hℓ h3 ⟨y, hy⟩

/-- Specialisation to `Fcyc ℓ ℓ 2 = ℚ(ζ_{2ℓ})`, the cyclotomic base of `M2 ℓ`. -/
theorem not_exists_pow_two_fcyc_self229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    ¬ ∃ x : Fcyc ℓ ℓ (2 : ℤ), x ^ ℓ = (2 : Fcyc ℓ ℓ (2 : ℤ)) :=
  not_exists_pow_two_fcyc229 hℓ h3 hℓ.pos.ne' hℓ.pos.ne' 2
    (by rw [Nat.lcm_self]; exact dvd_mul_left ℓ 2)

/-! ## 2. The field `M2 ℓ = ℚ(ζ_ℓ, 2^{1/ℓ})` in the ambient `KMN ℓ ℓ 2` -/

/-- `δ = (2^{1/(2ℓ)})² = 2^{1/ℓ}` in `KMN ℓ ℓ 2` (the `β`-generator at `k = 2`). -/
noncomputable def deltaK229 (ℓ : ℕ) : KMN ℓ ℓ (2 : ℤ) :=
  (betaK ℓ ℓ (2 : ℤ)) ^ 2

/-- `M2 ℓ` as an intermediate field over `Fcyc ℓ ℓ 2 = ℚ(ζ_{2ℓ})`:
`Fcyc⟮δ⟯` with `δ^ℓ = 2`.  For odd `ℓ`, `ℚ(ζ_{2ℓ}) = ℚ(ζ_ℓ)`, so this is
`ℚ(ζ_ℓ, 2^{1/ℓ})`. -/
noncomputable def M2field229 (ℓ : ℕ) :
    IntermediateField (Fcyc ℓ ℓ (2 : ℤ)) (KMN ℓ ℓ (2 : ℤ)) :=
  IntermediateField.adjoin (Fcyc ℓ ℓ (2 : ℤ)) {deltaK229 ℓ}

/-- The base-2 Kummer field `M2 ℓ = ℚ(ζ_ℓ, 2^{1/ℓ})` as a type. -/
noncomputable abbrev M2 (ℓ : ℕ) : Type :=
  M2field229 ℓ

/-- Number-field instance for `M2 ℓ` (subfield of the finite `KMN ℓ ℓ 2`). -/
instance numberField_M2_229 (ℓ : ℕ) : NumberField (M2 ℓ) := by
  haveI hfin : FiniteDimensional ℚ (KMN ℓ ℓ (2 : ℤ)) :=
    finiteDimensional_KMN_all ℓ ℓ (2 : ℤ)
  haveI : FiniteDimensional ℚ (M2 ℓ) :=
    FiniteDimensional.of_injective
      (((M2field229 ℓ).val).restrictScalars ℚ).toLinearMap (by
        intro a b hab
        exact Subtype.ext hab)
  exact NumberField.of_module_finite ℚ _

/-- `δ^ℓ = 2` in `KMN ℓ ℓ 2`, over `Fcyc`. -/
theorem deltaK_pow229 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (deltaK229 ℓ) ^ ℓ =
      algebraMap (Fcyc ℓ ℓ (2 : ℤ)) (KMN ℓ ℓ (2 : ℤ)) (2 : Fcyc ℓ ℓ (2 : ℤ)) := by
  show ((betaK ℓ ℓ (2 : ℤ)) ^ 2) ^ ℓ = _
  rw [← pow_mul]
  have h := betaK_pow (m := ℓ) (n := ℓ) hℓ (show (2 : ℤ) ≠ 0 by norm_num)
  rw [show (2 * ℓ) = 2 * ℓ from rfl] at h
  rw [h]
  simp only [map_ofNat]
  exact @Int.cast_ofNat (KMN ℓ ℓ (2 : ℤ)) _ 2 _

/-- `δ^ℓ = 2` in `KMN ℓ ℓ 2` (plain form). -/
theorem deltaK_pow_eq_two229 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (deltaK229 ℓ) ^ ℓ = (2 : KMN ℓ ℓ (2 : ℤ)) := by
  rw [deltaK_pow229 hℓ]
  simp only [map_ofNat]

/-- `δ` is integral over `ℤ` in `KMN ℓ ℓ 2`. -/
theorem isIntegral_deltaK_int229 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    IsIntegral ℤ (deltaK229 ℓ) :=
  (isIntegral_betaK_int hℓ (show (2 : ℤ) ≠ 0 by norm_num)).pow 2

/-- `δ` as an element of `M2 ℓ`. -/
noncomputable def deltaM2 (ℓ : ℕ) : M2 ℓ :=
  ⟨deltaK229 ℓ, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

/-- Power law in `M2 ℓ`: `δ^ℓ = 2` over `Fcyc`. -/
theorem deltaM2_pow229 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (deltaM2 ℓ) ^ ℓ =
      algebraMap (Fcyc ℓ ℓ (2 : ℤ)) (M2 ℓ) (2 : Fcyc ℓ ℓ (2 : ℤ)) := by
  apply Subtype.ext
  show (deltaK229 ℓ) ^ ℓ =
    ((algebraMap (Fcyc ℓ ℓ (2 : ℤ)) (M2 ℓ) (2 : Fcyc ℓ ℓ (2 : ℤ))) : KMN ℓ ℓ (2 : ℤ))
  rw [deltaK_pow229 hℓ]
  simp [IsScalarTower.algebraMap_apply]

/-- `δ` is integral over `ℤ` in `M2 ℓ`. -/
theorem isIntegral_deltaM2_int229 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    IsIntegral ℤ (deltaM2 ℓ) :=
  isIntegral_subtype_val (isIntegral_deltaK_int229 hℓ)

/-- `δ` as an element of `𝓞 (M2 ℓ)`. -/
noncomputable def deltaO229 (ℓ : ℕ) (hℓ : ℓ ≠ 0) : 𝓞 (M2 ℓ) :=
  ⟨deltaM2 ℓ, isIntegral_deltaM2_int229 hℓ⟩

/-- Power law (δ-step in `𝓞 (M2 ℓ)`): `δ^ℓ = 2`. -/
theorem deltaO_pow229 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (deltaO229 ℓ hℓ) ^ ℓ =
      algebraMap (𝓞 (Fcyc ℓ ℓ (2 : ℤ))) (𝓞 (M2 ℓ)) (2 : 𝓞 (Fcyc ℓ ℓ (2 : ℤ))) := by
  apply Subtype.ext
  apply Subtype.ext
  show (deltaK229 ℓ) ^ ℓ = _
  rw [deltaK_pow229 hℓ]
  simp only [NumberField.RingOfIntegers.coe_eq_algebraMap,
    IntermediateField.coe_algebraMap_apply, map_ofNat]
  rfl

/-- **Generation (δ-step):** `M2 ℓ = Fcyc⟮δ⟯` in `M2 ℓ`. -/
theorem adjoin_deltaM2_eq_top229 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    IntermediateField.adjoin (Fcyc ℓ ℓ (2 : ℤ)) {deltaM2 ℓ} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hδK_alg : IsAlgebraic (Fcyc ℓ ℓ (2 : ℤ)) (deltaK229 ℓ) := by
    have h1 : IsIntegral ℚ (deltaK229 ℓ) :=
      (isIntegral_deltaK_int229 hℓ).tower_top
    have h2 : IsIntegral (Fcyc ℓ ℓ (2 : ℤ)) (deltaK229 ℓ) := h1.tower_top
    exact h2.isAlgebraic
  have hy : (y : KMN ℓ ℓ (2 : ℤ)) ∈ Algebra.adjoin (Fcyc ℓ ℓ (2 : ℤ)) {deltaK229 ℓ} := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hδK_alg)]
    exact (IntermediateField.mem_toSubalgebra _ _).mpr y.2
  have key : ∀ z ∈ Algebra.adjoin (Fcyc ℓ ℓ (2 : ℤ)) {deltaK229 ℓ},
      ∃ w ∈ Algebra.adjoin (Fcyc ℓ ℓ (2 : ℤ)) {deltaM2 ℓ}, (w : KMN ℓ ℓ (2 : ℤ)) = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      exact ⟨deltaM2 ℓ, Algebra.subset_adjoin (Set.mem_singleton _), by
        cases hz
        rfl⟩
    | algebraMap r =>
      exact ⟨algebraMap (Fcyc ℓ ℓ (2 : ℤ)) (M2 ℓ) r,
        Subalgebra.algebraMap_mem _ r, by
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
  have hδM2_alg : IsAlgebraic (Fcyc ℓ ℓ (2 : ℤ)) (deltaM2 ℓ) := by
    have h1 : IsIntegral ℚ (deltaM2 ℓ) := (isIntegral_deltaM2_int229 hℓ).tower_top
    have h2 : IsIntegral (Fcyc ℓ ℓ (2 : ℤ)) (deltaM2 ℓ) := h1.tower_top
    exact h2.isAlgebraic
  rw [← IntermediateField.mem_toSubalgebra]
  show w ∈ (IntermediateField.adjoin (Fcyc ℓ ℓ (2 : ℤ)) {deltaM2 ℓ}).toSubalgebra
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact hδM2_alg)]
  exact hw

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Step degree `[M2 ℓ : Fcyc] = ℓ` (Phase 229, Tier A).**
Via `finrank_adjoin_prime_pow_order` (Phase 65, Lemma D1) at the prime
`ℓ`, primitive root `ζ_{2ℓ}² ∈ Fcyc`, `δ^ℓ = 2`, and
`not_exists_pow_two_fcyc_self229` (`2` is not an `ℓ`-th power in `Fcyc`). -/
theorem finrank_M2_over_fcyc229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    Module.finrank (Fcyc ℓ ℓ (2 : ℤ)) (M2 ℓ) = ℓ := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : NumberField (Fcyc ℓ ℓ (2 : ℤ)) := numberField_fcyc hℓ0 hℓ0 (2 : ℤ)
  set zF : Fcyc ℓ ℓ (2 : ℤ) :=
    ⟨zetaK ℓ ℓ (2 : ℤ), IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ with hzF
  have hzprim : IsPrimitiveRoot zF (2 * Nat.lcm ℓ ℓ) :=
    isPrimitiveRoot_subtype (zetaK_prim hℓ0 hℓ0 (2 : ℤ))
  have hη : IsPrimitiveRoot (zF ^ 2) ℓ :=
    hzprim.pow (by rw [Nat.lcm_self]; omega) (by rw [Nat.lcm_self])
  have hδint : IsIntegral (Fcyc ℓ ℓ (2 : ℤ)) (deltaK229 ℓ) :=
    (isIntegral_deltaK_int229 hℓ0).tower_top
  show Module.finrank (Fcyc ℓ ℓ (2 : ℤ))
      (IntermediateField.adjoin (Fcyc ℓ ℓ (2 : ℤ)) {deltaK229 ℓ}) = ℓ
  rw [finrank_adjoin_prime_pow_order hℓ (by norm_num : (2 : Fcyc ℓ ℓ (2 : ℤ)) ≠ 0)
    (zF ^ 2) hη hδint (deltaK_pow229 hℓ0),
    ite_eq_right (not_exists_pow_two_fcyc_self229 hℓ h3)]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Exact degree `[M2 ℓ : ℚ] = ℓ(ℓ−1)` (Phase 229, Tier A).**
Base-2 analogue of Phase 227's `finrank_M4_eq_mul_sub_one227`:
`[Fcyc : ℚ] = φ(2ℓ) = ℓ−1` and `[M2 ℓ : Fcyc] = ℓ` by
`finrank_M2_over_fcyc229` (`δ^ℓ = 2`, `2` not an `ℓ`-th power in `Fcyc`). -/
theorem finrank_M2_eq229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    Module.finrank ℚ (M2 ℓ) = ℓ * (ℓ - 1) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have hfcyc : Module.finrank ℚ (Fcyc ℓ ℓ (2 : ℤ)) = ℓ - 1 := by
    rw [finrank_fcyc hℓ0 hℓ0 (2 : ℤ), Nat.lcm_self]
    exact totient_two_mul_eq_sub_one hℓ h3
  have htower : Module.finrank ℚ (M2 ℓ) =
      Module.finrank ℚ (Fcyc ℓ ℓ (2 : ℤ)) *
        Module.finrank (Fcyc ℓ ℓ (2 : ℤ)) (M2 ℓ) :=
    (Module.finrank_mul_finrank ℚ (Fcyc ℓ ℓ (2 : ℤ)) (M2 ℓ)).symm
  rw [htower, hfcyc, finrank_M2_over_fcyc229 hℓ h3, mul_comm]

/-! ## 2b. Comparison with base 4 in the common ambient: `M2 = Falpha ℓ ℓ 2` -/

/-- **Base-2 field equals the common-ambient base-4 field (Phase 229).**
In `KMN ℓ ℓ 2`, `α = 4^{1/(2ℓ)}` and `δ = (2^{1/(2ℓ)})² = 2^{1/ℓ}` differ
by a `2ℓ`-th root of unity: `(α/δ)^{2ℓ} = 4/4 = 1`, and `Fcyc` contains
every `2ℓ`-th root.  Hence `α ∈ Fcyc⟮δ⟯` and `δ ∈ Fcyc⟮α⟯`, i.e.
`M2field229 ℓ = Falpha ℓ ℓ 2` as intermediate fields over `Fcyc`.
In particular `[M2 : M4] = 1` for the common-ambient incarnations:
the base-4 field is not a proper subfield of the base-2 field. -/
theorem M2field_eq_falpha229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    M2field229 ℓ = Falpha ℓ ℓ (2 : ℤ) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  set α : KMN ℓ ℓ (2 : ℤ) := alphaK ℓ ℓ (2 : ℤ) with hαdef
  set δ : KMN ℓ ℓ (2 : ℤ) := deltaK229 ℓ with hδdef
  have hαpow : α ^ (2 * ℓ) = (4 : KMN ℓ ℓ (2 : ℤ)) := alphaK_pow hℓ0 (2 : ℤ)
  have hδpow : δ ^ ℓ = (2 : KMN ℓ ℓ (2 : ℤ)) := deltaK_pow_eq_two229 hℓ0
  have hδ2ℓ : δ ^ (2 * ℓ) = (4 : KMN ℓ ℓ (2 : ℤ)) := by
    have h1 : δ ^ (2 * ℓ) = (δ ^ ℓ) ^ 2 := by
      rw [show 2 * ℓ = ℓ * 2 from mul_comm 2 ℓ, pow_mul]
    rw [h1, hδpow]
    norm_num
  have hδne : δ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hℓ0] at hδpow
    exact absurd hδpow.symm (by norm_num)
  have hαne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : 2 * ℓ ≠ 0)] at hαpow
    exact absurd hαpow.symm (by norm_num)
  have hrpow : (α / δ) ^ (2 * ℓ) = 1 := by
    rw [div_pow, hαpow, hδ2ℓ]
    exact div_self (by norm_num)
  have hzprimK : IsPrimitiveRoot (zetaK ℓ ℓ (2 : ℤ)) (2 * ℓ) := by
    have h := zetaK_prim hℓ0 hℓ0 (2 : ℤ)
    rwa [Nat.lcm_self] at h
  haveI : NeZero ((2 * ℓ : ℕ)) := ⟨Nat.mul_ne_zero (by norm_num) hℓ0⟩
  obtain ⟨j, -, hj⟩ := hzprimK.eq_pow_of_pow_eq_one hrpow
  -- Elements of `Fcyc` lie in both `M2field229 ℓ` and `Falpha ℓ ℓ 2`.
  have hmemF : ∀ w : KMN ℓ ℓ (2 : ℤ), w ∈ Fcyc ℓ ℓ (2 : ℤ) →
      w ∈ M2field229 ℓ ∧ w ∈ Falpha ℓ ℓ (2 : ℤ) := by
    intro w hw
    constructor
    · have h := (M2field229 ℓ).algebraMap_mem (⟨w, hw⟩ : Fcyc ℓ ℓ (2 : ℤ))
      simpa using h
    · have h := (Falpha ℓ ℓ (2 : ℤ)).algebraMap_mem (⟨w, hw⟩ : Fcyc ℓ ℓ (2 : ℤ))
      simpa using h
  have hzpow_memF : (zetaK ℓ ℓ (2 : ℤ)) ^ j ∈ Fcyc ℓ ℓ (2 : ℤ) :=
    (Fcyc ℓ ℓ (2 : ℤ)).pow_mem
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) j
  have hαeq : α = δ * (zetaK ℓ ℓ (2 : ℤ)) ^ j := by
    rw [hj, mul_div_cancel₀ _ hδne]
  have hδeq : δ = α * ((zetaK ℓ ℓ (2 : ℤ)) ^ j)⁻¹ := by
    rw [hj, inv_div, mul_div_cancel₀ _ hαne]
  have hδmemM2 : δ ∈ M2field229 ℓ :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hαmemFalpha : α ∈ Falpha ℓ ℓ (2 : ℤ) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hαmemM2 : α ∈ M2field229 ℓ := by
    rw [hαeq]
    exact mul_mem hδmemM2 (hmemF _ hzpow_memF).1
  have hδmemFalpha : δ ∈ Falpha ℓ ℓ (2 : ℤ) := by
    rw [hδeq]
    exact mul_mem hαmemFalpha (inv_mem (hmemF _ hzpow_memF).2)
  apply le_antisymm
  · show IntermediateField.adjoin (Fcyc ℓ ℓ (2 : ℤ)) {deltaK229 ℓ} ≤
      Falpha ℓ ℓ (2 : ℤ)
    rw [IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr hδmemFalpha
  · show IntermediateField.adjoin (Fcyc ℓ ℓ (2 : ℤ)) {alphaK ℓ ℓ (2 : ℤ)} ≤
      M2field229 ℓ
    rw [IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr hαmemM2

/-- Degree of the common-ambient base-4 field: `[Falpha ℓ ℓ 2 : ℚ] = ℓ(ℓ−1)`,
by equality with `M2 ℓ`. -/
theorem finrank_falpha_common229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    Module.finrank ℚ (Falpha ℓ ℓ (2 : ℤ)) = ℓ * (ℓ - 1) := by
  rw [← M2field_eq_falpha229 hℓ h3]
  exact finrank_M2_eq229 hℓ h3

/-- Step degree of the common-ambient base-4 field over `Fcyc` is `ℓ`,
by equality with `M2 ℓ`.  Together with `finrank_M2_over_fcyc229` this
says the relative degree `[M2 : M4]` in the common ambient is `1`. -/
theorem finrank_falpha_common_over_fcyc229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    Module.finrank (Fcyc ℓ ℓ (2 : ℤ)) (Falpha ℓ ℓ (2 : ℤ)) = ℓ := by
  rw [← M2field_eq_falpha229 hℓ h3]
  exact finrank_M2_over_fcyc229 hℓ h3

/-- Degree comparison with Phase 227's base-4 field: `M4 ℓ 2` and `M2 ℓ`
have the same degree `ℓ(ℓ−1)` over `ℚ` (different ambient incarnations;
the literal field equality is `M2field_eq_falpha229` in the common
ambient `KMN ℓ ℓ 2`). -/
theorem finrank_M4_two_eq_M2_229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    Module.finrank ℚ (M4 ℓ (2 : ℤ)) = Module.finrank ℚ (M2 ℓ) := by
  rw [finrank_M4_eq_mul_sub_one227 hℓ h3 (show (2 : ℤ) ≠ 0 by norm_num),
    finrank_M2_eq229 hℓ h3]

/-! ## 3. Split characterisation for `M2 ℓ` (direct Lemma R at the δ-step) -/

/-- Conductor denominator for the δ-step over `Fcyc` (Phase 57 bound
applied to the integral generator `deltaO229`). -/
noncomputable def conductorM2 (ℓ : ℕ) : 𝓞 (Fcyc ℓ ℓ (2 : ℤ)) :=
  if h : ℓ ≠ 0 then
    Classical.choose (exists_conductor_bound (F := Fcyc ℓ ℓ (2 : ℤ)) (E := M2 ℓ)
      (x := deltaO229 ℓ h) (adjoin_deltaM2_eq_top229 h))
  else 0

/-- Specification of `conductorM2`, mirroring `conductorM4_spec`. -/
theorem conductorM2_spec229 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    conductorM2 ℓ ≠ 0 ∧ ∀ {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))}
      [P.IsPrime] (hP : P.LiesOver (Ideal.span {(p : ℤ)})),
      ¬ p ∣ (Algebra.norm ℤ (conductorM2 ℓ)).natAbs →
      (conductor (𝓞 (Fcyc ℓ ℓ (2 : ℤ))) (deltaO229 ℓ hℓ)).comap
        (algebraMap (𝓞 (Fcyc ℓ ℓ (2 : ℤ))) (𝓞 (M2 ℓ))) ⊔ P = ⊤ := by
  have hex := exists_conductor_bound (F := Fcyc ℓ ℓ (2 : ℤ)) (E := M2 ℓ)
    (x := deltaO229 ℓ hℓ) (adjoin_deltaM2_eq_top229 hℓ)
  rw [conductorM2, dif_pos hℓ]
  exact Classical.choose_spec hex

/-- Exception integer for the `M2` split characterisation:
`2ℓ · |Norm conductor| · |discr M2 ℓ|`. -/
noncomputable def excIntM2_229 (ℓ : ℕ) : ℕ :=
  (2 * ℓ) * (Algebra.norm ℤ (conductorM2 ℓ)).natAbs *
    (NumberField.discr (M2 ℓ)).natAbs

/-- Exceptional primes for the `M2` split characterisation. -/
noncomputable def E2exc229 (ℓ : ℕ) : Finset ℕ :=
  (excIntM2_229 ℓ).primeFactors

/-- The `M2` exception integer is nonzero. -/
theorem excIntM2_ne_zero229 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    excIntM2_229 ℓ ≠ 0 := by
  refine Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) hℓ) ?_) ?_
  · exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (conductorM2_spec229 hℓ).1)
  · exact Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Base-2 split characterisation (Phase 229, Tier A).** Outside
`E2exc229 ℓ`, `M2 ℓ = ℚ(ζ_ℓ, 2^{1/ℓ})` splits completely at the prime
`p` iff `ℓ ∣ p−1 ∧ 2^{(p−1)/ℓ} = 1` in `ZMod p`.  Direct adaptation of
Phase 95's `splitCompletely_Mk_iff` to the δ-step (`N = ℓ`, `a = 2`):
cyclotomic step over `Fcyc` (`2ℓ ∣ p−1`), then Lemma R at exponent `ℓ`.
Base-2 analogue of `splitCompletely_M4_iff_twoMul` (Phase 128), whose
condition is `2ℓ ∣ p−1 ∧ 4^{(p−1)/(2ℓ)} = 1`; the two conditions are
equivalent for odd `p` (`splitCond_two_iff_splitCond_four229`, §4). -/
theorem splitCompletely_M2_iff229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    ∀ p : ℕ, p.Prime → p ∉ E2exc229 ℓ →
      (splitCompletely (M2 ℓ) p ↔
        ℓ ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / ℓ) = 1) := by
  classical
  intro p hp hpE
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  haveI : NumberField (Fcyc ℓ ℓ (2 : ℤ)) := numberField_fcyc hℓ0 hℓ0 (2 : ℤ)
  have hN2 : excIntM2_229 ℓ ≠ 0 := excIntM2_ne_zero229 hℓ0
  have hmem_of_dvd : p ∣ excIntM2_229 ℓ → p ∈ E2exc229 ℓ := by
    intro ha
    rw [E2exc229, Nat.mem_primeFactors]
    exact ⟨hp, ha, hN2⟩
  have hp2l : ¬ p ∣ 2 * ℓ := fun h => hpE (hmem_of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))
  have hd2p : ¬ p ∣ (Algebra.norm ℤ (conductorM2 ℓ)).natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have hdiscrN : ¬ p ∣ (NumberField.discr (M2 ℓ)).natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_right h _))
  have hdiscr : ¬ (p : ℤ) ∣ NumberField.discr (M2 ℓ) := by
    intro hd
    exact hdiscrN (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hp2ne : p ≠ 2 := by
    intro h
    apply hp2l
    rw [h]
    exact dvd_mul_right 2 _
  have hpnot2 : ¬ p ∣ 2 := fun h => hp2l (dvd_mul_of_dvd_left h ℓ)
  have hpnot2int : ¬ p ∣ ((2 : ℤ)).natAbs := by simpa using hpnot2
  have h2ne0 : (2 : ZMod p) ≠ 0 :=
    fun h0 => hpnot2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  have hpℓ : ¬ p ∣ ℓ := fun h => hp2l (h.trans (dvd_mul_left ℓ 2))
  have ha2_of : ∀ {P : Ideal (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))} [P.IsPrime]
      (hP : P.LiesOver (Ideal.span {(p : ℤ)})),
      (2 : 𝓞 (Fcyc ℓ ℓ (2 : ℤ))) ∉ P := by
    intro P _ hP
    have h := intCast_not_mem_of_not_dvd (F := Fcyc ℓ ℓ (2 : ℤ)) (a := (2 : ℤ))
      hpnot2int hP
    have h2eq : ((2 : ℤ) : 𝓞 (Fcyc ℓ ℓ (2 : ℤ))) = 2 := by norm_num
    rwa [h2eq] at h
  constructor
  · -- Forward: splitting ⟹ base-2 condition.
    intro hsplit
    have hsplitAll : ∀ (Q : Ideal (𝓞 (M2 ℓ))), Q.IsPrime →
        ((p : 𝓞 (M2 ℓ))) ∈ Q →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := hsplit.2
    have hsplit_ef : ∀ (Q : Ideal (𝓞 (M2 ℓ))), Q.IsPrime →
        Q.LiesOver (Ideal.span {(p : ℤ)}) →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := fun Q hQ hQL =>
      hsplitAll Q hQ ((mem_liesOver_span_iff (M2 ℓ) hp hQ).mp hQL)
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc ℓ ℓ (2 : ℤ))), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have h𝔓ne : 𝔓 ≠ ⊥ := by
        have hmem_p : ((p : ℕ) : 𝓞 (Fcyc ℓ ℓ (2 : ℤ))) ∈ 𝔓 :=
          (mem_liesOver_span_iff (Fcyc ℓ ℓ (2 : ℤ)) hp hprime).mp hlie
        intro hb
        rw [hb] at hmem_p
        exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
      haveI : 𝔓.IsMaximal := hprime.isMaximal h𝔓ne
      obtain ⟨Q, hQmax, hQlie⟩ :=
        Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (M2 ℓ)) 𝔓
      haveI := hQmax
      haveI := hQlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc ℓ ℓ (2 : ℤ))),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc ℓ ℓ (2 : ℤ))) (B := 𝓞 (M2 ℓ)) (P := Q)
            (p := 𝔓),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Fcyc ℓ ℓ (2 : ℤ))) (P := 𝔓)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hQmax.isPrime hQspan
      have hfchain := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc ℓ ℓ (2 : ℤ))
        (E := M2 ℓ) (p := p) Q hfQ
      have hechain := ramificationIdx_eq_one_and_eq_one_of_tower
        (F := Fcyc ℓ ℓ (2 : ℤ)) (E := M2 ℓ) (p := p) Q heQ
      have hunder : Q.under (𝓞 (Fcyc ℓ ℓ (2 : ℤ))) = 𝔓 :=
        (Ideal.LiesOver.over (A := 𝓞 (Fcyc ℓ ℓ (2 : ℤ))) (B := 𝓞 (M2 ℓ)) (P := Q)
          (p := 𝔓)).symm
      rw [hunder] at hfchain hechain
      exact ⟨hechain.1, hfchain.1⟩
    have h2l : 2 * ℓ ∣ p - 1 := by
      have h := (forall_ramificationInertia_fcyc_iff hℓ0 hℓ0 (2 : ℤ) hp
        (by rw [Nat.lcm_self]; exact hp2l)).mp hcyc
      rwa [Nat.lcm_self] at h
    have hℓdvd : ℓ ∣ p - 1 := dvd_trans (dvd_mul_left ℓ 2) h2l
    obtain ⟨Q₀, hQ₀max, hQ₀lie⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (M2 ℓ))
        (Ideal.span {(p : ℤ)})
    haveI := hQ₀max
    haveI := hQ₀lie
    obtain ⟨heQ₀, hfQ₀⟩ := hsplit_ef Q₀ hQ₀max.isPrime hQ₀lie
    have hfchain0 := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc ℓ ℓ (2 : ℤ))
      (E := M2 ℓ) (p := p) Q₀ hfQ₀
    haveI h𝔓₀lie : (Q₀.under (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (M2 ℓ)) (P := Q₀)
        (p := Ideal.span {(p : ℤ)})
    have hδstep : ∀ Q : Ideal (𝓞 (M2 ℓ)), Q.IsPrime →
        Q.LiesOver (Q₀.under (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))) →
        Q.ramificationIdx (𝓞 (Fcyc ℓ ℓ (2 : ℤ))) = 1 ∧
          Q.inertiaDeg (𝓞 (Fcyc ℓ ℓ (2 : ℤ))) = 1 := by
      intro Q hprime hlie
      haveI := hprime
      haveI := hlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc ℓ ℓ (2 : ℤ))),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc ℓ ℓ (2 : ℤ))) (B := 𝓞 (M2 ℓ))
            (P := Q) (p := Q₀.under (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))),
          Ideal.under_under (B := 𝓞 (Fcyc ℓ ℓ (2 : ℤ))),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (M2 ℓ)) (P := Q₀)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hprime hQspan
      exact ⟨(ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc ℓ ℓ (2 : ℤ))
          (E := M2 ℓ) (p := p) Q heQ).2,
        (inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc ℓ ℓ (2 : ℤ))
          (E := M2 ℓ) (p := p) Q hfQ).2⟩
    haveI : (Q₀.under (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))).IsPrime := inferInstance
    have hrootδ : ∃ r : 𝓞 (Fcyc ℓ ℓ (2 : ℤ)) ⧸ (Q₀.under (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))),
        r ^ ℓ = Ideal.Quotient.mk (Q₀.under (𝓞 (Fcyc ℓ ℓ (2 : ℤ))))
          (2 : 𝓞 (Fcyc ℓ ℓ (2 : ℤ))) := by
      have hcond := (conductorM2_spec229 hℓ0).2 hp h𝔓₀lie hd2p
      exact (lemmaR hp (deltaO_pow229 hℓ0) hℓ.pos hpℓ hℓdvd h𝔓₀lie hfchain0.1
        hcond (ha2_of h𝔓₀lie)).mp hδstep
    obtain ⟨eδ⟩ := quotientEquivZModOfInertiaDegEqOne hp h𝔓₀lie hfchain0.1
    have hrootδZ : ∃ r : ZMod p, r ^ ℓ = (2 : ZMod p) :=
      exists_pow_of_equiv' eδ (by simp only [map_ofNat]) hrootδ
    have hpow2 : (2 : ZMod p) ^ ((p - 1) / ℓ) = 1 :=
      (exists_pow_zmod_iff hp hℓ0 hℓdvd h2ne0).mp hrootδZ
    exact ⟨hℓdvd, hpow2⟩
  · -- Reverse: base-2 condition ⟹ splitting.
    intro hlevel
    obtain ⟨hℓdvd, hpow2⟩ := hlevel
    have h2dvd : 2 ∣ p - 1 := by
      obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2ne
      exact ⟨c, by omega⟩
    have h2l : 2 * ℓ ∣ p - 1 := by
      obtain ⟨c, hc⟩ := hℓdvd
      have hℓn2 : ¬ (2 : ℕ) ∣ ℓ := by
        intro h2l'
        have h2eq : 2 = ℓ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h2l'
        omega
      have h2c : 2 ∣ c := by
        have h2 : 2 ∣ ℓ * c := by
          rw [← hc]; exact h2dvd
        rcases (Nat.prime_two.dvd_mul).mp h2 with h | h
        · exact absurd h hℓn2
        · exact h
      obtain ⟨d, hd⟩ := h2c
      exact ⟨d, by rw [hc, hd]; ring⟩
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc ℓ ℓ (2 : ℤ))), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
      (forall_ramificationInertia_fcyc_iff hℓ0 hℓ0 (2 : ℤ) hp
        (by rw [Nat.lcm_self]; exact hp2l)).mpr (by rw [Nat.lcm_self]; exact h2l)
    have hδall : ∀ (𝔓 : Ideal (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ Q : Ideal (𝓞 (M2 ℓ)), Q.IsPrime →
          Q.LiesOver 𝔓 →
          Q.ramificationIdx (𝓞 (Fcyc ℓ ℓ (2 : ℤ))) = 1 ∧
            Q.inertiaDeg (𝓞 (Fcyc ℓ ℓ (2 : ℤ))) = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have hf𝔓 : 𝔓.inertiaDeg ℤ = 1 := (hcyc 𝔓 hprime hlie).2
      have hcond := (conductorM2_spec229 hℓ0).2 hp hlie hd2p
      have hrootδZ : ∃ r : ZMod p, r ^ ℓ = (2 : ZMod p) :=
        (exists_pow_zmod_iff hp hℓ0 hℓdvd h2ne0).mpr hpow2
      obtain ⟨eδ⟩ := quotientEquivZModOfInertiaDegEqOne hp hlie hf𝔓
      have hrootδ : ∃ r : 𝓞 (Fcyc ℓ ℓ (2 : ℤ)) ⧸ 𝔓,
          r ^ ℓ = Ideal.Quotient.mk 𝔓 (2 : 𝓞 (Fcyc ℓ ℓ (2 : ℤ))) :=
        exists_pow_of_equiv eδ (by simp only [map_ofNat]) hrootδZ
      exact (lemmaR hp (deltaO_pow229 hℓ0) hℓ.pos hpℓ hℓdvd hlie hf𝔓
        hcond (ha2_of hlie)).mpr hrootδ
    refine ⟨hp, fun Q hprime hmem => ?_⟩
    haveI := hprime
    have hQlie : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
      (mem_liesOver_span_iff (M2 ℓ) hp hprime).mpr hmem
    haveI := hQlie
    haveI h𝔓₀lie : (Q.under (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (M2 ℓ)) (P := Q)
        (p := Ideal.span {(p : ℤ)})
    have hfQ : Q.inertiaDeg ℤ = 1 := by
      have ht : Q.inertiaDeg ℤ =
          (Q.under (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))).inertiaDeg ℤ *
            Q.inertiaDeg (𝓞 (Fcyc ℓ ℓ (2 : ℤ))) :=
        Ideal.inertiaDeg_tower (Q.under (𝓞 (Fcyc ℓ ℓ (2 : ℤ)))) Q
      rw [(hcyc _ inferInstance h𝔓₀lie).2,
        (hδall _ inferInstance h𝔓₀lie Q hprime inferInstance).2, mul_one] at ht
      exact ht
    have hne : Q ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hmem
      exact (Nat.cast_ne_zero.mpr hp.pos.ne') hmem
    haveI : NeZero Q := ⟨hne⟩
    have hepos : 0 < Q.ramificationIdx ℤ := Q.ramificationIdx_pos ℤ
    have hnotge : ¬ 2 ≤ Q.ramificationIdx ℤ := fun hge =>
      hdiscr (dvd_discr_of_two_le_ramificationIdx (M2 ℓ) hp hprime hmem hge)
    exact ⟨by omega, hfQ⟩

/-- **Membership form (base 2).** Outside `E2exc229 ℓ`, membership in
`splitPrimesLe (M2 ℓ) X` is `p.Prime ∧ p ≤ X ∧ ℓ ∣ p−1 ∧ 2^{(p−1)/ℓ} = 1`. -/
theorem mem_splitPrimesLe_M2_iff229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {X p : ℕ} (hpE : p ∉ E2exc229 ℓ) :
    p ∈ splitPrimesLe (M2 ℓ) X ↔
      p.Prime ∧ p ≤ X ∧ ℓ ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / ℓ) = 1 := by
  constructor
  · intro hm
    have hm' : p ∈ (Finset.Ioc 0 X).filter
        (fun p => p.Prime ∧ splitCompletely (M2 ℓ) p) := hm
    obtain ⟨hmem, hp, hsplit⟩ := Finset.mem_filter.mp hm'
    have hpX : p ≤ X := (Finset.mem_Ioc.mp hmem).2
    obtain ⟨h1, h2⟩ := (splitCompletely_M2_iff229 hℓ h3 p hp hpE).mp hsplit
    exact ⟨hp, hpX, h1, h2⟩
  · rintro ⟨hp, hpX, h1, h2⟩
    have hsplit := (splitCompletely_M2_iff229 hℓ h3 p hp hpE).mpr ⟨h1, h2⟩
    have hm' : p ∈ (Finset.Ioc 0 X).filter
        (fun p => p.Prime ∧ splitCompletely (M2 ℓ) p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos, hpX⟩, hp, hsplit⟩
    exact hm'

/-! ## 4. Condition equivalence, odd-`k` anchor, and base-2 inventory wrappers -/

/-- For odd `p`, `ℓ ∣ p−1 ↔ 2ℓ ∣ p−1` (odd prime `ℓ`): the `2` in the
base-4 condition is already forced by the parity of `p−1`. -/
theorem two_mul_dvd_iff_dvd229 {ℓ p : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    (h2 : 2 ∣ p - 1) :
    (ℓ ∣ p - 1 ↔ 2 * ℓ ∣ p - 1) := by
  constructor
  · intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hℓn2 : ¬ (2 : ℕ) ∣ ℓ := by
      intro h2l'
      have h2eq : 2 = ℓ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h2l'
      omega
    have h2c : 2 ∣ c := by
      have h2dc : 2 ∣ ℓ * c := by
        rw [← hc]; exact h2
      rcases (Nat.prime_two.dvd_mul).mp h2dc with h | h
      · exact absurd h hℓn2
      · exact h
    obtain ⟨d, hd⟩ := h2c
    exact ⟨d, by rw [hc, hd]; ring⟩
  · intro hdvd
    exact dvd_trans (dvd_mul_left ℓ 2) hdvd

/-- When `2ℓ ∣ p−1`, `2^{(p−1)/ℓ} = 4^{(p−1)/(2ℓ)}` in `ZMod p`:
both exponents are `2c` vs `c` with `4^c = (2²)^c`. -/
theorem base2_pow_eq_base4_pow229 {ℓ p : ℕ} (hℓ : ℓ.Prime)
    (h2l : 2 * ℓ ∣ p - 1) :
    (2 : ZMod p) ^ ((p - 1) / ℓ) = (4 : ZMod p) ^ ((p - 1) / (2 * ℓ)) := by
  obtain ⟨c, hc⟩ := h2l
  have hℓpos : 0 < ℓ := hℓ.pos
  have e1 : (p - 1) / ℓ = 2 * c := by
    rw [hc, show 2 * ℓ * c = (2 * c) * ℓ from by ring]
    exact Nat.mul_div_left (2 * c) hℓpos
  have e2 : (p - 1) / (2 * ℓ) = c := by
    rw [hc]
    exact Nat.mul_div_right c (show (0 : ℕ) < 2 * ℓ by omega)
  have h22 : (2 : ZMod p) ^ 2 = (4 : ZMod p) := by norm_num
  rw [e1, e2, pow_mul, h22]

/-- **Base-2 condition = base-4 condition (Phase 229).** For an odd prime
`p`, `ℓ ∣ p−1 ∧ 2^{(p−1)/ℓ} = 1` iff `2ℓ ∣ p−1 ∧ 4^{(p−1)/(2ℓ)} = 1`.
So the split conditions for `M2 ℓ` (§3) and for `M4 ℓ k` (Phase 128)
coincide wherever both exception hypotheses hold — as they must, by
`M2field_eq_falpha229`. -/
theorem splitCond_two_iff_splitCond_four229 {ℓ p : ℕ} (hℓ : ℓ.Prime)
    (h3 : 3 ≤ ℓ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (ℓ ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / ℓ) = 1) ↔
      (2 * ℓ ∣ p - 1 ∧ (4 : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) := by
  have h2dvd : 2 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2
    exact ⟨c, by omega⟩
  constructor
  · rintro ⟨h1, h2⟩
    have h2l : 2 * ℓ ∣ p - 1 := (two_mul_dvd_iff_dvd229 hℓ h3 h2dvd).mp h1
    exact ⟨h2l, by rw [← base2_pow_eq_base4_pow229 hℓ h2l]; exact h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ℓ ∣ p - 1 := (two_mul_dvd_iff_dvd229 hℓ h3 h2dvd).mpr h1
    exact ⟨h1', by rw [base2_pow_eq_base4_pow229 hℓ h1]; exact h2⟩

/-- **Base-4 form of the `M2` split characterisation.** Outside
`E2exc229 ℓ`, for odd prime `p`: `M2 ℓ` splits completely at `p` iff
`2ℓ ∣ p−1 ∧ 4^{(p−1)/(2ℓ)} = 1` — literally Phase 128's condition for
`M4`.  Compare `splitCompletely_M4_iff_twoMul` (Phase 128): the fields
differ (different exception finsets), the conditions do not. -/
theorem splitCompletely_M2_iff_twoMul229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {p : ℕ} (hp : p.Prime) (hpE : p ∉ E2exc229 ℓ) (hp2 : p ≠ 2) :
    splitCompletely (M2 ℓ) p ↔
      2 * ℓ ∣ p - 1 ∧ (4 : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 :=
  (splitCompletely_M2_iff229 hℓ h3 p hp hpE).trans
    (splitCond_two_iff_splitCond_four229 hℓ h3 hp hp2)

/-- **Odd-`k` anchor (Phase 229).** For every `k : ℤ` (no parity
hypothesis), a base-2 reciprocal pair `p ∣ 2^q − k`, `q ∣ 2^p − k`
(distinct primes) lies in `A k`: `pq ∈ A k`.  Via Phase 187's
`two_prime_dvd_iff` the two-prime criterion is exactly these two
divisibilities.  This is IDEA_D_meta I5's anchor lemma; the base-4
anchors (`2pq ∈ A k`, `anchored_reciprocal_two_implies_infinite`,
Phase 8) need `Even k` because of the factor `2`. -/
theorem mem_A_mul_of_reciprocal229 {k : ℤ} {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q)
    (hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ q - k) (hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ p - k) :
    p * q ∈ A k := by
  refine ⟨Nat.mul_pos hp.pos hq.pos, ?_⟩
  rw [two_prime_dvd_iff hp hq hpq]
  constructor
  · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hq_dvd
    push_cast at hz
    exact sub_eq_zero.mp hz

/-- Base-2 reciprocal-pair supply (all `k`): arbitrarily large primes
`p < q`... precisely, for every bound `B` a reciprocal pair with `B < p`.
The hypothesis itself is open (cf. `ReciprocalTwoPrimeSupply`,
Phase 15, which is equivalent to a `TrackF` pair statement); nothing
here discharges it. -/
def ReciprocalPairSupply229 (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ B < p ∧
    (p : ℤ) ∣ (2 : ℤ) ^ q - k ∧ (q : ℤ) ∣ (2 : ℤ) ^ p - k

/-- Reciprocal-pair supply ⟹ `(solutionSet k).Infinite`, for `k ≠ 1`
(no parity hypothesis).  Compare Phase 8's
`anchored_reciprocal_two_implies_infinite`, which needs `Even k`. -/
theorem solutionSet_infinite_of_reciprocalPairSupply229 {k : ℤ} (hk1 : k ≠ 1)
    (h : ReciprocalPairSupply229 k) : (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk1]
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨p, q, hp, hq, hpq, hBp, hpdvd, hqdvd⟩ := h B
  exact ⟨p * q, mem_A_mul_of_reciprocal229 hp hq hpq hpdvd hqdvd,
    lt_of_lt_of_le hBp (Nat.le_mul_of_pos_right p hq.pos)⟩

/-- Inventory wrapper: odd `k` forces odd `n ∈ A k`
(`odd_of_mem_A_of_odd`, `LocalObstructions.lean:30`). -/
theorem odd_mem_A_of_odd_k229 {k : ℤ} (hk : k % 2 = 1) {n : ℕ}
    (hn : n ∈ A k) : Odd n :=
  odd_of_mem_A_of_odd hk hn

/-- Inventory wrapper: the odd-`k` criterion is base 2
(`odd_k_solutionSet_infinite_iff`, `WeakenedReductions.lean:301`). -/
theorem odd_k_solutionSet_infinite_iff229 {k : ℤ} (hk1 : k ≠ 1)
    (hkodd : k % 2 = 1) :
    (solutionSet k).Infinite ↔
      { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ m - k }.Infinite :=
  odd_k_solutionSet_infinite_iff hk1 hkodd

/-- Inventory wrapper: base-2 signed chain at odd `k`
(`solutionSet_infinite_of_tendsto_nuSumTwo`, `Phase22SignedEquid.lean:94`,
needs only `k ≠ 1`).  The oddness hypothesis is not needed by the chain;
it records that this is the chain the odd-`k` track consumes. -/
theorem odd_solutionSet_infinite_of_tendsto_nuSumTwo229 {k : ℤ}
    (_hkodd : k % 2 = 1) (hk1 : k ≠ 1)
    (h : Filter.Tendsto (nuSumTwo k) Filter.atTop Filter.atTop) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_tendsto_nuSumTwo hk1 h

/-- Inventory wrapper: full base-2 signed chain at odd `k`
(`Phase22SignedEquid.lean:119`).  All three inputs
(eventual `omegaTwo ≥ 1`, reciprocal-prime divergence,
`SignedEquidHypTwo`) remain open. -/
theorem odd_solutionSet_infinite_of_signedEquidTwo229 {k : ℤ}
    (_hkodd : k % 2 = 1) (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hs : SignedEquidHypTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_signedEquidTwo
    hk1 hω hS hs

/-- Inventory wrapper: squarefree membership in `A k` is the base-2
criterion over the prime divisors (Phase 187:
`mem_solutionSet_iff_dvd` + `squarefree_dvd_two_pow_sub_iff`).  The
criterion is parity-free; for odd `k` every `n ∈ A k` is odd anyway
(`odd_mem_A_of_odd_k229`), so only odd primes occur. -/
theorem squarefree_mem_A_iff229 {k : ℤ} (hk1 : k ≠ 1) {n : ℕ}
    (hn : Squarefree n) :
    n ∈ A k ↔ ∀ p ∈ n.primeFactors, (2 : ZMod p) ^ (n / p) = (k : ZMod p) := by
  have h1 : n ∈ A k ↔ n ∈ solutionSet k := by
    rw [solutionSet_eq_A hk1]
  rw [h1, mem_solutionSet_iff_dvd]
  exact squarefree_dvd_two_pow_sub_iff k hn

/-! ## 5. Galois-ness, PIT, and split density for `M2 ℓ` (fixed `ℓ`) -/

/-- `Falpha m n k` restricted to `ℚ` is `ℚ(ζ_{2·lcm}, α)` inside `K_{m,n}`.
General-`(m,n)` form of Phase 95's `restrictScalars_falpha_eq` (stated
there for `(ℓ,1)`; the proof is parameter-free). -/
theorem restrictScalars_falpha_eq_gen229 (m n : ℕ) (k : ℤ) :
    (Falpha m n k).restrictScalars ℚ =
      IntermediateField.adjoin ℚ {zetaK m n k, alphaK m n k} := by
  show (IntermediateField.adjoin (Fcyc m n k) {alphaK m n k}).restrictScalars ℚ = _
  rw [IntermediateField.restrictScalars_adjoin]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    apply Set.union_subset
    · intro x hx
      have hmono : IntermediateField.adjoin ℚ {zetaK m n k} ≤
          IntermediateField.adjoin ℚ {zetaK m n k, alphaK m n k} :=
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
/-- **Common-ambient `Falpha ℓ ℓ 2` is Galois over `ℚ`** (Phase 229):
all conjugates of `ζ_{2ℓ}` and `α` are root-of-unity multiples inside
the field.  Adaptation of Phase 95's `isGalois_M4` to `(ℓ,ℓ,2)`. -/
theorem isGalois_falpha_common229 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    IsGalois ℚ (Falpha ℓ ℓ (2 : ℤ)) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have hzprimC : IsPrimitiveRoot (zetaC ℓ) (2 * ℓ) := zetaC_prim hℓ0
  have hE'' : ((Falpha ℓ ℓ (2 : ℤ)).restrictScalars ℚ).map (KMN ℓ ℓ (2 : ℤ)).val =
      IntermediateField.adjoin ℚ {zetaC ℓ, alphaC ℓ} := by
    rw [restrictScalars_falpha_eq_gen229, IntermediateField.adjoin_map]
    congr 1
    simp [zetaK, alphaK, Nat.lcm_self]
  haveI : FiniteDimensional ℚ ((Falpha ℓ ℓ (2 : ℤ)).restrictScalars ℚ) :=
    finiteDimensional_subfield_KMN _
  haveI : FiniteDimensional ℚ
      (((Falpha ℓ ℓ (2 : ℤ)).restrictScalars ℚ).map (KMN ℓ ℓ (2 : ℤ)).val) :=
    LinearEquiv.finiteDimensional
      (IntermediateField.equivMap _ (KMN ℓ ℓ (2 : ℤ)).val).toLinearEquiv
  set zE : (((Falpha ℓ ℓ (2 : ℤ)).restrictScalars ℚ).map (KMN ℓ ℓ (2 : ℤ)).val) :=
    ⟨zetaC ℓ, by
      rw [hE'']
      exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩ with hzEdef
  have hzEprim : IsPrimitiveRoot zE (2 * ℓ) := isPrimitiveRoot_subtype hzprimC
  set αE : (((Falpha ℓ ℓ (2 : ℤ)).restrictScalars ℚ).map (KMN ℓ ℓ (2 : ℤ)).val) :=
    ⟨alphaC ℓ, by
      rw [hE'']
      exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩ with hαEdef
  have hαEpow : αE ^ (2 * ℓ) =
      algebraMap ℚ (((Falpha ℓ ℓ (2 : ℤ)).restrictScalars ℚ).map
        (KMN ℓ ℓ (2 : ℤ)).val) (4 : ℚ) := by
    apply Subtype.ext
    simp only [hαEdef, IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply]
    show (alphaC ℓ) ^ (2 * ℓ) = algebraMap ℚ ℂ (4 : ℚ)
    rw [alphaC_pow hℓ0]
    simp
  have hgal'' : IsGalois ℚ (((Falpha ℓ ℓ (2 : ℤ)).restrictScalars ℚ).map
      (KMN ℓ ℓ (2 : ℤ)).val) :=
    isGalois_of_splits hE'' (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨isIntegral_zetaC hℓ0, splits_minpoly_map_of_pow (by omega)
          (isIntegral_zetaC hℓ0)
          (by simp [hzprimC.pow_eq_one] :
            (zetaC ℓ) ^ (2 * ℓ) = algebraMap ℚ ℂ (1 : ℚ))
          hzEprim (by simp :
            (1 : (((Falpha ℓ ℓ (2 : ℤ)).restrictScalars ℚ).map
              (KMN ℓ ℓ (2 : ℤ)).val)) ^ (2 * ℓ) =
            algebraMap ℚ _ (1 : ℚ))⟩
      · exact ⟨isIntegral_alphaC hℓ0, splits_minpoly_map_of_pow (by omega)
          (isIntegral_alphaC hℓ0)
          (by simp [alphaC_pow hℓ0] :
            (alphaC ℓ) ^ (2 * ℓ) = algebraMap ℚ ℂ (4 : ℚ))
          hzEprim hαEpow⟩)
  haveI := hgal''
  haveI := IsGalois.of_algEquiv
    (IntermediateField.equivMap ((Falpha ℓ ℓ (2 : ℤ)).restrictScalars ℚ)
      (KMN ℓ ℓ (2 : ℤ)).val).symm
  exact IsGalois.of_algEquiv (restrictScalarsAlgEquiv (Falpha ℓ ℓ (2 : ℤ)))

/-- **`M2 ℓ` is Galois over `ℚ`** (Phase 229), by its equality with the
common-ambient `Falpha ℓ ℓ 2`. -/
theorem isGalois_M2_229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    IsGalois ℚ (M2 ℓ) := by
  haveI : IsGalois ℚ (Falpha ℓ ℓ (2 : ℤ)) := isGalois_falpha_common229 hℓ
  have hEq : M2field229 ℓ = Falpha ℓ ℓ (2 : ℤ) := M2field_eq_falpha229 hℓ h3
  have hEqR : (Falpha ℓ ℓ (2 : ℤ)).restrictScalars ℚ =
      (M2field229 ℓ).restrictScalars ℚ :=
    congrArg (fun E : IntermediateField (Fcyc ℓ ℓ (2 : ℤ)) (KMN ℓ ℓ (2 : ℤ)) =>
      E.restrictScalars ℚ) hEq.symm
  have e : (Falpha ℓ ℓ (2 : ℤ)) ≃ₐ[ℚ] (M2 ℓ) :=
    ((restrictScalarsAlgEquiv (Falpha ℓ ℓ (2 : ℤ))).symm.trans
      (IntermediateField.equivOfEq hEqR)).trans
      (restrictScalarsAlgEquiv (M2field229 ℓ))
  exact IsGalois.of_algEquiv e

/-- **PIT for `M2 ℓ`, unconditional (Phase 229).** Phase 90 ideal
counting (`θ = 1 − 1/d < 1`) through Phase 79 continuation; qualitative
(`ψ_K ~ x`) only, no rate.  Base-2 analogue of
`primeIdealTheoremHyp_M4_227` (Phase 227). -/
theorem primeIdealTheoremHyp_M2_229 {ℓ : ℕ} (_hℓ : ℓ.Prime) :
    PrimeIdealTheoremHyp (M2 ℓ) := by
  have hθ : (1 - (Module.finrank ℚ (M2 ℓ) : ℝ)⁻¹) < 1 := by
    have hpos : (0 : ℝ) < (Module.finrank ℚ (M2 ℓ) : ℝ) := by
      exact_mod_cast Module.finrank_pos
    have hinv : (0 : ℝ) < (Module.finrank ℚ (M2 ℓ) : ℝ)⁻¹ := inv_pos.mpr hpos
    linarith
  exact primeIdealTheoremHyp_of_idealCountingHyp (M2 ℓ) hθ
    (idealCountingHyp_proved (M2 ℓ))

/-- **Split density `1/(ℓ(ℓ−1))` for `M2 ℓ` (Phase 229, Tier B):**
`#split in M2 ℓ · logX/X → 1/(ℓ(ℓ−1))`, from Phase 45 isolation
(`tendsto_split_density`), `isGalois_M2_229`, the degree
`finrank_M2_eq229`, and Mathlib's PNT.  Qualitative only — no error
term, and no uniformity in `ℓ` (the fixed-`ℓ` field `M2 ℓ` has degree
growing with `ℓ`; a uniform Chebotarev input for the family `M2 ℓ` is
exactly as absent as for `M4` in Phase 227 §5).  Base-2 analogue of
`tendsto_splitM4_mul_log_div227`. -/
theorem tendsto_splitM2_mul_log_div229 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (M2 ℓ) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))) := by
  haveI : IsGalois ℚ (M2 ℓ) := isGalois_M2_229 hℓ h3
  have hden := tendsto_split_density (M2 ℓ) (primeIdealTheoremHyp_M2_229 hℓ)
  rw [finrank_M2_eq229 hℓ h3] at hden
  have hdegR : ((ℓ * (ℓ - 1) : ℕ) : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  rw [hdegR] at hden
  have hmul := hden.mul tendsto_primeCounting_mul_log_div_nat
  have heq : (fun X : ℕ => ((splitPrimesLe (M2 ℓ) X).card : ℝ) /
        (Nat.primeCounting X : ℝ) *
        ((Nat.primeCounting X : ℝ) * Real.log (X : ℝ) / (X : ℝ))) =ᶠ[Filter.atTop]
      (fun X : ℕ => ((splitPrimesLe (M2 ℓ) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with X hX2
    have hπpos : (0 : ℝ) < (Nat.primeCounting X : ℝ) := by
      have h1 : Nat.primeCounting 2 = 1 := by decide
      have h2 := Nat.monotone_primeCounting hX2
      rw [h1] at h2
      exact_mod_cast h2
    have hxne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    field_simp
  have hlim := Filter.Tendsto.congr' heq (by simpa using hmul)
  simpa only [one_div, mul_inv_rev] using hlim

end ProofGen.Erdos479
