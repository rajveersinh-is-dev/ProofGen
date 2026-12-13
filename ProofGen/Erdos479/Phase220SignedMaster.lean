module

public import ProofGen.Erdos479.Phase172RemainderSplit
public import ProofGen.Erdos479.Phase45Isolation
public import ProofGen.Erdos479.Phase79Continuation
public import ProofGen.Erdos479.Phase90IdealCounting
public import ProofGen.Erdos479.Phase95SubfieldBridge

/-!
# Erdős Problem 479: Phase 220 — Signed Kummer Master

## Goal and exact scope

This phase replaces the **norm-sum** Kummer input of Phase 172 by the
**signed** Kummer deviation that the Phase 169 expansion identities
actually consume, and proves the exact signed identities at `ℓ = 3`
and in general.  It follows the K2 signed reformulation recorded in
`research/kummer_hunt/KUM_D_meta.md`, `KUM_E_literature.md` (Idea K2)
and `KUM_B_algebraic.md` (R2); the analytic idea is
`KUM_A_analytic.md` Ideas 1–3.  No analytic remainder bound is proved
here: the signed remainder below is a *named hypothesis*, strictly
weaker than `KummerCharRemainder172`, and Erdős 479 remains open.

## The exact true identities (read carefully: two sign traps)

For a prime level `ℓ`, `S_j = kummerCharSum169 X ℓ a E j` is the sum
of `z_p^j` over the AP finset, `z_p = powResidueVal169 p ℓ a`.  Only
the Phase 169 spec (`powResidueVal169_spec`) is used:
`z^(2ℓ) = 1`, `z = 1 ↔ a^((p-1)/(2ℓ)) = 1`, and `a = 4 → z^ℓ = 1`.

1. **Conjugate pairing (general `a`).**  `‖z‖ = 1` (from `z^(2ℓ)=1`),
   so `conj (z^j) = z^(2ℓ-j)` for `j ≤ 2ℓ`, hence
   `conj S_j = S_(2ℓ-j)` (`kummerCharSum169_conj220`).

2. **`a = 4` periodicity.**  For `a = 4`, `z^ℓ = 1` *pointwise*
   (4 is a square), so `S_(j+ℓ) = S_j` for **every** `j`
   (`kummerCharSum169_four_add_ell220`).  In particular at `ℓ = 3`,
   `S_4 = S_1` and `S_5 = S_2`.  The sometimes-guessed
   `S_(j+3) = -S_j` is **false** for `a = 4`: the sign is `+`.

3. **General `a` at `ℓ = 3`: the sign is per-prime, not constant.**
   For general `a` (e.g. `a = k`), `z^3` satisfies `(z^3)^2 = z^6 = 1`,
   so `z^3 = ε_p ∈ {1, -1}` **per prime `p`**, and
   `S_(j+3) = ∑_p ε_p z_p^j` (`kummerCharSum169_three_add_three220`,
   `powResidueVal169_cube_eq_pm_one220`).  There is no constant sign:
   `S_(j+3) = ±S_j` does not hold in general, and the spec alone does
   not identify `ε_p` with a Legendre symbol.  We state only what the
   spec proves.

4. **`ℓ = 3`, `a = 4` collapse.**  Combining (1) and (2):
   `S_2 = S_5 = conj S_1` and `S_4 = S_1`, hence
   `∑_{j ∈ {1,2,4,5}} S_j = 4·Re S_1`
   (`sum_kummerCharSum169_three_four_eq220`), and the norm sum is
   `4‖S_1‖` (`sum_norm_kummerCharSum169_three_four_eq220`).  This is
   the `Re`-form needed to replace `CubicCharSumSmall170` by the
   single real bound `|Re S_1| ≤ X/(100 log X)`
   (`CubicReSmall220`, `ℓ3SplitLowerHyp170_of_reCubic220`).

## Signed remainder ⟹ corrected master (Tier A)

`kummerSignedDev220SM` is `kummerDev172` with the sum of norms replaced
by the norm of the signed sum.  Per level, the signed term is exactly
the split-count deviation in `elemSplit_M4/Mk_complex169` with no
triangle-inequality loss over `j` (generic signed deviation lemma
`abs_deviation_signed220`, mirroring `abs_deviation_le169` with its
`hterm2` step replaced by equality).  Hence, with the exact Phase 172
hypothesis names,

`APDevSmallHyp172 k + KummerSignedRemainder220SM k ⟹
CorrectedAveragedChebotarev169 k`

(`corrected169_of_APDevSmall_signed220SM`, via
`APDeviationHyp172_of_small172` and `sum_exc_le169`), and the
corrected terminal master variant with `SignedEquidHypFour` +
`AbcPow10` (`A_infinite_of_APDevSmall_KummerSigned_SignedEquid_abc220`,
via Phase 171's chain).  The signed remainder is strictly weaker than
the norm remainder: `KummerCharRemainder172 k ⟹
KummerSignedRemainder220SM k`
(`KummerSignedRemainder220_of_KummerCharRemainder172SM`).  Note the
signed remainder does **not** imply `KMNCharRemainder169` (which
contains the norm sums); the correct target is the corrected form
above.  Consequently also `¬AveragedChebotarevHypFour k` under the
signed + AP hyps, via `not_corrected_and_original169`.

## Stretch (proved at the end of this file)

The unconditional `¬AveragedChebotarevHypFour k` (`k ≠ 0`) via
Phase 90 counting → Phase 79 PIT → Phase 45 isolation at `M4 3 k`
(exact degree `6`, `finrank_M4_three220`) is proved at the end of
this file: `not_AveragedChebotarevHypFour220`, through
`ℓ3SplitLowerHyp170_of_density220`.  No cubic reciprocity and no
named remainder hypothesis is used there.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. Norm and conjugate pairing from the spec -/

/-- The spec value has norm `1`: `z^(2ℓ) = 1` forces `‖z‖ = 1`. -/
theorem powResidueVal169_norm_eq_one220 {p ℓ : ℕ} {a : ℤ} (hℓ : 0 < ℓ)
    (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) (ha : (a : ZMod p) ≠ 0) :
    ‖powResidueVal169 p ℓ a‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one
    (powResidueVal169_spec p ℓ a hℓ hp hdvd ha).1 (by omega)

/-- Termwise conjugate pairing: for `j ≤ 2ℓ`,
`conj (z^j) = z^(2ℓ-j)`, since `‖z^j‖ = 1` and `z^j · z^(2ℓ-j) = 1`. -/
theorem conj_powResidueVal169_pow220 {p ℓ : ℕ} {a : ℤ} (hℓ : 0 < ℓ)
    (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) (ha : (a : ZMod p) ≠ 0)
    {j : ℕ} (hj : j ≤ 2 * ℓ) :
    (starRingEnd ℂ) ((powResidueVal169 p ℓ a) ^ j) =
      (powResidueVal169 p ℓ a) ^ (2 * ℓ - j) := by
  obtain ⟨hzpow, -, -⟩ := powResidueVal169_spec p ℓ a hℓ hp hdvd ha
  set z := powResidueVal169 p ℓ a with hzdef
  have hznorm : ‖z‖ = 1 :=
    powResidueVal169_norm_eq_one220 hℓ hp hdvd ha
  have hnormj : ‖z ^ j‖ = 1 := by rw [norm_pow, hznorm, one_pow]
  have hmul : z ^ (2 * ℓ - j) * z ^ j = 1 := by
    rw [← pow_add]
    have hsum : (2 * ℓ - j) + j = 2 * ℓ := by omega
    rw [hsum, hzpow]
  have hinv : (z ^ j)⁻¹ = z ^ (2 * ℓ - j) := inv_eq_of_mul_eq_one_left hmul
  rw [← hinv]
  exact (Complex.inv_eq_conj hnormj).symm

/-- **Conjugate pairing of Kummer sums (general `a`):**
`conj S_j = S_(2ℓ-j)` for `j ≤ 2ℓ`, assuming `(a : ZMod p) ≠ 0` on the
AP finset.  This is [SPEC] in `KUM_B_algebraic.md` §0. -/
theorem kummerCharSum169_conj220 {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hℓ : 0 < ℓ)
    (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0)
    {j : ℕ} (hj : j ≤ 2 * ℓ) :
    (starRingEnd ℂ) (kummerCharSum169 X ℓ a E j) =
      kummerCharSum169 X ℓ a E (2 * ℓ - j) := by
  unfold kummerCharSum169
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  exact conj_powResidueVal169_pow220 hℓ hpprime hdvd (haE p hp) hj

/-! ## 2. Periodicity for `a = 4`, and the per-prime sign for general `a` -/

/-- **Periodicity from `z^ℓ = 1` pointwise:** if every spec value on
the finset satisfies `z^ℓ = 1`, then `S_(j+ℓ) = S_j` for all `j`. -/
theorem kummerCharSum169_add_ell_of_pow_eq_one220 {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {j : ℕ}
    (hpow : ∀ p ∈ apFinset169 X ℓ E, (powResidueVal169 p ℓ a) ^ ℓ = 1) :
    kummerCharSum169 X ℓ a E (j + ℓ) = kummerCharSum169 X ℓ a E j := by
  unfold kummerCharSum169
  apply Finset.sum_congr rfl
  intro p hp
  rw [pow_add, hpow p hp, mul_one]

/-- **`a = 4` periodicity (general `ℓ`):** `S_(j+ℓ) = S_j` over
`E4' ℓ k`, since `(powResidueVal169 p ℓ 4)^ℓ = 1` by the spec.  The
sign is `+`, not `-`. -/
theorem kummerCharSum169_four_add_ell220 {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℤ)
    (X j : ℕ) :
    kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) (j + ℓ) =
      kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
  apply kummerCharSum169_add_ell_of_pow_eq_one220
  intro p hp
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha := four_intCast_ne_zero_of_not_mem_E4' hℓ k hpprime hpE
  exact (powResidueVal169_spec p ℓ (4 : ℤ) hℓ.pos hpprime hdvd ha).2.2 rfl

/-- At `ℓ = 3`, `a = 4`: the cube of the spec value is `1`
(the `a = 4` case of the per-prime sign below; **not** `±1` varying). -/
theorem powResidueVal169_four_cube_eq_one220 {p : ℕ} {k : ℤ}
    (hp : p.Prime) (hdvd : 2 * 3 ∣ p - 1) (hpE : p ∉ E4' 3 k) :
    (powResidueVal169 p 3 (4 : ℤ)) ^ 3 = 1 := by
  have ha := four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hp hpE
  exact (powResidueVal169_spec p 3 (4 : ℤ) (by norm_num) hp hdvd ha).2.2 rfl

/-- **General `a` at order 6: the cube is a per-prime sign.**
`(z^3)^2 = z^6 = 1`, so `z^3 ∈ {1, -1}` in `ℂ`.  The sign depends on
`p` (and on `a`); the spec alone gives no constant sign and no
Legendre-symbol identification. -/
theorem powResidueVal169_cube_eq_pm_one220 {p : ℕ} {a : ℤ}
    (hp : p.Prime) (hdvd : 2 * 3 ∣ p - 1) (ha : (a : ZMod p) ≠ 0) :
    (powResidueVal169 p 3 a) ^ 3 = 1 ∨ (powResidueVal169 p 3 a) ^ 3 = -1 := by
  obtain ⟨hzpow, -, -⟩ :=
    powResidueVal169_spec p 3 a (by norm_num) hp hdvd ha
  set z := powResidueVal169 p 3 a with hzdef
  have hsq : (z ^ 3) ^ 2 = 1 := by
    rw [← pow_mul]
    have h6 : 3 * 2 = 2 * 3 := by norm_num
    rw [h6]
    exact hzpow
  exact sq_eq_one_iff.mp hsq

/-- **General `a`, `ℓ = 3`: shift by 3 is the per-prime sign twist**
`S_(j+3) = ∑_p (z_p^3) · z_p^j` with `z_p^3 ∈ {±1}` per prime.
In particular `S_(j+3) = ±S_j` with a constant sign is **not** claimed
(and is false in general); for `a = 4` the twist is trivial
(`z_p^3 = 1`, `kummerCharSum169_four_add_ell220` at `ℓ = 3`). -/
theorem kummerCharSum169_three_add_three220 {X : ℕ} {a : ℤ} {E : Finset ℕ}
    (j : ℕ) :
    kummerCharSum169 X 3 a E (j + 3) =
      ∑ p ∈ apFinset169 X 3 E,
        (powResidueVal169 p 3 a) ^ 3 * (powResidueVal169 p 3 a) ^ j := by
  unfold kummerCharSum169
  apply Finset.sum_congr rfl
  intro p _
  rw [pow_add, mul_comm]

/-! ## 3. The `ℓ = 3`, `a = 4` collapse: `∑_{1,2,4,5} S_j = 4·Re S_1` -/

/-- At `ℓ = 3`, `a = 4`: `S_4 = S_1` (periodicity, `1 + 3 = 4`). -/
theorem kummerCharSum169_four_four_eq220 {k : ℤ} (X : ℕ) :
    kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 4 =
      kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 := by
  have h := kummerCharSum169_four_add_ell220 (ℓ := 3) (by norm_num) k X 1
  simpa using h

/-- At `ℓ = 3`, `a = 4`: `S_5 = S_2` (periodicity, `2 + 3 = 5`). -/
theorem kummerCharSum169_four_five_eq220 {k : ℤ} (X : ℕ) :
    kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 5 =
      kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2 := by
  have h := kummerCharSum169_four_add_ell220 (ℓ := 3) (by norm_num) k X 2
  simpa using h

/-- At `ℓ = 3`, `a = 4`: `conj S_1 = S_2`.  Indeed
`conj S_1 = S_5` (pairing, `6 - 1 = 5`) and `S_5 = S_2`. -/
theorem conj_kummerCharSum169_four_one_eq220 {k : ℤ} (X : ℕ) :
    (starRingEnd ℂ) (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1) =
      kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2 := by
  have haE : ∀ p ∈ apFinset169 X 3 (E4' 3 k), (((4 : ℤ)) : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE
  have h := kummerCharSum169_conj220 (by norm_num) haE
    (j := 1) (by norm_num)
  rw [h]
  simpa using kummerCharSum169_four_five_eq220 (k := k) X

/-- At `ℓ = 3`, `a = 4`: `conj S_2 = S_1`.  Indeed
`conj S_2 = S_4` (pairing, `6 - 2 = 4`) and `S_4 = S_1`. -/
theorem conj_kummerCharSum169_four_two_eq220 {k : ℤ} (X : ℕ) :
    (starRingEnd ℂ) (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2) =
      kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 := by
  have haE : ∀ p ∈ apFinset169 X 3 (E4' 3 k), (((4 : ℤ)) : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE
  have h := kummerCharSum169_conj220 (by norm_num) haE
    (j := 2) (by norm_num)
  rw [h]
  simpa using kummerCharSum169_four_four_eq220 (k := k) X

/-- **Exact `ℓ = 3`, `a = 4` signed identity:**
`∑_{j ∈ {1,2,4,5}} S_j = 4·Re S_1` (as a cast of the real number
`4 * (S_1).re`), because `S_4 = S_1`, `S_5 = S_2 = conj S_1`. -/
theorem sum_kummerCharSum169_three_four_eq220 {k : ℤ} (X : ℕ) :
    (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
        kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j) =
      ((4 * (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re : ℝ) : ℂ) := by
  have hsum : (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
        kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j) =
      kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 +
        kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2 +
        kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 4 +
        kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 5 := by
    norm_num [Finset.sum_insert, Finset.sum_singleton]
    ring
  rw [hsum, kummerCharSum169_four_four_eq220 X,
    kummerCharSum169_four_five_eq220 X,
    ← conj_kummerCharSum169_four_one_eq220 X]
  have h := Complex.add_conj (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1)
  -- `S₁ + conj S₁ + S₁ + conj S₁ = 2 * (S₁ + conj S₁) = 4 * Re S₁`
  calc kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 +
          (starRingEnd ℂ) (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1) +
        kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 +
          (starRingEnd ℂ) (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1)
      = 2 * (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 +
          (starRingEnd ℂ) (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1)) := by ring
    _ = ((4 * (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re : ℝ) : ℂ) := by
        rw [h]
        push_cast
        ring

/-- **Norm form at `ℓ = 3`, `a = 4`:** the norm sum over
`{1,2,4,5}` is `4‖S_1‖`, since `‖S_2‖ = ‖conj S_1‖ = ‖S_1‖` and
`S_4 = S_1`, `S_5 = S_2`. -/
theorem sum_norm_kummerCharSum169_three_four_eq220 {k : ℤ} (X : ℕ) :
    (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
        ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j‖) =
      4 * ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ := by
  have hsum : (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
        ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j‖) =
      ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ +
        ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2‖ +
        ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 4‖ +
        ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 5‖ := by
    norm_num [Finset.sum_insert, Finset.sum_singleton]
    ring
  have h2 : ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2‖ =
      ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ := by
    rw [← conj_kummerCharSum169_four_one_eq220 X]
    exact Complex.norm_conj _
  rw [hsum, h2, kummerCharSum169_four_four_eq220 X,
    kummerCharSum169_four_five_eq220 X, h2]
  ring

/-! ## 4. `Re`-form at `ℓ = 3` (replacing `CubicCharSumSmall170`) -/

/-- **Real-part reduction at `ℓ = 3` (unconditional):** if the AP
count is at least `A` and `|Re S_1| ≤ B`, then
`splitM4(3,k)(X) ≥ A/3 - (2/3)B`.  This is
`splitM4_three_ge170` with the norm sum replaced by its exact value
`∑_{1,2,4,5} S_j = 4·Re S_1`: the nonexceptional split count is
`AP/3 + (2/3)·Re S_1`. -/
theorem splitM4_three_ge_Re220 {k : ℤ} (hk : k ≠ 0) (X : ℕ) {A B : ℝ}
    (hA : A ≤ ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
    (hB : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re| ≤ B) :
    A / 3 - (2 / 3) * B ≤ ((splitPrimesLe (M4 3 k) X).card : ℝ) := by
  have hexp := elemSplit_M4_three170 hk X
  have hsplit : ((splitPrimesLe (M4 3 k) X).card : ℝ) =
      (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) +
        (((splitPrimesLe (M4 3 k) X ∩ E4' 3 k).card : ℝ)) := by
    have h := Finset.card_sdiff_add_card_inter
      (splitPrimesLe (M4 3 k) X) (E4' 3 k)
    exact_mod_cast h.symm
  set apC : ℝ := ((apFinset169 X 3 (E4' 3 k)).card : ℝ) with hapC
  set elemC : ℝ := ((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ) with helemC
  set S1 : ℂ := kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 with hS1def
  have hsum_eq := sum_kummerCharSum169_three_four_eq220 (k := k) X
  have hre : elemC = apC / 3 + (2 / 3) * S1.re := by
    have hexp2 : ((elemC : ℝ) : ℂ) =
        ((apC / 3 + (2 / 3) * S1.re : ℝ) : ℂ) := by
      rw [hexp, hsum_eq]
      push_cast
      field_simp
      ring
    have h := congrArg Complex.re hexp2
    simpa using h
  have hre_lb : -(2 / 3) * B ≤ (2 / 3) * S1.re := by
    have h1 : -B ≤ S1.re := neg_le_of_abs_le hB
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    linarith [h2]
  have hexcnn : (0 : ℝ) ≤
      (((splitPrimesLe (M4 3 k) X ∩ E4' 3 k).card : ℝ)) :=
    Nat.cast_nonneg _
  linarith [hre, hre_lb, hsplit, hA, hexcnn]

/-- **Named real-part cubic bound (Phase 220; weaker than
`CubicCharSumSmall170`):** eventually `|Re S_1| ≤ (1/100)·X/logX` at
`ℓ = 3`, `a = 4`.  By the exact identity this is the signed content
of the cubic sum bound; no norm bound on individual `S_j` is needed. -/
def CubicReSmall220 (k : ℤ) : Prop :=
  ∃ X₁ : ℕ, ∀ X ≥ X₁,
    |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re| ≤
      (1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)

/-- **Bridge (proved):** the unconditional AP lower bound
(`apFinset169_three_card_lower170`, coefficient `49/100`) plus
`CubicReSmall220` yields `ℓ3SplitLowerHyp170 k`, with coefficients
`(49/100)/3 - (2/3)(1/100) = 47/300 = 1/6 - 1/100`. -/
theorem ℓ3SplitLowerHyp170_of_reCubic220 {k : ℤ} (hk : k ≠ 0)
    (hrecub : CubicReSmall220 k) :
    ℓ3SplitLowerHyp170 k := by
  obtain ⟨Xa, hA⟩ := apFinset169_three_card_lower170 hk
  obtain ⟨Xc, hC⟩ := hrecub
  refine ⟨max Xa Xc, fun X hX => ?_⟩
  have hXa : Xa ≤ X := le_trans (le_max_left _ _) hX
  have hXc : Xc ≤ X := le_trans (le_max_right _ _) hX
  have hge := splitM4_three_ge_Re220 hk X (hA X hXa) (hC X hXc)
  have heq : ((1 / 2 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) / 3 -
        (2 / 3) * ((1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) =
      (1 / 6 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by ring
  rw [heq] at hge
  exact hge

/-- **Tier B headline in `Re`-form (proved, conditional on
`CubicReSmall220 k`; `k ≠ 0`):** `¬AveragedChebotarevHypFour k`. -/
theorem not_AveragedChebotarevHypFour_of_reCubic220 {k : ℤ} (hk : k ≠ 0)
    (hrecub : CubicReSmall220 k) :
    ¬ AveragedChebotarevHypFour k :=
  not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170 k
    (ℓ3SplitLowerHyp170_of_reCubic220 hk hrecub)

/-- The Phase 170 norm-form cubic bound implies the `Re`-form:
`4‖S_1‖ = ∑‖S_j‖ ≤ (1/25)·X/logX` gives `|Re S_1| ≤ ‖S_1‖ ≤
(1/100)·X/logX`. -/
theorem CubicReSmall220_of_cubic170 {k : ℤ} (hcub : CubicCharSumSmall170 k) :
    CubicReSmall220 k := by
  obtain ⟨Xc, hC⟩ := hcub
  refine ⟨Xc, fun X hX => ?_⟩
  have hnormsum := hC X hX
  rw [sum_norm_kummerCharSum169_three_four_eq220 X] at hnormsum
  have hre_le : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re| ≤
      ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ :=
    Complex.abs_re_le_norm _
  refine le_trans hre_le ?_
  calc ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖
      = (1 / 4) * (4 * ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖) := by ring
    _ ≤ (1 / 4) * ((1 / 25 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hnormsum (by norm_num)
    _ = (1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by ring

/-! ## 5. Signed Kummer deviation and its remainder hypothesis -/

/-- **Generic signed deviation bound:** as `abs_deviation_le169`, but
with the signed term `‖(2ℓ)⁻¹∑_{rest} S_j‖` kept intact (no
triangle-inequality loss over `j`). -/
theorem abs_deviation_signed220 {splitC elemC apC excC main APmain c0 : ℝ}
    {ℓ : ℕ}
    (_hℓ : 0 < ℓ) {rest : Finset ℕ} {S : ℕ → ℂ} (hexcnn : 0 ≤ excC)
    (hsplit : splitC = elemC + excC)
    (hident : ((elemC : ℂ)) = ((apC : ℂ)) * ((c0 : ℂ)) +
      (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ rest, S j)
    (hmain : main = APmain * c0) (hc0 : 0 ≤ c0) :
    |splitC - main| ≤ c0 * |apC - APmain| +
      ‖(2 * ℓ : ℂ)⁻¹ * (∑ j ∈ rest, S j)‖ + excC := by
  have hdev : (((splitC - main : ℝ)) : ℂ) =
      (((apC * c0 - APmain * c0 : ℝ)) : ℂ) +
        (2 * ℓ : ℂ)⁻¹ * (∑ j ∈ rest, S j) + ((excC : ℂ)) := by
    have e1 : (((splitC - main : ℝ)) : ℂ) =
        ((elemC : ℂ)) + ((excC : ℂ)) - ((main : ℂ)) := by
      rw [hsplit]; push_cast; ring
    have e2 : ((apC : ℂ)) * ((c0 : ℂ)) = (((apC * c0 : ℝ)) : ℂ) := by
      push_cast; ring
    have e3 : ((main : ℂ)) = (((APmain * c0 : ℝ)) : ℂ) := by
      rw [hmain]
    rw [e1, hident, e2, e3]
    push_cast
    ring
  have hterm1 : ‖(((apC * c0 - APmain * c0 : ℝ)) : ℂ)‖ = c0 * |apC - APmain| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have heq : apC * c0 - APmain * c0 = (apC - APmain) * c0 := by ring
    rw [heq, abs_mul, abs_of_nonneg hc0, mul_comm]
  have hterm3 : ‖((excC : ℂ))‖ = excC := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hexcnn]
  calc |splitC - main| = ‖(((splitC - main : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(((apC * c0 - APmain * c0 : ℝ)) : ℂ)‖ +
          ‖(2 * ℓ : ℂ)⁻¹ * (∑ j ∈ rest, S j)‖ + ‖((excC : ℂ))‖ := by
        rw [hdev]
        exact (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ = c0 * |apC - APmain| + ‖(2 * ℓ : ℂ)⁻¹ * (∑ j ∈ rest, S j)‖ + excC := by
        rw [hterm1, hterm3]

/-- **Per-level signed deviation bound for `M4`** (unconditional):
the middle term is the norm of the signed sum, not the sum of norms. -/
theorem abs_splitM4_sub_main_signed220SM {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    |(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤
      (ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ +
        (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) := by
  apply abs_deviation_signed220 hℓ.pos (Nat.cast_nonneg _)
  · have h := Finset.card_sdiff_add_card_inter
      (splitPrimesLe (M4 ℓ k) X) (E4' ℓ k)
    have hR : (((splitPrimesLe (M4 ℓ k) X).card : ℝ)) =
        (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) +
          (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) := by
      exact_mod_cast h.symm
    exact hR
  · exact elemSplit_M4_complex169 hℓ hk X
  · exact main4_eq169 h3
  · positivity

/-- **Per-level signed deviation bound for `Mk`** (unconditional). -/
theorem abs_splitMk_sub_main_signed220SM {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤
      (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ +
        (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) := by
  apply abs_deviation_signed220 hℓ.pos (Nat.cast_nonneg _)
  · have h := Finset.card_sdiff_add_card_inter
      (splitPrimesLe (Mk ℓ k) X) (Ek' ℓ k)
    have hR : (((splitPrimesLe (Mk ℓ k) X).card : ℝ)) =
        (((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) +
          (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) := by
      exact_mod_cast h.symm
    exact hR
  · exact elemSplit_Mk_complex169 hℓ hk X
  · exact maink_eq169 h3
  · positivity

/-- **Signed Kummer deviation at level `ℓ` (Phase 220):**
`kummerDev172` with the sum of norms replaced by the norm of the
signed sum.  Each signed term equals the corresponding real
split-count deviation in `elemSplit_M4/Mk_complex169` (hence is
choice-independent, unlike the individual norms). -/
noncomputable def kummerSignedDev220SM (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
      kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ +
    ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
      kummerCharSum169 X ℓ k (Ek' ℓ k) j‖

/-- **Named signed Kummer remainder (Phase 220; open):** the signed
Kummer deviation summed over `levelRange169 X` is `O(X/(logX)²)`.
Strictly weaker than `KummerCharRemainder172` (see
`KummerSignedRemainder220_of_KummerCharRemainder172SM` below). -/
def KummerSignedRemainder220SM (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, kummerSignedDev220SM X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- Combined per-level signed bound: corrected pair deviation ≤
`apDev172` (Phase 172 AP part) + signed Kummer part + exceptions. -/
theorem abs_split_pair_signed220 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (|(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
     |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|) ≤
      apDev172 X ℓ k + kummerSignedDev220SM X ℓ k +
        (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
        (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) := by
  have h1 := abs_splitM4_sub_main_signed220SM hℓ h3 hk X
  have h2 := abs_splitMk_sub_main_signed220SM hℓ h3 hk X
  unfold apDev172 kummerSignedDev220SM
  linarith [h1, h2]

/-- **Tier A assembly (signed):** `APDeviationHyp172 k` (Phase 172,
exact name) plus `KummerSignedRemainder220SM k` implies
`CorrectedAveragedChebotarev169 k` (Phase 169, exact name), via the
signed per-level bounds and `sum_exc_le169`.  The signed remainder
alone does not imply `KMNCharRemainder169` (whose summand contains
the norm sums); this corrected form is the true consumer. -/
theorem corrected169_of_APDeviation_signed220 {k : ℤ} (hk : k ≠ 0)
    (hAP : APDeviationHyp172 k) (hS : KummerSignedRemainder220SM k) :
    CorrectedAveragedChebotarev169 k := by
  classical
  obtain ⟨CAP, hCAP, XAP, hAPb⟩ := hAP
  obtain ⟨CS, hCS, XS, hSb⟩ := hS
  obtain ⟨Xe, hXe⟩ := sum_exc_le169 hk
  refine ⟨CAP + CS + 1, by linarith, max (max XAP XS) Xe, fun X hX => ?_⟩
  have hXAP : XAP ≤ X := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) hX)
  have hXS : XS ≤ X := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) hX)
  have hXeX : Xe ≤ X := le_trans (le_max_right _ _) hX
  calc (∑ ℓ ∈ levelRange169 X,
        (|(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|))
      ≤ ∑ ℓ ∈ levelRange169 X,
          (apDev172 X ℓ k + kummerSignedDev220SM X ℓ k +
            ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
              (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) := by
        apply Finset.sum_le_sum
        intro ℓ hℓmem
        obtain ⟨h3, -, hℓprime, -⟩ := mem_levelRange169.mp hℓmem
        have hstep := abs_split_pair_signed220 hℓprime h3 hk X
        refine hstep.trans_eq ?_
        ring
    _ = (∑ ℓ ∈ levelRange169 X, apDev172 X ℓ k) +
          (∑ ℓ ∈ levelRange169 X, kummerSignedDev220SM X ℓ k) +
          (∑ ℓ ∈ levelRange169 X,
            ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
              (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ CAP * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          CS * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (add_le_add (hAPb X hXAP) (hSb X hXS)) (hXe X hXeX)
    _ = (CAP + CS + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Tier A assembly (signed, small-range AP):**
`APDevSmallHyp172 k` (Phase 172, exact name) plus
`KummerSignedRemainder220SM k` implies
`CorrectedAveragedChebotarev169 k`, using the unconditional Phase 172
tail (`APDeviationHyp172_of_small172`). -/
theorem corrected169_of_APDevSmall_signed220SM {k : ℤ} (hk : k ≠ 0)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainder220SM k) :
    CorrectedAveragedChebotarev169 k :=
  corrected169_of_APDeviation_signed220 hk
    (APDeviationHyp172_of_small172 hAP) hS

/-- Triangle bound for one signed term:
`‖(2ℓ)⁻¹∑S_j‖ ≤ (2ℓ)⁻¹∑‖S_j‖` (the `hterm2` step of Phase 169). -/
theorem norm_signed_le220 {ℓ : ℕ} (_hℓ : 0 < ℓ) {rest : Finset ℕ}
    {S : ℕ → ℂ} :
    ‖(2 * ℓ : ℂ)⁻¹ * (∑ j ∈ rest, S j)‖ ≤
      (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ rest, ‖S j‖) := by
  rw [norm_mul, norm_inv]
  have hnorm2ℓ : ‖(2 * ℓ : ℂ)‖ = 2 * (ℓ : ℝ) := by
    rw [show (2 * ℓ : ℂ) = ((2 * ℓ : ℕ) : ℂ) by push_cast; ring]
    simp
  rw [hnorm2ℓ]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (by positivity)

/-- Per level, the signed deviation is at most the Phase 172 norm
deviation `kummerDev172`. -/
theorem kummerSignedDev220_le_kummerDev172SM {X ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℤ) :
    kummerSignedDev220SM X ℓ k ≤ kummerDev172 X ℓ k := by
  unfold kummerSignedDev220SM kummerDev172
  exact add_le_add (norm_signed_le220 hℓ) (norm_signed_le220 hℓ)

/-- **Strict weakening:** the norm remainder
`KummerCharRemainder172 k` implies the signed remainder
`KummerSignedRemainder220SM k`. -/
theorem KummerSignedRemainder220_of_KummerCharRemainder172SM {k : ℤ}
    (hKum : KummerCharRemainder172 k) :
    KummerSignedRemainder220SM k := by
  obtain ⟨C, hC, X₀, hbound⟩ := hKum
  refine ⟨C, hC, X₀, fun X hX => le_trans ?_ (hbound X hX)⟩
  apply Finset.sum_le_sum
  intro ℓ hℓmem
  have hℓprime : ℓ.Prime := (mem_levelRange169.mp hℓmem).2.2.1
  exact kummerSignedDev220_le_kummerDev172SM hℓprime.pos k

/-- `apDev172` is nonnegative (used to extract the Kummer part from
`KMNCharRemainder169`). -/
theorem apDev172_nonneg220 (X ℓ : ℕ) (k : ℤ) : 0 ≤ apDev172 X ℓ k := by
  unfold apDev172
  positivity

/-- The full Phase 169 norm remainder also implies the signed
remainder (extract the Kummer part levelwise, then weaken). -/
theorem KummerSignedRemainder220_of_KMNCharRemainder169 {k : ℤ}
    (h : KMNCharRemainder169 k) :
    KummerSignedRemainder220SM k := by
  obtain ⟨C, hC, X₀, hbound⟩ := h
  refine ⟨C, hC, X₀, fun X hX => le_trans ?_ (hbound X hX)⟩
  apply Finset.sum_le_sum
  intro ℓ hℓmem
  have hℓprime : ℓ.Prime := (mem_levelRange169.mp hℓmem).2.2.1
  have hle1 := kummerSignedDev220_le_kummerDev172SM (X := X) (ℓ := ℓ)
    hℓprime.pos k
  have hsplit := kmnSummand172_eq X ℓ k
  have hnn := apDev172_nonneg220 X ℓ k
  refine le_trans hle1 ?_
  rw [hsplit]
  linarith [hnn]

/-- **Pinpoint (signed):** `APDevSmallHyp172` + signed remainder
implies `¬AveragedChebotarevHypFour k` (Phase 134 original), via the
corrected form and `not_corrected_and_original169`. -/
theorem not_AveragedChebotarevHypFour_of_APDevSmall_signed220 {k : ℤ}
    (hk : k ≠ 0) (hAP : APDevSmallHyp172 k)
    (hS : KummerSignedRemainder220SM k) :
    ¬ AveragedChebotarevHypFour k :=
  fun hAC => not_corrected_and_original169 k
    ⟨corrected169_of_APDevSmall_signed220SM hk hAP hS, hAC⟩

/-- **Corrected terminal master with the signed remainder
(Phase 220):** finite side + `APDevSmallHyp172 k` +
`KummerSignedRemainder220SM k` + `SignedEquidHypFour k` + `AbcPow10`
imply `(A k).Infinite`, by the Phase 171 chain with the signed
corrected implication in place of `KMNCharRemainder169`.  Conditional
on the named open hypotheses; no infinitude is claimed. -/
theorem A_infinite_of_APDevSmall_KummerSigned_SignedEquid_abc220 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainder220SM k)
    (hsigned : SignedEquidHypFour k) (habc : AbcPow10) :
    (A k).Infinite := by
  have hUBAvg : UBAveragedHypFour k :=
    UBAveragedHypFour_of_corrected169 hk0 hk1 hkm1
      (corrected169_of_APDevSmall_signed220SM hk0 hAP hS)
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hweak : WeakSignedEquidFour168 k (1 / 2) :=
    (signedEquidHypFour_iff_weakHalf168 k).mp hsigned
  exact A_infinite_of_UBAvg_abcPow10_weakSigned168 (by norm_num) hk1 hkm1 hk0
    hkeven hsplit hUBAvg habc hweak

/-- **Signed master at `k = 6`:** finite side discharged; conditional
on `APDevSmallHyp172 6`, `KummerSignedRemainder220SM 6`,
`SignedEquidHypFour 6`, and `AbcPow10` (all open). -/
theorem A_six_infinite_of_APDevSmall_KummerSigned_SignedEquid_abc220
    (hAP : APDevSmallHyp172 (6 : ℤ))
    (hS : KummerSignedRemainder220SM (6 : ℤ))
    (hsigned : SignedEquidHypFour (6 : ℤ)) (habc : AbcPow10) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_APDevSmall_KummerSigned_SignedEquid_abc220 (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩
    (HrAll_of_HrOne hrOne_six) deltaBasePosFour_six hAP hS hsigned habc

/-- **Signed master at `k = 10`:** finite side discharged; conditional
on `APDevSmallHyp172 10`, `KummerSignedRemainder220SM 10`,
`SignedEquidHypFour 10`, and `AbcPow10` (all open). -/
theorem A_ten_infinite_of_APDevSmall_KummerSigned_SignedEquid_abc220
    (hAP : APDevSmallHyp172 (10 : ℤ))
    (hS : KummerSignedRemainder220SM (10 : ℤ))
    (hsigned : SignedEquidHypFour (10 : ℤ)) (habc : AbcPow10) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_APDevSmall_KummerSigned_SignedEquid_abc220 (by norm_num)
    (by norm_num) (by norm_num) ⟨5, by norm_num⟩
    (HrAll_of_HrOne hrOne_ten) deltaBasePosFour_ten hAP hS hsigned habc

/-! ## 6. Stretch: unconditional `¬AveragedChebotarevHypFour` at `ℓ = 3`

Assembly: Phase 90 counting (`idealCountingHyp_proved`) → Phase 79
PIT (`primeIdealTheoremHyp_of_idealCountingHyp`) → Phase 45 isolation
(`tendsto_split_density`) at the fixed field `M4 3 k`, once its exact
degree `6` is known, plus Phase 170's AP count
(`tendsto_apFinset169_three170` / `apFinset169_three_card_lower170`
route).  The output is `ℓ3SplitLowerHyp170 k`, hence
`¬AveragedChebotarevHypFour k` for `k ≠ 0` with no remaining named
hypothesis. -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
set_option linter.style.haveILetI false in
/-- **Exact degree `[M4 3 k : ℚ] = 6`** (upper bound new here):
`le_finrank_M4` gives `≥ 3·2`; for `≤`, with `β = α² ∈ Falpha`
(`α = alphaFa 3 1 k`), `α³ = ±2` (since `(α³)² = α⁶ = 4`), so
`α = α³/β ∈ Fcyc⟮β⟯`, i.e. `Fcyc⟮β⟯ = Falpha` over `Fcyc`, and
`[Fcyc⟮β⟯ : Fcyc] = 3` by `finrank_adjoin_prime_pow_order`
(`4` is not a cube in `Fcyc`, `not_exists_pow_four_fcyc`).  Tower
with `[Fcyc : ℚ] = φ(6) = 2` gives `6`. -/
theorem finrank_M4_three220 {k : ℤ} (_hk : k ≠ 0) :
    Module.finrank ℚ (M4 3 k) = 6 := by
  classical
  show Module.finrank ℚ (Falpha 3 1 k) = 6
  have hℓ0 : (3 : ℕ) ≠ 0 := by norm_num
  haveI : NumberField (Fcyc 3 1 k) := numberField_fcyc hℓ0 one_ne_zero k
  -- primitive cube root of unity in Fcyc: ζ²
  set zF : Fcyc 3 1 k :=
    ⟨zetaK 3 1 k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ with hzF
  have hzprim : IsPrimitiveRoot zF (2 * Nat.lcm 3 1) :=
    isPrimitiveRoot_subtype (zetaK_prim hℓ0 one_ne_zero k)
  have hη : IsPrimitiveRoot (zF ^ 2) 3 :=
    hzprim.pow (by rw [Nat.lcm_one_right]; omega) (by rw [Nat.lcm_one_right])
  set y : Falpha 3 1 k := alphaFa 3 1 k ^ 2 with hydef
  have hy_pow : y ^ 3 = algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (4 : Fcyc 3 1 k) := by
    rw [hydef, ← pow_mul]
    exact alphaFa_pow_two_mul hℓ0 k
  have hy_int : IsIntegral (Fcyc 3 1 k) y := by
    have h1 : IsIntegral ℤ (alphaFa 3 1 k ^ 2) :=
      (isIntegral_alphaFa 3 1 hℓ0 k).pow 2
    exact h1.tower_top
  have hy0 : y ≠ 0 := by
    intro hy
    rw [hy, zero_pow (by norm_num : (3 : ℕ) ≠ 0)] at hy_pow
    have h4 : (4 : Fcyc 3 1 k) ≠ 0 := by norm_num
    exact h4 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mp
      hy_pow.symm)
  have hα0 : alphaFa 3 1 k ≠ 0 := by
    intro hα
    apply hy0
    rw [hydef, hα, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  -- α³ = ±2 in Falpha, since (α³)² = α⁶ = 4 = (algebraMap 2)²
  have hα3 : alphaFa 3 1 k ^ 3 =
        algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (2 : Fcyc 3 1 k) ∨
      alphaFa 3 1 k ^ 3 =
        -algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (2 : Fcyc 3 1 k) := by
    have hsq : (alphaFa 3 1 k ^ 3) ^ 2 =
        (algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (2 : Fcyc 3 1 k)) ^ 2 := by
      calc (alphaFa 3 1 k ^ 3) ^ 2 = alphaFa 3 1 k ^ (2 * 3) := by
            rw [← pow_mul]
        _ = algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (4 : Fcyc 3 1 k) :=
            alphaFa_pow_two_mul hℓ0 k
        _ = (algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (2 : Fcyc 3 1 k)) ^ 2 := by
            rw [← map_pow]
            norm_num
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hαmem : alphaFa 3 1 k ∈
      IntermediateField.adjoin (Fcyc 3 1 k) {y} := by
    have heqα : alphaFa 3 1 k ^ 3 = y * alphaFa 3 1 k := by
      rw [hydef]; ring
    have hαeq : alphaFa 3 1 k = alphaFa 3 1 k ^ 3 / y := by
      rw [heqα]
      exact (mul_div_cancel_left₀ (alphaFa 3 1 k) hy0).symm
    rw [hαeq]
    apply div_mem
    · rcases hα3 with h | h
      · rw [h]
        exact (IntermediateField.adjoin (Fcyc 3 1 k) {y}).algebraMap_mem 2
      · rw [h]
        exact neg_mem ((IntermediateField.adjoin (Fcyc 3 1 k) {y}).algebraMap_mem 2)
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hadj_top : IntermediateField.adjoin (Fcyc 3 1 k) {y} = ⊤ := by
    apply le_antisymm le_top
    calc (⊤ : IntermediateField (Fcyc 3 1 k) (Falpha 3 1 k))
        = IntermediateField.adjoin (Fcyc 3 1 k) {alphaFa 3 1 k} :=
          (adjoin_alphaFa_eq_top 3 1 hℓ0 k).symm
      _ ≤ IntermediateField.adjoin (Fcyc 3 1 k) {y} :=
          IntermediateField.adjoin_le_iff.mpr
            (Set.singleton_subset_iff.mpr hαmem)
  have hfin_y : Module.finrank (Fcyc 3 1 k)
      (IntermediateField.adjoin (Fcyc 3 1 k) {y}) = 3 := by
    rw [finrank_adjoin_prime_pow_order (by norm_num : Nat.Prime 3)
      (by norm_num : (4 : Fcyc 3 1 k) ≠ 0)
      (zF ^ 2) hη hy_int hy_pow,
      ite_eq_right (not_exists_pow_four_fcyc (by norm_num) (le_refl 3) k)]
  have hfin_step : Module.finrank (Fcyc 3 1 k) (Falpha 3 1 k) = 3 := by
    rw [← IntermediateField.finrank_top', ← hadj_top]
    exact hfin_y
  have hfcyc : Module.finrank ℚ (Fcyc 3 1 k) = 2 := by
    rw [finrank_fcyc hℓ0 one_ne_zero k, Nat.lcm_one_right]
    exact totient_two_mul_eq_sub_one (by norm_num) (le_refl 3)
  have htower : Module.finrank ℚ (Falpha 3 1 k) =
      Module.finrank ℚ (Fcyc 3 1 k) *
        Module.finrank (Fcyc 3 1 k) (Falpha 3 1 k) :=
    (Module.finrank_mul_finrank ℚ (Fcyc 3 1 k) (Falpha 3 1 k)).symm
  rw [htower, hfcyc, hfin_step]

/-- **PIT for `M4 3 k`, unconditional:** Phase 90 ideal counting
(`idealCountingHyp_proved`, every number field) through Phase 79
(`primeIdealTheoremHyp_of_idealCountingHyp`) at `θ = 1 - 1/[K:ℚ] < 1`. -/
theorem primeIdealTheoremHyp_M4_three220 (k : ℤ) :
    PrimeIdealTheoremHyp (M4 3 k) := by
  have hdpos : 0 < Module.finrank ℚ (M4 3 k) := Module.finrank_pos
  have hinv : (0 : ℝ) < ((Module.finrank ℚ (M4 3 k) : ℝ))⁻¹ :=
    inv_pos.mpr (by exact_mod_cast hdpos)
  have hθ : (1 - ((Module.finrank ℚ (M4 3 k) : ℝ))⁻¹) < 1 := by linarith
  exact primeIdealTheoremHyp_of_idealCountingHyp (M4 3 k) hθ
    (idealCountingHyp_proved (M4 3 k))

set_option linter.style.haveILetI false in
/-- **Split density of `M4 3 k`, unconditional:** Phase 45 isolation
(`tendsto_split_density`, PIT + Galois) with exact degree `6`:
`#splitPrimesLe (M4 3 k) X / π(X) → 1/6`. -/
theorem tendsto_splitM4_three_density220 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (M4 3 k) X).card : ℝ) /
        (Nat.primeCounting X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) := by
  haveI : IsGalois ℚ (M4 3 k) := isGalois_M4 (by norm_num) hk
  have h := tendsto_split_density (M4 3 k) (primeIdealTheoremHyp_M4_three220 k)
  simpa [finrank_M4_three220 hk] using h

/-- **Split count asymptotic at `ℓ = 3`, unconditional:**
`#splitPrimesLe (M4 3 k) X · log X / X → 1/6`, by multiplying the
density by `π(X)·logX/X → 1` (`tendsto_primeCounting_mul_log_div_nat`). -/
theorem tendsto_splitM4_three_mul_log_div220 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (M4 3 k) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) := by
  have hprod := (tendsto_splitM4_three_density220 hk).mul
    tendsto_primeCounting_mul_log_div_nat
  have heq : (fun X : ℕ => (((splitPrimesLe (M4 3 k) X).card : ℝ) /
        (Nat.primeCounting X : ℝ)) *
        ((Nat.primeCounting X : ℝ) * Real.log (X : ℝ) / (X : ℝ))) =ᶠ[Filter.atTop]
      (fun X : ℕ => ((splitPrimesLe (M4 3 k) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with X hX
    have hπ : 0 < Nat.primeCounting X := by
      have h2 : Nat.primeCounting 2 = 1 := by decide
      have h3 := Nat.monotone_primeCounting hX
      omega
    have hπne : (Nat.primeCounting X : ℝ) ≠ 0 := by exact_mod_cast hπ.ne'
    field_simp
  refine Filter.Tendsto.congr' heq ?_
  simpa using hprod

/-- **Unconditional `ℓ3SplitLowerHyp170` (`k ≠ 0`):** eventually
`#splitPrimesLe (M4 3 k) X ≥ (1/6 - 1/100)·X/logX`, from the density
`→ 1/6` above (threshold `47/300 < 1/6`).  This discharges the named
Phase 170 lower bound with no character-sum hypothesis: the
fixed-field PIT route replaces cubic reciprocity at `ℓ = 3`. -/
theorem ℓ3SplitLowerHyp170_of_density220 {k : ℤ} (hk : k ≠ 0) :
    ℓ3SplitLowerHyp170 k := by
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      (47 / 300 : ℝ) < ((splitPrimesLe (M4 3 k) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ) :=
    (tendsto_splitM4_three_mul_log_div220 hk).eventually
      (Ioi_mem_nhds (by norm_num : (47 / 300 : ℝ) < 1 / 6))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (hev.and (Filter.eventually_ge_atTop 2))
  refine ⟨max X₁ 2, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hgt, -⟩ := hX₁ X hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have heq1 : (1 / 6 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
      ((47 / 300 : ℝ) * (X : ℝ)) / Real.log (X : ℝ) := by ring
  rw [heq1, div_le_iff₀ hlogpos]
  have hgt2 : (47 / 300 : ℝ) * (X : ℝ) <
      ((splitPrimesLe (M4 3 k) X).card : ℝ) * Real.log (X : ℝ) := by
    have h := (lt_div_iff₀ hXpos).mp hgt
    linarith [h]
  linarith [hgt2]

/-- **Stretch headline (unconditional):**
`¬AveragedChebotarevHypFour k` for every `k ≠ 0` (Phase 134 original
definition), via the unconditional `ℓ = 3` split lower bound and
Phase 170's `not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170`.
No cubic reciprocity and no named remainder hypothesis is used. -/
theorem not_AveragedChebotarevHypFour220 {k : ℤ} (hk : k ≠ 0) :
    ¬ AveragedChebotarevHypFour k :=
  not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170 k
    (ℓ3SplitLowerHyp170_of_density220 hk)

end ProofGen.Erdos479
