module

public import ProofGen.Erdos479.Phase133Hilbert
public import ProofGen.Erdos479.Phase26LSQ

/-!
# Erdős Problem 479: Phase 138 — SignedEquid Second-Moment Attempt

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Target: `SignedEquidHypFour k` (eventually `nuSumFour ≥ mainFour / 2`,
Phase 22), in the Phase 24 character form
`AvgCharSumFour = ↑(nuSum − main)` and the Phase 25 double-sum form.
Phase 130 numerics were inconclusive; `mainFour` grows only
doubly-logarithmically. Phase 26 proved the plain second-moment barrier:
Cauchy–Schwarz over the admissible primes loses `√N_X`, where
`N_X = #(admLeFour k X)`. This module attempts, in order, the sharp-sieve
double-sum route (A), an explicit moment-hypothesis reduction (B), and a
formal barrier quantification (C).

## (A) Sharp-sieve double sum: precise assessment (grouped identity proved)

Regrouping over `q` first does **not** produce a single coefficient
sequence to which `largeSieve_prim_sharp` (Phase 133:
`Σ_{d≤Q} Σ^*_χ ‖Σ_{n≤N} a_n χ(n)‖² ≤ 8(N+Q²) Σ ‖a_n‖²`) applies.
The obstruction is visible already after grouping admissible primes by
modulus and discrete logarithm: for a fixed pair `(ℓ, a)`, the `q`-sum
over the group `{p : ordFour p = ℓ, discLogFour k p = a}` has
coefficients `groupCoeffFour k X ℓ a q`
(`#{p in group : q ∈ bigPrimeDivsFour k p}`) that are independent of `χ`
— this rearrangement is proved below as
`group_double_sum_eq_coeff_sum` (and its `Icc` form) — but the
coefficients still depend on the group `(ℓ, a)`. Applying the sharp
sieve group-by-group (wrapper `group_coeff_largeSieve_le`) and summing
over all groups `(ℓ, a)` gives a bound whose right-hand side is a sum
of cross-collision counts `Σ_q (groupCoeff)²`
(`Σ_{p,p' ∈ group} #{(q,q') : q≡i q'}`-type terms), i.e. exactly a
second-moment quantity of the kind Phase 26 already controls by
`PairsSumFour`. There is no gain: the sieve is applied once per group
with a different sequence each time, so the `8(N+Q²)` factor is paid
per group. Grouping instead by conductor `d ∣ ordFour p` and
`A ≡ discLogFour (mod d)` (via Phase 131's primitive decomposition)
leaves the same problem one level down: the coefficient for a primitive
`χ mod d` is a weighted count
`Σ_{p : d ∣ ordFour p, discLog ≡ A (mod d), q | 4^p − k} φ(ordFour p)⁻¹`,
which depends on `(d, A, q)` — because the support condition
`q ∣ 4^p − k`, the constraint `d ∣ ord_p(4)`, and the weight
`φ(ord_p(4))⁻¹` all vary with `p`. No modulus-independent sequence
`a_q` reproduces the signed error. **Route (A) in its single-sequence
form therefore does not apply; no unconditional discharge is claimed.**

## (B) Reduction to an explicit moment hypothesis (proved implication)

The weakest hypothesis that the (proved) Cauchy–Schwarz argument needs
is stated at exactly the strength that argument consumes. Per prime,
Cauchy–Schwarz over `χ ≠ 1 (mod d_p)` gives (Phase 26 pattern, kept in
second-moment form here)
`|ν_p − main_p|² ≤ (φ(d_p) − 1) · Σ_{χ≠1} |T_p(χ)|² / φ(d_p)²`,
where by erased Parseval (Phase 26 `sum_norm_sq_erase_four`)
`Σ_{χ≠1} |T_p(χ)|² / φ(d_p)² = pairs_p / φ(d_p) − main_p²`.
Note the unweighted sum `Σ_p pairs_p / φ(d_p)` alone does **not**
control the defect: the per-prime Cauchy–Schwarz costs the factor
`(φ(d_p) − 1)`, which is unbounded, and the sharper pointwise bound
`|ν_p − main_p|² ≤ pairs_p / φ(d_p) − main_p²` is false (Phase 26).
Define `weightedCharSecondMomentFour` as the sum of the
`(φ_p − 1)`-weighted per-prime second moments and

`SecondMomentHypFour k : ∃ X₀, ∀ X ≥ X₀,
  N_X · weightedCharSecondMomentFour k X ≤ (mainFour k X / 2)²`.

Then `signedEquidFour_of_secondMomentHypFour` proves
`SecondMomentHypFour k → SignedEquidHypFour k`, via exactly two
Cauchy–Schwarz steps: over `χ` (per prime, factor `φ_p − 1`, absorbed
in the weighted moment) and over `p ≤ X` (factor `N_X`, absorbed in the
hypothesis). Honest labelling: this is a repackaging at the strength the
CS step needs, **not** a discharge. At natural scale the weighted
moment is comparable to `PairsSumFour ≥ Σ_p ω_p ≥ mainFour` (proved
below), whereas the hypothesis needs it `≤ main² / (4 N_X)`; since
`mainFour` grows doubly-logarithmically and `N_X → ∞` along the
admissible sequence, the required strength is far beyond the natural
second-moment scale — the hypothesis should be read as making the
Phase 26 loss exact, not as a plausible analytic input. The same
implication is also proved with `PairsSumFour` in place of the weighted
moment (`PairsSecondMomentHypFour`, via Phase 26's
`defectSqFour_le`), which is the form closest to Phase 26's barrier
statement `‖AvgCharSum‖² ≤ N_X · PairsSum`.

## (C) Barrier formalization (CS loss quantified, and sharp)

`signedEquidFour_of_defectSq_le_of_eventual` proves: any bound
`defectSqFour k X ≤ B X` (with `defectSqFour = Σ_p |ν_p − main_p|²`)
yields `SignedEquidHypFour` provided eventually
`N_X · B X ≤ (mainFour k X / 2)²` — i.e. `B = O(main² / N_X)` with
constant `1/4`, and in particular if `B = o(main² / N_X)`
(`signedEquidFour_of_defectSq_isLittleO_mainSq_div_card`).
The loss is not an artifact of a weak CS proof:
`norm_sum_sq_eq_card_mul_sum_norm_sq_const` shows Cauchy–Schwarz over
`p` is an equality for constant sequences, so from a second-moment
bound alone no better factor is available in general.
Finally `card_le_mainFour_div_four_of_pairs_bound` quantifies the
PairsSum route concretely: since `mainFour ≤ PairsSumFour` (proved via
the diagonal `ω_p ≤ pairs_p`), the Phase 26 bound
`N_X · PairsSum ≤ (main/2)²` can hold (with `main > 0`) only in the
regime `N_X ≤ mainFour / 4`.

**Outcome: (B) reduction with proved implication, plus (C) barrier.
(A) assessed and blocked in single-sequence form (grouped identity
proved). `SignedEquidHypFour` is not discharged.**
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Per-prime second moment over nonprincipal characters (base 4):
`Σ_{χ≠1} ‖T_p(χ)‖² / φ(d_p)²`. -/
noncomputable def charSecondMomentTermFour (k : ℤ) (p : ℕ) : ℝ :=
  (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
    ‖charSumFour k p χ‖ ^ 2) / (Nat.totient (ordFour p) : ℝ) ^ 2

/-- Weighted second moment: `Σ_p (φ(d_p) − 1) · (per-prime second moment)`.
The `(φ_p − 1)` factor is the exact price of Cauchy–Schwarz over `χ ≠ 1`. -/
noncomputable def weightedCharSecondMomentFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, ((Nat.totient (ordFour p) : ℝ) - 1) *
    charSecondMomentTermFour k p

/-- **Second-moment hypothesis (base 4), at exactly CS-needed strength:**
eventually `N_X · weightedSecondMoment ≤ (main / 2)²`. Weaker than the
`o(main² / N_X)` little-o form; still far stronger than natural scale.
Not discharged — see module doc. -/
def SecondMomentHypFour (k : ℤ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X ≤
      (mainFour k X / 2) ^ 2

/-- PairsSum form of the second-moment hypothesis (Phase 26 quantity):
eventually `N_X · PairsSumFour ≤ (main / 2)²`. -/
def PairsSecondMomentHypFour (k : ℤ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ((admLeFour k X).card : ℝ) * PairsSumFour k X ≤ (mainFour k X / 2) ^ 2

/-- Admissible primes `≤ X` in one `(modulus, discrete-log)` group. -/
noncomputable def admGroupFour (k : ℤ) (X ℓ a : ℕ) : Finset ℕ :=
  (admLeFour k X).filter (fun p => ordFour p = ℓ ∧ discLogFour k p = a)

/-- Group-local `q`-coefficient: number of group primes `p` with
`q ∈ bigPrimeDivsFour k p`. Depends on the group `(ℓ, a)` — this is the
(A)-obstruction made precise. -/
noncomputable def groupCoeffFour (k : ℤ) (X ℓ a q : ℕ) : ℕ :=
  ((admGroupFour k X ℓ a).filter (fun p => q ∈ bigPrimeDivsFour k p)).card

theorem mem_admGroupFour_iff {k : ℤ} {X ℓ a p : ℕ} :
    p ∈ admGroupFour k X ℓ a ↔
      p ∈ admLeFour k X ∧ ordFour p = ℓ ∧ discLogFour k p = a := by
  simp [admGroupFour]

/-- The main term is nonnegative (sum of nonnegative terms). -/
theorem mainFour_nonneg138 (k : ℤ) (X : ℕ) : 0 ≤ mainFour k X := by
  unfold mainFour
  exact Finset.sum_nonneg (fun p _ => by
    unfold mainTermFour; positivity)

/-- Erased Parseval in second-moment form (base 4):
`Σ_{χ≠1} ‖T_p(χ)‖² / φ² = pairs_p / φ − main_p²`. -/
theorem charSecondMomentTermFour_eq {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    charSecondMomentTermFour k p =
      (pairsCardFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ) -
        (mainTermFour k p) ^ 2 := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφ : (Nat.totient (ordFour p) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
  unfold charSecondMomentTermFour mainTermFour
  rw [sum_norm_sq_erase_four hp]
  field_simp

/-- Per-prime weighted second moment is at most the collision count:
`(φ − 1) · (pairs/φ − main²) ≤ pairs`. -/
theorem weightedTermFour_le_pairsCardFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    ((Nat.totient (ordFour p) : ℝ) - 1) * charSecondMomentTermFour k p ≤
      (pairsCardFour k p : ℝ) := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  have hφ1 : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  rw [charSecondMomentTermFour_eq hp]
  have hpairs : (0 : ℝ) ≤ (pairsCardFour k p : ℝ) := by positivity
  have hsq : (0 : ℝ) ≤ (mainTermFour k p) ^ 2 := by positivity
  calc ((Nat.totient (ordFour p) : ℝ) - 1) *
        ((pairsCardFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ) -
          (mainTermFour k p) ^ 2)
      ≤ ((Nat.totient (ordFour p) : ℝ) - 1) *
          ((pairsCardFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = (pairsCardFour k p : ℝ) *
          (((Nat.totient (ordFour p) : ℝ) - 1) / (Nat.totient (ordFour p) : ℝ)) := by
        ring
    _ ≤ (pairsCardFour k p : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by
          rw [div_le_one hφposR]; linarith) hpairs
    _ = (pairsCardFour k p : ℝ) := mul_one _

/-- Summed: weighted second moment `≤ PairsSumFour` (Phase 26 quantity). -/
theorem weightedCharSecondMomentFour_le_pairsSumFour (k : ℤ) (X : ℕ) :
    weightedCharSecondMomentFour k X ≤ PairsSumFour k X := by
  unfold weightedCharSecondMomentFour PairsSumFour
  exact Finset.sum_le_sum (fun p hp =>
    weightedTermFour_le_pairsCardFour (mem_admLeFour_iff.mp hp).2)

/-- **CS over `χ` (per prime):** `|ν_p − main_p|² ≤ (φ_p − 1) · SM_p`,
where `SM_p` is the per-prime second moment. This is the Phase 26 CS
step stopped before crude bounding by `pairs_p`. -/
theorem norm_err_sq_le_weightedTermFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    ‖(((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ)‖ ^ 2 ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) * charSecondMomentTermFour k p := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφpos_nat : 0 < Nat.totient (ordFour p) := Nat.totient_pos.mpr hdpos
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast hφpos_nat
  have hid := nuFour_sub_mainTermFour_eq hp
  have hcs : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ‖ ^ 2 ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          ‖charSumFour k p χ‖ ^ 2 := by
    have hcard : (Finset.univ.erase
        (1 : DirichletCharacter ℂ (ordFour p))).card =
        Nat.totient (ordFour p) - 1 := by
      haveI : NeZero (ordFour p) := ⟨hdpos.ne'⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hcardtot : Fintype.card (DirichletCharacter ℂ (ordFour p)) =
          Nat.totient (ordFour p) := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _
      rw [hcardtot]
    have h := norm_sum_sq_le_card_mul_sum_norm_sq
      (Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)))
      (fun χ => χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ)
    rw [hcard] at h
    simp only [Nat.cast_sub hφpos_nat, Nat.cast_one] at h
    refine le_trans h ?_
    apply mul_le_mul_of_nonneg_left _ (by
      have h1 : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
        exact_mod_cast hφpos_nat
      linarith)
    apply Finset.sum_le_sum
    intro χ _
    rw [norm_mul, mul_pow]
    calc ‖χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹)‖ ^ 2 *
          ‖charSumFour k p χ‖ ^ 2
        ≤ 1 * ‖charSumFour k p χ‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
      _ = ‖charSumFour k p χ‖ ^ 2 := one_mul _
  rw [hid, norm_mul, norm_inv]
  have hnormφ : ‖((Nat.totient (ordFour p) : ℂ))‖ =
      (Nat.totient (ordFour p) : ℝ) := by
    simp
  rw [hnormφ, mul_pow]
  calc ((Nat.totient (ordFour p) : ℝ))⁻¹ ^ 2 *
        ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) *
            charSumFour k p χ‖ ^ 2
      ≤ ((Nat.totient (ordFour p) : ℝ))⁻¹ ^ 2 *
          (((Nat.totient (ordFour p) : ℝ) - 1) *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
              ‖charSumFour k p χ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((Nat.totient (ordFour p) : ℝ) - 1) * charSecondMomentTermFour k p := by
        unfold charSecondMomentTermFour
        rw [div_eq_inv_mul, inv_pow]
        ring

/-- Summed defect bound in weighted-moment form:
`Σ_p |ν_p − main_p|² ≤ weightedCharSecondMomentFour`. -/
theorem defectSqFour_le_weightedCharSecondMomentFour (k : ℤ) (X : ℕ) :
    defectSqFour k X ≤ weightedCharSecondMomentFour k X := by
  unfold defectSqFour weightedCharSecondMomentFour
  exact Finset.sum_le_sum (fun p hp =>
    norm_err_sq_le_weightedTermFour (mem_admLeFour_iff.mp hp).2)

/-- **CS over `p` (sharp form in terms of the defect):**
`‖AvgCharSum‖² ≤ N_X · defectSqFour`. -/
theorem norm_AvgCharSumFour_sq_le_card_mul_defectSqFour (k : ℤ) (X : ℕ) :
    ‖AvgCharSumFour k X‖ ^ 2 ≤
      ((admLeFour k X).card : ℝ) * defectSqFour k X := by
  have hsum : AvgCharSumFour k X =
      ∑ p ∈ admLeFour k X, (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ) := by
    rw [← cast_nuSumFour_sub_mainFour_eq]
    unfold nuSumFour mainFour
    push_cast
    rw [Finset.sum_sub_distrib]
  rw [hsum]
  refine le_trans (norm_sum_sq_le_card_mul_sum_norm_sq _ _) ?_
  rfl

/-- **CS over `p` in weighted-moment form:**
`‖AvgCharSum‖² ≤ N_X · weightedCharSecondMomentFour`. -/
theorem norm_AvgCharSumFour_sq_le_weightedCharSecondMomentFour (k : ℤ) (X : ℕ) :
    ‖AvgCharSumFour k X‖ ^ 2 ≤
      ((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X := by
  refine le_trans (norm_AvgCharSumFour_sq_le_card_mul_defectSqFour k X) ?_
  exact mul_le_mul_of_nonneg_left
    (defectSqFour_le_weightedCharSecondMomentFour k X) (by positivity)

/-- Eventual `‖AvgCharSum‖ ≤ main/2` implies `SignedEquidHypFour`:
`AvgCharSum` is the cast of the real `νSum − main`, so its norm bounds
the one-sided defect. -/
theorem signedEquidFour_of_eventually_norm_AvgCharSum_le {k : ℤ}
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ‖AvgCharSumFour k X‖ ≤ mainFour k X / 2) :
    SignedEquidHypFour k := by
  obtain ⟨X₀, hX₀⟩ := h
  refine ⟨X₀, fun X hX => ?_⟩
  have hnorm := hX₀ X hX
  rw [← cast_nuSumFour_sub_mainFour_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hge : -(mainFour k X / 2) ≤ nuSumFour k X - mainFour k X :=
    le_trans (neg_le_neg hnorm) (neg_abs_le _)
  linarith

/-- **(B) Proved reduction:** `SecondMomentHypFour k → SignedEquidHypFour k`.
Exact CS steps: over `χ` per prime (absorbed in the weighted moment) and
over `p ≤ X` (factor `N_X`, absorbed in the hypothesis). No discharge. -/
theorem signedEquidFour_of_secondMomentHypFour {k : ℤ}
    (h : SecondMomentHypFour k) : SignedEquidHypFour k := by
  apply signedEquidFour_of_eventually_norm_AvgCharSum_le
  obtain ⟨X₀, hX₀⟩ := h
  refine ⟨X₀, fun X hX => ?_⟩
  have hsq : ‖AvgCharSumFour k X‖ ^ 2 ≤ (mainFour k X / 2) ^ 2 :=
    le_trans (norm_AvgCharSumFour_sq_le_weightedCharSecondMomentFour k X)
      (hX₀ X hX)
  calc ‖AvgCharSumFour k X‖ = Real.sqrt (‖AvgCharSumFour k X‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((mainFour k X / 2) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = mainFour k X / 2 :=
        Real.sqrt_sq (by linarith [mainFour_nonneg138 k X])

/-- **(C) Barrier quantification:** any defect bound `defectSqFour ≤ B`
yields `SignedEquidHypFour` if eventually `N_X · B X ≤ (main/2)²` —
the exact strength the `p`-Cauchy–Schwarz step consumes. -/
theorem signedEquidFour_of_defectSq_le_of_eventual {k : ℤ} {B : ℕ → ℝ}
    (hB : ∀ X : ℕ, defectSqFour k X ≤ B X)
    (hkey : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((admLeFour k X).card : ℝ) * B X ≤ (mainFour k X / 2) ^ 2) :
    SignedEquidHypFour k := by
  apply signedEquidFour_of_eventually_norm_AvgCharSum_le
  obtain ⟨X₀, hX₀⟩ := hkey
  refine ⟨X₀, fun X hX => ?_⟩
  have hsq : ‖AvgCharSumFour k X‖ ^ 2 ≤ (mainFour k X / 2) ^ 2 := by
    calc ‖AvgCharSumFour k X‖ ^ 2
        ≤ ((admLeFour k X).card : ℝ) * defectSqFour k X :=
          norm_AvgCharSumFour_sq_le_card_mul_defectSqFour k X
      _ ≤ ((admLeFour k X).card : ℝ) * B X :=
          mul_le_mul_of_nonneg_left (hB X) (by positivity)
      _ ≤ (mainFour k X / 2) ^ 2 := hX₀ X hX
  calc ‖AvgCharSumFour k X‖ = Real.sqrt (‖AvgCharSumFour k X‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((mainFour k X / 2) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = mainFour k X / 2 :=
        Real.sqrt_sq (by linarith [mainFour_nonneg138 k X])

/-- **(C) Little-o form:** `defectSqFour ≤ B` with
`B = o(main² / N_X)` implies `SignedEquidHypFour`. -/
theorem signedEquidFour_of_defectSq_isLittleO_mainSq_div_card {k : ℤ} {B : ℕ → ℝ}
    (hB : ∀ X : ℕ, defectSqFour k X ≤ B X)
    (hBo : Asymptotics.IsLittleO Filter.atTop B
      (fun X => (mainFour k X) ^ 2 / ((admLeFour k X).card : ℝ))) :
    SignedEquidHypFour k := by
  have hev : ∀ᶠ X in Filter.atTop, ‖B X‖ ≤ (1 / 4 : ℝ) *
      ‖(mainFour k X) ^ 2 / ((admLeFour k X).card : ℝ)‖ :=
    Asymptotics.isLittleO_iff.mp hBo (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  apply signedEquidFour_of_defectSq_le_of_eventual hB
  refine ⟨X₀, fun X hX => ?_⟩
  have hnorm := hX₀ X hX
  have hdefnn : (0 : ℝ) ≤ defectSqFour k X := by
    unfold defectSqFour
    exact Finset.sum_nonneg (fun p _ => by positivity)
  have hBnn : (0 : ℝ) ≤ B X := le_trans hdefnn (hB X)
  rw [Real.norm_eq_abs, abs_of_nonneg hBnn] at hnorm
  by_cases hcard : ((admLeFour k X).card : ℝ) = 0
  · rw [hcard]
    simp [sq_nonneg (mainFour k X / 2)]
  · have hcardpos : (0 : ℝ) < ((admLeFour k X).card : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((admLeFour k X).card : ℝ) := by positivity
      exact lt_of_le_of_ne hnn (Ne.symm hcard)
    have hRHS : ‖(mainFour k X) ^ 2 / ((admLeFour k X).card : ℝ)‖ =
        (mainFour k X) ^ 2 / ((admLeFour k X).card : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact div_nonneg (by positivity) hcardpos.le
    rw [hRHS] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm hcardpos.le
    refine le_trans hmul ?_
    have heq : ((admLeFour k X).card : ℝ) *
        ((1 / 4) * ((mainFour k X) ^ 2 / ((admLeFour k X).card : ℝ))) =
        (mainFour k X / 2) ^ 2 := by
      field_simp
      ring
    rw [heq]

/-- **(B/C) PairsSum form:** `PairsSecondMomentHypFour → SignedEquidHypFour`,
via Phase 26 `defectSqFour_le` and the quantified barrier lemma. -/
theorem signedEquidFour_of_pairsSecondMomentHypFour {k : ℤ}
    (h : PairsSecondMomentHypFour k) : SignedEquidHypFour k :=
  signedEquidFour_of_defectSq_le_of_eventual (B := PairsSumFour k)
    (fun X => defectSqFour_le k X) h

/-- Cauchy–Schwarz over `p` is sharp for constant sequences:
`‖Σ_p c‖² = N_X · Σ_p ‖c‖²`. Hence no argument using only a
second-moment bound `Σ_p |D_p|² ≤ B` can beat the factor `N_X` in
general; the strength in (C) is necessary for that step. -/
theorem norm_sum_sq_eq_card_mul_sum_norm_sq_const {ι : Type*} (s : Finset ι)
    (c : ℝ) :
    ‖∑ _i ∈ s, (c : ℂ)‖ ^ 2 = (s.card : ℝ) * ∑ _i ∈ s, ‖(c : ℂ)‖ ^ 2 := by
  simp [Finset.sum_const, nsmul_eq_mul, Complex.norm_real]
  rw [mul_pow, sq_abs]
  ring

/-- Diagonal collisions: `ω_p ≤ pairs_p` for every `p`
(the diagonal `q = q'` pairs always collide). -/
theorem omegaFour_le_pairsCardFour (k : ℤ) (p : ℕ) :
    (omegaFour k p : ℝ) ≤ (pairsCardFour k p : ℝ) := by
  have hsub : (bigPrimeDivsFour k p).image (fun q : ℕ => (q, q)) ⊆
      (bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter
        (fun qq => (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))) := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp [Finset.mem_product, hq]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _
    (fun a b hab => congrArg Prod.fst hab)] at hcard
  unfold omegaFour pairsCardFour
  exact_mod_cast hcard

/-- Summed diagonal bound: `Σ_p ω_p ≤ PairsSumFour`. -/
theorem sum_omegaFour_le_pairsSumFour (k : ℤ) (X : ℕ) :
    (∑ p ∈ admLeFour k X, (omegaFour k p : ℝ)) ≤ PairsSumFour k X := by
  unfold PairsSumFour
  exact Finset.sum_le_sum (fun p _ => omegaFour_le_pairsCardFour k p)

/-- `mainFour ≤ Σ_p ω_p` (since `φ(d_p) ≥ 1` on admissible primes). -/
theorem mainFour_le_sum_omegaFour (k : ℤ) (X : ℕ) :
    mainFour k X ≤ ∑ p ∈ admLeFour k X, (omegaFour k p : ℝ) := by
  unfold mainFour
  apply Finset.sum_le_sum
  intro p hp
  have hadm : p ∈ admissibleFourPrimes k := (mem_admLeFour_iff.mp hp).2
  have hφ1 : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hadm)
  unfold mainTermFour
  exact div_le_self (by positivity) hφ1

/-- Hence `mainFour ≤ PairsSumFour`: natural second-moment scale is at
least the main term. -/
theorem mainFour_le_pairsSumFour (k : ℤ) (X : ℕ) :
    mainFour k X ≤ PairsSumFour k X :=
  le_trans (mainFour_le_sum_omegaFour k X) (sum_omegaFour_le_pairsSumFour k X)

/-- **Quantified barrier for the PairsSum route:** if `mainFour > 0` and
`N_X · PairsSumFour ≤ (main/2)²` (the strength (C) needs), then
necessarily `N_X ≤ mainFour / 4`. So the Phase 26 CS bound can only
close when the (doubly-logarithmic) main term dominates `4·N_X`. -/
theorem card_le_mainFour_div_four_of_pairs_bound {k : ℤ} {X : ℕ}
    (hm : 0 < mainFour k X)
    (h : ((admLeFour k X).card : ℝ) * PairsSumFour k X ≤
      (mainFour k X / 2) ^ 2) :
    ((admLeFour k X).card : ℝ) ≤ mainFour k X / 4 := by
  have hle : mainFour k X ≤ PairsSumFour k X := mainFour_le_pairsSumFour k X
  have h1 : ((admLeFour k X).card : ℝ) * mainFour k X ≤
      ((admLeFour k X).card : ℝ) * PairsSumFour k X :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have h2 : ((admLeFour k X).card : ℝ) * mainFour k X ≤
      (mainFour k X / 4) * mainFour k X := by
    have heq : (mainFour k X / 2) ^ 2 = (mainFour k X / 4) * mainFour k X := by
      ring
    rw [heq] at h
    exact le_trans h1 h
  exact le_of_mul_le_mul_right h2 hm

/-- **(A) Grouped double-sum identity:** for a fixed group `(ℓ, a)` and
`χ mod ℓ`, the group double sum equals the coefficient-weighted sum
`Σ_q groupCoeffFour k X ℓ a q · χ(q)`. The coefficients are
`χ`-independent but depend on `(ℓ, a)` — see module doc. -/
theorem group_double_sum_eq_coeff_sum {k : ℤ} {X ℓ a : ℕ}
    (χ : DirichletCharacter ℂ ℓ) :
    (∑ p ∈ admGroupFour k X ℓ a, ∑ q ∈ bigPrimeDivsFour k p,
      χ (q : ZMod ℓ)) =
    ∑ q ∈ (admGroupFour k X ℓ a).biUnion (fun p => bigPrimeDivsFour k p),
      (groupCoeffFour k X ℓ a q : ℂ) * χ (q : ZMod ℓ) := by
  classical
  have hsub : ∀ p ∈ admGroupFour k X ℓ a,
      bigPrimeDivsFour k p ⊆
        (admGroupFour k X ℓ a).biUnion (fun p => bigPrimeDivsFour k p) :=
    fun p hp => Finset.subset_biUnion_of_mem _ hp
  calc (∑ p ∈ admGroupFour k X ℓ a, ∑ q ∈ bigPrimeDivsFour k p,
        χ (q : ZMod ℓ))
      = ∑ p ∈ admGroupFour k X ℓ a,
          ∑ q ∈ (admGroupFour k X ℓ a).biUnion (fun p => bigPrimeDivsFour k p),
            if q ∈ bigPrimeDivsFour k p then χ (q : ZMod ℓ) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hsub p hp)]
    _ = ∑ q ∈ (admGroupFour k X ℓ a).biUnion (fun p => bigPrimeDivsFour k p),
          ∑ p ∈ admGroupFour k X ℓ a,
            if q ∈ bigPrimeDivsFour k p then χ (q : ZMod ℓ) else 0 :=
        Finset.sum_comm
    _ = ∑ q ∈ (admGroupFour k X ℓ a).biUnion (fun p => bigPrimeDivsFour k p),
          (groupCoeffFour k X ℓ a q : ℂ) * χ (q : ZMod ℓ) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl

/-- Grouped identity in `Icc 1 N` form (as consumed by the large sieve),
whenever the group `q`-support lies in `Icc 1 N`. -/
theorem group_double_sum_eq_sum_Icc {k : ℤ} {X ℓ a N : ℕ}
    (χ : DirichletCharacter ℂ ℓ)
    (hQ : (admGroupFour k X ℓ a).biUnion (fun p => bigPrimeDivsFour k p) ⊆
      Finset.Icc 1 N) :
    (∑ p ∈ admGroupFour k X ℓ a, ∑ q ∈ bigPrimeDivsFour k p,
      χ (q : ZMod ℓ)) =
    ∑ n ∈ Finset.Icc 1 N, (groupCoeffFour k X ℓ a n : ℂ) * χ (n : ZMod ℓ) := by
  rw [group_double_sum_eq_coeff_sum χ]
  apply Finset.sum_subset hQ
  intro q _ hqnot
  have hcoeff : groupCoeffFour k X ℓ a q = 0 := by
    unfold groupCoeffFour
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hqbig
    exact hqnot (Finset.mem_biUnion.mpr ⟨p, hp, hqbig⟩)
  simp [hcoeff]

/-- Per-group sharp sieve bound (direct instance of
`largeSieve_prim_sharp` with the group-local coefficient sequence).
Summing this over all groups `(ℓ, a)` pays the `8(N+Q²)` factor per
group and leaves a cross-collision second moment on the right — it does
not yield the signed error bound. See module doc (A). -/
theorem group_coeff_largeSieve_le {k : ℤ} {X ℓ a : ℕ} (Q N : ℕ) :
    (∑ d ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ d,
      if χ.IsPrimitive then
        ‖∑ n ∈ Finset.Icc 1 N,
          (groupCoeffFour k X ℓ a n : ℂ) * χ (n : ZMod d)‖ ^ 2
      else 0)
      ≤ 8 * ((N : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N, ‖(groupCoeffFour k X ℓ a n : ℂ)‖ ^ 2 :=
  largeSieve_prim_sharp Q N (fun n => (groupCoeffFour k X ℓ a n : ℂ))

end ProofGen.Erdos479
