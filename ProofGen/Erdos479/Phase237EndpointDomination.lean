module

public import ProofGen.Erdos479.Phase219APDevSmall
public import ProofGen.Erdos479.Phase226HeckeRate

/-!
# Erdős Problem 479: Phase 237 — endpoint domination for `primT219`

## Target and verdict

The plan (`research/wave3/DISC_F_shortest_path.md`, ranked input 3) asks for
`EndpointDomination219 primT219` (`Phase219APDevSmall.lean:636`), i.e.
`∀ X ℓ n, n ≤ X → primT219 n ℓ ≤ primT219 X ℓ`, the input consumed by
`graded_of_endpoint219_of_domination219` (`:659`).

**This statement is false**, and it is refuted here
(`not_endpointDomination219_primT219`). A counterexample is
`ℓ = 3`, `n = 2`, `X = 4` (the smallest prime level): the unique primitive
character mod `3` is the quadratic one `χ₃` (`chi3Dir226`), and

`ψ(2, χ₃) = Λ 2 · χ₃(2) = −log 2`,  `ψ(4, χ₃) = −log 2 + Λ 4 · χ₃(1) = 0`,

so `primT219 2 3 = (log 2)/2 > 0 = primT219 4 3`. The mathematical reason is
structural: `primT219 X ℓ` is a sum of norms of partial character sums, and
partial sums are not monotone in the argument (`X ↦ ‖ψ(X, χ)‖` oscillates).
The Phase 219 header already records that domination is "not implied by
`BVChi166`"; this file shows it is outright false, not merely unproved.

## What replaces it

`PrimTIncrement219 C` is the corrected (strictly weaker) input: on the BV
range `ℓ ∈ apLevels183 X` (where `ℓ ≤ levelCut172 X ≍ √X/log³X`), domination
up to an additive slack `C · X / ((ℓ−1) log² X)` at the graded scale. The
target implies it with `C = 0` (`endpointDomination219_imp_increment219`). It
is consumed by `graded_of_endpoint219_of_increment219`, which reproduces the
Phase 219 graded conclusion with constant `Cψ + C`: the graded Abel deviation
input `GradedPsiAPDevHyp183 (Cψ + C) primT219` modulo a threshold `X₀` and an
additive constant `K`. The increment form is *not* known to be false for large
`C`: in the BV range it is a sup-norm character-sum estimate far weaker than
BV (Pólya–Vinogradov strength `√ℓ log ℓ` is well below `X/((ℓ−1) log²X)` on
that range).

`primT219_increment_le219` proves the trivial instance of the corrected shape
with linear slack `12 · X`, so the corrected form is non-vacuous.

## What remains open (named Prop, not an axiom)

`PrimTIncrement219 C` for a suitable absolute constant `C` is **not proved**
in this file or in the tree. The exact remaining task is a bound
`sup_{n ≤ X} primT219 n ℓ − primT219 X ℓ ≤ C X/((ℓ−1) log² X)` on the BV
range, i.e. a maximal (sup-norm) form of the Bombieri–Vinogradov input.
Alternatively, the Phase 219 header's integral form of the BV bound
(`∫ primT219 t ℓ /(t log² t) dt` summed over `ℓ`) is the analytically correct
replacement; it is not formalized here either.

Erdős 479 remains open. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped ArithmeticFunction Topology

/-! ## 1. The quadratic character mod 3 is the unique primitive character -/

/-- **`chi3Dir226` is primitive (Phase 237):** its conductor divides the
level `3` and is not `1` (else the character would be `1`, but
`chi3Dir226 ≠ 1`), hence equals `3`. -/
theorem chi3Dir226_isPrimitive237 : DirichletCharacter.IsPrimitive chi3Dir226 := by
  have : NeZero 3 := ⟨by norm_num⟩
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chi3Dir226.conductor ∣ 3 := DirichletCharacter.conductor_dvd_level _
  have hne1 : chi3Dir226.conductor ≠ 1 := by
    intro h
    exact chi3Dir226_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
  · exact absurd h hne1
  · exact h

/-- **The primitive characters mod 3 (Phase 237):** the filter is the
singleton `{chi3Dir226}`. The count is `3 − 2 = 1`
(`card_primitive_prime219`) and `chi3Dir226` is primitive. -/
theorem filter_primitive_three237 :
    Finset.univ.filter (fun ψ : DirichletCharacter ℂ 3 => ψ.IsPrimitive) = {chi3Dir226} := by
  have hcard : (Finset.univ.filter
      (fun ψ : DirichletCharacter ℂ 3 => ψ.IsPrimitive)).card = 1 := by
    simpa using card_primitive_prime219 Nat.prime_three
  have hmem : chi3Dir226 ∈
      Finset.univ.filter (fun ψ : DirichletCharacter ℂ 3 => ψ.IsPrimitive) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, chi3Dir226_isPrimitive237⟩
  obtain ⟨ψ₀, hψ₀⟩ := Finset.card_eq_one.mp hcard
  rw [hψ₀, Finset.mem_singleton] at hmem
  rw [hψ₀, hmem]

/-! ## 2. Evaluating the character sums at `(X, ℓ) = (2, 3)` and `(4, 3)` -/

/-- `Λ 4 = log 2`. -/
theorem vonMangoldt_four237 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : (2 : ℕ) ≠ 0)]
  exact ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two

/-- **`ψ(2, χ₃) = −log 2`:** the sum over `{1, 2}` collapses to
`Λ 2 · χ₃(2) = log 2 · (−1)`. -/
theorem psiChi_two_chi3 : psiChi 2 chi3Dir226 = ((-(Real.log 2) : ℝ) : ℂ) := by
  unfold psiChi
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  simp [ArithmeticFunction.vonMangoldt_apply_one,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, chi3Dir226_two]

/-- **`ψ(4, χ₃) = 0`:** `Λ 2 · χ₃(2) + Λ 3 · χ₃(3) + Λ 4 · χ₃(4)
= −log 2 + 0 + log 2 = 0`. -/
theorem psiChi_four_chi3 : psiChi 4 chi3Dir226 = 0 := by
  unfold psiChi
  rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) from by decide]
  rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton]
  have h1c : ((1 : ℕ) : ZMod 3) = 1 := by decide
  have h2c : ((2 : ℕ) : ZMod 3) = 2 := by decide
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  have h4 : ((4 : ℕ) : ZMod 3) = 1 := by decide
  rw [h1c, h2c, h3, h4, chi3Dir226_zero, chi3Dir226_one, chi3Dir226_two,
    vonMangoldt_four237, ArithmeticFunction.vonMangoldt_apply_one,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  ring

/-- **`primCharSum219 2 3 = log 2`.** -/
theorem primCharSum219_two_three237 : primCharSum219 2 3 = Real.log 2 := by
  unfold primCharSum219
  rw [filter_primitive_three237, Finset.sum_singleton, psiChi_two_chi3,
    Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (Real.log_pos (by norm_num))]

/-- **`primCharSum219 4 3 = 0`.** -/
theorem primCharSum219_four_three237 : primCharSum219 4 3 = 0 := by
  unfold primCharSum219
  rw [filter_primitive_three237, Finset.sum_singleton, psiChi_four_chi3, norm_zero]

/-- **`primT219 2 3 = (log 2)/2`.** -/
theorem primT219_two_three237 : primT219 2 3 = Real.log 2 / 2 := by
  unfold primT219
  rw [primCharSum219_two_three237]
  norm_num

/-- **`primT219 4 3 = 0`.** -/
theorem primT219_four_three237 : primT219 4 3 = 0 := by
  unfold primT219
  rw [primCharSum219_four_three237]
  norm_num

/-- **`EndpointDomination219 primT219` is false (Phase 237).**
Counterexample: `X = 4`, `ℓ = 3`, `n = 2`, since
`primT219 2 3 = (log 2)/2 > 0 = primT219 4 3`. -/
theorem not_endpointDomination219_primT219 : ¬ EndpointDomination219 primT219 := by
  intro h
  have h24 : primT219 2 3 ≤ primT219 4 3 := h 4 3 2 (by norm_num)
  rw [primT219_two_three237, primT219_four_three237] at h24
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-! ## 3. The corrected input: endpoint domination with graded slack -/

/-- **Endpoint increment (Phase 237; corrected form of
`EndpointDomination219`):** on the BV range `ℓ ∈ apLevels183 X` (so
`ℓ ≤ levelCut172 X ≍ √X/log³X`), the primitive term at `n` is dominated by
its value at `X` up to the graded slack `C · X/((ℓ−1) log²X)`.

With slack `0` and without the range restriction this is
`EndpointDomination219`, which is false (`not_endpointDomination219_primT219`);
`endpointDomination219_imp_increment219` records that the target implies this
form. For `C > 0` it is a sup-norm (maximal) character-sum estimate in the BV
range; it is not proved in the tree. -/
def PrimTIncrement219 (C : ℝ) : Prop :=
  ∀ X ℓ n : ℕ, ℓ ∈ apLevels183 X → n ≤ X →
    primT219 n ℓ ≤ primT219 X ℓ + C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)

/-- The target `EndpointDomination219 primT219` implies the corrected form
with zero slack (the range restriction is a weakening). -/
theorem endpointDomination219_imp_increment219 :
    EndpointDomination219 primT219 → PrimTIncrement219 0 := by
  intro h X ℓ n _ hnX
  simpa using h X ℓ n hnX

/-- **Graded bound from the endpoint increment (Phase 237):** the Phase 219
consumer `graded_of_endpoint219_of_domination219` re-run with the corrected
input `PrimTIncrement219 C`: under `psiRate173` and the increment bound, for
all large `X` and `ℓ ∈ apLevels183 X`,
`PsiAPDevBound175 X (2ℓ) 1 (C'·X/((ℓ−1)log²X) + primT219 X ℓ + 6 log X + K)`
with constant `C' = Cψ + C` and `K = 13·max(X₀,16)` absorbing `n < max(X₀,16)`.
This is the graded Abel deviation input `GradedPsiAPDevHyp183 C' primT219`
modulo the threshold `X₀` and the additive `K`. -/
theorem graded_of_endpoint219_of_increment219 (hpsi : psiRate173) {C : ℝ} (hC : 0 ≤ C)
    (hinc : PrimTIncrement219 C) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ X₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ X ≥ X₀, ∀ ℓ ∈ apLevels183 X,
        PsiAPDevBound175 X (2 * ℓ) 1
          (C' * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)
            + primT219 X ℓ + 6 * Real.log (X : ℝ) + K) := by
  obtain ⟨Cψ, hCψ, X₀e, hend⟩ := psiAP_two_mul_prime_dev219 hpsi
  refine ⟨Cψ + C, by linarith, max X₀e 2, 13 * ((max X₀e 16 : ℕ) : ℝ), by positivity,
    fun X hX ℓ hℓX => ?_⟩
  have hℓ : ℓ.Prime := prime_of_mem_apLevels183 hℓX
  have hℓ3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓX
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  intro n hn
  obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hφpos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hlogXn : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnX)
  have hlogXnn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hKnn : (0 : ℝ) ≤ 13 * ((max X₀e 16 : ℕ) : ℝ) := by positivity
  have hCnn : 0 ≤ Cψ * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) :=
    div_nonneg (mul_nonneg hCψ.le (Nat.cast_nonneg X)) (by positivity)
  have hTnn := primT219_nonneg_of_three_le hℓ3 X
  by_cases hnN : max X₀e 16 ≤ n
  · have hendn := hend ℓ hℓ hℓ3 n (le_trans (le_max_left _ _) hnN)
    have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hnN
    have hmono := div_log_sq_mono219 hn16 hnX
    have hmonoC : Cψ * (n : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (n : ℝ)) ^ 2)
        ≤ Cψ * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) := by
      have hℓ1ne : ((ℓ : ℝ) - 1) ≠ 0 := ne_of_gt hφpos
      have hlognne : Real.log (n : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      have hlogXne : Real.log (X : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < X)))
      calc Cψ * (n : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (n : ℝ)) ^ 2)
          = (Cψ / ((ℓ : ℝ) - 1)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
            field_simp
        _ ≤ (Cψ / ((ℓ : ℝ) - 1)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hmono
              (div_nonneg hCψ.le hφpos.le)
        _ = Cψ * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) := by
            field_simp
    have hincn : primT219 n ℓ ≤
        primT219 X ℓ + C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) :=
      hinc X ℓ n hℓX hnX
    have hgoal : (Cψ + C) * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)
        = Cψ * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)
          + C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) := by ring
    linarith [hendn, hmonoC, hincn, hlogXn, hlogXnn, hKnn, hgoal]
  · have htriv := abs_psiAP_sub_div_le_trivial219 (q := 2 * ℓ) (by omega) 1 n
    have hnle : (n : ℝ) ≤ ((max X₀e 16 : ℕ) : ℝ) := by
      have : n ≤ max X₀e 16 := by omega
      exact_mod_cast this
    have h13 : 13 * (n : ℝ) ≤ 13 * ((max X₀e 16 : ℕ) : ℝ) := by linarith
    have hSnn : 0 ≤ C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) :=
      div_nonneg (mul_nonneg hC (Nat.cast_nonneg X)) (by positivity)
    have hgoal : (Cψ + C) * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)
        = Cψ * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)
          + C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) := by ring
    linarith [htriv, h13, hCnn, hSnn, hTnn, hlogXnn, hgoal]

/-! ## 4. The corrected form is non-vacuous: trivial bounds -/

/-- **Trivial primitive term bound (Phase 237):** `primT219 n ℓ ≤ 12 n`.
Each `‖ψ(n,χ)‖` is at most `∑_{m≤n} Λ m ≤ 12n`, and there are at most
`ℓ − 1` primitive characters mod `ℓ` (at most `φ(ℓ)`), so the average over
`ℓ − 1` is at most `12n`; for `ℓ ≤ 1` the term is nonpositive. -/
theorem primT219_le_twelve_mul219 (n ℓ : ℕ) : primT219 n ℓ ≤ 12 * (n : ℝ) := by
  have h12n : (0 : ℝ) ≤ 12 * (n : ℝ) := by positivity
  rcases Nat.lt_or_ge ℓ 2 with hℓ | hℓ
  · -- ℓ = 0 or 1: the denominator is `≤ 0`, so the quotient is `≤ 0`
    have hℓ1 : (ℓ : ℝ) - 1 ≤ 0 := by
      have : (ℓ : ℝ) ≤ 1 := by exact_mod_cast (by omega : ℓ ≤ 1)
      linarith
    unfold primT219
    have hnn : 0 ≤ primCharSum219 n ℓ := primCharSum219_nonneg n ℓ
    exact (div_nonpos_of_nonneg_of_nonpos hnn hℓ1).trans h12n
  · have hℓ2 : (2 : ℕ) ≤ ℓ := hℓ
    have : NeZero ℓ := ⟨by omega⟩
    have hpos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      linarith
    have hΛ : ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m ≤ 12 * (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      · exact sum_vonMangoldt_Icc_le n hn
    have hcardNat : (Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card ≤ ℓ - 1 := by
      have hle : (Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card ≤ ℓ.totient := by
        let f : ℕ → ℕ := fun d =>
          (Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card
        have hmem : ℓ ∈ ℓ.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
        have hsingle : f ℓ ≤ ∑ d ∈ ℓ.divisors, f d :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        have hsum0 : ∑ d ∈ ℓ.divisors, f d = ℓ.totient :=
          sum_card_primitive_eq_totient174 (q := ℓ)
        exact hsingle.trans_eq hsum0
      have hlt : ℓ.totient < ℓ := Nat.totient_lt ℓ (by omega)
      omega
    have hcard : ((Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) ≤ (ℓ : ℝ) - 1 := by
      calc ((Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ)
          ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast hcardNat
        _ = (ℓ : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]
            norm_num
    have hsum : primCharSum219 n ℓ ≤ ((ℓ : ℝ) - 1) * (12 * (n : ℝ)) := by
      unfold primCharSum219
      calc ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
            ‖psiChi n ψ‖
          ≤ ∑ _ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
              (12 * (n : ℝ)) := by
            apply Finset.sum_le_sum
            intro ψ _
            exact (psiChi_norm_le n ψ).trans hΛ
        _ = ((Finset.univ.filter
              (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) * (12 * (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((ℓ : ℝ) - 1) * (12 * (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hcard
            positivity
    unfold primT219
    rw [div_le_iff₀ hpos]
    calc primCharSum219 n ℓ ≤ ((ℓ : ℝ) - 1) * (12 * (n : ℝ)) := hsum
      _ = 12 * (n : ℝ) * ((ℓ : ℝ) - 1) := by ring

/-- **Trivial increment bound (Phase 237):** for `ℓ ≥ 3` the corrected
domination shape holds with linear slack,
`primT219 n ℓ ≤ primT219 X ℓ + 12 X` for `n ≤ X`. This shows the corrected
form is non-vacuous, but the graded consumer needs the sharper slack
`C·X/((ℓ−1)log²X)`. -/
theorem primT219_increment_le219 {X ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hnX : n ≤ X) :
    primT219 n ℓ ≤ primT219 X ℓ + 12 * (X : ℝ) := by
  have h1 : primT219 n ℓ ≤ 12 * (n : ℝ) := primT219_le_twelve_mul219 n ℓ
  have h2 : (12 : ℝ) * (n : ℝ) ≤ 12 * (X : ℝ) := by
    have : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
    linarith
  have h3 : 0 ≤ primT219 X ℓ := primT219_nonneg_of_three_le hℓ X
  linarith

end ProofGen.Erdos479
