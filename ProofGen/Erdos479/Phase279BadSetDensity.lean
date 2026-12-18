module

public import ProofGen.Erdos479.Phase276SmallOrderCount
public import ProofGen.Erdos479.Phase267SignedTail
public import ProofGen.Erdos479.Phase257BadSetBudget

/-!
# Erdős Problem 479: Phase 279 — the bad-set density under average `ω` (M3.2)

Formalises M3.2 of `research/wave21/SIGNED_BUDGET_NEXT.md` §M3 (corrected for the
`Y = 0` edge, where division by `Y` is junk): under `AvgOmega267`
(`∑_{p ≤ X} ω_p ≤ C · #adm · log X`) the bad set
`B_X = {p ∈ admLeFour 4 X : 1 ≤ m_p}` is counted by

`#B_X ≤ 6 Y³ + C · #adm · log X / Y`   for every `Y ≥ 1`.

The two ingredients are multiplied here for the first time:

* on `B_X`, `m_p = ω_p / φ_p ≥ 1` with `φ_p = φ(ord_p(4)) > 0`, hence `φ_p ≤ ω_p`;
* splitting `B_X` at `φ_p ≤ Y`: the small part is contained in the M3.1 filter, so
  it has at most `6 Y³` elements (`card_filter_totient_ordFour_le254`, Phase 276),
  while on the large part `1 ≤ φ_p / Y` termwise, so its cardinality is at most
  `(1/Y) · ∑_{B_X} φ_p ≤ (1/Y) · ∑_{adm} ω_p ≤ (1/Y) · C · #adm · log X`.

Erdős 479 remains **OPEN**: nothing here claims an infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Bad primes have `φ_p ≤ ω_p` -/

/-- The bad set is a subset of the admissible primes. -/
theorem badSetFour257_subset_admLeFour (X : ℕ) :
    badSetFour257 X ⊆ admLeFour (4 : ℤ) X :=
  Finset.filter_subset _ _

/-- On a bad prime, `m_p ≥ 1` and `φ_p > 0`, hence `φ_p ≤ ω_p`. -/
theorem totient_ordFour_le_omegaFour_of_bad {X p : ℕ} (hp : p ∈ badSetFour257 X) :
    (Nat.totient (ordFour p) : ℝ) ≤ (omegaFour (4 : ℤ) p : ℝ) := by
  obtain ⟨hpX, hm⟩ := mem_badSetFour257.mp hp
  have hadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hadm
  have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  have hdiv : (1 : ℝ) ≤
      (omegaFour (4 : ℤ) p : ℝ) / (Nat.totient (ordFour p) : ℝ) := hm
  have h := (le_div_iff₀ hφpos).mp hdiv
  simpa using h

/-- The total `φ`-mass of the bad set is at most the total `ω`-mass of the
admissible primes. -/
theorem sum_totient_badSet_le_sum_omegaFour (X : ℕ) :
    ∑ p ∈ badSetFour257 X, (Nat.totient (ordFour p) : ℝ) ≤
      ∑ p ∈ admLeFour (4 : ℤ) X, (omegaFour (4 : ℤ) p : ℝ) := by
  calc ∑ p ∈ badSetFour257 X, (Nat.totient (ordFour p) : ℝ)
      ≤ ∑ p ∈ badSetFour257 X, (omegaFour (4 : ℤ) p : ℝ) :=
        Finset.sum_le_sum fun p hp => totient_ordFour_le_omegaFour_of_bad hp
    _ ≤ ∑ p ∈ admLeFour (4 : ℤ) X, (omegaFour (4 : ℤ) p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (badSetFour257_subset_admLeFour X)
          (fun _ _ _ => by positivity)

/-! ## 2. The split at scale `Y` -/

/-- **Split lemma** (`Y ≥ 1`): the bad set is at most the small-`φ` filter plus
`1/Y` times its total `φ`-mass. -/
theorem card_badSet_le_card_small_add_div (X Y : ℕ) (hY : 1 ≤ Y) :
    ((badSetFour257 X).card : ℝ) ≤
      (((admLeFour (4 : ℤ) X).filter (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℝ) +
        (1 / (Y : ℝ)) * ∑ p ∈ badSetFour257 X, (Nat.totient (ordFour p) : ℝ) := by
  classical
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hYne : (Y : ℝ) ≠ 0 := hYpos.ne'
  -- Small part: contained in the M3.1 filter.
  have hsmall :
      (((badSetFour257 X).filter (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℝ) ≤
        (((admLeFour (4 : ℤ) X).filter
          (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (Finset.filter_subset_filter (fun p => Nat.totient (ordFour p) ≤ Y)
        (badSetFour257_subset_admLeFour X))
  -- Large part: `1 ≤ φ_p / Y` termwise.
  have hlarge :
      (((badSetFour257 X).filter (fun p => ¬ Nat.totient (ordFour p) ≤ Y)).card : ℝ) ≤
        (1 / (Y : ℝ)) * ∑ p ∈ badSetFour257 X, (Nat.totient (ordFour p) : ℝ) := by
    have hrewrite :
        (((badSetFour257 X).filter (fun p => ¬ Nat.totient (ordFour p) ≤ Y)).card : ℝ) =
          ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ Nat.totient (ordFour p) ≤ Y),
            (1 : ℝ) := by
      simp
    rw [hrewrite]
    calc ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ Nat.totient (ordFour p) ≤ Y), (1 : ℝ)
        ≤ ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ Nat.totient (ordFour p) ≤ Y),
            (1 / (Y : ℝ)) * (Nat.totient (ordFour p) : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨-, hpphi⟩ := Finset.mem_filter.mp hp
          have hYphi : (Y : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
            have : Y ≤ Nat.totient (ordFour p) := by omega
            exact_mod_cast this
          calc (1 : ℝ) = (1 / (Y : ℝ)) * (Y : ℝ) := by
                rw [one_div, inv_mul_cancel₀ hYne]
            _ ≤ (1 / (Y : ℝ)) * (Nat.totient (ordFour p) : ℝ) :=
                mul_le_mul_of_nonneg_left hYphi (by positivity)
      _ = (1 / (Y : ℝ)) *
            ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ Nat.totient (ordFour p) ≤ Y),
              (Nat.totient (ordFour p) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (1 / (Y : ℝ)) *
            ∑ p ∈ badSetFour257 X, (Nat.totient (ordFour p) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
  -- Cardinality split.
  have hcard : ((badSetFour257 X).card : ℝ) =
      (((badSetFour257 X).filter (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℝ) +
        (((badSetFour257 X).filter
          (fun p => ¬ Nat.totient (ordFour p) ≤ Y)).card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := badSetFour257 X)
      (p := fun p => Nat.totient (ordFour p) ≤ Y)
    rw [← h]
    push_cast
    ring
  rw [hcard]
  linarith [hsmall, hlarge]

/-! ## 3. M3.2: `AvgOmega` counts the bad set -/

/-- **M3.2**: under `AvgOmega267`, `#B_X ≤ 6 Y³ + C · #adm · log X / Y` for every
`Y ≥ 1` and all large `X`. -/
theorem card_badSet_le_of_avgOmega267 (h : AvgOmega267) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ Y : ℕ, 1 ≤ Y →
      ((badSetFour257 X).card : ℝ) ≤
        6 * (Y : ℝ) ^ 3 +
          C * ((admLeFour (4 : ℤ) X).card : ℝ) * Real.log X / (Y : ℝ) := by
  obtain ⟨C, hC, X₁, hAvg⟩ := h
  refine ⟨C, hC, max X₁ 1, fun X hX Y hY => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hXge1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hsplit := card_badSet_le_card_small_add_div X Y hY
  -- Small part by M3.1.
  have hsmall :
      (((admLeFour (4 : ℤ) X).filter
        (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℝ) ≤ 6 * (Y : ℝ) ^ 3 := by
    have h := card_filter_totient_ordFour_le254 X Y
    have hcast :
        ((((admLeFour (4 : ℤ) X).filter
          (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℕ) : ℝ) ≤
          ((6 * Y ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
    calc (((admLeFour (4 : ℤ) X).filter
          (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℝ)
        ≤ ((6 * Y ^ 3 : ℕ) : ℝ) := hcast
      _ = 6 * (Y : ℝ) ^ 3 := by push_cast; ring
  -- Large part by `AvgOmega`.
  have hsum :
      ∑ p ∈ badSetFour257 X, (Nat.totient (ordFour p) : ℝ) ≤
        C * ((admLeFour (4 : ℤ) X).card : ℝ) * Real.log X :=
    (sum_totient_badSet_le_sum_omegaFour X).trans (hAvg X hX1)
  -- `log X ≥ 0` since `X ≥ 1`.
  have hlog : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hXge1)
  calc ((badSetFour257 X).card : ℝ)
      ≤ (((admLeFour (4 : ℤ) X).filter
          (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℝ) +
          (1 / (Y : ℝ)) * ∑ p ∈ badSetFour257 X, (Nat.totient (ordFour p) : ℝ) := hsplit
    _ ≤ 6 * (Y : ℝ) ^ 3 +
          (1 / (Y : ℝ)) * (C * ((admLeFour (4 : ℤ) X).card : ℝ) * Real.log X) := by
        refine add_le_add hsmall ?_
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 6 * (Y : ℝ) ^ 3 +
          C * ((admLeFour (4 : ℤ) X).card : ℝ) * Real.log X / (Y : ℝ) := by
        rw [one_div_mul_eq_div]

end ProofGen.Erdos479
