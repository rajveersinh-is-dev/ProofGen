module

public import ProofGen.Erdos479.Phase257BadSetBudget

/-!
# Erdős Problem 479: Phase 259 — the exact good-set slack and the Bang-only floor

Implementation of the rank-1 package of `research/wave16/WALL_signed_R2.md` §2
(the signed wall at `k = 4`, `WeakSignedEquidFour168 4 c`).

For `X : ℕ` and `c : ℝ` put `main = badMass + goodMass`, `nuSum = badNu + goodNu`
(Phase 257) and

* `badDeficit(c) = c·badMass − badNu`,
* `goodSlack(c) = goodNu − c·goodMass`.

The wall is exactly `badDeficit(c) ≤ goodSlack(c)` eventually. On a good prime
`m_p < 1 ≤ ν_p` (the second inequality is Bang, `nuFour_four_pos251`), so one hit
per good prime is guaranteed and the slack is exactly one free hit per good
prime plus the multi-hit surplus minus `c` times the good mass.

## Proved here (no open hypothesis in the statements)

* §1 cardinality bookkeeping: `#good ≤ goodNu`, `#bad ≤ badNu`,
  `#good + #bad = #adm`.
* §2 the exact decomposition of the slack
  `goodNu − c·goodMass = (#good − c·goodMass) + ∑_{p ∈ good} (ν_p − 1)`, the
  Bang floor `#good − c·goodMass ≤ goodNu − c·goodMass`, and its convenient
  weakening `(1−c)·#good ≤ goodNu − c·goodMass` for `c ≥ 0`.
* §3 the exact minimal condition: the wall is equivalent to
  `c·badMass − badNu ≤ goodNu − c·goodMass` eventually.
* §4 the Bang-only relaxed budget: `c·main ≤ badNu + #good` eventually implies
  the wall, and the plain bad-set budget implies it for `c ≤ 1`.  In particular
  the pointwise form `c·main X ≤ badNu X + #good X` holds whenever
  `c·badMass X ≤ badNu X` and `c ≤ 1`.
* §5 any eventual bound `m_p < K` (`K > 0`) implies the wall at some positive
  constant; the Phase-251 threshold `m_p < 1` is only the case `K = 1`.
* §6 `[NO-GO]` shifting the bad-set threshold upward does not weaken the
  budget: for `1 ≤ t ≤ c⁻¹` the threshold-`t` budget implies the `t = 1`
  budget.  The threshold `1` is the weakest member of the family.

## What remains open (never claimed here)

`BadSetBudget257 c`, `BadSetPointwise257 c` and any eventual bound on `m_p`
are not proved, and no constant `c > 0` is proved.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Cardinalities of the good and bad sets -/

/-- Every good prime contributes at least one hit (Bang, `nuFour_four_pos251`),
so the good set is no larger than the good hit mass. -/
theorem card_goodSet_le_goodNu259 (X : ℕ) :
    ((goodSetFour257 X).card : ℝ) ≤ goodNuFour257 X := by
  have hcard : ((goodSetFour257 X).card : ℝ) =
      ∑ p ∈ goodSetFour257 X, (1 : ℝ) := by simp
  rw [hcard]
  unfold goodNuFour257
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpX, -⟩ := mem_goodSetFour257.mp hp
  have hadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
  exact mod_cast Nat.succ_le_of_lt (nuFour_four_pos251 hadm)

/-- Same for the bad set: `#bad ≤ badNu` by Bang. -/
theorem card_badSet_le_badNu259 (X : ℕ) :
    ((badSetFour257 X).card : ℝ) ≤ badNuFour257 X := by
  have hcard : ((badSetFour257 X).card : ℝ) =
      ∑ p ∈ badSetFour257 X, (1 : ℝ) := by simp
  rw [hcard]
  unfold badNuFour257
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpX, -⟩ := mem_badSetFour257.mp hp
  have hadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
  exact mod_cast Nat.succ_le_of_lt (nuFour_four_pos251 hadm)

/-- The two sets partition `admLeFour 4 X`. -/
theorem card_goodSet_add_card_badSet259 (X : ℕ) :
    (goodSetFour257 X).card + (badSetFour257 X).card = (admLeFour (4 : ℤ) X).card := by
  unfold goodSetFour257 badSetFour257
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-! ## 2. The exact decomposition of the good-set slack

Per good prime, `ν_p ≥ 1`, so `ν_p − c·m_p = (1 − c·m_p) + (ν_p − 1)`: one free
hit plus the multi-hit surplus, minus `c` times the mass.  Summing gives the
exact decomposition; dropping the (nonnegative) surplus gives the Bang floor. -/

/-- **Exact decomposition of the good-set slack** into the Bang floor
`#good − c·goodMass` plus the multi-hit surplus `∑_{p ∈ good} (ν_p − 1)`. -/
theorem goodSlack_eq_card_sub_mul_add_multiHit259 (c : ℝ) (X : ℕ) :
    goodNuFour257 X - c * goodMassFour257 X =
      (((goodSetFour257 X).card : ℝ) - c * goodMassFour257 X) +
        ∑ p ∈ goodSetFour257 X, ((nuFour (4 : ℤ) p : ℝ) - 1) := by
  have h1 : goodNuFour257 X - c * goodMassFour257 X =
      ∑ p ∈ goodSetFour257 X,
        ((nuFour (4 : ℤ) p : ℝ) - c * mainTermFour (4 : ℤ) p) := by
    unfold goodNuFour257 goodMassFour257
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [h1]
  have h2 : ∑ p ∈ goodSetFour257 X,
        ((nuFour (4 : ℤ) p : ℝ) - c * mainTermFour (4 : ℤ) p) =
      ∑ p ∈ goodSetFour257 X,
        ((1 - c * mainTermFour (4 : ℤ) p) + ((nuFour (4 : ℤ) p : ℝ) - 1)) := by
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h2, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_sub_distrib]
  have hc1 : ∑ p ∈ goodSetFour257 X, (1 : ℝ) = ((goodSetFour257 X).card : ℝ) := by
    simp
  have hc2 : ∑ p ∈ goodSetFour257 X, c * mainTermFour (4 : ℤ) p =
      c * goodMassFour257 X := by
    unfold goodMassFour257
    rw [Finset.mul_sum]
  rw [hc1, hc2]

/-- **Bang floor of the good-set slack:** one hit per good prime. -/
theorem card_sub_mul_mass_le_goodSlack259 (c : ℝ) (X : ℕ) :
    ((goodSetFour257 X).card : ℝ) - c * goodMassFour257 X ≤
      goodNuFour257 X - c * goodMassFour257 X := by
  rw [goodSlack_eq_card_sub_mul_add_multiHit259]
  have h : 0 ≤ ∑ p ∈ goodSetFour257 X, ((nuFour (4 : ℤ) p : ℝ) - 1) := by
    refine Finset.sum_nonneg fun p hp => ?_
    obtain ⟨hpX, -⟩ := mem_goodSetFour257.mp hp
    have hadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
    have h1 : (1 : ℝ) ≤ (nuFour (4 : ℤ) p : ℝ) :=
      mod_cast Nat.succ_le_of_lt (nuFour_four_pos251 hadm)
    linarith
  linarith

/-- Convenient weakening of the Bang floor: for `c ≥ 0`, since every good prime
has `m_p < 1`, `(1 − c)·#good ≤ goodNu − c·goodMass`. -/
theorem one_sub_mul_card_le_goodSlack259 {c : ℝ} (hc0 : 0 ≤ c) (X : ℕ) :
    (1 - c) * ((goodSetFour257 X).card : ℝ) ≤
      goodNuFour257 X - c * goodMassFour257 X := by
  have h1 := card_sub_mul_mass_le_goodSlack259 c X
  have h2 : goodMassFour257 X ≤ ((goodSetFour257 X).card : ℝ) := by
    have hcard : ((goodSetFour257 X).card : ℝ) =
        ∑ p ∈ goodSetFour257 X, (1 : ℝ) := by simp
    rw [hcard]
    unfold goodMassFour257
    refine Finset.sum_le_sum fun p hp => ?_
    have hlt : mainTermFour (4 : ℤ) p < 1 := not_le.mp (mem_goodSetFour257.mp hp).2
    linarith [mainTermFour_nonneg (k := (4 : ℤ)) (p := p)]
  have h3 : c * goodMassFour257 X ≤ c * ((goodSetFour257 X).card : ℝ) :=
    mul_le_mul_of_nonneg_left h2 hc0
  linarith

/-! ## 3. The exact minimal condition on the slack -/

/-- **Exact minimal condition on the good-set slack**: the wall at `c` is
equivalent to `badDeficit(c) ≤ goodSlack(c)` eventually.  This is Phase 257's
slack form after regrouping (`linarith`). -/
theorem weakSignedFour168_iff_badDeficit_le_slack259 {c : ℝ} :
    WeakSignedEquidFour168 (4 : ℤ) c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * badMassFour257 X - badNuFour257 X ≤
          goodNuFour257 X - c * goodMassFour257 X := by
  rw [weakSignedFour168_iff_badSetBudget_with_slack257]
  constructor
  · rintro ⟨X₀, hX⟩
    exact ⟨X₀, fun X hX0 => by linarith [hX X hX0]⟩
  · rintro ⟨X₀, hX⟩
    exact ⟨X₀, fun X hX0 => by linarith [hX X hX0]⟩

/-! ## 4. The Bang-only relaxed budget `c·main ≤ badNu + #good` -/

/-- **Target: the Bang-only floor.**  If `c ≤ 1` and the bad-set budget holds at
`X` (`c·badMass ≤ badNu`), then

`c·main X = c·badMass + c·goodMass ≤ badNu + #good X`,

because on the good set `c·m_p ≤ m_p < 1`.  This is the pointwise form of the
strictly weaker sufficient condition `c·main ≤ badNu + #good`. -/
theorem c_mul_main_le_badNu_add_cardGood259 {c : ℝ} (hc1 : c ≤ 1) {X : ℕ}
    (hbudget : c * badMassFour257 X ≤ badNuFour257 X) :
    c * mainFour (4 : ℤ) X ≤ badNuFour257 X + ((goodSetFour257 X).card : ℝ) := by
  have hgood : c * goodMassFour257 X ≤ ((goodSetFour257 X).card : ℝ) := by
    have h : c * goodMassFour257 X ≤ ∑ p ∈ goodSetFour257 X, (1 : ℝ) := by
      unfold goodMassFour257
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hlt : mainTermFour (4 : ℤ) p < 1 := not_le.mp (mem_goodSetFour257.mp hp).2
      have h0 : 0 ≤ mainTermFour (4 : ℤ) p := mainTermFour_nonneg
      nlinarith
    have hcard : ∑ p ∈ goodSetFour257 X, (1 : ℝ) = ((goodSetFour257 X).card : ℝ) := by
      simp
    linarith
  calc c * mainFour (4 : ℤ) X
      = c * badMassFour257 X + c * goodMassFour257 X := by
        rw [mainFour_four_eq_badMass_add_good257]
        ring
    _ ≤ badNuFour257 X + ((goodSetFour257 X).card : ℝ) := add_le_add hbudget hgood

/-- **The relaxed budget implies the wall**: `c·main ≤ badNu + #good` eventually
suffices, since `#good ≤ goodNu`. -/
theorem weakSignedFour168_of_main_le_badNu_add_card259 {c : ℝ}
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * mainFour (4 : ℤ) X ≤ badNuFour257 X + ((goodSetFour257 X).card : ℝ)) :
    WeakSignedEquidFour168 (4 : ℤ) c := by
  obtain ⟨X₀, hX⟩ := h
  refine ⟨X₀, fun X hX0 => ?_⟩
  have h1 := hX X hX0
  have h2 := card_goodSet_le_goodNu259 X
  rw [nuSumFour_four_eq_badNu_add_goodNu257]
  linarith

/-- The plain bad-set budget implies the relaxed one for `c ≤ 1` (the good
primes pay `c·m_p ≤ 1` each). -/
theorem badSetBudget_imp_main_le_badNu_add_card259 {c : ℝ} (hc1 : c ≤ 1)
    (h : BadSetBudget257 c) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * mainFour (4 : ℤ) X ≤ badNuFour257 X + ((goodSetFour257 X).card : ℝ) := by
  obtain ⟨X₀, hX⟩ := h
  exact ⟨X₀, fun X hX0 => c_mul_main_le_badNu_add_cardGood259 hc1 (hX X hX0)⟩

/-! ## 5. Any eventual bound `m_p < K` proves the wall

Redoing the Phase-251 prefix bookkeeping (`mainFour_sub_nuSumFour_le_of_threshold251`)
with the level `K` instead of `1`: on the tail every summand satisfies
`m_p − ν_p ≤ (1−c)·m_p` as soon as `c·K ≤ 1`.  Since `mainFour → ∞`, the fixed
prefix is eventually dominated, so the wall holds at every `c' < c`. -/

/-- **Prefix bookkeeping at level `K`.**  If `0 ≤ c`, `c ≤ 1`, `c·K ≤ 1` and
`m_p < K` from `P₀` on, then

`main X − nuSum X ≤ main (P₀ − 1) + (1 − c)·main X`. -/
theorem mainFour_sub_nuSumFour_le_of_threshold_K259 {K c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hcK : c * K ≤ 1) {P₀ X : ℕ}
    (hP₀ : ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes (4 : ℤ) →
      mainTermFour (4 : ℤ) p < K) :
    mainFour (4 : ℤ) X - nuSumFour (4 : ℤ) X ≤
      mainFour (4 : ℤ) (P₀ - 1) + (1 - c) * mainFour (4 : ℤ) X := by
  have hmain_sub : mainFour (4 : ℤ) X - nuSumFour (4 : ℤ) X =
      ∑ p ∈ admLeFour (4 : ℤ) X,
        (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) := by
    unfold mainFour nuSumFour
    rw [Finset.sum_sub_distrib]
  rw [hmain_sub]
  rw [show ∑ p ∈ admLeFour (4 : ℤ) X,
        (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) =
      ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => P₀ ≤ p),
          (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) +
        ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p),
          (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) from
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm]
  -- The part from `P₀` on is bounded by `(1 − c) · main`.
  have htail : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => P₀ ≤ p),
      (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) ≤
      (1 - c) * mainFour (4 : ℤ) X := by
    have hstep : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => P₀ ≤ p),
        (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) ≤
        ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => P₀ ≤ p),
          (1 - c) * mainTermFour (4 : ℤ) p := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpX, hpge⟩ := Finset.mem_filter.mp hp
      have hpAdm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
      have hthr : mainTermFour (4 : ℤ) p < K := hP₀ p hpge hpAdm
      have hm0 : 0 ≤ mainTermFour (4 : ℤ) p := mainTermFour_nonneg
      have hν : (1 : ℝ) ≤ (nuFour (4 : ℤ) p : ℝ) :=
        mod_cast Nat.succ_le_of_lt (nuFour_four_pos251 hpAdm)
      have hcm : c * mainTermFour (4 : ℤ) p ≤ 1 := by
        have h1 : c * mainTermFour (4 : ℤ) p ≤ c * K :=
          mul_le_mul_of_nonneg_left (le_of_lt hthr) hc0
        linarith
      nlinarith
    have hsum : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => P₀ ≤ p),
        (1 - c) * mainTermFour (4 : ℤ) p ≤ (1 - c) * mainFour (4 : ℤ) X := by
      have h1c : 0 ≤ 1 - c := by linarith
      have hsub : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => P₀ ≤ p),
          mainTermFour (4 : ℤ) p ≤ mainFour (4 : ℤ) X :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mainTermFour_nonneg)
      calc ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => P₀ ≤ p),
            (1 - c) * mainTermFour (4 : ℤ) p
          = (1 - c) * ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => P₀ ≤ p),
              mainTermFour (4 : ℤ) p := by rw [Finset.mul_sum]
        _ ≤ (1 - c) * mainFour (4 : ℤ) X := mul_le_mul_of_nonneg_left hsub h1c
    exact hstep.trans hsum
  -- The finite prefix is bounded by `main (P₀ − 1)`.
  have hhead : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p),
      (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) ≤ mainFour (4 : ℤ) (P₀ - 1) := by
    have hsub : (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p) ⊆
        admLeFour (4 : ℤ) (P₀ - 1) := by
      intro p hp
      obtain ⟨hpX, hplt⟩ := Finset.mem_filter.mp hp
      rw [mem_admLeFour_iff] at hpX ⊢
      exact ⟨by omega, hpX.2⟩
    have hle : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p),
          (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) ≤
        ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p),
          mainTermFour (4 : ℤ) p := by
      apply Finset.sum_le_sum
      intro p _
      have hν : (0 : ℝ) ≤ (nuFour (4 : ℤ) p : ℝ) := by positivity
      linarith
    have hle2 : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p),
          mainTermFour (4 : ℤ) p ≤
        ∑ p ∈ admLeFour (4 : ℤ) (P₀ - 1), mainTermFour (4 : ℤ) p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mainTermFour_nonneg)
    have hmain : mainFour (4 : ℤ) (P₀ - 1) =
        ∑ p ∈ admLeFour (4 : ℤ) (P₀ - 1), mainTermFour (4 : ℤ) p := rfl
    linarith
  linarith

/-- **Any eventual bound `m_p < K` with `K > 0` gives the wall at some positive
constant** (the proof gives every `c < 1/K`; here
`c = min (1/2) (1/(2K)) / 2`).  This is the memo form, with the per-prime
hypothesis restricted to admissible primes. -/
theorem exists_weakSignedFour168_of_eventually_mainTerm_lt259 {K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ p : ℕ in Filter.atTop,
      p ∈ admissibleFourPrimes (4 : ℤ) → mainTermFour (4 : ℤ) p < K) :
    ∃ c : ℝ, 0 < c ∧ WeakSignedEquidFour168 (4 : ℤ) c := by
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp h
  -- The absorbing constant and its half.
  set c : ℝ := min (1 / 2) (1 / (2 * K)) with hcdef
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hcK : c * K ≤ 1 := by
    have h1 : c ≤ 1 / (2 * K) := min_le_right _ _
    have h2 : c * K ≤ (1 / (2 * K)) * K := mul_le_mul_of_nonneg_right h1 (le_of_lt hK)
    have h3 : (1 / (2 * K)) * K = 1 / 2 := by field_simp
    linarith
  -- `main → ∞` dominates the fixed prefix.
  have hmain_ev : ∀ᶠ X : ℕ in Filter.atTop,
      2 * mainFour (4 : ℤ) (P₀ - 1) / c ≤ mainFour (4 : ℤ) X :=
    tendsto_mainFour_four251.eventually
      (Filter.eventually_ge_atTop (2 * mainFour (4 : ℤ) (P₀ - 1) / c))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hmain_ev
  refine ⟨c / 2, by linarith, ?_⟩
  refine (weakSignedFour168_iff_sub237 (k := (4 : ℤ)) (c / 2)).mpr ⟨X₁, fun X hX => ?_⟩
  have h1 := mainFour_sub_nuSumFour_le_of_threshold_K259 (K := K) (c := c)
    (le_of_lt hc0) hc1 hcK (P₀ := P₀) (X := X) hP₀
  have h2 : mainFour (4 : ℤ) (P₀ - 1) ≤ (c / 2) * mainFour (4 : ℤ) X := by
    have h2' : 2 * mainFour (4 : ℤ) (P₀ - 1) / c ≤ mainFour (4 : ℤ) X := hX₁ X hX
    rw [div_le_iff₀ hc0] at h2'
    linarith
  have h3 : 0 ≤ mainFour (4 : ℤ) X := mainFour_nonneg138 4 X
  linarith

/-- **Any eventual bound `m_p < K` (`K > 0`) proves the wall at a positive
constant.**  Phase-251's threshold `m_p < 1` is only the case `K = 1`; the wall
does not need a threshold at `1` at all. -/
theorem weakSignedFour168_of_mp_lt_K259 {K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ p : ℕ in Filter.atTop, mainTermFour (4 : ℤ) p < K) :
    ∃ c : ℝ, 0 < c ∧ WeakSignedEquidFour168 (4 : ℤ) c :=
  exists_weakSignedFour168_of_eventually_mainTerm_lt259 hK (h.mono fun _ hp _ => hp)

/-- Consequently any eventual bound on `m_p` gives the positive-constant wall
`SignedEquidPositive237 4`. -/
theorem signedEquidPositive237_four_of_bounded_mainTerm259 {K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ p : ℕ in Filter.atTop, mainTermFour (4 : ℤ) p < K) :
    SignedEquidPositive237 (4 : ℤ) := by
  obtain ⟨c, hc0, hw⟩ := weakSignedFour168_of_mp_lt_K259 hK h
  exact signedEquidPositive237_of_weak hc0 hw

/-! ## 6. `[NO-GO]` Shifting the bad-set threshold does not weaken the budget

Define the threshold-`t` bad set `B_t = {p ∈ adm : t ≤ m_p}` and its masses.
For `1 ≤ t ≤ c⁻¹` the set `B_t` sits inside `B_1`, and on the middle set
`{1 ≤ m_p < t}` one has `c·m_p < 1 ≤ ν_p`.  Hence

`c·badMass_t − badNu_t ≥ c·badMass_1 − badNu_1`,

so a threshold-`t` budget implies the threshold-`1` budget: moving the
threshold up makes the budget stronger, never easier. -/

/-- The threshold-`t` bad set: admissible `p ≤ X` with `t ≤ m_p`. -/
noncomputable def badSetAt259 (t : ℝ) (X : ℕ) : Finset ℕ :=
  (admLeFour (4 : ℤ) X).filter fun p => t ≤ mainTermFour (4 : ℤ) p

/-- Main-term mass on the threshold-`t` bad set. -/
noncomputable def badMassAt259 (t : ℝ) (X : ℕ) : ℝ :=
  ∑ p ∈ badSetAt259 t X, mainTermFour (4 : ℤ) p

/-- Hit mass on the threshold-`t` bad set. -/
noncomputable def badNuAt259 (t : ℝ) (X : ℕ) : ℝ :=
  ∑ p ∈ badSetAt259 t X, (nuFour (4 : ℤ) p : ℝ)

/-- The threshold-`t` bad-set budget: eventually `c · ∑_{B_t} m_p ≤ ∑_{B_t} ν_p`. -/
def BadSetBudgetAt259 (c t : ℝ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c * badMassAt259 t X ≤ badNuAt259 t X

/-- At `t = 1` the threshold family is the Phase-257 bad set. -/
theorem badSetAt_one_eq_badSet259 (X : ℕ) : badSetAt259 1 X = badSetFour257 X :=
  rfl

/-- **Key comparison (sum form):** for `1 ≤ t ≤ c⁻¹` and `c > 0`,

`∑_{p ∈ B} (c·m_p − ν_p) ≤ ∑_{p ∈ B_t} (c·m_p − ν_p)`,

because the middle set `{1 ≤ m_p < t}` has `c·m_p < 1 ≤ ν_p`, so every middle
summand is nonpositive.  Stated in sum form on purpose: the surrounding
conversions (`c_mul_badMass_sub_badNu_eq_sum259`,
`c_mul_badMassAt_sub_badNuAt_eq_sum259`) are the only places where the additive
structure of the two masses is unfolded. -/
theorem sum_cm_sub_nu_le_sum_at259 {c t : ℝ} (hc0 : 0 < c) (ht1 : 1 ≤ t)
    (htc : t ≤ c⁻¹) (X : ℕ) :
    ∑ p ∈ badSetFour257 X, (c * mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) ≤
      ∑ p ∈ badSetAt259 t X,
        (c * mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) := by
  -- `B_t = B ∩ {t ≤ m_p}` for `t ≥ 1`.
  have hfilter : badSetAt259 t X =
      (badSetFour257 X).filter (fun p => t ≤ mainTermFour (4 : ℤ) p) := by
    unfold badSetAt259 badSetFour257
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p _
    exact ⟨fun h => ⟨le_trans ht1 h, h⟩, fun h => h.2⟩
  rw [hfilter]
  -- Split the bad set into `B_t` and the middle set.
  rw [← Finset.sum_filter_add_sum_filter_not (badSetFour257 X)
    (fun p => t ≤ mainTermFour (4 : ℤ) p)
    (fun p => c * mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ))]
  have hmid : ∑ p ∈ (badSetFour257 X).filter
        (fun p => ¬ t ≤ mainTermFour (4 : ℤ) p),
        (c * mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    obtain ⟨hp1, hpt⟩ := Finset.mem_filter.mp hp
    have hpX : p ∈ admLeFour (4 : ℤ) X := (mem_badSetFour257.mp hp1).1
    have hadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
    have hlt : mainTermFour (4 : ℤ) p < t := not_le.mp hpt
    have hν : (1 : ℝ) ≤ (nuFour (4 : ℤ) p : ℝ) :=
      mod_cast Nat.succ_le_of_lt (nuFour_four_pos251 hadm)
    have hcm : c * mainTermFour (4 : ℤ) p ≤ 1 := by
      have h2 : c * mainTermFour (4 : ℤ) p < c * t :=
        mul_lt_mul_of_pos_left hlt hc0
      have h3 : c * t ≤ c * c⁻¹ := mul_le_mul_of_nonneg_left htc (le_of_lt hc0)
      have h4 : c * c⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hc0)
      linarith
    linarith
  linarith

/-- Conversion: `c·badMass − badNu` is the sum of `c·m_p − ν_p` over the bad set. -/
theorem c_mul_badMass_sub_badNu_eq_sum259 (c : ℝ) (X : ℕ) :
    c * badMassFour257 X - badNuFour257 X =
      ∑ p ∈ badSetFour257 X,
        (c * mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) := by
  rw [show badMassFour257 X = ∑ p ∈ badSetFour257 X, mainTermFour (4 : ℤ) p from rfl,
    show badNuFour257 X = ∑ p ∈ badSetFour257 X, (nuFour (4 : ℤ) p : ℝ) from rfl]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- Conversion: `c·badMass_t − badNu_t` is the sum of `c·m_p − ν_p` over `B_t`. -/
theorem c_mul_badMassAt_sub_badNuAt_eq_sum259 (c t : ℝ) (X : ℕ) :
    c * badMassAt259 t X - badNuAt259 t X =
      ∑ p ∈ badSetAt259 t X,
        (c * mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) := by
  rw [show badMassAt259 t X = ∑ p ∈ badSetAt259 t X, mainTermFour (4 : ℤ) p from rfl,
    show badNuAt259 t X = ∑ p ∈ badSetAt259 t X, (nuFour (4 : ℤ) p : ℝ) from rfl]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- **`[NO-GO]` Threshold shifting does not weaken the budget.**  For
`0 < c ≤ 1` and `1 ≤ t ≤ c⁻¹`, a threshold-`t` bad-set budget implies the
Phase-257 bad-set budget.  Hence `t = 1` is the weakest member of the family and
"use a smaller bad set" cannot make the budget easier. -/
theorem badSet_threshold_no_weaken259 {c t : ℝ} (hc0 : 0 < c) (_hc1 : c ≤ 1)
    (ht1 : 1 ≤ t) (htc : t ≤ c⁻¹) (h : BadSetBudgetAt259 c t) :
    BadSetBudget257 c := by
  obtain ⟨X₀, hX⟩ := h
  refine ⟨X₀, fun X hX0 => ?_⟩
  have hcomp := sum_cm_sub_nu_le_sum_at259 hc0 ht1 htc X
  have hB := c_mul_badMass_sub_badNu_eq_sum259 c X
  have hT := c_mul_badMassAt_sub_badNuAt_eq_sum259 c t X
  have h2 := hX X hX0
  have h3 : ∑ p ∈ badSetAt259 t X,
        (c * mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) ≤ 0 := by
    linarith
  linarith

end ProofGen.Erdos479
