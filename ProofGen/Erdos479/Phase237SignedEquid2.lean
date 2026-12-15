module

public import ProofGen.Erdos479.Phase237SignedEquid
public import ProofGen.Erdos479.Phase168TerminalRepair

/-!
# Erdős Problem 479: Phase 237 (cont.) — Signed equidistribution, general-`k` count form

## Scope

This file extends `Phase237SignedEquid.lean` from the structural identities to a
**general-`k` count-level characterization of the wall** `WeakSignedEquidFour168`
(Phase 168) and records the next exactly computable instance `k = 4`.

Recall the per-prime residue counts (`Phase237SignedEquid.lean`):

`N_v = resCount237 k p v = #{q ∈ bigPrimeDivsFour k p : q ≡ v (mod ordFour p)}`,

the reduced divisor count `ω_p = ∑_v N_v` (over all of `ZMod (ordFour p)`) and the
signed deviation `ν_p − ω_p/φ_p`, where `ν_p = nuFour k p` is the number of retained
divisors in the class of the discrete logarithm `a_p = discLogFour k p`.

## What is proved here (standard axioms only)

1. **Count level (§1).**
   - `nuFour_eq_resCount237`: `ν_p = N_{a_p}` *as natural numbers* (Phase 237
     proved the real-valued difference form only).
   - `mainTermFour_eq_sum_resCount237_div`: `ω_p/φ_p` is the average of the class
     counts over the unit classes.
   - `charSecondMomentTermFour_eq_count237`: the per-prime `χ²` defect is exactly
     `Pairs_p/φ_p − (ω_p/φ_p)²` (collision density minus squared average).
   - `coord_dev237`: the deviation is the integer `φ_p·N_{a_p} − ω_p` over `φ_p`.

2. **Exact wall characterization (§2).**  With
   `countSum237 k X = ∑_{p ≤ X} N_{a_p}` (= `nuSumFour k X`):
   - `weakSignedEquidFour168_iff_count237`:
     `WeakSignedEquidFour168 k c ↔ ∃ X₀, ∀ X ≥ X₀, c·mainFour k X ≤ countSum237 k X`;
   - `signedEquidPositive237_iff_count237`:
     `SignedEquidPositive237 k ↔ ∃ c > 0, ∃ X₀, ∀ X ≥ X₀, c·mainFour k X ≤ countSum237 k X`;
   - `weakSignedEquidFour168_iff_sum_dev237` (and the centred
     `signedEquidPositive237_iff_count_sub237`): the same with
     `∑_p (N_{a_p} − ω_p/φ_p)` on the right (`countSum237_sub_mainFour_eq_sum_dev237`);
   - `signedEquidPositive237_iff_exists_inv_nat_succ237`: the existential constant
     can be taken of the form `1/(n+1)`;
   - `sum_sq_dev_le_weightedCharSecondMoment237` and
     `weakSignedEquidFour168_of_defect_budget237`: the second-moment route in
     exact form, `√(N_X·weightedSecondMoment) ≤ (1−c)·mainFour ⟹ wall(c)`
     (`signedEquidPositive237_of_defect_budget237` for the positive form).

3. **The instance `k = 4` (§3).**  At `k = 4` *every* odd prime is admissible:
   `p ∈ admissibleFourPrimes 4 ↔ p.Prime ∧ 2 < p`, and the
   discrete-log class is always `1` (`discLogFour_four237`), so the wall at
   `k = 4` is exactly an eventual inequality against `∑_p N_1`
   (`weakSignedEquidFour168_four_iff237`).  At `p = 13` the exact data is
   `ordFour 13 = 6`, `bigPrimeDivsFour 4 13 = {17, 241}`, `N_1 = N_5 = 1`,
   `ω = 2`, `φ = 2`, `Pairs = 2`, so `mainTermFour 4 13 = 1 = nuFour 4 13`
   and the defect `charSecondMomentTermFour 4 13` vanishes (coordinate positivity
   holds with equality at `13`), while `ν_13 = 1 < 2 = ω_13` refutes the
   "all divisors hit" sub-route `AllHit237` at `k = 4` (`not_allHit_four237`;
   `AllHit237 k` would imply `SignedEquidPositive237 k`, see
   `signedEquidPositive237_of_allHit237`).
   A computational scan (not formalized) finds no failure of coordinate
   positivity at `k = 4` for primes `p ≤ 260` where `4^p − 4` factors completely;
   hence the wall at `k = 4` is *not* decided here.

## Honest assessment

The general-`k` count form is exact but does not by itself bound the signed sum;
it exhibits the wall as a comparison between the hit count `N_{a_p}` and the
average class count.  The defect budget of `weakSignedEquidFour168_of_defect_budget237`
is only a sufficient condition, and Phase 168 shows the related Cauchy–Schwarz
budget fails in the good regime; no budget is proved here.  Erdős 479 remains
**open**; nothing here proves `SignedEquidPositive237 k` for any new `k`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Count-level identities for general `k` -/

/-- The hit divisors are exactly the class-`a_p` fibre of the retained divisors
under reduction modulo `ordFour p` (no admissibility needed). -/
theorem hitPrimeDivsFour_eq_filter237 (k : ℤ) (p : ℕ) :
    hitPrimeDivsFour k p =
      (bigPrimeDivsFour k p).filter
        (fun q : ℕ => (q : ZMod (ordFour p)) = ((discLogFour k p : ℕ) : ZMod (ordFour p))) := by
  unfold hitPrimeDivsFour
  exact Finset.filter_congr
    (fun q _ => (ZMod.natCast_eq_natCast_iff q (discLogFour k p) (ordFour p)).symm)

/-- **Exact count identity:** the hit count is the residue count in the class of
the discrete logarithm, `ν_p = N_{a_p}` (as natural numbers). -/
theorem nuFour_eq_resCount237 (k : ℤ) (p : ℕ) :
    nuFour k p = resCount237 k p ((discLogFour k p : ℕ) : ZMod (ordFour p)) := by
  unfold nuFour resCount237
  rw [hitPrimeDivsFour_eq_filter237]

/-- The main term is the average class count over the unit classes:
`ω_p/φ_p = (∑_{v unit} N_v)/φ_p`. -/
theorem mainTermFour_eq_sum_resCount237_div {k : ℤ} {p : ℕ} [NeZero (ordFour p)] :
    mainTermFour k p =
      (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
        (resCount237 k p v : ℝ)) / (Nat.totient (ordFour p) : ℝ) := by
  unfold mainTermFour
  rw [← sum_resCount237_units (k := k) (p := p), Nat.cast_sum]

/-- **Exact defect formula:** the per-prime `χ²` defect is the collision density
minus the squared average count,
`defect_p = Pairs_p/φ_p − (ω_p/φ_p)²`. -/
theorem charSecondMomentTermFour_eq_count237 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) [NeZero (ordFour p)] :
    charSecondMomentTermFour k p =
      (pairsCardFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ) -
        ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2 := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  have hcard : ((Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v)).card : ℝ) =
      (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast card_filter_isUnit_zmod237 (n := ordFour p)
  have hsum : (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
      (resCount237 k p v : ℝ)) = (omegaFour k p : ℝ) := by
    exact_mod_cast sum_resCount237_units (p := p)
  have hsq : (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
      (resCount237 k p v : ℝ) ^ 2) = (pairsCardFour k p : ℝ) := by
    rw [Finset.sum_subset
      (s₁ := Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v))
      (s₂ := Finset.univ) (f := fun v => (resCount237 k p v : ℝ) ^ 2)
      (Finset.filter_subset _ _) (fun v _ hv => by
        rw [resCount237_eq_zero_of_not_isUnit (by simpa using hv)]
        simp)]
    exact_mod_cast (pairsCardFour_eq_sum_resCount237_sq k p).symm
  have hexp : ∀ v : ZMod (ordFour p),
      ((resCount237 k p v : ℝ) -
          (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2 =
        (resCount237 k p v : ℝ) ^ 2 -
          2 * ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) *
            (resCount237 k p v : ℝ) +
          ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2 :=
    fun v => by ring
  have h2 : (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
      ((resCount237 k p v : ℝ) -
        (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2) =
      (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
        (resCount237 k p v : ℝ) ^ 2) -
      2 * ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) *
        (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
          (resCount237 k p v : ℝ)) +
      (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
        ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2) := by
    rw [Finset.sum_congr rfl (fun v _ => hexp v), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdiag := sum_sq_centered_resCount237 hp
  rw [h2, hsum, hsq, Finset.sum_const, nsmul_eq_mul, hcard] at hdiag
  -- hdiag : Pairs − 2·(ω/φ)·ω + φ·(ω/φ)² = φ · defect
  have hφne : (Nat.totient (ordFour p) : ℝ) ≠ 0 := ne_of_gt hφpos
  have hsqavg : (Nat.totient (ordFour p) : ℝ) *
      ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2
      = (omegaFour k p : ℝ) ^ 2 / (Nat.totient (ordFour p) : ℝ) := by
    field_simp
  rw [hsqavg] at hdiag
  have hmid : (pairsCardFour k p : ℝ) -
      2 * ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) * (omegaFour k p : ℝ)
      = (pairsCardFour k p : ℝ) - 2 * (omegaFour k p : ℝ) ^ 2 /
          (Nat.totient (ordFour p) : ℝ) := by
    field_simp
  rw [hmid] at hdiag
  have hdiag' : (pairsCardFour k p : ℝ) -
      (omegaFour k p : ℝ) ^ 2 / (Nat.totient (ordFour p) : ℝ) =
      (Nat.totient (ordFour p) : ℝ) * charSecondMomentTermFour k p := by
    rw [← hdiag]
    ring
  have h5 : charSecondMomentTermFour k p =
      ((pairsCardFour k p : ℝ) -
          (omegaFour k p : ℝ) ^ 2 / (Nat.totient (ordFour p) : ℝ)) /
        (Nat.totient (ordFour p) : ℝ) := by
    rw [eq_div_iff hφne, mul_comm]
    exact hdiag'.symm
  rw [h5, sub_div, div_pow]
  field_simp

/-- **Deviation as an integer over `φ_p`:**
`ν_p − ω_p/φ_p = (φ_p·N_{a_p} − ω_p)/φ_p`. -/
theorem coord_dev237 {k : ℤ} {p : ℕ} [NeZero (ordFour p)] :
    (nuFour k p : ℝ) - mainTermFour k p =
      ((Nat.totient (ordFour p) : ℝ) *
          (resCount237 k p ((discLogFour k p : ℕ) : ZMod (ordFour p)) : ℝ) -
        (omegaFour k p : ℝ)) / (Nat.totient (ordFour p) : ℝ) := by
  have hφne : (Nat.totient (ordFour p) : ℝ) ≠ 0 := by
    have h1 : 0 < Nat.totient (ordFour p) :=
      Nat.totient_pos.mpr (Nat.pos_of_ne_zero NeZero.out)
    exact_mod_cast ne_of_gt h1
  unfold mainTermFour
  rw [← nuFour_eq_resCount237]
  field_simp

/-! ## 2. The wall as an exact count inequality -/

/-- The signed hit sum expressed through residue counts:
`∑_{p ≤ X} N_{a_p}` (equal to `nuSumFour k X`). -/
noncomputable def countSum237 (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (resCount237 k p ((discLogFour k p : ℕ) : ZMod (ordFour p)) : ℝ)

/-- `countSum237` is `nuSumFour`, termwise by `nuFour_eq_resCount237`. -/
theorem nuSumFour_eq_countSum237 (k : ℤ) (X : ℕ) :
    nuSumFour k X = countSum237 k X := by
  unfold nuSumFour countSum237
  exact Finset.sum_congr rfl (fun p _ => by rw [nuFour_eq_resCount237])

/-- **The wall in exact count form:**
`WeakSignedEquidFour168 k c` iff eventually `c·mainFour ≤ ∑ N_{a_p}`. -/
theorem weakSignedEquidFour168_iff_count237 (k : ℤ) (c : ℝ) :
    WeakSignedEquidFour168 k c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c * mainFour k X ≤ countSum237 k X := by
  unfold WeakSignedEquidFour168
  constructor
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by rw [← nuSumFour_eq_countSum237]; exact h X hX⟩
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by rw [nuSumFour_eq_countSum237]; exact h X hX⟩

/-- **The positive-constant wall in exact count form:**
`SignedEquidPositive237 k` iff some `c > 0` makes `c·mainFour ≤ ∑ N_{a_p}`
eventually. -/
theorem signedEquidPositive237_iff_count237 (k : ℤ) :
    SignedEquidPositive237 k ↔
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * mainFour k X ≤ countSum237 k X := by
  unfold SignedEquidPositive237
  exact exists_congr
    (fun c => and_congr_right (fun _ => weakSignedEquidFour168_iff_count237 k c))

/-- The centred signed sum as a sum of per-prime count deviations. -/
theorem countSum237_sub_mainFour_eq_sum_dev237 (k : ℤ) (X : ℕ) :
    countSum237 k X - mainFour k X =
      ∑ p ∈ admLeFour k X,
        ((resCount237 k p ((discLogFour k p : ℕ) : ZMod (ordFour p)) : ℝ) -
          (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) := by
  rw [← nuSumFour_eq_countSum237]
  unfold nuSumFour mainFour
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl
    (fun p hp => nuFour_sub_mainTermFour_eq_resCount237 (mem_admLeFour_iff.mp hp).2)

/-- **The wall in deviation-sum form:** `c·main ≤ νSum` iff
`(c−1)·main ≤ ∑_p (N_{a_p} − ω_p/φ_p)`. -/
theorem weakSignedEquidFour168_iff_sum_dev237 (k : ℤ) (c : ℝ) :
    WeakSignedEquidFour168 k c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (c - 1) * mainFour k X ≤
          ∑ p ∈ admLeFour k X,
            ((resCount237 k p ((discLogFour k p : ℕ) : ZMod (ordFour p)) : ℝ) -
              (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) := by
  rw [weakSignedEquidFour168_iff_count237]
  constructor
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by
      rw [← countSum237_sub_mainFour_eq_sum_dev237]
      linarith [h X hX]⟩
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by
      have h' := h X hX
      rw [← countSum237_sub_mainFour_eq_sum_dev237] at h'
      linarith⟩

/-- **Squared deviations are dominated by the weighted second moment**
(per-prime `(ν_p − m_p)² ≤ (φ_p − 1)·defect_p`). -/
theorem sum_sq_dev_le_weightedCharSecondMoment237 (k : ℤ) (X : ℕ) :
    (∑ p ∈ admLeFour k X, ((nuFour k p : ℝ) - mainTermFour k p) ^ 2) ≤
      weightedCharSecondMomentFour k X := by
  unfold weightedCharSecondMomentFour
  exact Finset.sum_le_sum
    (fun p hp => signed_coord_sq_le_defect237 (mem_admLeFour_iff.mp hp).2)

/-- **Defect budget suffices for the wall:** if
`√(N_X · weightedSecondMoment) ≤ (1−c)·mainFour` eventually, then the wall
holds with constant `c` (Cauchy–Schwarz over `p` plus the per-prime defect
bound).  This is the exact second-moment trade-off; whether the budget can hold
is a separate (open) question. -/
theorem weakSignedEquidFour168_of_defect_budget237 {k : ℤ} {c : ℝ}
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      Real.sqrt (((admLeFour k X).card : ℝ) *
        weightedCharSecondMomentFour k X) ≤ (1 - c) * mainFour k X) :
    WeakSignedEquidFour168 k c := by
  obtain ⟨X₀, hX₀⟩ := h
  refine ⟨X₀, fun X hX => ?_⟩
  have hcs : (∑ p ∈ admLeFour k X,
      ((nuFour k p : ℝ) - mainTermFour k p)) ^ 2 ≤
      ((admLeFour k X).card : ℝ) *
        ∑ p ∈ admLeFour k X, ((nuFour k p : ℝ) - mainTermFour k p) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hW := sum_sq_dev_le_weightedCharSecondMoment237 k X
  have hcard : (0 : ℝ) ≤ ((admLeFour k X).card : ℝ) := by positivity
  have hsq : (∑ p ∈ admLeFour k X,
      ((nuFour k p : ℝ) - mainTermFour k p)) ^ 2 ≤
      ((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X :=
    le_trans hcs (mul_le_mul_of_nonneg_left hW hcard)
  have habs : |∑ p ∈ admLeFour k X, ((nuFour k p : ℝ) - mainTermFour k p)| ≤
      Real.sqrt (((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hbudget := hX₀ X hX
  have hS : -(1 - c) * mainFour k X ≤
      ∑ p ∈ admLeFour k X, ((nuFour k p : ℝ) - mainTermFour k p) := by
    have h1 := neg_abs_le (∑ p ∈ admLeFour k X, ((nuFour k p : ℝ) - mainTermFour k p))
    linarith
  have hnu : nuSumFour k X - mainFour k X =
      ∑ p ∈ admLeFour k X, ((nuFour k p : ℝ) - mainTermFour k p) := by
    unfold nuSumFour mainFour
    rw [Finset.sum_sub_distrib]
  linarith

/-- The defect budget gives `SignedEquidPositive237`. -/
theorem signedEquidPositive237_of_defect_budget237 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      Real.sqrt (((admLeFour k X).card : ℝ) *
        weightedCharSecondMomentFour k X) ≤ (1 - c) * mainFour k X) :
    SignedEquidPositive237 k :=
  ⟨c, hc, weakSignedEquidFour168_of_defect_budget237 h⟩

/-- Centred count form: the wall at `c` iff eventually
`(c−1)·mainFour ≤ countSum237 − mainFour`. -/
theorem signedEquidPositive237_iff_count_sub237 (k : ℤ) :
    SignedEquidPositive237 k ↔
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (c - 1) * mainFour k X ≤ countSum237 k X - mainFour k X := by
  rw [signedEquidPositive237_iff_count237]
  constructor
  · rintro ⟨c, hc, X₀, h⟩
    exact ⟨c, hc, X₀, fun X hX => by linarith [h X hX]⟩
  · rintro ⟨c, hc, X₀, h⟩
    exact ⟨c, hc, X₀, fun X hX => by linarith [h X hX]⟩

/-- The existential constant in `SignedEquidPositive237` may be taken of the form
`1/(n+1)` (the wall is monotone in the constant). -/
theorem signedEquidPositive237_iff_exists_inv_nat_succ237 (k : ℤ) :
    SignedEquidPositive237 k ↔ ∃ n : ℕ, WeakSignedEquidFour168 k (1 / (n + 1)) := by
  constructor
  · rintro ⟨c, hc, hw⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
    have h1c : (0 : ℝ) < 1 / c := one_div_pos.mpr hc
    have hnpos : 0 < n := by
      have hnr : (0 : ℝ) < (n : ℝ) := lt_trans h1c hn
      exact_mod_cast hnr
    have hnc : 1 / (n : ℝ) < c :=
      (one_div_lt (by exact_mod_cast hnpos) hc).mpr hn
    have hle' : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hnpos) (by linarith)
    have hle : (1 : ℝ) / (n + 1) ≤ 1 / (n : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hle'
    exact ⟨n, weakSignedFour168_mono237 (le_trans hle hnc.le) hw⟩
  · rintro ⟨n, hw⟩
    exact ⟨1 / (n + 1), by positivity, hw⟩

/-! ## 3. The instance `k = 4`: every odd prime is admissible -/

/-- At `k = 4` every odd prime is admissible (`ord_p(4) = ord_p(4)` trivially). -/
theorem mem_admissibleFourPrimes_four237 {p : ℕ} :
    p ∈ admissibleFourPrimes (4 : ℤ) ↔ p.Prime ∧ 2 < p := by
  simp only [admissibleFourPrimes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · intro h
      have hp4 : p ∣ 4 := by exact_mod_cast h
      have hp2 : p ∣ 2 := h1.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4)
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq h1 Nat.prime_two).mp hp2
      omega
    · push_cast
      rfl

/-- Membership in `admLeFour 4 X`: the odd primes `≤ X`. -/
theorem mem_admLeFour_four237 {X p : ℕ} :
    p ∈ admLeFour (4 : ℤ) X ↔ p ≤ X ∧ p.Prime ∧ 2 < p := by
  rw [mem_admLeFour_iff, mem_admissibleFourPrimes_four237]

/-- At `k = 4`, the discrete-log class is the class `1`
(in `ZMod (ordFour p)`; trivial when `ordFour p = 1`). -/
theorem discLogFour_four237 {p : ℕ} (hp : p ∈ admissibleFourPrimes (4 : ℤ)) :
    ((discLogFour 4 p : ℕ) : ZMod (ordFour p)) = 1 := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  obtain ⟨hlt, heq⟩ := discLogFour_spec hp
  by_cases hd : ordFour p = 1
  · rw [hd]
    exact Subsingleton.elim _ _
  · have hd2 : 1 < ordFour p := by omega
    have ha0 : discLogFour 4 p ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at heq
      have h4eq : ((4 : ℕ) : ZMod p) = 1 := by simpa using heq.symm
      have h3 : (3 : ZMod p) = 0 := by
        have h : ((4 : ℕ) : ZMod p) - 1 = 0 := by rw [h4eq]; ring
        rwa [show ((4 : ℕ) : ZMod p) - 1 = 3 by norm_num] at h
      have hpdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
      have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp hpdvd
      rw [hp3] at hd
      exact hd ordFour_three237
    have ha1 : 1 ≤ discLogFour 4 p := Nat.one_le_iff_ne_zero.mpr ha0
    have hcancel : (4 : ZMod p) ^ (discLogFour 4 p - 1) = 1 := by
      have h4 : (4 : ZMod p) ^ discLogFour 4 p = (4 : ZMod p) ^ 1 := by
        rw [pow_one]
        simpa using heq
      have hstep : (4 : ZMod p) ^ (discLogFour 4 p - 1) * 4 = 4 := by
        rw [← pow_succ, Nat.sub_add_cancel ha1, h4, pow_one]
      have hord1 : (4 : ZMod p) ^ ordFour p = 1 := pow_orderOf_eq_one _
      have h3 : (4 : ZMod p) ^ ordFour p = (4 : ZMod p) * (4 : ZMod p) ^ (ordFour p - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ ordFour p by omega)]
      have h2 : (4 : ZMod p) ^ (discLogFour 4 p - 1) * (4 : ZMod p) ^ ordFour p = 1 := by
        rw [h3, ← mul_assoc, hstep, ← h3, hord1]
      simpa [hord1] using h2
    have hddvd : ordFour p ∣ discLogFour 4 p - 1 :=
      orderOf_dvd_iff_pow_eq_one.mpr hcancel
    have hlt' : discLogFour 4 p - 1 < ordFour p := by omega
    have hzero : discLogFour 4 p - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hddvd hlt'
    have hone : discLogFour 4 p = 1 := by omega
    rw [hone]
    norm_num

/-- `ordFour 13 = 6` (`4` has order `6` modulo `13`). -/
theorem ordFour_thirteen237 : ordFour 13 = 6 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- `4^13 − 4 = 67108860 = 2^2·3^2·5·7·13·17·241`, so the retained prime
divisors at `p = 13`, `k = 4` are `{17, 241}`. -/
theorem bigPrimeDivsFour_four_thirteen237 : bigPrimeDivsFour (4 : ℤ) 13 = {17, 241} := by
  have hN : (4 : ℤ) ^ 13 - 4 = (67108860 : ℤ) := by norm_num
  ext q
  rw [mem_bigPrimeDivsFour_iff (by rw [hN]; norm_num), ordFour_thirteen237]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hqprime, hq13, hq6, hqdvd⟩
    have hqN : q ∣ 67108860 := by
      have h : (q : ℤ) ∣ (67108860 : ℤ) := by rw [← hN]; exact hqdvd
      exact_mod_cast h
    have hq2 : q ≠ 2 := by omega
    have hq3 : q ≠ 3 := by omega
    have hq5 : q ≠ 5 := by omega
    have hq7 : q ≠ 7 := by omega
    have hq13' : q ≠ 13 := by omega
    have hcop : Nat.Coprime q (2 ^ 2 * 3 ^ 2 * 5 * 7 * 13) := by
      have h2 : Nat.Coprime q 2 := (Nat.coprime_primes hqprime Nat.prime_two).mpr hq2
      have h3 : Nat.Coprime q 3 := (Nat.coprime_primes hqprime (by norm_num)).mpr hq3
      have h5 : Nat.Coprime q 5 := (Nat.coprime_primes hqprime (by norm_num)).mpr hq5
      have h7 : Nat.Coprime q 7 := (Nat.coprime_primes hqprime (by norm_num)).mpr hq7
      have h13 : Nat.Coprime q 13 := (Nat.coprime_primes hqprime (by norm_num)).mpr hq13'
      have h22 : Nat.Coprime q (2 ^ 2) := by simpa using h2.pow_right 2
      have h32 : Nat.Coprime q (3 ^ 2) := by simpa using h3.pow_right 2
      exact (((h22.mul_right h32).mul_right h5).mul_right h7).mul_right h13
    have hq4097 : q ∣ 4097 := by
      have hsplit : 67108860 = 2 ^ 2 * 3 ^ 2 * 5 * 7 * 13 * 4097 := by norm_num
      rw [hsplit] at hqN
      exact hcop.dvd_of_dvd_mul_left hqN
    have h4097 : (4097 : ℕ) = 17 * 241 := by norm_num
    rw [h4097] at hq4097
    rcases hqprime.dvd_mul.mp hq4097 with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h)
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `ω(13) = 2` at `k = 4`. -/
theorem omegaFour_four_thirteen237 : omegaFour (4 : ℤ) 13 = 2 := by
  unfold omegaFour
  rw [bigPrimeDivsFour_four_thirteen237]
  norm_num

/-- `φ(ordFour 13) = φ(6) = 2`. -/
theorem totient_ordFour_thirteen237 : Nat.totient (ordFour 13) = 2 := by
  rw [ordFour_thirteen237]
  decide

/-- `mainTermFour 4 13 = 2/2 = 1`. -/
theorem mainTermFour_four_thirteen237 : mainTermFour (4 : ℤ) 13 = 1 := by
  unfold mainTermFour
  rw [omegaFour_four_thirteen237, totient_ordFour_thirteen237]
  norm_num

/-- The class count `N_1 = 1` at `k = 4`, `p = 13` (`241 ≡ 1 mod 6`). -/
theorem resCount237_four_thirteen_one237 : resCount237 (4 : ℤ) 13 1 = 1 := by
  unfold resCount237
  rw [bigPrimeDivsFour_four_thirteen237, ordFour_thirteen237]
  decide

/-- The class count `N_5 = 1` at `k = 4`, `p = 13` (`17 ≡ 5 mod 6`):
a non-`discLog` class carries a retained divisor. -/
theorem resCount237_four_thirteen_five237 : resCount237 (4 : ℤ) 13 5 = 1 := by
  unfold resCount237
  rw [bigPrimeDivsFour_four_thirteen237, ordFour_thirteen237]
  decide

/-- `discLogFour 4 13 = 1`. -/
theorem discLogFour_four_thirteen237 : discLogFour (4 : ℤ) 13 = 1 := by
  have hp : 13 ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hcast := discLogFour_four237 hp
  rw [ordFour_thirteen237] at hcast
  obtain ⟨hlt, -⟩ := discLogFour_spec hp
  rw [ordFour_thirteen237] at hlt
  have hmod : discLogFour (4 : ℤ) 13 ≡ 1 [MOD 6] :=
    (ZMod.natCast_eq_natCast_iff (discLogFour 4 13) 1 6).mp hcast
  have h2 : discLogFour (4 : ℤ) 13 % 6 = 1 := by
    have := hmod
    rwa [Nat.ModEq] at this
  omega

/-- `ν(13) = 1` at `k = 4`: the retained divisors lie one in class `1` and one in
class `5`, while the discrete log is `1`. -/
theorem nuFour_four_thirteen237 : nuFour (4 : ℤ) 13 = 1 := by
  rw [nuFour_eq_resCount237, discLogFour_four_thirteen237, Nat.cast_one]
  exact resCount237_four_thirteen_one237

/-- `ν_13 < ω_13` at `k = 4`: not every retained divisor lies in the class of the
discrete log. -/
theorem nuFour_lt_omegaFour_four_thirteen237 : nuFour (4 : ℤ) 13 < omegaFour (4 : ℤ) 13 := by
  rw [nuFour_four_thirteen237, omegaFour_four_thirteen237]
  norm_num

/-- **The "all divisors hit" sub-route**: every retained divisor is congruent to
the discrete log modulo `ordFour p`, i.e. `ν_p = ω_p` for all admissible `p`. -/
def AllHit237 (k : ℤ) : Prop :=
  ∀ p ∈ admissibleFourPrimes k, nuFour k p = omegaFour k p

/-- The all-hit sub-route implies coordinate positivity
(`ν_p = ω_p ≥ ω_p/φ_p`). -/
theorem coordPositive237_of_allHit237 {k : ℤ} (h : AllHit237 k) : CoordPositive237 k := by
  intro p hp
  have hhit : nuFour k p = omegaFour k p := h p hp
  unfold mainTermFour
  rw [hhit]
  have hφ : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
    have h1 : 0 < Nat.totient (ordFour p) :=
      Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hp)
    exact_mod_cast h1
  exact div_le_self (by positivity) hφ

/-- The all-hit sub-route implies the wall with constant `c = 1`
(since `ω_p ≥ ω_p/φ_p`). -/
theorem signedEquidPositive237_of_allHit237 {k : ℤ} (h : AllHit237 k) :
    SignedEquidPositive237 k := by
  refine ⟨1, one_pos, ?_⟩
  refine ⟨0, fun X _ => ?_⟩
  rw [one_mul]
  unfold mainFour nuSumFour
  apply Finset.sum_le_sum
  intro p hp
  have hp' : p ∈ admissibleFourPrimes k := (mem_admLeFour_iff.mp hp).2
  have hhit : (nuFour k p : ℝ) = (omegaFour k p : ℝ) := by rw [h p hp']
  rw [hhit]
  unfold mainTermFour
  have hφ : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
    have h1 : 0 < Nat.totient (ordFour p) :=
      Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hp')
    exact_mod_cast h1
  exact div_le_self (by positivity) hφ

/-- **The all-hit sub-route is refuted at `k = 4`** (witness `p = 13`). -/
theorem not_allHit_four237 : ¬ AllHit237 4 := by
  intro h
  have h13 := h 13 (mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩)
  rw [nuFour_four_thirteen237, omegaFour_four_thirteen237] at h13
  norm_num at h13

/-- **The wall at `k = 4` is exactly an eventual inequality between
`mainFour` and the class-`1` counts `∑_p N_1`** (the discrete-log class is
always `1` at `k = 4`). -/
theorem weakSignedEquidFour168_four_iff237 (c : ℝ) :
    WeakSignedEquidFour168 4 c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * mainFour 4 X ≤ ∑ p ∈ admLeFour (4 : ℤ) X, (resCount237 4 p 1 : ℝ) := by
  rw [weakSignedEquidFour168_iff_count237]
  have hsum : ∀ X : ℕ, countSum237 4 X =
      ∑ p ∈ admLeFour (4 : ℤ) X, (resCount237 4 p 1 : ℝ) := by
    intro X
    unfold countSum237
    exact Finset.sum_congr rfl
      (fun p hp => by rw [discLogFour_four237 (mem_admLeFour_iff.mp hp).2])
  constructor
  · rintro ⟨X₀, h⟩
    refine ⟨X₀, fun X hX => ?_⟩
    rw [← hsum X]
    exact h X hX
  · rintro ⟨X₀, h⟩
    refine ⟨X₀, fun X hX => ?_⟩
    rw [hsum X]
    exact h X hX

/-- Collision count at `k = 4`, `p = 13`: `∑_v N_v² = 1² + 1² = 2`. -/
theorem pairsCardFour_four_thirteen237 : pairsCardFour (4 : ℤ) 13 = 2 := by
  unfold pairsCardFour
  rw [bigPrimeDivsFour_four_thirteen237, ordFour_thirteen237]
  decide

set_option linter.style.haveILetI false in
/-- The per-prime `χ²` defect vanishes at `k = 4`, `p = 13`
(`Pairs/φ = 1 = (ω/φ)²`): the class counts are exactly uniform. -/
theorem charSecondMomentTermFour_four_thirteen237 :
    charSecondMomentTermFour (4 : ℤ) 13 = 0 := by
  haveI : NeZero (ordFour 13) := ⟨by rw [ordFour_thirteen237]; norm_num⟩
  rw [charSecondMomentTermFour_eq_count237
    (mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩)]
  rw [pairsCardFour_four_thirteen237, omegaFour_four_thirteen237,
    totient_ordFour_thirteen237]
  norm_num

/-- **The positive-constant wall at `k = 4`, in exact count form:** some
`1/(n+1)` eventually bounds `mainFour` by the class-`1` counts. -/
theorem signedEquidPositive237_four_iff_exists_count237 :
    SignedEquidPositive237 4 ↔
      ∃ n : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (1 / (n + 1)) * mainFour 4 X ≤
          ∑ p ∈ admLeFour (4 : ℤ) X, (resCount237 4 p 1 : ℝ) := by
  rw [signedEquidPositive237_iff_exists_inv_nat_succ237]
  constructor
  · rintro ⟨n, h⟩
    rw [weakSignedEquidFour168_four_iff237] at h
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, (weakSignedEquidFour168_four_iff237 _).mpr h⟩

/-- Coordinate positivity holds with equality at `k = 4`, `p = 13`
(`ν_13 = main_13 = 1`). -/
theorem coordPositive_at_thirteen237 :
    mainTermFour (4 : ℤ) 13 ≤ (nuFour (4 : ℤ) 13 : ℝ) := by
  rw [mainTermFour_four_thirteen237, nuFour_four_thirteen237]
  norm_num

end ProofGen.Erdos479







