module

public import ProofGen.Erdos479.Phase251SignedFour

/-!
# Erdős Problem 479: Phase 257 — the wall at `k = 4` is a bad-set-only budget

## Scope

This file implements item S1 of `research/wave15/WALL_signed.md` §1.  The signed
wall at `k = 4` is `WeakSignedEquidFour168 4 c`
(`∃ X₀, ∀ X ≥ X₀, c · mainFour 4 X ≤ nuSumFour 4 X`, Phase 168).  The claim is
that it only needs a comparison on the **bad** primes
`B_X = {p ∈ admLeFour 4 X : 1 ≤ mainTermFour 4 p}`.

On the good set `G_X = admLeFour 4 X \ B_X` no input is needed: `m_p < 1`
there by definition, while `ν_p ≥ 1` unconditionally at `k = 4` (Bang,
`nuFour_four_pos251`).  Hence `c · m_p ≤ m_p < 1 ≤ ν_p` for every `c ≤ 1`,
i.e. the good part of the main term is absorbed by the hit mass.  This is
sharper than the wave-12 ε-excess form and bypasses the Phase 167/168
deviation barrier entirely.

## Proved here (no open hypothesis in the statements)

- `mainFour_four_eq_badMass_add_good257`, `nuSumFour_four_eq_badNu_add_goodNu257`:
  the split of the two sums along `B_X` / `G_X`.
- `goodMass_le_goodNu257`, `c_mul_goodMass_le_goodNu257`: the good-set absorption.
- `weakSignedFour168_of_badSetBudget257`: if `c · badMass ≤ badNu` eventually for
  some `c ≤ 1`, then `WeakSignedEquidFour168 4 c`.
- `weakSignedFour168_one_of_badSetBudget257`: the `c = 1` budget gives the wall
  at `c = 1`; `weakSignedFour168_half_of_badSetBudget257` gives it at `1/2`
  (monotonicity).
- `signedEquidPositive237_four_of_badSetBudget257`: any `c ∈ (0, 1]` budget gives
  `SignedEquidPositive237 4`.
- `badSetBudget_iff_excess257`: the budget is exactly the bad-set excess form
  `badMass − badNu ≤ (1 − c) · badMass`; `badSetBudget_imp_excess257` transfers it
  to the wave-12 ε-excess form against the full main term.
- `weakSignedFour168_iff_badSetBudget_with_slack257`: exact form of the wall:
  the bad-set budget *plus the good-set slack* `goodNu − c · goodMass`.

## What remains open (never claimed here)

`BadSetBudget257 c` (`∃ X₀, ∀ X ≥ X₀, c · badMassFour257 X ≤ badNuFour257 X`) is
not proved: it is the remaining analytic input.  The census of
`research/wave15/WALL_signed.md` §7 is `[EVIDENCE]` only: at `X = 257`,
`badNu/badMass = 3.61`, and `ν_p ≥ m_p` at all twelve known bad primes `≤ 257`.
In particular `SignedEquidPositive237 4` is **not** proved here, and Erdős 479
remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The bad and good sets of `admLeFour 4 X` -/

/-- The **bad** primes: admissible `p ≤ X` whose main term is at least `1`. -/
noncomputable def badSetFour257 (X : ℕ) : Finset ℕ :=
  (admLeFour (4 : ℤ) X).filter fun p => 1 ≤ mainTermFour (4 : ℤ) p

/-- The **good** primes: the complement of the bad set in `admLeFour 4 X`. -/
noncomputable def goodSetFour257 (X : ℕ) : Finset ℕ :=
  (admLeFour (4 : ℤ) X).filter fun p => ¬ 1 ≤ mainTermFour (4 : ℤ) p

theorem mem_badSetFour257 {X p : ℕ} :
    p ∈ badSetFour257 X ↔
      p ∈ admLeFour (4 : ℤ) X ∧ 1 ≤ mainTermFour (4 : ℤ) p :=
  Finset.mem_filter

theorem mem_goodSetFour257 {X p : ℕ} :
    p ∈ goodSetFour257 X ↔
      p ∈ admLeFour (4 : ℤ) X ∧ ¬ 1 ≤ mainTermFour (4 : ℤ) p :=
  Finset.mem_filter

/-- Main-term mass on the bad primes, `∑_{p ∈ B_X} m_p`. -/
noncomputable def badMassFour257 (X : ℕ) : ℝ :=
  ∑ p ∈ badSetFour257 X, mainTermFour (4 : ℤ) p

/-- Hit mass on the bad primes, `∑_{p ∈ B_X} ν_p`. -/
noncomputable def badNuFour257 (X : ℕ) : ℝ :=
  ∑ p ∈ badSetFour257 X, (nuFour (4 : ℤ) p : ℝ)

/-- Main-term mass on the good primes, `∑_{p ∈ G_X} m_p`. -/
noncomputable def goodMassFour257 (X : ℕ) : ℝ :=
  ∑ p ∈ goodSetFour257 X, mainTermFour (4 : ℤ) p

/-- Hit mass on the good primes, `∑_{p ∈ G_X} ν_p`. -/
noncomputable def goodNuFour257 (X : ℕ) : ℝ :=
  ∑ p ∈ goodSetFour257 X, (nuFour (4 : ℤ) p : ℝ)

/-! ## 2. Splitting the two sums and nonnegativity -/

/-- `mainFour` splits into the bad part and the good part. -/
theorem mainFour_four_eq_badMass_add_good257 (X : ℕ) :
    mainFour (4 : ℤ) X = badMassFour257 X + goodMassFour257 X := by
  unfold mainFour badMassFour257 goodMassFour257 badSetFour257 goodSetFour257
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- `nuSumFour` splits into the bad part and the good part. -/
theorem nuSumFour_four_eq_badNu_add_goodNu257 (X : ℕ) :
    nuSumFour (4 : ℤ) X = badNuFour257 X + goodNuFour257 X := by
  unfold nuSumFour badNuFour257 goodNuFour257 badSetFour257 goodSetFour257
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem badMassFour257_nonneg (X : ℕ) : 0 ≤ badMassFour257 X :=
  Finset.sum_nonneg fun _ _ => mainTermFour_nonneg

theorem goodMassFour257_nonneg (X : ℕ) : 0 ≤ goodMassFour257 X :=
  Finset.sum_nonneg fun _ _ => mainTermFour_nonneg

theorem badNuFour257_nonneg (X : ℕ) : 0 ≤ badNuFour257 X :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem goodNuFour257_nonneg (X : ℕ) : 0 ≤ goodNuFour257 X :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The bad part of the main term is at most the whole main term. -/
theorem badMass_le_mainFour257 (X : ℕ) : badMassFour257 X ≤ mainFour (4 : ℤ) X := by
  rw [mainFour_four_eq_badMass_add_good257]
  linarith [goodMassFour257_nonneg X]

/-! ## 3. The good primes are free

On `G_X` we have `m_p < 1` by definition and `1 ≤ ν_p` by Bang
(`nuFour_four_pos251`), so `m_p ≤ ν_p` and, for `c ≤ 1`, `c · m_p ≤ ν_p`. -/

theorem mainTerm_le_nu_of_good257 {X p : ℕ} (hp : p ∈ goodSetFour257 X) :
    mainTermFour (4 : ℤ) p ≤ (nuFour (4 : ℤ) p : ℝ) := by
  obtain ⟨hpX, hp1⟩ := mem_goodSetFour257.mp hp
  have hadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
  have hnu : (1 : ℝ) ≤ (nuFour (4 : ℤ) p : ℝ) :=
    mod_cast Nat.succ_le_of_lt (nuFour_four_pos251 hadm)
  have hlt : mainTermFour (4 : ℤ) p < 1 := not_le.mp hp1
  linarith

/-- Good mass is absorbed by the good hit mass (Bang alone). -/
theorem goodMass_le_goodNu257 (X : ℕ) : goodMassFour257 X ≤ goodNuFour257 X :=
  Finset.sum_le_sum fun _ hp => mainTerm_le_nu_of_good257 hp

/-- Good mass is absorbed by the full hit sum. -/
theorem goodMass_le_nuSumFour257 (X : ℕ) : goodMassFour257 X ≤ nuSumFour (4 : ℤ) X := by
  rw [nuSumFour_four_eq_badNu_add_goodNu257]
  linarith [goodMass_le_goodNu257 X, badNuFour257_nonneg X]

/-- For `c ≤ 1`, the good part of the main term scaled by `c` is still absorbed
by the good hit mass. -/
theorem c_mul_goodMass_le_goodNu257 {c : ℝ} (hc1 : c ≤ 1) (X : ℕ) :
    c * goodMassFour257 X ≤ goodNuFour257 X := by
  unfold goodMassFour257 goodNuFour257
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hm0 : 0 ≤ mainTermFour (4 : ℤ) p := mainTermFour_nonneg
  calc c * mainTermFour (4 : ℤ) p
      ≤ 1 * mainTermFour (4 : ℤ) p := mul_le_mul_of_nonneg_right hc1 hm0
    _ = mainTermFour (4 : ℤ) p := one_mul _
    _ ≤ (nuFour (4 : ℤ) p : ℝ) := mainTerm_le_nu_of_good257 hp

/-! ## 4. The bad-set budget suffices for the wall -/

/-- **The bad-set budget:** eventually `c · ∑_B m_p ≤ ∑_B ν_p`. -/
def BadSetBudget257 (c : ℝ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c * badMassFour257 X ≤ badNuFour257 X

/-- **S1 reduction:** the bad-set budget at `c ≤ 1` implies the wall at `c`.

Indeed `c · main = c · badMass + c · goodMass ≤ badNu + goodNu = nuSum`. -/
theorem weakSignedFour168_of_badSetBudget257 {c : ℝ} (hc1 : c ≤ 1)
    (h : BadSetBudget257 c) : WeakSignedEquidFour168 (4 : ℤ) c := by
  obtain ⟨X₀, hX⟩ := h
  refine ⟨X₀, fun X hX0 => ?_⟩
  have hb := hX X hX0
  have hg := c_mul_goodMass_le_goodNu257 hc1 X
  calc c * mainFour (4 : ℤ) X
      = c * (badMassFour257 X + goodMassFour257 X) := by
        rw [mainFour_four_eq_badMass_add_good257]
    _ = c * badMassFour257 X + c * goodMassFour257 X := by ring
    _ ≤ badNuFour257 X + goodNuFour257 X := add_le_add hb hg
    _ = nuSumFour (4 : ℤ) X := (nuSumFour_four_eq_badNu_add_goodNu257 X).symm

/-- The `c = 1` budget (the census form `badMass ≤ badNu`) gives the wall at
`c = 1`. -/
theorem weakSignedFour168_one_of_badSetBudget257 (h : BadSetBudget257 1) :
    WeakSignedEquidFour168 (4 : ℤ) 1 :=
  weakSignedFour168_of_badSetBudget257 le_rfl h

/-- The `c = 1` budget also gives the wall at `c = 1/2` (monotonicity of the
wall in the constant). -/
theorem weakSignedFour168_half_of_badSetBudget257 (h : BadSetBudget257 1) :
    WeakSignedEquidFour168 (4 : ℤ) (1 / 2) :=
  weakSignedFour168_mono237 (by norm_num) (weakSignedFour168_one_of_badSetBudget257 h)

/-- Any bad-set budget with `c ∈ (0, 1]` gives the positive-constant wall
`SignedEquidPositive237 4`. -/
theorem signedEquidPositive237_four_of_badSetBudget257
    (h : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ BadSetBudget257 c) :
    SignedEquidPositive237 (4 : ℤ) := by
  obtain ⟨c, hc0, hc1, hb⟩ := h
  exact signedEquidPositive237_of_weak hc0 (weakSignedFour168_of_badSetBudget257 hc1 hb)

/-! ## 5. Exact forms

The wall at `c` is *exactly* the bad-set budget with the good-set slack
`goodNu − c · goodMass` added on the right.  The plain budget is the stronger
statement obtained by dropping the slack; the converse budget-from-wall would
need the slack to be nonpositive, which is not the case (`c ≤ 1` makes it
`≥ 0` termwise on the good set). -/

/-- Exact slack form: `Wall c ↔` eventually
`c · badMass ≤ badNu + (goodNu − c · goodMass)`. -/
theorem weakSignedFour168_iff_badSetBudget_with_slack257 {c : ℝ} :
    WeakSignedEquidFour168 (4 : ℤ) c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * badMassFour257 X ≤
          badNuFour257 X + (goodNuFour257 X - c * goodMassFour257 X) := by
  unfold WeakSignedEquidFour168
  constructor
  · rintro ⟨X₀, hX⟩
    refine ⟨X₀, fun X hX0 => ?_⟩
    have h1 := hX X hX0
    rw [mainFour_four_eq_badMass_add_good257,
      nuSumFour_four_eq_badNu_add_goodNu257] at h1
    linarith
  · rintro ⟨X₀, hX⟩
    refine ⟨X₀, fun X hX0 => ?_⟩
    have h1 := hX X hX0
    rw [mainFour_four_eq_badMass_add_good257, nuSumFour_four_eq_badNu_add_goodNu257]
    linarith

/-- The budget is exactly the **bad-set excess form**
`badMass − badNu ≤ (1 − c) · badMass` (pure rearrangement). -/
theorem badSetBudget_iff_excess257 {c : ℝ} :
    BadSetBudget257 c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        badMassFour257 X - badNuFour257 X ≤ (1 - c) * badMassFour257 X := by
  unfold BadSetBudget257
  constructor <;> rintro ⟨X₀, hX⟩ <;> refine ⟨X₀, fun X hX0 => ?_⟩
  · linarith [hX X hX0]
  · linarith [hX X hX0]

/-- The budget implies the wave-12 ε-excess form against the full main term
(with `ε = 1 − c`), since `badMass ≤ mainFour`. -/
theorem badSetBudget_imp_excess257 {c : ℝ} (hc : c ≤ 1) (h : BadSetBudget257 c) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      badMassFour257 X - badNuFour257 X ≤ (1 - c) * mainFour (4 : ℤ) X := by
  obtain ⟨X₀, hX⟩ := badSetBudget_iff_excess257.mp h
  refine ⟨X₀, fun X hX0 => ?_⟩
  have h1 := hX X hX0
  have h2 : badMassFour257 X ≤ mainFour (4 : ℤ) X := badMass_le_mainFour257 X
  have h3 : 0 ≤ 1 - c := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 h3)

/-! ## 6. Pointwise form

The pointwise comparison `c · m_p ≤ ν_p` on bad primes only is stronger than
the budget: below a threshold `P₀` the bad mass is a fixed constant, covered
by the fixed bad hit mass after shrinking the constant. -/

/-- Pointwise bad-set comparison: eventually `c · m_p ≤ ν_p` at every bad
admissible prime. -/
def BadSetPointwise257 (c : ℝ) : Prop :=
  ∀ᶠ p : ℕ in Filter.atTop,
    p ∈ admissibleFourPrimes (4 : ℤ) → 1 ≤ mainTermFour (4 : ℤ) p →
      c * mainTermFour (4 : ℤ) p ≤ (nuFour (4 : ℤ) p : ℝ)

/-- Below the threshold the bad set of `X` is the bad set of `P₀ − 1`. -/
theorem badSetFour257_filter_lt_eq {P₀ X : ℕ} (hX : P₀ ≤ X) :
    (badSetFour257 X).filter (fun p => p < P₀) = badSetFour257 (P₀ - 1) := by
  ext p
  simp only [Finset.mem_filter, mem_badSetFour257, mem_admLeFour_iff]
  constructor
  · rintro ⟨⟨⟨hpX, hadm⟩, h1⟩, hlt⟩
    exact ⟨⟨by omega, hadm⟩, h1⟩
  · rintro ⟨⟨hple, hadm⟩, h1⟩
    have h2 : 2 < p := (mem_admissibleFourPrimes_four237.mp hadm).2
    have hP₀ne : P₀ ≠ 0 := by
      rintro rfl
      simp at hple
      omega
    exact ⟨⟨⟨by omega, hadm⟩, h1⟩, Nat.lt_of_le_of_lt hple (Nat.pred_lt hP₀ne)⟩

/-- Bad main mass splits at `P₀` into a fixed prefix and a tail. -/
theorem badMassFour257_eq_prefix_add_tail {P₀ X : ℕ} (hX : P₀ ≤ X) :
    badMassFour257 X = badMassFour257 (P₀ - 1) +
      ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ p < P₀),
        mainTermFour (4 : ℤ) p := by
  unfold badMassFour257
  rw [← badSetFour257_filter_lt_eq hX]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- Bad hit mass splits at `P₀` into a fixed prefix and a tail. -/
theorem badNuFour257_eq_prefix_add_tail {P₀ X : ℕ} (hX : P₀ ≤ X) :
    badNuFour257 X = badNuFour257 (P₀ - 1) +
      ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ p < P₀),
        (nuFour (4 : ℤ) p : ℝ) := by
  unfold badNuFour257
  rw [← badSetFour257_filter_lt_eq hX]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- The tail of the bad set obeys the pointwise comparison with constant `c`
whenever the pointwise comparison `c' ≤ c` holds there. -/
theorem tail_c_mul_le_nu257 {c c' : ℝ} (hc'c : c' ≤ c) {P₀ X : ℕ}
    (hP₀ : ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes (4 : ℤ) →
      1 ≤ mainTermFour (4 : ℤ) p →
        c * mainTermFour (4 : ℤ) p ≤ (nuFour (4 : ℤ) p : ℝ)) :
    ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ p < P₀),
        c' * mainTermFour (4 : ℤ) p
      ≤ ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ p < P₀),
        (nuFour (4 : ℤ) p : ℝ) := by
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpbad, hpP₀⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpX, hm⟩ := mem_badSetFour257.mp hpbad
  have hP₀p : P₀ ≤ p := by omega
  have hν := hP₀ p hP₀p (mem_admLeFour_iff.mp hpX).2 hm
  calc c' * mainTermFour (4 : ℤ) p ≤ c * mainTermFour (4 : ℤ) p :=
        mul_le_mul_of_nonneg_right hc'c mainTermFour_nonneg
    _ ≤ (nuFour (4 : ℤ) p : ℝ) := hν

/-- A bound on the finite bad prefix and the pointwise comparison on the tail
give the bad-set budget at `c'`. -/
theorem badSetBudget_of_prefix_bound {c c' : ℝ} (hc'c : c' ≤ c) {P₀ : ℕ}
    (hprefix : c' * badMassFour257 (P₀ - 1) ≤ badNuFour257 (P₀ - 1))
    (hP₀ : ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes (4 : ℤ) →
      1 ≤ mainTermFour (4 : ℤ) p →
        c * mainTermFour (4 : ℤ) p ≤ (nuFour (4 : ℤ) p : ℝ)) :
    BadSetBudget257 c' := by
  refine ⟨P₀, fun X hX => ?_⟩
  have htail := tail_c_mul_le_nu257 (X := X) hc'c hP₀
  rw [badMassFour257_eq_prefix_add_tail hX, badNuFour257_eq_prefix_add_tail hX]
  calc c' * (badMassFour257 (P₀ - 1) +
        ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ p < P₀),
          mainTermFour (4 : ℤ) p)
      = c' * badMassFour257 (P₀ - 1) +
        c' * ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ p < P₀),
          mainTermFour (4 : ℤ) p := by ring
    _ = c' * badMassFour257 (P₀ - 1) +
        ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ p < P₀),
          c' * mainTermFour (4 : ℤ) p := by rw [Finset.mul_sum]
    _ ≤ badNuFour257 (P₀ - 1) +
        ∑ p ∈ (badSetFour257 X).filter (fun p => ¬ p < P₀),
          (nuFour (4 : ℤ) p : ℝ) := add_le_add hprefix htail

/-- The pointwise bad-set comparison at `c` implies a bad-set budget at some
smaller `c' ∈ (0, 1]`. -/
theorem exists_badSetBudget_of_badSetPointwise257 {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (h : BadSetPointwise257 c) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ 1 ∧ BadSetBudget257 c' := by
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp h
  by_cases hpre : badSetFour257 (P₀ - 1) = ∅
  · -- empty prefix: `c' = c/2` already works, the prefix contributes nothing.
    have hC : badMassFour257 (P₀ - 1) = 0 := by
      unfold badMassFour257
      rw [hpre]
      exact Finset.sum_empty
    have hN : badNuFour257 (P₀ - 1) = 0 := by
      unfold badNuFour257
      rw [hpre]
      exact Finset.sum_empty
    refine ⟨c / 2, by linarith, by linarith,
      badSetBudget_of_prefix_bound (P₀ := P₀) ?_ ?_ hP₀⟩
    · linarith
    · rw [hC, hN, mul_zero]
  · -- nonempty prefix: shrink the constant so that `c' · C₀ ≤ N₀`.
    obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hpre
    have hC1 : 1 ≤ badMassFour257 (P₀ - 1) := by
      have h1 : mainTermFour (4 : ℤ) p₀ ≤ badMassFour257 (P₀ - 1) :=
        Finset.single_le_sum (f := fun p => mainTermFour (4 : ℤ) p)
          (fun _ _ => mainTermFour_nonneg) hp₀
      have h2 : 1 ≤ mainTermFour (4 : ℤ) p₀ := (mem_badSetFour257.mp hp₀).2
      linarith
    have hN1 : 1 ≤ badNuFour257 (P₀ - 1) := by
      have h1 : (nuFour (4 : ℤ) p₀ : ℝ) ≤ badNuFour257 (P₀ - 1) :=
        Finset.single_le_sum (f := fun p => (nuFour (4 : ℤ) p : ℝ))
          (fun _ _ => by positivity) hp₀
      have hadm : p₀ ∈ admissibleFourPrimes (4 : ℤ) :=
        (mem_admLeFour_iff.mp (mem_badSetFour257.mp hp₀).1).2
      have h2 : (1 : ℝ) ≤ (nuFour (4 : ℤ) p₀ : ℝ) :=
        mod_cast Nat.succ_le_of_lt (nuFour_four_pos251 hadm)
      linarith
    have hCpos : 0 < badMassFour257 (P₀ - 1) := by linarith
    have hNpos : 0 < badNuFour257 (P₀ - 1) := by linarith
    refine ⟨min (c / 2) (min 1
        (badNuFour257 (P₀ - 1) / (2 * badMassFour257 (P₀ - 1)))),
      ?_, ?_, badSetBudget_of_prefix_bound (P₀ := P₀) ?_ ?_ hP₀⟩
    · exact lt_min (by linarith) (lt_min one_pos (div_pos hNpos (by linarith)))
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_left _ _) (by linarith)
    · have h1 : min (c / 2) (min 1
          (badNuFour257 (P₀ - 1) / (2 * badMassFour257 (P₀ - 1))))
          ≤ badNuFour257 (P₀ - 1) / (2 * badMassFour257 (P₀ - 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      calc min (c / 2) (min 1
            (badNuFour257 (P₀ - 1) / (2 * badMassFour257 (P₀ - 1)))) *
            badMassFour257 (P₀ - 1)
          ≤ (badNuFour257 (P₀ - 1) / (2 * badMassFour257 (P₀ - 1))) *
              badMassFour257 (P₀ - 1) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = badNuFour257 (P₀ - 1) / 2 := by field_simp
        _ ≤ badNuFour257 (P₀ - 1) := by linarith

/-- The pointwise bad-set comparison at some `c ∈ (0, 1]` gives
`SignedEquidPositive237 4`. -/
theorem signedEquidPositive237_four_of_badSetPointwise257 {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (h : BadSetPointwise257 c) : SignedEquidPositive237 (4 : ℤ) := by
  obtain ⟨c', hc'0, hc'1, hb⟩ := exists_badSetBudget_of_badSetPointwise257 hc0 hc1 h
  exact signedEquidPositive237_four_of_badSetBudget257 ⟨c', hc'0, hc'1, hb⟩

end ProofGen.Erdos479
