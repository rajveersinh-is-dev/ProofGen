module

public import ProofGen.Erdos479.Phase264AxisRight

/-!
# Erdős Problem 479: Phase 267 -- the right canonical bridge `RightCanonOrbitLogFive`

## The target

`Phase264AxisRight` reduces the AP-mean axis to the two named inputs
`AxisLowOrbitLogFive k` and `RightCanonOrbitLogFive k`
(`axisLowOrbitToAPMean_of_canon264`).  The second one is

`∑_{ℓ ∈ levelRangeTwo X} (O₂^{canon}(ℓ) − N_ℓ/(2ℓ))² ≤ C·X√X/(log X)⁵`,

where `O₂^{canon}(ℓ) = #{p ∈ AP : orderOf (kummerCharMod237 p ℓ k) = 2}` is the
order-`2` orbit count of the explicit Kummer character, while the opaque count
`O₂^{(k)}(ℓ)` entering `AxisLowOrbitLogFive` is the order-`2` orbit count of
`powResidueVal169`.  The exact remaining step is the identification
`O₂^{canon} = O₂^{(k)}` -- `KummerCharRep237`-type information about the opaque
`Classical.choose`, which Phase 263 shows the Phase 169 spec does not determine.

## What this file proves

1. **The exact order-`2` algebra** (§1): for `x : ℂ`,
   `orderOf x = 2 ↔ x² = 1 ∧ x ≠ 1`, and the cardinality identity
   `#{orderOf f = 2} + #{f = 1} = #{f² = 1}` for any `f : ℕ → ℂ` on any finset.
2. **The exact support of the discrepancy** (§2): for two values sharing their
   `1`-fibre, the order-`2` classes agree exactly when the square classes agree
   (`orderOf_two_iff_iff_sq_one_iff267`); hence the discrepancy is supported
   exactly on the primes where `z² = 1` and `χ² = 1` disagree.
3. **The exact discrepancy formula** (§3):
   `O₂^{canon} − O₂^{(k)} = #{w = 1} − #{z² = 1}`, where `z = powResidueVal169`,
   `w = powResidueValTwo`, and `#{χ² = 1} = #{w = 1}` is the Phase 263/264
   `1`-fibre identity (`powResidueValTwo_eq_one_iff_canon264`).
4. **Agreement criteria** (§4): each of `KummerCharRep237` (pointwise `z = χ`),
   `z² = χ²`, `z² = 1 ↔ χ² = 1`, or `z² = w`, makes the two order-`2` counts
   equal at every level, hence proves `RightCanonOrbitLogFive k` from
   `AxisLowOrbitLogFive k` (§5).
5. **The discrepancy-bounded form** (§5): with the discrepancy sum itself at
   the `(log X)^5` scale (`RightCanonDiscrepancyLogFive k`),
   `RightCanonOrbitLogFive k` follows from `AxisLowOrbitLogFive k`.
6. **The canonical orbit aggregate** (§6): the `d = 2` summand of the full
   canonical aggregate gives `OrbitKLogFiveCanon267 k → RightCanonOrbitLogFive k`.

## What is NOT reached

`RightCanonOrbitLogFive k` itself is not proved.  Modulo `AxisLowOrbitLogFive`
it is exactly `O₂^{canon} = O₂^{(k)}`, i.e. `z² = 1 ↔ w = 1` on the AP, which is
the spec-independent gap of Phase 263 (no in-tree fact identifies `z²` with
`w`; the only in-tree relation is the shared `1`-fibre and the `±` ambiguity of
`powResidueVal169_pow_ell_eq_or_neg_powResidueValC220_pow_ell237`).

The three agreement sources named in Phase 263/264 are used as follows:

* the `1`-fibre identity is used (`#{w = 1} = #{χ² = 1}`), but it does not
  determine `z²`;
* the `ℓ = 2` exactness (`powResidueValTwo_canon_eq_two264`) cannot be used on
  the level range, which starts at `ℓ = 3` (`mem_levelRange169`);
* the `a = 4` power relation gives the only unconditional order-`2` agreement:
  at `a = 4` both counts vanish (§7, `z^ℓ = χ(4)^ℓ = 1` and `2 ∤ ℓ`), but
  `RightCanonOrbitLogFive` concerns `a = k`.

Erdős 479 remains **OPEN**: every input named here is open and no character sum
is bounded unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The order-`2` class as a square class -/

/-- **Order `2` is the square class minus `1`**: for `x : ℂ`,
`orderOf x = 2 ↔ x² = 1 ∧ x ≠ 1`. -/
theorem orderOf_eq_two_iff267 {x : ℂ} : orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h]
      exact pow_orderOf_eq_one x
    · rintro rfl
      rw [orderOf_one] at h
      exact absurd h (by norm_num)
  · rintro ⟨h2, h1⟩
    have hdvd : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h2
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) h1
    · exact h

/-- **`x` has order `2` or is `1` iff `x² = 1`** (for `x : ℂ`). -/
theorem orderOf_eq_two_or_eq_one_iff267 {x : ℂ} : orderOf x = 2 ∨ x = 1 ↔ x ^ 2 = 1 := by
  constructor
  · rintro (h | h)
    · exact (orderOf_eq_two_iff267.mp h).1
    · rw [h]
      norm_num
  · intro h2
    rcases sq_eq_one_iff.mp h2 with h | h
    · exact Or.inr h
    · exact Or.inl (orderOf_eq_two_iff267.mpr ⟨h2, by rw [h]; norm_num⟩)

/-- **Cardinality form**: for any `f : ℕ → ℂ` and finset `s`,
`#{orderOf f = 2} + #{f = 1} = #{f² = 1}`. -/
theorem card_filter_orderOf_eq_two_add267 (s : Finset ℕ) (f : ℕ → ℂ) :
    (s.filter fun p => orderOf (f p) = 2).card + (s.filter fun p => f p = 1).card =
      (s.filter fun p => (f p) ^ 2 = 1).card := by
  have hunion : (s.filter fun p => orderOf (f p) = 2) ∪ (s.filter fun p => f p = 1) =
      s.filter fun p => (f p) ^ 2 = 1 := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr fun p _ => orderOf_eq_two_or_eq_one_iff267
  have hdisj : Disjoint (s.filter fun p => orderOf (f p) = 2) (s.filter fun p => f p = 1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    rw [hp2.2, orderOf_one] at hp1
    exact absurd hp1.2 (by norm_num)
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-! ## 2. The exact support of the canonical/opaque discrepancy -/

/-- **The order-`2` classes agree iff the square classes agree**, given the
shared `1`-fibre: for `z χ : ℂ` with `z = 1 ↔ χ = 1`,
`(orderOf z = 2 ↔ orderOf χ = 2) ↔ (z² = 1 ↔ χ² = 1)`.

Hence the primes where the two order-`2` indicators differ are exactly the
primes where `z² = 1` and `χ² = 1` disagree (the symmetric difference). -/
theorem orderOf_two_iff_iff_sq_one_iff267 {z χ : ℂ} (h1 : z = 1 ↔ χ = 1) :
    (orderOf z = 2 ↔ orderOf χ = 2) ↔ (z ^ 2 = 1 ↔ χ ^ 2 = 1) := by
  constructor
  · intro h
    rw [← orderOf_eq_two_or_eq_one_iff267 (x := z),
      ← orderOf_eq_two_or_eq_one_iff267 (x := χ), h, h1]
  · intro h
    rw [orderOf_eq_two_iff267, orderOf_eq_two_iff267]
    constructor
    · rintro ⟨h2, hne⟩
      exact ⟨h.mp h2, fun hc => hne (h1.mpr hc)⟩
    · rintro ⟨h2, hne⟩
      exact ⟨h.mpr h2, fun hz => hne (h1.mp hz)⟩

/-! ## 3. The two order-`2` orbit counts and their exact difference -/

/-- **The opaque order-`2` orbit count plus the order-`1` count is the square
class**: `O₂^{(k)} + #{z = 1} = #{z² = 1}` over the `Ek'` AP, from the Phase 169
spec (`z` is a `(2ℓ)`-th root of unity). -/
theorem orbitCount_two_add267 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 +
      (((apFinset169 X ℓ (Ek' ℓ k)).filter fun p => powResidueVal169 p ℓ k = 1).card : ℝ) =
      (((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => (powResidueVal169 p ℓ k) ^ 2 = 1).card : ℝ) := by
  have hz : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 := by
    intro p hp
    obtain ⟨-, -, hpp, hpE, hdvd⟩ := mem_apFinset169.mp hp
    exact (powResidueVal169_spec p ℓ k hℓp.pos hpp hdvd
      (k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpp hpE)).1
  have h := card_filter_orderOf_eq_two_add267 (apFinset169 X ℓ (Ek' ℓ k))
    (fun p => powResidueVal169 p ℓ k)
  rw [orbitCount235_eq_card_filter_orderOf237 hℓp.pos hz 2]
  exact_mod_cast h

/-- **The canonical order-`2` orbit count plus the order-`1` count is the square
class** over the base-2 AP (definition of `orbitCountCanon264`). -/
theorem orbitCountCanon_two_add_raw267 (X ℓ : ℕ) (k : ℤ) :
    orbitCountCanon264 X ℓ k 2 +
      (((apFinsetTwo X ℓ k).filter
        fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1).card : ℝ) =
      (((apFinsetTwo X ℓ k).filter
        fun p => (kummerCharMod237 p ℓ (k : ZMod p)) ^ 2 = 1).card : ℝ) := by
  have h := card_filter_orderOf_eq_two_add267 (apFinsetTwo X ℓ k)
    (fun p => kummerCharMod237 p ℓ (k : ZMod p))
  unfold orbitCountCanon264
  exact_mod_cast h

/-- The same identity over the `Ek'` AP (the base-2 AP is the `Ek'` AP,
`apFinsetTwo_eq_apFinset169_Ek'263`). -/
theorem orbitCountCanon_two_add267 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    orbitCountCanon264 X ℓ k 2 +
      (((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1).card : ℝ) =
      (((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => (kummerCharMod237 p ℓ (k : ZMod p)) ^ 2 = 1).card : ℝ) := by
  have h := orbitCountCanon_two_add_raw267 X ℓ k
  rw [apFinsetTwo_eq_apFinset169_Ek'263 hℓp h3 hk] at h
  exact h

/-- **The `1`-fibre**: the opaque value is `1` exactly when the canonical
character is (`powResidueVal169_eq_one_iff_kummerChar237`). -/
theorem filter_powResidueVal169_eq_one267 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    ((apFinset169 X ℓ (Ek' ℓ k)).filter fun p => powResidueVal169 p ℓ k = 1) =
      ((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1) := by
  apply Finset.filter_congr
  intro p hp
  obtain ⟨-, -, hpp, hpE, hdvd⟩ := mem_apFinset169.mp hp
  exact powResidueVal169_eq_one_iff_kummerChar237 hℓp.pos hpp hdvd
    (k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpp hpE)

/-- **The canonical square class is the base-2 class**:
`#{χ² = 1} = #{w = 1}` (`powResidueValTwo_eq_one_iff_canon264`, the `1`-fibre
identity of Phase 263/264). -/
theorem filter_kummerCharSq_eq_one267 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    ((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => (kummerCharMod237 p ℓ (k : ZMod p)) ^ 2 = 1) =
      ((apFinset169 X ℓ (Ek' ℓ k)).filter fun p => powResidueValTwo p ℓ k = 1) := by
  apply Finset.filter_congr
  intro p hp
  obtain ⟨-, -, hpp, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have hk0 : (k : ZMod p) ≠ 0 := k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpp hpE
  have h := powResidueValTwo_eq_one_iff_canon264 hℓp hpp hdvd hk0
  unfold powResidueValTwoCanon at h
  exact h.symm

/-- **The exact discrepancy formula**:
`O₂^{canon} − O₂^{(k)} = #{w = 1} − #{z² = 1}`.
The two order-`1` counts cancel by the shared `1`-fibre, and `#{χ² = 1}` is
`#{w = 1}`. -/
theorem orbitCountCanon264_sub_orbitCount_two267 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    orbitCountCanon264 X ℓ k 2 - orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 =
      (((apFinset169 X ℓ (Ek' ℓ k)).filter fun p => powResidueValTwo p ℓ k = 1).card : ℝ) -
      (((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => (powResidueVal169 p ℓ k) ^ 2 = 1).card : ℝ) := by
  have hO := orbitCount_two_add267 (X := X) hℓp hk
  have hC := orbitCountCanon_two_add267 (X := X) hℓp h3 hk
  have h1 : (((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => powResidueVal169 p ℓ k = 1).card : ℝ) =
      (((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1).card : ℝ) := by
    rw [filter_powResidueVal169_eq_one267 hℓp hk]
  have h2 : (((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => (kummerCharMod237 p ℓ (k : ZMod p)) ^ 2 = 1).card : ℝ) =
      (((apFinset169 X ℓ (Ek' ℓ k)).filter fun p => powResidueValTwo p ℓ k = 1).card : ℝ) := by
    rw [filter_kummerCharSq_eq_one267 hℓp hk]
  linarith

/-! ## 4. Agreement criteria: when the two order-`2` counts coincide -/

/-- **`O₂^{canon} = O₂^{(k)}` from square-class agreement**: if `z² = 1 ↔ χ² = 1`
on the AP, the two order-`2` counts are equal. -/
theorem orbitCountCanon264_two_eq_of_sq_one_iff267 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0)
    (h : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      (powResidueVal169 p ℓ k) ^ 2 = 1 ↔ (kummerCharMod237 p ℓ (k : ZMod p)) ^ 2 = 1) :
    orbitCountCanon264 X ℓ k 2 = orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 := by
  have hsub := orbitCountCanon264_sub_orbitCount_two267 (X := X) hℓp h3 hk
  have hcard : ((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => (powResidueVal169 p ℓ k) ^ 2 = 1).card =
      ((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => (kummerCharMod237 p ℓ (k : ZMod p)) ^ 2 = 1).card := by
    congr 1
    apply Finset.filter_congr
    intro p hp
    exact h p hp
  have h2 : (((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => (kummerCharMod237 p ℓ (k : ZMod p)) ^ 2 = 1).card : ℝ) =
      (((apFinset169 X ℓ (Ek' ℓ k)).filter fun p => powResidueValTwo p ℓ k = 1).card : ℝ) := by
    rw [filter_kummerCharSq_eq_one267 hℓp hk]
  rw [hcard, h2] at hsub
  linarith

/-- **`O₂^{canon} = O₂^{(k)}` from the character representation**: if
`powResidueVal169 = kummerCharMod237` on the AP (`KummerCharRep237`), the two
counts are equal. -/
theorem orbitCountCanon264_two_eq_of_kummerCharRep267 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0)
    (hrep : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), KummerCharRep237 p ℓ k) :
    orbitCountCanon264 X ℓ k 2 = orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 := by
  apply orbitCountCanon264_two_eq_of_sq_one_iff267 hℓp h3 hk
  intro p hp
  rw [hrep p hp]

/-- **`O₂^{canon} = O₂^{(k)}` from `z² = w`**: if the opaque value squares to the
base-2 value (`powResidueVal169² = powResidueValTwo`, the hidden internal
structure of the choice), the two counts are equal -- the square class of `χ` is
the `1`-fibre class of `w`. -/
theorem orbitCountCanon264_two_eq_of_powResidueValTwo_eq_sq267 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0)
    (h : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), powResidueValTwo p ℓ k = (powResidueVal169 p ℓ k) ^ 2) :
    orbitCountCanon264 X ℓ k 2 = orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 := by
  have hsub := orbitCountCanon264_sub_orbitCount_two267 (X := X) hℓp h3 hk
  have hW : ((apFinset169 X ℓ (Ek' ℓ k)).filter fun p => powResidueValTwo p ℓ k = 1).card =
      ((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => (powResidueVal169 p ℓ k) ^ 2 = 1).card := by
    congr 1
    apply Finset.filter_congr
    intro p hp
    rw [h p hp]
  rw [hW] at hsub
  linarith

/-! ## 5. `RightCanonOrbitLogFive` from `AxisLowOrbitLogFive` -/

/-- **`RightCanonOrbitLogFive` from square-class agreement**: under
`z² = 1 ↔ χ² = 1` on every AP, the canonical `d = 2` summand is literally the
opaque one, so `AxisLowOrbitLogFive k` gives `RightCanonOrbitLogFive k`. -/
theorem rightCanonOrbitLogFive_of_sq_one_iff267 {k : ℤ} (hk : k ≠ 0)
    (h : ∀ (X ℓ : ℕ) (p : ℕ), ℓ.Prime → 3 ≤ ℓ → p ∈ apFinset169 X ℓ (Ek' ℓ k) →
      ((powResidueVal169 p ℓ k) ^ 2 = 1 ↔ (kummerCharMod237 p ℓ (k : ZMod p)) ^ 2 = 1))
    (hLow : AxisLowOrbitLogFive k) : RightCanonOrbitLogFive k := by
  obtain ⟨C, hC, X₀, hb⟩ := hLow
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  have hsum : (∑ ℓ ∈ levelRangeTwo X,
        (orbitCountCanon264 X ℓ k 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) =
      ∑ ℓ ∈ levelRangeTwo X,
        (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 := by
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    rw [orbitCountCanon264_two_eq_of_sq_one_iff267 hℓp h3 hk (fun p hp => h X ℓ p hℓp h3 hp)]
  rw [hsum]
  calc (∑ ℓ ∈ levelRangeTwo X,
        (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)
      ≤ ∑ ℓ ∈ levelRangeTwo X,
          (orbitOnePair237 X ℓ k +
            (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
              ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) :=
        Finset.sum_le_sum fun ℓ _ => le_add_of_nonneg_left (orbitOnePair237_nonneg X ℓ k)
    _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := hb X hX

/-- **`RightCanonOrbitLogFive` from the character representation** (local form):
if `KummerCharRep237 p ℓ k` holds at every `Ek'`-AP prime, then
`AxisLowOrbitLogFive k → RightCanonOrbitLogFive k`. -/
theorem rightCanonOrbitLogFive_of_kummerCharRep267 {k : ℤ} (hk : k ≠ 0)
    (hrep : ∀ (p ℓ : ℕ), p.Prime → 0 < ℓ → 2 * ℓ ∣ p - 1 → (k : ZMod p) ≠ 0 →
      KummerCharRep237 p ℓ k)
    (hLow : AxisLowOrbitLogFive k) : RightCanonOrbitLogFive k := by
  apply rightCanonOrbitLogFive_of_sq_one_iff267 hk _ hLow
  intro X ℓ p hℓp h3 hp
  obtain ⟨-, -, hpp, hpE, hdvd⟩ := mem_apFinset169.mp hp
  rw [hrep p ℓ hpp hℓp.pos hdvd (k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpp hpE)]

/-- **`RightCanonOrbitLogFive` from `KummerCharRepHyp237`** (the named `∀`
form of the representation, Phase 237). -/
theorem rightCanonOrbitLogFive_of_kummerCharRepHyp267 {k : ℤ} (hk : k ≠ 0)
    (hrep : KummerCharRepHyp237) (hLow : AxisLowOrbitLogFive k) :
    RightCanonOrbitLogFive k :=
  rightCanonOrbitLogFive_of_kummerCharRep267 hk
    (fun p ℓ hpp hℓ hdvd hk0 => hrep p ℓ hpp hℓ hdvd k hk0) hLow

/-- **The canonical/opaque discrepancy at the `(log X)^5` scale** (named; open):
`∑_ℓ (O₂^{canon} − O₂^{(k)})² = O(X√X/(log X)^5)`.  This is the exact
quantitative form of the remaining gap `O₂^{canon} = O₂^{(k)}`. -/
def RightCanonDiscrepancyLogFive (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      (orbitCountCanon264 X ℓ k 2 -
        orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2) ^ 2) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **`RightCanonOrbitLogFive` from the discrepancy bound**: splitting
`O₂^{canon} − N/(2ℓ) = (O₂^{(k)} − N/(2ℓ)) + (O₂^{canon} − O₂^{(k)})` and using
`(u + δ)² ≤ 2u² + 2δ²`, the `AxisLowOrbitLogFive` square plus the discrepancy
square give the canonical bound with constant `2C_L + 2C_D`. -/
theorem rightCanonOrbitLogFive_of_discrepancyBound267 {k : ℤ}
    (hLow : AxisLowOrbitLogFive k) (hDisc : RightCanonDiscrepancyLogFive k) :
    RightCanonOrbitLogFive k := by
  obtain ⟨CL, hCL, XL, hbL⟩ := hLow
  obtain ⟨CD, hCD, XD, hbD⟩ := hDisc
  refine ⟨2 * CL + 2 * CD, by linarith, max XL XD, fun X hX => ?_⟩
  have hXL : XL ≤ X := le_trans (le_max_left _ _) hX
  have hXD : XD ≤ X := le_trans (le_max_right _ _) hX
  have hbLX := hbL X hXL
  have hbDX := hbD X hXD
  have hpt : ∀ ℓ ∈ levelRangeTwo X,
      (orbitCountCanon264 X ℓ k 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 ≤
        2 * (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 +
        2 * (orbitCountCanon264 X ℓ k 2 -
          orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2) ^ 2 := by
    intro ℓ _
    nlinarith [sq_nonneg
      ((orbitCountCanon264 X ℓ k 2 - orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2) -
        (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))))]
  calc (∑ ℓ ∈ levelRangeTwo X,
        (orbitCountCanon264 X ℓ k 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)
      ≤ ∑ ℓ ∈ levelRangeTwo X,
          (2 * (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
              ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 +
            2 * (orbitCountCanon264 X ℓ k 2 -
              orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = 2 * (∑ ℓ ∈ levelRangeTwo X,
          (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) +
        2 * (∑ ℓ ∈ levelRangeTwo X,
          (orbitCountCanon264 X ℓ k 2 -
            orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (CL * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) +
        2 * (CD * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact le_trans
            (Finset.sum_le_sum fun ℓ _ => le_add_of_nonneg_left (orbitOnePair237_nonneg X ℓ k))
            hbLX
        · exact mul_le_mul_of_nonneg_left hbDX (by norm_num)
    _ = (2 * CL + 2 * CD) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
        ring

/-! ## 6. The canonical orbit aggregate -/

/-- **The canonical orbit aggregate at the `(log X)^5` scale** (named, open): the
`a = k` Pearson aggregate of the explicit character `χ(k)`, the canonical
analogue of `OrbitKLogFive237`. -/
def OrbitKLogFiveCanon267 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      orbitWeighted237 (fun p ℓ a => kummerCharMod237 p ℓ (a : ZMod p)) X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- The orbit count of the canonical family is `orbitCountCanon264`. -/
theorem orbitCount235_kummerChar_eq_canon267 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (d : ℕ) :
    orbitCount235 (fun p ℓ a => kummerCharMod237 p ℓ (a : ZMod p)) X ℓ k (Ek' ℓ k) d =
      orbitCountCanon264 X ℓ k d := by
  have hz : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      (kummerCharMod237 p ℓ (k : ZMod p)) ^ (2 * ℓ) = 1 := by
    intro p hp
    obtain ⟨-, -, hpp, hpE, hdvd⟩ := mem_apFinset169.mp hp
    exact kummerCharMod237_pow_eq_one hpp hℓp.pos hdvd
      (k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpp hpE)
  rw [orbitCount235_eq_card_filter_orderOf237 hℓp.pos hz d]
  unfold orbitCountCanon264
  rw [apFinsetTwo_eq_apFinset169_Ek'263 hℓp h3 hk]

/-- **The `d = 2` summand of the canonical aggregate is `(O₂^{canon} − N/(2ℓ))²`**
(`φ(2) = 1`), hence at most the canonical aggregate. -/
theorem sq_sub_mean_le_orbitWeightedCanon267 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    (orbitCountCanon264 X ℓ k 2 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 ≤
      orbitWeighted237 (fun p ℓ a => kummerCharMod237 p ℓ (a : ZMod p)) X ℓ k (Ek' ℓ k) := by
  have hm : 2 * ℓ ≠ 0 := Nat.mul_ne_zero (by norm_num) hℓp.pos.ne'
  have hmem : 2 ∈ (2 * ℓ).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right 2 ℓ, hm⟩
  have hsingle := Finset.single_le_sum
    (f := fun d => (1 / (Nat.totient d : ℝ)) *
      (orbitCount235 (fun p ℓ a => kummerCharMod237 p ℓ (a : ZMod p)) X ℓ k (Ek' ℓ k) d -
        (Nat.totient d : ℝ) * ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)
    (fun d _ => mul_nonneg (by positivity) (sq_nonneg _)) hmem
  rw [Nat.totient_two, orbitCount235_kummerChar_eq_canon267 hℓp h3 hk 2] at hsingle
  simpa only [orbitWeighted237, Nat.cast_one, one_div, inv_one, one_mul] using hsingle

/-- **`RightCanonOrbitLogFive` from the canonical orbit aggregate**: the
`(log X)^5` canonical aggregate implies the right canonical bridge. -/
theorem rightCanonOrbitLogFive_of_canonOrbit267 {k : ℤ} (hk : k ≠ 0)
    (h : OrbitKLogFiveCanon267 k) : RightCanonOrbitLogFive k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  calc (∑ ℓ ∈ levelRangeTwo X,
        (orbitCountCanon264 X ℓ k 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)
      ≤ ∑ ℓ ∈ levelRangeTwo X,
          orbitWeighted237 (fun p ℓ a => kummerCharMod237 p ℓ (a : ZMod p))
            X ℓ k (Ek' ℓ k) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
        exact sq_sub_mean_le_orbitWeightedCanon267 hℓp h3 hk
    _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := hb X hX

/-! ## 7. The `a = 4` case: both order-`2` counts vanish -/

/-- **At `a = 4` the opaque order-`2` count is `0`**: the spec gives
`z(4)^ℓ = 1`, so the order divides the odd prime `ℓ` and cannot be `2`
(`orbitCount235_eq_zero_of_not_dvd249`). -/
theorem orbitCount_two_four_eq_zero267 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 2 = 0 := by
  apply orbitCount235_eq_zero_of_not_dvd249 (d := 2) ?_ ?_
  · intro p hp
    obtain ⟨-, -, hpp, hpE, hdvd⟩ := mem_apFinset169.mp hp
    exact (powResidueVal169_spec p ℓ 4 hℓp.pos hpp hdvd
      (four_intCast_ne_zero_of_not_mem_E4' hℓp k hpp hpE)).2.2 rfl
  · intro h2
    rcases (Nat.dvd_prime hℓp).mp h2 with h | h
    · norm_num at h
    · omega

/-- **At `a = 4` the canonical order-`2` count is `0`**: `χ(4) = χ(2)²`, so
`χ(4)^ℓ = χ(2)^{2ℓ} = 1` and the order divides the odd prime `ℓ`. -/
theorem orbitCountCanon_four_two_eq_zero267 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    ((apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => orderOf (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p)) = 2)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hord
  obtain ⟨-, -, hpp, -, hdvd⟩ := mem_apFinset169.mp hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle : 2 * ℓ ≤ 2 - 1 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have hle := Nat.le_of_dvd (by norm_num) hd
      exact hp2 (le_antisymm hle hpp.two_le)
    simpa using h
  have hχ2 : (kummerCharMod237 p ℓ (2 : ZMod p)) ^ (2 * ℓ) = 1 :=
    kummerCharMod237_pow_eq_one hpp hℓp.pos hdvd h2
  have h4 : ((4 : ℤ) : ZMod p) = (2 : ZMod p) * (2 : ZMod p) := by
    push_cast
    ring
  have hpow : (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p)) ^ ℓ = 1 := by
    rw [h4, kummerCharMod237_mul, mul_pow, ← pow_add, show ℓ + ℓ = 2 * ℓ by ring]
    exact hχ2
  have hdvd2 : orderOf (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p)) ∣ ℓ :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow
  rw [hord] at hdvd2
  rcases (Nat.dvd_prime hℓp).mp hdvd2 with h | h
  · norm_num at h
  · omega

/-! ## 8. What remains

**Proved above (all unconditional):** the order-`2` algebra
(`orderOf_eq_two_iff267`, `card_filter_orderOf_eq_two_add267`), the exact
support theorem (`orderOf_two_iff_iff_sq_one_iff267`), the exact discrepancy
formula (`orbitCountCanon264_sub_orbitCount_two267`), the agreement criteria
(`orbitCountCanon264_two_eq_of_sq_one_iff267`,
`orbitCountCanon264_two_eq_of_kummerCharRep267`,
`orbitCountCanon264_two_eq_of_powResidueValTwo_eq_sq267`) with their
`RightCanonOrbitLogFive` consequences, the discrepancy-bounded reduction
(`rightCanonOrbitLogFive_of_discrepancyBound267`), the canonical-aggregate
reduction (`rightCanonOrbitLogFive_of_canonOrbit267`), and the `a = 4`
vanishing (`orbitCount_two_four_eq_zero267`,
`orbitCountCanon_four_two_eq_zero267`).

**Not proved (the exact gap):** `RightCanonOrbitLogFive k` (and
`RightCanonDiscrepancyLogFive k`).  By §3 the discrepancy is
`#{w = 1} − #{z² = 1}`; it vanishes exactly when `z² = 1 ↔ w = 1` on the AP
(§2 with `χ²` replaced by `w`, the `1`-fibre identity of Phase 264).  No in-tree
fact identifies `z²` with `w`: the only relations available are the shared
`1`-fibre (`powResidueVal169_eq_one_iff_kummerChar237`,
`powResidueValTwo_eq_one_iff_canon264`) and the `±` ambiguity
`z^ℓ = ± powResidueValC220^ℓ`
(`powResidueVal169_pow_ell_eq_or_neg_powResidueValC220_pow_ell237`), neither of
which determines the square class.  This is exactly the `KummerCharRep237`-type
statement shown spec-independent in Phase 263
(`not_spec_forces_kummerCharRep263`).

Erdős 479 remains **OPEN**. -/

end ProofGen.Erdos479
