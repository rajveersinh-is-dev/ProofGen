module

public import ProofGen.Erdos479.Phase262AxisLow
public import ProofGen.Erdos479.Phase263KummerCharRep

/-!
# Erdős Problem 479: Phase 264 -- the right class identity in canonical form

## The target

Memo `RES_AXIS` §2.1 states the right class identity

`levelCountTwo k X 1 ℓ = O₁^{(k)} + O₂^{(k)}`

(`O_d^{(k)}` the order-`d` orbit counts of the opaque value
`powResidueVal169 p ℓ k` over the AP), which is the second half of
`AxisLowOrbitToAPMean` (`Phase262AxisLow.lean`, section 5).  Phase 263 proved
that `KummerCharRep237` -- hence the exact value of the opaque
`Classical.choose` -- is not derivable from its spec, so the identity cannot be
proved for the actual choices.

## What this file proves

1. **The canonical base-2 value** `powResidueValTwoCanon p ℓ a :=
   (kummerCharMod237 p ℓ a) ^ 2` (§1): it satisfies both spec clauses of
   `powResidueValTwo` (`powResidueValTwoCanon_spec264`), shares its `1`-fibre
   (`powResidueValTwo_eq_one_iff_canon264`), and equals the actual opaque value
   in the cases where the value is determined by the spec -- at `ℓ = 2`
   (`powResidueValTwo_canon_eq_two264`) and on the `1`-fibre
   (`powResidueValTwo_canon_eq_of_eq_one264`), bundled as
   `powResidueValTwo_canon_eq264`; in general it is a power of the
   canonical value (`exists_pow_eq_powResidueValTwoCanon264`), which is all
   Phase 263 derives.
2. **The canonical right class identity** (§2)
   `axisRight_eq_orbit1D_canon264`:
   `levelCountTwo k X 1 ℓ = O₁^{(k)} + O₂^{canon}` where `O₂^{canon}` is the
   order-`2` orbit count of the explicit character `χ(k)`, and
   `O₁^{canon} = O₁^{(k)}` is the actual `d = 1` orbit count
   (`orbitCountCanon264_one264`).  The pure canonical form
   `axisRight_eq_orbitCanon264` and the per-level deviation decomposition
   `axisDevTwoRight_eq_orbitDev264` follow.

## What is NOT reached

The identification `O₂^{canon} = O₂^{(k)}` is exactly the non-derivable part
(`powResidueVal169` is opaque), so `AxisLowOrbitToAPMean` is not proved here;
see the final section for the exact remaining step.

Erdős 479 remains **OPEN**: nothing here bounds any character sum or claims
infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The canonical base-2 Kummer value -/

/-- **The canonical base-2 Kummer value**: the square of the explicit Kummer
character `kummerCharMod237` (on the cyclic unit group `g^t ↦ (ζ²)^t`,
`ζ = exp(2πi/(2ℓ))`).  It satisfies both spec clauses of the opaque
`powResidueValTwo` (`powResidueValTwoCanon_spec264`), so it is the canonical
representative of that `Classical.choose` value. -/
noncomputable def powResidueValTwoCanon (p ℓ : ℕ) (a : ℤ) : ℂ :=
  (kummerCharMod237 p ℓ (a : ZMod p)) ^ 2

/-- The canonical value is an `ℓ`-th root of unity. -/
theorem powResidueValTwoCanon_pow_eq_one264 {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueValTwoCanon p ℓ a ^ ℓ = 1 := by
  unfold powResidueValTwoCanon
  rw [← pow_mul]
  exact kummerCharMod237_pow_eq_one hp hℓ hdvd ha

/-- The `1`-fibre of the canonical value: `χ(a)² = 1 ↔ a^((p-1)/ℓ) = 1`. -/
theorem powResidueValTwoCanon_eq_one_iff264 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueValTwoCanon p ℓ a = 1 ↔ (a : ZMod p) ^ ((p - 1) / ℓ) = 1 :=
  kummerCharSq_eq_one_iff263 hℓp hp hdvd ha

/-- **The canonical value satisfies the spec of `powResidueValTwo`**: it is an
`ℓ`-th root of unity with the same `1`-fibre. -/
theorem powResidueValTwoCanon_spec264 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueValTwoCanon p ℓ a ^ ℓ = 1 ∧
      (powResidueValTwoCanon p ℓ a = 1 ↔ (a : ZMod p) ^ ((p - 1) / ℓ) = 1) :=
  ⟨powResidueValTwoCanon_pow_eq_one264 hp hℓp.pos hdvd ha,
    powResidueValTwoCanon_eq_one_iff264 hℓp hp hdvd ha⟩

/-- **The actual and canonical values have the same `1`-fibre.** -/
theorem powResidueValTwo_eq_one_iff_canon264 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueValTwo p ℓ a = 1 ↔ powResidueValTwoCanon p ℓ a = 1 := by
  rw [(powResidueValTwo_spec p ℓ a hℓp.pos hp
      (dvd_trans (dvd_mul_left ℓ 2) hdvd) ha).2,
    powResidueValTwoCanon_eq_one_iff264 hℓp hp hdvd ha]

/-- **The canonical value is the actual value at `ℓ = 2`** (the exact case of
Phase 263: both lie in `μ₂ = {1, -1}` with the same `1`-fibre). -/
theorem powResidueValTwo_canon_eq_two264 {p : ℕ} (hp : p.Prime) (hdvd : 4 ∣ p - 1)
    {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueValTwo p 2 a = powResidueValTwoCanon p 2 a :=
  powResidueValTwo_two_eq_kummerCharSq263 hp hdvd ha

/-- **The canonical value is the actual value on the `1`-fibre**: if
`a^((p-1)/ℓ) = 1` both values are `1`. -/
theorem powResidueValTwo_canon_eq_of_eq_one264 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (h : (a : ZMod p) ^ ((p - 1) / ℓ) = 1) :
    powResidueValTwo p ℓ a = powResidueValTwoCanon p ℓ a := by
  rw [(powResidueValTwo_spec p ℓ a hℓp.pos hp
      (dvd_trans (dvd_mul_left ℓ 2) hdvd) ha).2.mpr h,
    (powResidueValTwoCanon_eq_one_iff264 hℓp hp hdvd ha).mpr h]

/-- **The canonical value is the actual value in the cases determined by the
spec** (Phase 263's cases): at `ℓ = 2`, or on the `1`-fibre. -/
theorem powResidueValTwo_canon_eq264 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (hcase : ℓ = 2 ∨ (a : ZMod p) ^ ((p - 1) / ℓ) = 1) :
    powResidueValTwo p ℓ a = powResidueValTwoCanon p ℓ a := by
  rcases hcase with h2 | h1
  · subst h2
    exact powResidueValTwo_canon_eq_two264 hp (by simpa using hdvd) ha
  · exact powResidueValTwo_canon_eq_of_eq_one264 hℓp hp hdvd ha h1

/-- **The general relation between the actual and canonical values**: at a prime
level the actual opaque value is a power of the canonical one (the base-2
corrected statement of Phase 263). -/
theorem exists_pow_eq_powResidueValTwoCanon264 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    ∃ j ∈ Finset.range ℓ, powResidueValTwo p ℓ a = powResidueValTwoCanon p ℓ a ^ j :=
  exists_pow_eq_kummerCharSq_two263 hℓp hp hdvd ha

/-! ## 2. Canonical orbit counts and the right class identity -/

/-- **Order-`d` orbit count of the canonical Kummer character** `χ(k)` over the
base-2 AP: the canonical analogue of `orbitCount235`. -/
noncomputable def orbitCountCanon264 (X ℓ : ℕ) (k : ℤ) (d : ℕ) : ℝ :=
  (((apFinsetTwo X ℓ k).filter
    (fun p => orderOf (kummerCharMod237 p ℓ (k : ZMod p)) = d)).card : ℝ)

/-- On the base-2 AP, `(k : ZMod p) ≠ 0` (`p ∤ 2k` and `p` is odd). -/
theorem k_intCast_ne_zero_of_mem_apFinsetTwo264 {X ℓ : ℕ} {k : ℤ} {p : ℕ}
    (hp : p ∈ apFinsetTwo X ℓ k) : (k : ZMod p) ≠ 0 := by
  obtain ⟨-, -, -, hpk, -⟩ := mem_apFinsetTwo.mp hp
  intro h0
  exact hpk (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0) 2)

/-- On the base-2 AP, the canonical Kummer character value is a `(2ℓ)`-th root
of unity. -/
theorem kummerChar_pow_eq_one_of_mem_apFinsetTwo264 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} {p : ℕ} (hp : p ∈ apFinsetTwo X ℓ k) :
    (kummerCharMod237 p ℓ (k : ZMod p)) ^ (2 * ℓ) = 1 := by
  obtain ⟨-, -, hpp, -, -⟩ := mem_apFinsetTwo.mp hp
  exact kummerCharMod237_pow_eq_one hpp hℓp.pos
    (two_mul_dvd_sub_one_of_mem_apFinsetTwo263 hℓp h3 hp)
    (k_intCast_ne_zero_of_mem_apFinsetTwo264 hp)

/-- `orderOf χ = 1 ↔ χ = 1` on the base-2 AP. -/
theorem filter_orderOf_one264 {X ℓ : ℕ} {k : ℤ} :
    (apFinsetTwo X ℓ k).filter
        (fun p => orderOf (kummerCharMod237 p ℓ (k : ZMod p)) = 1) =
      (apFinsetTwo X ℓ k).filter (fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1) := by
  apply Finset.filter_congr
  intro p _
  exact orderOf_eq_one_iff

/-- `orderOf χ = 2 ↔ χ = -1` on the base-2 AP (the unique order-`2` element of
`ℂ` is `-1`). -/
theorem filter_orderOf_two264 {X ℓ : ℕ} {k : ℤ} :
    (apFinsetTwo X ℓ k).filter
        (fun p => orderOf (kummerCharMod237 p ℓ (k : ZMod p)) = 2) =
      (apFinsetTwo X ℓ k).filter (fun p => kummerCharMod237 p ℓ (k : ZMod p) = -1) := by
  apply Finset.filter_congr
  intro p _
  constructor
  · intro h2
    have hsq : kummerCharMod237 p ℓ (k : ZMod p) ^ 2 = 1 := by
      rw [← h2]
      exact pow_orderOf_eq_one _
    rcases sq_eq_one_iff.mp hsq with h | h
    · rw [h] at h2
      exact absurd h2 (by norm_num)
    · exact h
  · intro hm1
    rw [hm1]
    have hdvd : orderOf (-1 : ℂ) ∣ 2 :=
      orderOf_dvd_iff_pow_eq_one.mpr (by norm_num)
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) (by norm_num)
    · exact h

/-- The canonical `d = 1` orbit count is the actual `d = 1` orbit count of
`powResidueVal169`: both count the primes where the value is `1`, and the
`1`-fibres agree. -/
theorem orbitCountCanon264_one264 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    orbitCountCanon264 X ℓ k 1 = orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 := by
  have hfe : (apFinsetTwo X ℓ k).filter
        (fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1) =
      (apFinset169 X ℓ (Ek' ℓ k)).filter (fun p => powResidueVal169 p ℓ k = 1) := by
    rw [← apFinsetTwo_eq_apFinset169_Ek'263 hℓp h3 hk]
    apply Finset.filter_congr
    intro p hp
    exact (powResidueVal169_eq_one_iff_kummerChar237 hℓp.pos (mem_apFinsetTwo.mp hp).2.2.1
      (two_mul_dvd_sub_one_of_mem_apFinsetTwo263 hℓp h3 hp)
      (k_intCast_ne_zero_of_mem_apFinsetTwo264 hp)).symm
  unfold orbitCountCanon264
  rw [filter_orderOf_one264,
    orbitCount235_one237 powResidueVal169 X ℓ k (Ek' ℓ k) hℓp.pos, hfe]
  rfl

/-- **The right level count is the sum of the `a = k` orbit counts `d = 1` and
`d = 2`, with the `d = 2` count taken for the canonical character** (the
`d = 1` count is the actual one, `orbitCountCanon264_one264`).

This is the derivable form of the memo's right identity
`levelCountTwo k X 1 ℓ = O₁^{(k)} + O₂^{(k)}`: the `d = 1` class is exact, and
the `d = 2` class is replaced by the explicit character's order-`2` count. -/
theorem axisRight_eq_orbit1D_canon264 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    (levelCountTwo k X 1 ℓ : ℝ) =
      orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 + orbitCountCanon264 X ℓ k 2 := by
  have h1 := levelCountTwo_axis_right_eq_card_filter (X := X) (ℓ := ℓ) hℓp h3 (k := k)
  have h2 : ((apFinsetTwo X ℓ k).filter (fun p => powResidueValTwo p ℓ k = 1)).card =
      ((apFinsetTwo X ℓ k).filter (fun p => powResidueValTwoCanon p ℓ k = 1)).card := by
    congr 1
    apply Finset.filter_congr
    intro p hp
    exact powResidueValTwo_eq_one_iff_canon264 hℓp (mem_apFinsetTwo.mp hp).2.2.1
      (two_mul_dvd_sub_one_of_mem_apFinsetTwo263 hℓp h3 hp)
      (k_intCast_ne_zero_of_mem_apFinsetTwo264 hp)
  have hsplit : ((apFinsetTwo X ℓ k).filter
        (fun p => powResidueValTwoCanon p ℓ k = 1)).card =
      ((apFinsetTwo X ℓ k).filter (fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1)).card +
      ((apFinsetTwo X ℓ k).filter (fun p => kummerCharMod237 p ℓ (k : ZMod p) = -1)).card := by
    have hfe : (apFinsetTwo X ℓ k).filter (fun p => powResidueValTwoCanon p ℓ k = 1) =
        (apFinsetTwo X ℓ k).filter
            (fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1) ∪
          (apFinsetTwo X ℓ k).filter
            (fun p => kummerCharMod237 p ℓ (k : ZMod p) = -1) := by
      rw [← Finset.filter_or]
      apply Finset.filter_congr
      intro p _
      unfold powResidueValTwoCanon
      exact sq_eq_one_iff
    have hdisj : Disjoint ((apFinsetTwo X ℓ k).filter
          (fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1))
        ((apFinsetTwo X ℓ k).filter
          (fun p => kummerCharMod237 p ℓ (k : ZMod p) = -1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1 hp2
      have h : (1 : ℂ) = -1 := hp1.2.symm.trans hp2.2
      norm_num at h
    rw [hfe, Finset.card_union_of_disjoint hdisj]
  have hO2 : orbitCountCanon264 X ℓ k 2 =
      (((apFinsetTwo X ℓ k).filter
        (fun p => kummerCharMod237 p ℓ (k : ZMod p) = -1)).card : ℝ) := by
    unfold orbitCountCanon264
    rw [filter_orderOf_two264]
  have hO1 : orbitCountCanon264 X ℓ k 1 =
      (((apFinsetTwo X ℓ k).filter
        (fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1)).card : ℝ) := by
    unfold orbitCountCanon264
    rw [filter_orderOf_one264]
  have hL : levelCountTwo k X 1 ℓ =
      ((apFinsetTwo X ℓ k).filter (fun p => kummerCharMod237 p ℓ (k : ZMod p) = 1)).card +
      ((apFinsetTwo X ℓ k).filter (fun p => kummerCharMod237 p ℓ (k : ZMod p) = -1)).card := by
    rw [h1, h2, hsplit]
  rw [hL, ← orbitCountCanon264_one264 hℓp h3 hk, hO1, hO2]
  push_cast
  ring

/-- The pure canonical form of the right identity:
`levelCountTwo k X 1 ℓ = O₁^{canon} + O₂^{canon}`. -/
theorem axisRight_eq_orbitCanon264 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    (levelCountTwo k X 1 ℓ : ℝ) = orbitCountCanon264 X ℓ k 1 + orbitCountCanon264 X ℓ k 2 := by
  rw [axisRight_eq_orbit1D_canon264 hℓp h3 hk, orbitCountCanon264_one264 hℓp h3 hk]

/-- **Per-level decomposition of the right axis deviation**: one actual orbit
deviation (`d = 1`) plus one canonical orbit deviation (`d = 2`). -/
theorem axisDevTwoRight_eq_orbitDev264 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    axisDevTwoRight k X ℓ =
      (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) +
      (orbitCountCanon264 X ℓ k 2 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓp.pos.ne'
  unfold axisDevTwoRight
  rw [axisRight_eq_orbit1D_canon264 hℓp h3 hk, apFinsetTwo_eq_apFinset169_Ek'263 hℓp h3 hk]
  field_simp
  ring

/-! ## 3. From the low-orbit interface to the AP-mean axis, with the canonical bridge -/

/-- **The canonical `d = 2` orbit deviation at the `(log X)^5` scale** (named
bridge, open): the order-`2` orbit count of the explicit character `χ(k)` has
the same `(log X)^5` control as the actual orbit counts in
`AxisLowOrbitLogFive`.  This is the exact gap left by the opacity of
`powResidueVal169`: `O₂^{canon} = O₂^{(k)}` would be `KummerCharRep237`-type
information (see the final section). -/
def RightCanonOrbitLogFive (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      (orbitCountCanon264 X ℓ k 2 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **Cauchy–Schwarz in the level index, squared form:**
`∑ f ≤ √(card · ∑ f²)` for nonnegative `f` (from `sum_sqrt_le_sqrt_card_mul221`). -/
theorem sum_le_sqrt_card_mul_sum_sq264 {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ ℓ ∈ s, 0 ≤ f ℓ) :
    (∑ ℓ ∈ s, f ℓ) ≤ Real.sqrt ((s.card : ℝ) * ∑ ℓ ∈ s, f ℓ ^ 2) := by
  have h := sum_sqrt_le_sqrt_card_mul221 (s := s) (f := fun ℓ => f ℓ ^ 2)
    (fun ℓ _ => sq_nonneg _)
  calc ∑ ℓ ∈ s, f ℓ = ∑ ℓ ∈ s, Real.sqrt (f ℓ ^ 2) := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        exact (Real.sqrt_sq (hf ℓ hℓ)).symm
    _ ≤ _ := h

/-- `(log X)² ≤ 4X` for `X ≥ 1`: `log X = 2 log √X ≤ 2(√X − 1)`. -/
theorem log_sq_le_four_mul264 (X : ℕ) (hX : 0 < X) :
    Real.log (X : ℝ) ^ 2 ≤ 4 * (X : ℝ) := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have h1 : Real.log (X : ℝ) = 2 * Real.log (Real.sqrt (X : ℝ)) := by
    have h := Real.log_sqrt (Nat.cast_nonneg X)
    linarith
  have h3 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX0)
  have h4 : Real.log (X : ℝ) ≤ 2 * (Real.sqrt (X : ℝ) - 1) := by
    rw [h1]; linarith
  have hlog0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have h6 : 0 ≤ Real.sqrt (X : ℝ) - 1 := by
    rw [sub_nonneg, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hX1
  have h5 : Real.sqrt (X : ℝ) - 1 ≤ Real.sqrt (X : ℝ) := by
    linarith [Real.sqrt_nonneg (X : ℝ)]
  calc Real.log (X : ℝ) ^ 2 ≤ (2 * (Real.sqrt (X : ℝ) - 1)) ^ 2 :=
        pow_le_pow_left₀ hlog0 h4 2
    _ = 4 * (Real.sqrt (X : ℝ) - 1) ^ 2 := by ring
    _ ≤ 4 * (X : ℝ) := by
        have hsq : (Real.sqrt (X : ℝ) - 1) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ h6 h5 2
        rw [Real.sq_sqrt hX0.le] at hsq
        linarith

/-- `1/4 ≤ X/(log X)²` for `X ≥ 16` (from `(log X)² ≤ 4X`). -/
theorem quarter_le_div_log_sq264 (X : ℕ) (hX : 16 ≤ X) :
    (1 / 4 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  have hlogpos : 0 < Real.log (X : ℝ) := by
    linarith [one_le_log_of_ge_sixteen221 hX]
  rw [le_div_iff₀ (by positivity : 0 < Real.log (X : ℝ) ^ 2)]
  nlinarith [log_sq_le_four_mul264 X (by omega : 0 < X)]

/-- **The right axis from the canonical identity:** the low-orbit interface plus
the canonical `d = 2` bridge bound `∑ |v_ℓ|`.

Per level `v = (O₁ − N/2ℓ) + (O₂^{canon} − N/2ℓ)` (`axisDevTwoRight_eq_orbitDev264`);
Cauchy–Schwarz over levels and `orbit_arith237` convert the two `(log X)^5`
inputs into `O(X/(log X)²)`. -/
theorem sum_abs_axisDevTwoRight_le264 {k : ℤ} (hk : k ≠ 0)
    (hLow : AxisLowOrbitLogFive k) (hCanon : RightCanonOrbitLogFive k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRangeTwo X, |axisDevTwoRight k X ℓ|) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨CL, hCL, XL, hbL⟩ := hLow
  obtain ⟨CC, hCC, XC, hbC⟩ := hCanon
  have hCL0 : 0 ≤ CL := hCL.le
  have hCC0 : 0 ≤ CC := hCC.le
  refine ⟨Real.sqrt (2 * CL) + Real.sqrt (2 * CC),
    add_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith)),
    max (max XL XC) 16, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  have hXL : XL ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXC : XC ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : ((levelRangeTwo X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    rw [show levelRangeTwo X = levelRange169 X from rfl]
    exact card_levelRange169_le X hX16
  have hA1 : (∑ ℓ ∈ levelRangeTwo X, orbitOnePair237 X ℓ k) ≤
      CL * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    refine le_trans ?_ (hbL X hXL)
    exact Finset.sum_le_sum fun ℓ _ => le_add_of_nonneg_right (sq_nonneg _)
  have hA2 : (∑ ℓ ∈ levelRangeTwo X,
      (orbitCountCanon264 X ℓ k 2 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) ≤
      CC * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := hbC X hXC
  -- per level: `|v| ≤ kSignedPiece + |O₂^{canon} − N/2ℓ|`
  have hpt : ∀ ℓ ∈ levelRangeTwo X, |axisDevTwoRight k X ℓ| ≤
      kSignedPiece221SC X ℓ k +
        |orbitCountCanon264 X ℓ k 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    rw [axisDevTwoRight_eq_orbitDev264 hℓp h3 hk]
    have h1 : |orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| =
        kSignedPiece221SC X ℓ k := by
      rw [kSignedPiece221SC_eq_abs hℓp h3 hk X,
        ← residueCount221_powResidueVal169_one_k237 hℓp hk X,
        orbitCount235_one237 powResidueVal169 X ℓ k (Ek' ℓ k) hℓp.pos]
    rw [← h1]
    exact abs_add_le _ _
  have hsum_le : (∑ ℓ ∈ levelRangeTwo X, |axisDevTwoRight k X ℓ|) ≤
      (∑ ℓ ∈ levelRangeTwo X, kSignedPiece221SC X ℓ k) +
      (∑ ℓ ∈ levelRangeTwo X,
        |orbitCountCanon264 X ℓ k 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  -- the `d = 1` half
  have hB1 : (∑ ℓ ∈ levelRangeTwo X, kSignedPiece221SC X ℓ k) ≤
      Real.sqrt (2 * CL) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hcs := sum_le_sqrt_card_mul_sum_sq264 (s := levelRangeTwo X)
      (f := fun ℓ => kSignedPiece221SC X ℓ k) (fun ℓ _ => norm_nonneg _)
    have hsq : (∑ ℓ ∈ levelRangeTwo X, kSignedPiece221SC X ℓ k ^ 2) ≤
        ∑ ℓ ∈ levelRangeTwo X, orbitOnePair237 X ℓ k := by
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
      have h1 : kSignedPiece221SC X ℓ k =
          |orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| := by
        rw [kSignedPiece221SC_eq_abs hℓp h3 hk X,
          ← residueCount221_powResidueVal169_one_k237 hℓp hk X,
          orbitCount235_one237 powResidueVal169 X ℓ k (Ek' ℓ k) hℓp.pos]
      rw [h1, sq_abs]
      unfold orbitOnePair237
      nlinarith [sq_nonneg (orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ))]
    have hprod := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg ((levelRangeTwo X).card))
    have harith := orbit_arith237 (X := (X : ℝ)) (C := CL)
      (cardR := ((levelRangeTwo X).card : ℝ))
      (sumO := ∑ ℓ ∈ levelRangeTwo X, orbitOnePair237 X ℓ k)
      (Nat.cast_nonneg X) hCL0 hlog1 hcard
      (Finset.sum_nonneg fun ℓ _ => orbitOnePair237_nonneg X ℓ k) hA1
    exact le_trans hcs (le_trans (Real.sqrt_le_sqrt hprod) harith)
  -- the canonical `d = 2` half
  have hB2 : (∑ ℓ ∈ levelRangeTwo X,
      |orbitCountCanon264 X ℓ k 2 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))|) ≤
      Real.sqrt (2 * CC) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hcs := sum_le_sqrt_card_mul_sum_sq264 (s := levelRangeTwo X)
      (f := fun ℓ => |orbitCountCanon264 X ℓ k 2 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))|)
      (fun ℓ _ => abs_nonneg _)
    have hsq : (∑ ℓ ∈ levelRangeTwo X,
        |orbitCountCanon264 X ℓ k 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| ^ 2) =
        ∑ ℓ ∈ levelRangeTwo X,
          (orbitCountCanon264 X ℓ k 2 -
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      exact sq_abs _
    rw [hsq] at hcs
    have harith := orbit_arith237 (X := (X : ℝ)) (C := CC)
      (cardR := ((levelRangeTwo X).card : ℝ))
      (sumO := ∑ ℓ ∈ levelRangeTwo X,
        (orbitCountCanon264 X ℓ k 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)
      (Nat.cast_nonneg X) hCC0 hlog1 hcard
      (Finset.sum_nonneg fun ℓ _ => sq_nonneg _) hA2
    exact le_trans hcs harith
  calc (∑ ℓ ∈ levelRangeTwo X, |axisDevTwoRight k X ℓ|)
      ≤ (∑ ℓ ∈ levelRangeTwo X, kSignedPiece221SC X ℓ k) +
        (∑ ℓ ∈ levelRangeTwo X,
          |orbitCountCanon264 X ℓ k 2 -
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))|) := hsum_le
    _ ≤ Real.sqrt (2 * CL) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        Real.sqrt (2 * CC) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := add_le_add hB1 hB2
    _ = (Real.sqrt (2 * CL) + Real.sqrt (2 * CC)) * (X : ℝ) /
        (Real.log (X : ℝ)) ^ 2 := by ring

/-- **The left axis from the low-orbit interface** (Phase 262's repaired left
identity plus the `d = 1` `a = 4` square inside `orbitOnePair237`).

The `Ek'` removal cost is the constant `B` of
`sum_card_apFinset169_diff_le169`; for `X ≥ 16` it is absorbed by
`B ≤ 4B·X/(log X)²`. -/
theorem sum_abs_axisDevTwoLeft_le264 {k : ℤ} (hk : k ≠ 0)
    (hLow : AxisLowOrbitLogFive k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRangeTwo X, |axisDevTwoLeft k X ℓ|) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨CL, hCL, XL, hbL⟩ := hLow
  obtain ⟨B, hB0, hB⟩ := sum_abs_axisDevTwoLeft_le263 hk
  refine ⟨Real.sqrt (2 * CL) + 4 * B,
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (by positivity), max XL 16,
    fun X hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  have hXL : XL ≤ X := le_trans (le_max_left _ _) hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : ((levelRangeTwo X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    rw [show levelRangeTwo X = levelRange169 X from rfl]
    exact card_levelRange169_le X hX16
  have hA1 : (∑ ℓ ∈ levelRangeTwo X, orbitOnePair237 X ℓ k) ≤
      CL * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    refine le_trans ?_ (hbL X hXL)
    exact Finset.sum_le_sum fun ℓ _ => le_add_of_nonneg_right (sq_nonneg _)
  have hpt : ∀ ℓ ∈ levelRangeTwo X,
      (|orbitCountFour237 X ℓ k 1 - ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)|) ^ 2 ≤
        orbitOnePair237 X ℓ k := by
    intro ℓ hℓ
    obtain ⟨-, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    have h1 : |orbitCountFour237 X ℓ k 1 - ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)| =
        |orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| := by
      rw [apFinset169_E4'_eq_empty169 hℓp hk,
        orbitCount235_four_one_eq_orbitCountFour237 hℓp.pos X k]
    rw [h1, sq_abs]
    unfold orbitOnePair237
    nlinarith [sq_nonneg (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ)))]
  have hcs := sum_le_sqrt_card_mul_sum_sq264 (s := levelRangeTwo X)
    (f := fun ℓ => |orbitCountFour237 X ℓ k 1 - ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)|)
    (fun ℓ _ => abs_nonneg _)
  have hsq : (∑ ℓ ∈ levelRangeTwo X,
      (|orbitCountFour237 X ℓ k 1 - ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)|) ^ 2) ≤
      ∑ ℓ ∈ levelRangeTwo X, orbitOnePair237 X ℓ k := Finset.sum_le_sum hpt
  have hprod := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg ((levelRangeTwo X).card))
  have harith := orbit_arith237 (X := (X : ℝ)) (C := CL)
    (cardR := ((levelRangeTwo X).card : ℝ))
    (sumO := ∑ ℓ ∈ levelRangeTwo X, orbitOnePair237 X ℓ k)
    (Nat.cast_nonneg X) hCL.le hlog1 hcard
    (Finset.sum_nonneg fun ℓ _ => orbitOnePair237_nonneg X ℓ k) hA1
  have hfour : (∑ ℓ ∈ levelRangeTwo X,
      |orbitCountFour237 X ℓ k 1 - ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)|) ≤
      Real.sqrt (2 * CL) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    le_trans hcs (le_trans (Real.sqrt_le_sqrt hprod) harith)
  have hBabs : B ≤ 4 * B * ((X : ℝ) / Real.log (X : ℝ) ^ 2) := by
    have hq := quarter_le_div_log_sq264 X hX16
    have hmul := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 4 * B)
    have hB4 : 4 * B * (1 / 4) = B := by ring
    rwa [hB4] at hmul
  calc (∑ ℓ ∈ levelRangeTwo X, |axisDevTwoLeft k X ℓ|)
      ≤ (∑ ℓ ∈ levelRangeTwo X,
          |orbitCountFour237 X ℓ k 1 - ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)|) + B :=
        hB X
    _ ≤ Real.sqrt (2 * CL) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        4 * B * ((X : ℝ) / Real.log (X : ℝ) ^ 2) := add_le_add hfour hBabs
    _ = (Real.sqrt (2 * CL) + 4 * B) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **The reduction from the low-orbit interface to the AP-mean axis**, given
the canonical `d = 2` bridge `RightCanonOrbitLogFive k`.  Both axis halves are
`O(X/(log X)²)` (`sum_abs_axisDevTwoLeft_le264`,
`sum_abs_axisDevTwoRight_le264`). -/
theorem axisLowOrbitToAPMean_of_canon264 {k : ℤ} (hk : k ≠ 0)
    (hLow : AxisLowOrbitLogFive k) (hCanon : RightCanonOrbitLogFive k) :
    AxisAroundAPMean k := by
  obtain ⟨C1, hC1, X1, h1⟩ := sum_abs_axisDevTwoLeft_le264 hk hLow
  obtain ⟨C2, hC2, X2, h2⟩ := sum_abs_axisDevTwoRight_le264 hk hLow hCanon
  refine ⟨C1 + C2, by linarith, max X1 X2, fun X hX => ?_⟩
  have hb1 := h1 X (le_trans (le_max_left _ _) hX)
  have hb2 := h2 X (le_trans (le_max_right _ _) hX)
  calc (∑ ℓ ∈ levelRangeTwo X,
        (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|))
      = (∑ ℓ ∈ levelRangeTwo X, |axisDevTwoLeft k X ℓ|) +
        (∑ ℓ ∈ levelRangeTwo X, |axisDevTwoRight k X ℓ|) := Finset.sum_add_distrib
    _ ≤ C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := add_le_add hb1 hb2
    _ = (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-! ## 4. The exact remaining step

**Proved above:** the right class identity in canonical form
(`axisRight_eq_orbit1D_canon264`): the right level count equals the actual
`d = 1` orbit count plus the order-`2` orbit count of the explicit character
`χ(k)`; the pure canonical form (`axisRight_eq_orbitCanon264`), the per-level
deviation decomposition (`axisDevTwoRight_eq_orbitDev264`), and the reduction
`axisLowOrbitToAPMean_of_canon264` from `AxisLowOrbitLogFive` plus the named
canonical bridge `RightCanonOrbitLogFive`.

**Not proved (the exact gap):** `AxisLowOrbitLogFive k → AxisAroundAPMean k`
(Phase 262's `AxisLowOrbitToAPMean`) is not derivable here, because the bridge

`RightCanonOrbitLogFive k`  (i.e. `∑_ℓ (O₂^{canon} − N/(2ℓ))² ≪ X√X/(log X)⁵`)

is not implied by `AxisLowOrbitLogFive k`.  `AxisLowOrbitLogFive` controls the
*actual* order-`2` orbit deviation `(O₂ − N/(2ℓ))²`, while the canonical
identity leaves the *canonical* one `(O₂^{canon} − N/(2ℓ))²`; identifying the
two orbit counts `O₂^{canon} = O₂^{(k)}` is a statement about the opaque
`powResidueVal169` of exactly the `KummerCharRep237` type shown independent of
the spec in Phase 263 (`not_spec_forces_kummerCharRep263`,
`exists_spec_ne_kummerChar237`).  No axiom is introduced for it: it is a named
`Prop` hypothesis `RightCanonOrbitLogFive` of the conditional reduction.

Erdős 479 remains **OPEN**; nothing here bounds a character sum unconditionally
or claims infinitude. -/

end ProofGen.Erdos479
