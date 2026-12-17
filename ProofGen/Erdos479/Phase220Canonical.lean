module

public import ProofGen.Erdos479.Phase172RemainderSplit

/-!
# Erdős Problem 479: Phase 220 — Canonicalisation of the Kummer sums

## Background (research/kummer_hunt/KUM_A/KUM_B/KUM_C)

`powResidueVal169 p ℓ a` (`Phase169AvgCheb.lean:279`) is
`Classical.choose (exists_powResidueVal169 p ℓ a)`.  Its only proved spec
(`powResidueVal169_spec`, `:282`) is, for prime `p`, `0 < ℓ`, `2ℓ ∣ p - 1`
and `p ∤ a`:

```
z^(2ℓ) = 1,   z = 1 ↔ a^((p-1)/(2ℓ)) = 1 in ZMod p,   a = 4 → z^ℓ = 1.
```

KUM_B §0 / KUM_C Idea 1 observe that this spec does **not** determine the
individual norms `‖S_j‖` of the Kummer character sums
`S_j = kummerCharSum169 X ℓ a E j`: replacing each value by `z^u` with
`gcd(u, 2ℓ) = 1` (possibly depending on `(p, ℓ, a)`) preserves every spec
clause.  What *is* determined by the spec is every **signed** combination,
in particular the split-count deviations
`(2ℓ)⁻¹∑_{j≠0,ℓ} S_j^{(4)} = N₁ - N/ℓ` and
`(2ℓ)⁻¹∑_{j≠0} S_j^{(k)} = N_k - N/(2ℓ)` (exact identities R2 of KUM_B,
from `elemSplit_M4_complex169` / `elemSplit_Mk_complex169`).

## What is proved here

1. **Twist preservation** (`admissible220_twist`): for any admissible
   family `z` (the three spec clauses at prime levels `ℓ ≥ 3`, see
   `Admissible220`) and any per-`(p,ℓ,a)` exponent `u` coprime to `2ℓ`,
   the family `z^u` is again admissible.  `powResidueVal169` itself is
   admissible (`admissible220_powResidueVal169`).

2. **Choice-dependence, concretely**
   (`norm_kummerCharSum169_thirteen_twist_ne220`): at `ℓ = 3`, `a = 4`,
   `X = 13`, `E = ∅` (so `apFinset169 13 3 ∅ = {7, 13}`, both primes
   non-split for `a = 4`), twisting the `p = 13` value alone by the unit
   `u = 5` (coprime to `6`) preserves admissibility but changes
   `‖S₁‖`: the two values are roots of `x² + x + 1 = 0`, the original sum
   is either `2b` or `-1` and the twisted sum is the other, so the norms
   are `2` and `1` in some order, hence different.  This is a statement
   about the actual `powResidueVal169` term, proved from its spec alone
   (the values at `7` and `13` are each `ω` or `ω²`, unspecified which).

3. **Signed independence** (`signed_sum_eq_of_spec220`,
   `kummerSignedDevZ220_eq_canonical220`): for *any* two admissible
   families `z, z'`, the signed sums
   `∑_{j≠0,ℓ} S_j^{(4)}(z)` and `∑_{j≠0} S_j^{(k)}(z)` coincide, and both
   equal the canonical real split-count deviations
   `|N₁ - N/ℓ|`, `|N_k - N/(2ℓ)|` (with `N₁`, `N_k` the nonexceptional
   split counts of `M4`, `Mk`).  In particular the signed deviation is
   invariant under every unit twist, although the individual `S_j` are
   permuted/moved by twists (`kummerCharSumZ220_twist`).

4. **Canonical signed remainder and downstream refactor.**
   `KummerSignedRemainder220 k` is the choice-free statement that the
   summed canonical signed deviations are `O(X/(logX)²)`.  It is
   *weaker* than the norm form `KummerCharRemainder172 k`: the norm form
   implies it (`KummerSignedRemainder220_of_KummerCharRemainder172`, by
   the triangle inequality `‖∑ S_j‖ ≤ ∑ ‖S_j‖`, the step that Phase 169
   discards signed cancellation).  The converse does not follow from
   that inequality, and §§2–3 show why the norm form is the wrong target:
   its integrand depends on the unspecified choice while the signed one
   does not.  The exact downstream implication available (the refactor
   of Phase 169's `abs_deviation_le169` with the `hterm2` triangle step
   removed) is

   ```
   APDeviationHyp172 k + KummerSignedRemainder220 k
     → CorrectedAveragedChebotarev169 k
     → UBAveragedHypFour k,
   ```

   (`corrected169_of_APDev_signed220`,
   `UBAveragedHypFour_of_APDev_signed220`), i.e. the signed remainder
   discharges exactly the Kummer part that the corrected master
   consumes, bypassing `KMNCharRemainder169`'s norm sums.  A small-range
   AP variant is also given.  `KummerSignedRemainder220`,
   `APDeviationHyp172` and `AbcPow10` all remain **open**; Erdős 479
   remains open and no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Admissible families and unit twists -/

/-- **Admissible Kummer family (Phase 220):** a family
`z : ℕ → ℕ → ℤ → ℂ` satisfying the three clauses of
`powResidueVal169_spec` at every prime level `ℓ ≥ 3` (the levels used
downstream).  `powResidueVal169` is admissible (below); §3 shows the
signed sums of *every* admissible family coincide. -/
def Admissible220 (z : ℕ → ℕ → ℤ → ℂ) : Prop :=
  ∀ p ℓ (a : ℤ), ℓ.Prime → 3 ≤ ℓ → p.Prime → 2 * ℓ ∣ p - 1 →
    (a : ZMod p) ≠ 0 →
      z p ℓ a ^ (2 * ℓ) = 1 ∧
        (z p ℓ a = 1 ↔ (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) ∧
        (a = 4 → z p ℓ a ^ ℓ = 1)

/-- `powResidueVal169` is admissible: its spec
(`powResidueVal169_spec`) at prime levels `ℓ ≥ 3`. -/
theorem admissible220_powResidueVal169 : Admissible220 powResidueVal169 := by
  intro p ℓ a hℓp hℓ3 hp hdvd ha
  exact powResidueVal169_spec p ℓ a hℓp.pos hp hdvd ha

/-- The `j`-th Kummer character sum for an arbitrary family `z`
(Phase 169's `kummerCharSum169` is the case `z = powResidueVal169`). -/
noncomputable def kummerCharSumZ220 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) (j : ℕ) : ℂ :=
  ∑ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ j

/-- The generalised sum at `z = powResidueVal169` is Phase 169's sum. -/
theorem kummerCharSumZ220_powResidueVal169 (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ)
    (j : ℕ) :
    kummerCharSumZ220 powResidueVal169 X ℓ a E j =
      kummerCharSum169 X ℓ a E j := rfl

/-- **Unit twist of a family:** `(twistZ220 z u) p ℓ a = (z p ℓ a)^(u p ℓ a)`,
with `u` allowed to depend on `(p, ℓ, a)`. -/
noncomputable def twistZ220 (z : ℕ → ℕ → ℤ → ℂ) (u : ℕ → ℕ → ℤ → ℕ)
    (p ℓ : ℕ) (a : ℤ) : ℂ :=
  (z p ℓ a) ^ (u p ℓ a)

/-- **Twists preserve admissibility (Phase 220, countermodel lemma):**
if `z` is admissible and `gcd(u p ℓ a, 2ℓ) = 1` at every prime level
`ℓ ≥ 3`, then the twisted family `z^u` is admissible.  Indeed
`(z^u)^(2ℓ) = (z^(2ℓ))^u = 1`; `z^u = 1 → z = 1` because
`orderOf z` divides both `u` and `2ℓ`, hence divides their gcd `1`;
and `(z^u)^ℓ = (z^ℓ)^u`. -/
theorem admissible220_twist {z : ℕ → ℕ → ℤ → ℂ} {u : ℕ → ℕ → ℤ → ℕ}
    (hz : Admissible220 z)
    (hu : ∀ p ℓ (a : ℤ), ℓ.Prime → 3 ≤ ℓ → Nat.Coprime (u p ℓ a) (2 * ℓ)) :
    Admissible220 (twistZ220 z u) := by
  intro p ℓ a hℓp hℓ3 hp hdvd ha
  obtain ⟨hzpow, hziff, hz4⟩ := hz p ℓ a hℓp hℓ3 hp hdvd ha
  have hcop : Nat.Coprime (u p ℓ a) (2 * ℓ) := hu p ℓ a hℓp hℓ3
  have hgcd : Nat.gcd (u p ℓ a) (2 * ℓ) = 1 := hcop
  refine ⟨?_, ?_, ?_⟩
  · show ((z p ℓ a) ^ (u p ℓ a)) ^ (2 * ℓ) = 1
    rw [← pow_mul, mul_comm (u p ℓ a) (2 * ℓ), pow_mul, hzpow, one_pow]
  · constructor
    · intro h
      have hord1 : orderOf (z p ℓ a) ∣ u p ℓ a :=
        orderOf_dvd_iff_pow_eq_one.mpr h
      have hord2 : orderOf (z p ℓ a) ∣ 2 * ℓ :=
        orderOf_dvd_iff_pow_eq_one.mpr hzpow
      have horddvd : orderOf (z p ℓ a) ∣ Nat.gcd (u p ℓ a) (2 * ℓ) :=
        Nat.dvd_gcd hord1 hord2
      rw [hgcd] at horddvd
      exact hziff.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp horddvd))
    · intro hsplit
      have hz1 : z p ℓ a = 1 := hziff.mpr hsplit
      show ((z p ℓ a) ^ (u p ℓ a)) = 1
      rw [hz1, one_pow]
  · intro ha4
    show ((z p ℓ a) ^ (u p ℓ a)) ^ ℓ = 1
    rw [← pow_mul, mul_comm (u p ℓ a) ℓ, pow_mul, hz4 ha4, one_pow]

/-- **Twisted character sums:** `S_j(z^u) = ∑_p z_p^(u_p · j)`.  For a
`p`-independent unit `u` this is `S_{uj}(z)`: a permutation of the
individual sums.  For per-`p` units the individual `S_j` genuinely move
(next section), while the signed sums do not (§3). -/
theorem kummerCharSumZ220_twist (z : ℕ → ℕ → ℤ → ℂ) (u : ℕ → ℕ → ℤ → ℕ)
    (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) (j : ℕ) :
    kummerCharSumZ220 (twistZ220 z u) X ℓ a E j =
      ∑ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ((u p ℓ a) * j) := by
  apply Finset.sum_congr rfl
  intro p _
  show ((z p ℓ a) ^ (u p ℓ a)) ^ j = (z p ℓ a) ^ ((u p ℓ a) * j)
  rw [← pow_mul]

/-! ## Choice-dependence: an explicit admissible twist changing `‖S₁‖` -/

/-- The exponent function of the concrete countermodel: `5` at
`(p, ℓ, a) = (13, 3, 4)`, and `1` elsewhere.  `gcd(5, 6) = 1`, so the
twist is admissible. -/
def u13_220 (p ℓ : ℕ) (a : ℤ) : ℕ :=
  if p = 13 ∧ ℓ = 3 ∧ a = 4 then 5 else 1

/-- The twisted family of the concrete countermodel. -/
noncomputable def twist13_220 : ℕ → ℕ → ℤ → ℂ :=
  twistZ220 powResidueVal169 u13_220

/-- The concrete twist is admissible. -/
theorem admissible220_twist13 : Admissible220 twist13_220 := by
  apply admissible220_twist admissible220_powResidueVal169
  intro p ℓ a _ _
  unfold u13_220
  by_cases h : p = 13 ∧ ℓ = 3 ∧ a = 4
  · rw [ite_eq_left h]
    obtain ⟨-, rfl, -⟩ := h
    decide
  · rw [ite_eq_right h]
    exact Nat.coprime_one_left _

/-- `apFinset169 13 3 ∅ = {7, 13}` (both `≤ 13`, prime, `6 ∣ p - 1`). -/
theorem apFinset169_13_3_empty220 : apFinset169 13 3 ∅ = {7, 13} := by
  decide

/-- An element with `w³ = 1`, `w ≠ 1` satisfies `w² + w + 1 = 0`. -/
theorem order_three_add_eq_zero220 {w : ℂ} (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) :
    w ^ 2 + w + 1 = 0 := by
  have hfact : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    have hring : (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
    rw [hring, hw3]
    simp
  exact (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hw1)

/-- **Choice-dependence at `X = 13, ℓ = 3, a = 4` (Phase 220):** the
admissible twist `twist13_220` (twist `p = 13` by `5`, identity
elsewhere) has a different `‖S₁‖` from `powResidueVal169` over
`apFinset169 13 3 ∅ = {7, 13}`.  Both values at `7` and `13` are cube
roots of unity `≠ 1` (non-split for `a = 4`), so with `a`, `b` the two
values the original sum `a + b` is `2b` or `-1` and the twisted sum
`a + b²` is the other; the norms are `2` and `1` in some order. -/
theorem norm_kummerCharSum169_thirteen_twist_ne220 :
    ‖kummerCharSum169 13 3 (4 : ℤ) ∅ 1‖ ≠
      ‖kummerCharSumZ220 twist13_220 13 3 (4 : ℤ) ∅ 1‖ := by
  -- Spec data at `p = 7`.
  obtain ⟨h7pow, h7iff, h74⟩ :=
    powResidueVal169_spec 7 3 (4 : ℤ) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  have h7ne1 : powResidueVal169 7 3 (4 : ℤ) ≠ 1 := by
    intro h1
    have hsplit := h7iff.mp h1
    exact (by decide : (((4 : ℤ)) : ZMod 7) ^ ((7 - 1) / (2 * 3)) ≠ 1) hsplit
  have h73 : (powResidueVal169 7 3 (4 : ℤ)) ^ 3 = 1 := h74 rfl
  have h7norm : ‖powResidueVal169 7 3 (4 : ℤ)‖ = 1 := by
    have hnorm3 : ‖powResidueVal169 7 3 (4 : ℤ)‖ ^ 3 = 1 := by
      have hh := congrArg (fun w : ℂ => ‖w‖) h73
      simpa [Complex.norm_pow] using hh
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp hnorm3
  -- Spec data at `p = 13`.
  obtain ⟨h13pow, h13iff, h134⟩ :=
    powResidueVal169_spec 13 3 (4 : ℤ) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  have h13ne1 : powResidueVal169 13 3 (4 : ℤ) ≠ 1 := by
    intro h1
    have hsplit := h13iff.mp h1
    exact (by decide : (((4 : ℤ)) : ZMod 13) ^ ((13 - 1) / (2 * 3)) ≠ 1) hsplit
  have h133 : (powResidueVal169 13 3 (4 : ℤ)) ^ 3 = 1 := h134 rfl
  have h13norm : ‖powResidueVal169 13 3 (4 : ℤ)‖ = 1 := by
    have hnorm3 : ‖powResidueVal169 13 3 (4 : ℤ)‖ ^ 3 = 1 := by
      have hh := congrArg (fun w : ℂ => ‖w‖) h133
      simpa [Complex.norm_pow] using hh
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp hnorm3
  -- Abbreviate the two values.
  set a : ℂ := powResidueVal169 7 3 (4 : ℤ) with hadef
  set b : ℂ := powResidueVal169 13 3 (4 : ℤ) with hbdef
  have ha2 : a ^ 2 + a + 1 = 0 := order_three_add_eq_zero220 h73 h7ne1
  have hb2 : b ^ 2 + b + 1 = 0 := order_three_add_eq_zero220 h133 h13ne1
  have hb5 : b ^ 5 = b ^ 2 := by
    calc b ^ 5 = b ^ 3 * b ^ 2 := by ring
      _ = b ^ 2 := by rw [h133, one_mul]
  -- The two sums, as `a + b` and `a + b²`.
  have hsumorig : kummerCharSum169 13 3 (4 : ℤ) ∅ 1 = a + b := by
    unfold kummerCharSum169
    rw [apFinset169_13_3_empty220, Finset.sum_pair (by norm_num : (7 : ℕ) ≠ 13)]
    simp [hadef, hbdef]
  have hsumtwist : kummerCharSumZ220 twist13_220 13 3 (4 : ℤ) ∅ 1 = a + b ^ 2 := by
    unfold kummerCharSumZ220 twist13_220 twistZ220 u13_220
    rw [apFinset169_13_3_empty220, Finset.sum_pair (by norm_num : (7 : ℕ) ≠ 13)]
    rw [ite_eq_right (by norm_num : ¬(7 = 13 ∧ 3 = 3 ∧ (4 : ℤ) = 4)),
      ite_eq_left (by norm_num : (13 : ℕ) = 13 ∧ 3 = 3 ∧ (4 : ℤ) = 4)]
    simp only [pow_one]
    rw [hb5]
  -- `a = b` or `a = b²`.
  have hcases : a = b ∨ a = b ^ 2 := by
    have hfact : (a - b) * (a + b + 1) = 0 := by
      have hring : (a - b) * (a + b + 1) = (a ^ 2 + a + 1) - (b ^ 2 + b + 1) := by ring
      rw [hring, ha2, hb2, sub_self]
    rcases mul_eq_zero.mp hfact with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · right
      have h1 : a = -b - 1 := by linear_combination h
      have h2 : b ^ 2 = -b - 1 := by linear_combination hb2
      rw [h1, ← h2]
  rw [hsumorig, hsumtwist]
  rcases hcases with hab | hab
  · -- `a = b`: sums `2b`, `-1`; norms `2`, `1`.
    have h1 : a + b = 2 * b := by rw [hab]; ring
    have h2 : a + b ^ 2 = -1 := by
      rw [hab]
      linear_combination hb2
    rw [h1, h2, Complex.norm_mul, h13norm]
    have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2norm]
    norm_num
  · -- `a = b²`: sums `-1`, `2b²`; norms `1`, `2`.
    have h1 : a + b = -1 := by
      rw [hab]
      linear_combination hb2
    have h2 : a + b ^ 2 = 2 * b ^ 2 := by rw [hab]; ring
    have hb2norm : ‖b ^ 2‖ = 1 := by
      rw [Complex.norm_pow, h13norm]
      norm_num
    rw [h1, h2, Complex.norm_mul, hb2norm]
    have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2norm]
    norm_num

/-! ## Signed independence: the signed sums are determined by the spec -/

/-- **Split indicator for an arbitrary admissible family** (Phase 169's
`splitIndicator169`, for general `z`): the indicator of
`a^((p-1)/(2ℓ)) = 1` is `(2ℓ)⁻¹∑_{j<2ℓ} (z p ℓ a)^j`.  The proof is the
geometric sum, using only `z^(2ℓ) = 1` and `z = 1 ↔` split. -/
theorem splitIndicatorZ220 {z : ℕ → ℕ → ℤ → ℂ} (hz : Admissible220 z)
    {p ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    (if (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 then (1 : ℂ) else 0) =
      (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ), (z p ℓ a) ^ j := by
  obtain ⟨hzpow, hziff, -⟩ := hz p ℓ a hℓp hℓ3 hp hdvd ha
  set w := z p ℓ a with hwdef
  have h2ℓne : (2 * ℓ : ℂ) ≠ 0 := by
    have h2 : ((2 * ℓ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h2 ⊢
    exact h2
  by_cases hcond : (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1
  · have hw1 : w = 1 := hziff.mpr hcond
    rw [ite_eq_left hcond, hw1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    exact (inv_mul_cancel₀ h2ℓne).symm
  · have hw1 : w ≠ 1 := fun h => hcond (hziff.mp h)
    have hsum0 : ∑ j ∈ Finset.range (2 * ℓ), w ^ j = 0 := by
      have hmul := geom_sum_mul w (2 * ℓ)
      rw [hzpow] at hmul
      have h2 : (∑ j ∈ Finset.range (2 * ℓ), w ^ j) * (w - 1) = 0 := by
        rw [hmul]; simp
      exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hw1)
    rw [ite_eq_right hcond, hsum0, mul_zero]

/-- **Summed expansion for an arbitrary admissible family** (Phase 169's
`elemCard_filter_cast169`, for general `z`): the split count over the AP
finset equals `(2ℓ)⁻¹` times the signed sum of all `S_j(z)`. -/
theorem elemCard_filter_castZ220 {z : ℕ → ℕ → ℤ → ℂ} (hz : Admissible220 z)
    {X ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) {a : ℤ} {E : Finset ℕ}
    (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    (((apFinset169 X ℓ E).filter
        (fun p => (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card : ℂ) =
      (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ), kummerCharSumZ220 z X ℓ a E j := by
  classical
  calc (((apFinset169 X ℓ E).filter
          (fun p => (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card : ℂ)
      = ∑ p ∈ apFinset169 X ℓ E,
          (if (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 then (1 : ℂ) else 0) :=
        (Finset.sum_boole _ _).symm
    _ = ∑ p ∈ apFinset169 X ℓ E,
          (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ), (z p ℓ a) ^ j := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
        exact splitIndicatorZ220 hz hℓp hℓ3 hpprime hdvd (haE p hp)
    _ = (2 * ℓ : ℂ)⁻¹ * ∑ p ∈ apFinset169 X ℓ E,
          ∑ j ∈ Finset.range (2 * ℓ), (z p ℓ a) ^ j := by
        rw [Finset.mul_sum]
    _ = (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ),
          ∑ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ j := by
        rw [Finset.sum_comm]
    _ = (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ),
          kummerCharSumZ220 z X ℓ a E j := rfl

/-- The `j = 0` generalised Kummer sum is the AP count. -/
theorem kummerCharSumZ220_zero (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) :
    kummerCharSumZ220 z X ℓ a E 0 = ((apFinset169 X ℓ E).card : ℂ) := by
  simp [kummerCharSumZ220]

/-- The `j = ℓ` generalised Kummer sum for `a = 4` is the AP count
(every value `(z p ℓ 4)^ℓ` is `1`, by admissibility). -/
theorem kummerCharSumZ220_four_at_ℓ {z : ℕ → ℕ → ℤ → ℂ} (hz : Admissible220 z)
    {X ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (k : ℤ) :
    kummerCharSumZ220 z X ℓ (4 : ℤ) (E4' ℓ k) ℓ =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) := by
  unfold kummerCharSumZ220
  calc (∑ p ∈ apFinset169 X ℓ (E4' ℓ k), (z p ℓ (4 : ℤ)) ^ ℓ)
      = ∑ _p ∈ apFinset169 X ℓ (E4' ℓ k), (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
        have ha := four_intCast_ne_zero_of_not_mem_E4' hℓp k hpprime hpE
        exact (hz p ℓ (4 : ℤ) hℓp hℓ3 hpprime hdvd ha).2.2 rfl
    _ = ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) := by simp

/-- **Signed `M4` identity for an arbitrary admissible family**
(exact identity R2 of KUM_B): `(2ℓ)⁻¹∑_{j≠0,ℓ} S_j^{(4)}(z)` equals the
real split-count deviation `N₁ - N/ℓ` (cast to `ℂ`), where `N₁` is the
nonexceptional split count of `M4` and `N` the AP count.  The
right-hand side involves no choice of `z`. -/
theorem signedSumFour_eq220 {z : ℕ → ℕ → ℤ → ℂ} (hz : Admissible220 z)
    {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSumZ220 z X ℓ (4 : ℤ) (E4' ℓ k) j =
      ((((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ) : ℝ) : ℂ) := by
  have haE : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (((4 : ℤ)) : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact four_intCast_ne_zero_of_not_mem_E4' hℓp k hpprime hpE
  have hexp := elemCard_filter_castZ220 hz hℓp hℓ3 (a := (4 : ℤ))
    (E := E4' ℓ k) haE
  rw [← splitPrimesLe_M4_sdiff_eq169 hℓp hk X] at hexp
  rw [sum_range_two_mul_eq169 hℓp.pos, kummerCharSumZ220_zero,
    kummerCharSumZ220_four_at_ℓ hz hℓp hℓ3 k] at hexp
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
  have hA : ∀ A : ℂ, (2 * ℓ : ℂ)⁻¹ * (A + A) = A * (ℓ : ℂ)⁻¹ := by
    intro A
    field_simp
    ring
  have key : (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSumZ220 z X ℓ (4 : ℤ) (E4' ℓ k) j =
      (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℂ)) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) * (ℓ : ℂ)⁻¹ := by
    calc (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          kummerCharSumZ220 z X ℓ (4 : ℤ) (E4' ℓ k) j
        = (2 * ℓ : ℂ)⁻¹ * (((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) +
            ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) +
            ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
              kummerCharSumZ220 z X ℓ (4 : ℤ) (E4' ℓ k) j) -
          (2 * ℓ : ℂ)⁻¹ * (((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) +
            ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ)) := by ring
      _ = (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℂ)) -
            ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) * (ℓ : ℂ)⁻¹ := by
          rw [← hexp, hA]
  rw [key]
  push_cast
  ring

/-- **Signed `Mk` identity for an arbitrary admissible family** (exact
identity R2 of KUM_B): `(2ℓ)⁻¹∑_{j≠0} S_j^{(k)}(z)` equals the real
split-count deviation `N_k - N/(2ℓ)` (cast to `ℂ`). -/
theorem signedSumMk_eq220 {z : ℕ → ℕ → ℤ → ℂ} (hz : Admissible220 z)
    {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSumZ220 z X ℓ k (Ek' ℓ k) j =
      ((((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ) -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ)) : ℝ) : ℂ) := by
  have haE : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), (k : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpprime hpE
  have hexp := elemCard_filter_castZ220 hz hℓp hℓ3 (a := k)
    (E := Ek' ℓ k) haE
  rw [← splitPrimesLe_Mk_sdiff_eq169 hℓp hk X] at hexp
  rw [sum_range_two_mul_eq_zero169 hℓp.pos, kummerCharSumZ220_zero] at hexp
  have key : (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSumZ220 z X ℓ k (Ek' ℓ k) j =
      (((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℂ)) -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℂ) * (2 * (ℓ : ℂ))⁻¹ := by
    calc (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          kummerCharSumZ220 z X ℓ k (Ek' ℓ k) j
        = (2 * ℓ : ℂ)⁻¹ * (((apFinset169 X ℓ (Ek' ℓ k)).card : ℂ) +
            ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
              kummerCharSumZ220 z X ℓ k (Ek' ℓ k) j) -
          (2 * ℓ : ℂ)⁻¹ * ((apFinset169 X ℓ (Ek' ℓ k)).card : ℂ) := by ring
      _ = (((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℂ)) -
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℂ) * (2 * (ℓ : ℂ))⁻¹ := by
          rw [← hexp]
          ring
  rw [key]
  push_cast
  ring

/-- **Canonical signed deviation at level `ℓ` (Phase 220):** the two
real split-count deviations `|N₁ - N/ℓ|` (for `M4`) and
`|N_k - N/(2ℓ)|` (for `Mk`).  No family `z` appears: this is the
choice-free quantity of KUM_B R2. -/
noncomputable def kummerSignedDev220 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  |(((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) -
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| +
    |(((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) -
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))|

/-- **Signed deviation for a family `z` (Phase 220):** the norm-of-sum
form `(2ℓ)⁻¹`-weighted norms of the two signed sums, with index sets
exactly as in `kummerDev172`. -/
noncomputable def kummerSignedDevZ220 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ)
    (k : ℤ) : ℝ :=
  ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
      kummerCharSumZ220 z X ℓ (4 : ℤ) (E4' ℓ k) j‖ +
    ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
      kummerCharSumZ220 z X ℓ k (Ek' ℓ k) j‖

/-- **The signed deviation is choice-independent:** for every
admissible `z`, `kummerSignedDevZ220 z` equals the canonical
`kummerSignedDev220` (which mentions no `z`). -/
theorem kummerSignedDevZ220_eq_canonical220 {z : ℕ → ℕ → ℤ → ℂ}
    (hz : Admissible220 z) {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDevZ220 z X ℓ k = kummerSignedDev220 X ℓ k := by
  unfold kummerSignedDevZ220 kummerSignedDev220
  rw [signedSumFour_eq220 hz hℓp hℓ3 hk X, signedSumMk_eq220 hz hℓp hℓ3 hk X,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

/-- **Signed sums coincide for any two admissible families**
(Phase 220): both signed sums for `z` and for `z'` equal the same
canonical split-count deviations, hence equal each other.  This is the
choice-independence that the individual norms `‖S_j‖` fail (§2). -/
theorem signed_sum_eq_of_spec220 {z z' : ℕ → ℕ → ℤ → ℂ}
    (hz : Admissible220 z) (hz' : Admissible220 z')
    {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSumZ220 z X ℓ (4 : ℤ) (E4' ℓ k) j) =
      (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSumZ220 z' X ℓ (4 : ℤ) (E4' ℓ k) j) ∧
    (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSumZ220 z X ℓ k (Ek' ℓ k) j) =
      (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSumZ220 z' X ℓ k (Ek' ℓ k) j) := by
  have hne : (2 * ℓ : ℂ)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    have h2 : ((2 * ℓ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h2 ⊢
    exact h2
  have e4 : (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSumZ220 z X ℓ (4 : ℤ) (E4' ℓ k) j =
      (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSumZ220 z' X ℓ (4 : ℤ) (E4' ℓ k) j := by
    rw [signedSumFour_eq220 hz hℓp hℓ3 hk X,
      signedSumFour_eq220 hz' hℓp hℓ3 hk X]
  have ek : (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSumZ220 z X ℓ k (Ek' ℓ k) j =
      (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSumZ220 z' X ℓ k (Ek' ℓ k) j := by
    rw [signedSumMk_eq220 hz hℓp hℓ3 hk X, signedSumMk_eq220 hz' hℓp hℓ3 hk X]
  exact ⟨mul_left_cancel₀ hne e4, mul_left_cancel₀ hne ek⟩

/-- **Twist-invariance of the signed deviation:** twisting an
admissible family by per-`(p,ℓ,a)` units does not change its signed
deviation (although it moves the individual `S_j`). -/
theorem kummerSignedDevZ220_twist_eq220 {z : ℕ → ℕ → ℤ → ℂ}
    {u : ℕ → ℕ → ℤ → ℕ} (hz : Admissible220 z)
    (hu : ∀ p ℓ (a : ℤ), ℓ.Prime → 3 ≤ ℓ → Nat.Coprime (u p ℓ a) (2 * ℓ))
    {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDevZ220 (twistZ220 z u) X ℓ k =
      kummerSignedDevZ220 z X ℓ k := by
  rw [kummerSignedDevZ220_eq_canonical220 (admissible220_twist hz hu) hℓp hℓ3 hk X,
    kummerSignedDevZ220_eq_canonical220 hz hℓp hℓ3 hk X]

/-! ## The canonical signed remainder and the downstream refactor -/

/-- **Generic signed deviation bound (Phase 220 refactor of Phase 169's
`abs_deviation_le169`):** identical proof, except the `hterm2` triangle
step `‖∑ S_j‖ ≤ ∑ ‖S_j‖` is *not* taken — the signed term
`‖(2ℓ)⁻¹∑_{j∈rest} S_j‖` is kept whole.  This is exactly the step whose
removal makes the bound choice-independent (§3). -/
theorem abs_deviation_signed_le220 {splitC elemC apC excC main APmain c0 : ℝ}
    {ℓ : ℕ} (_hℓ : 0 < ℓ) {rest : Finset ℕ} {S : ℕ → ℂ} (hexcnn : 0 ≤ excC)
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

/-- **Per-level signed deviation bound for `M4` (Phase 220):** Phase
169's `abs_splitM4_sub_main169` with the norm sum replaced by the single
signed term `‖(2ℓ)⁻¹∑_{j≠0,ℓ} S_j^{(4)}‖`. -/
theorem abs_splitM4_sub_main_signed220 {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    |(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤
      (ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ +
        (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) := by
  apply abs_deviation_signed_le220 hℓp.pos (Nat.cast_nonneg _)
  · have h := Finset.card_sdiff_add_card_inter
      (splitPrimesLe (M4 ℓ k) X) (E4' ℓ k)
    have hR : (((splitPrimesLe (M4 ℓ k) X).card : ℝ)) =
        (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) +
          (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) := by
      exact_mod_cast h.symm
    exact hR
  · exact elemSplit_M4_complex169 hℓp hk X
  · exact main4_eq169 h3
  · positivity

/-- **Per-level signed deviation bound for `Mk` (Phase 220):** Phase
169's `abs_splitMk_sub_main169` with the norm sum replaced by the single
signed term `‖(2ℓ)⁻¹∑_{j≠0} S_j^{(k)}‖`. -/
theorem abs_splitMk_sub_main_signed220 {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤
      (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ +
        (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) := by
  apply abs_deviation_signed_le220 hℓp.pos (Nat.cast_nonneg _)
  · have h := Finset.card_sdiff_add_card_inter
      (splitPrimesLe (Mk ℓ k) X) (Ek' ℓ k)
    have hR : (((splitPrimesLe (Mk ℓ k) X).card : ℝ)) =
        (((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) +
          (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) := by
      exact_mod_cast h.symm
    exact hR
  · exact elemSplit_Mk_complex169 hℓp hk X
  · exact maink_eq169 h3
  · positivity

/-- **Combined per-level signed bound (Phase 220):** the corrected pair
deviation at level `ℓ` is at most the Phase 172 AP part `apDev172` plus
the canonical signed deviation `kummerSignedDev220` plus the two
exceptional split counts.  Unconditional. -/
theorem abs_split_pair_signed_le220 {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (|(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
     |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|) ≤
      ((apDev172 X ℓ k + kummerSignedDev220 X ℓ k) +
        ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
          (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) := by
  have h1 := abs_splitM4_sub_main_signed220 hℓp h3 hk X
  have h2 := abs_splitMk_sub_main_signed220 hℓp h3 hk X
  have e4 : ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ =
      |(((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| := by
    show ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSumZ220 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ = _
    rw [signedSumFour_eq220 admissible220_powResidueVal169 hℓp h3 hk X,
      Complex.norm_real, Real.norm_eq_abs]
  have ek : ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ =
      |(((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| := by
    show ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSumZ220 powResidueVal169 X ℓ k (Ek' ℓ k) j‖ = _
    rw [signedSumMk_eq220 admissible220_powResidueVal169 hℓp h3 hk X,
      Complex.norm_real, Real.norm_eq_abs]
  rw [e4] at h1
  rw [ek] at h2
  unfold apDev172 kummerSignedDev220
  linarith [h1, h2]

/-- **Canonical signed Kummer remainder (Phase 220; open,
choice-free):** the summed canonical signed deviations
`kummerSignedDev220` over prime levels `3 ≤ ℓ ≤ √X·logX` are
`O(X/(logX)²)`.  This is KUM_B R2's `KummerSignedRemainder`: the
weakest hypothesis the exact expansion identities allow, and (by §3)
independent of any choice of admissible family. -/
def KummerSignedRemainder220 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Norm form implies signed form (Phase 220):** per level,
`kummerSignedDev220 ≤ kummerDev172` by the triangle inequality
`‖∑ S_j‖ ≤ ∑ ‖S_j‖` — the direction that holds.  (The converse does not
follow from this inequality; §§2–3 show the norm integrand is
choice-dependent while the signed integrand is not.) -/
theorem kummerSignedDev220_le_kummerDev172 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) :
    kummerSignedDev220 X ℓ k ≤ kummerDev172 X ℓ k := by
  have hcanon : kummerSignedDev220 X ℓ k =
      kummerSignedDevZ220 powResidueVal169 X ℓ k :=
    (kummerSignedDevZ220_eq_canonical220 admissible220_powResidueVal169
      hℓp hℓ3 hk X).symm
  have hnorm : ∀ (rest : Finset ℕ) (S : ℕ → ℂ),
      ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ rest, S j‖ ≤
        (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ rest, ‖S j‖ := by
    intro rest S
    rw [norm_mul, norm_inv]
    have hnorm2ℓ : ‖(2 * ℓ : ℂ)‖ = 2 * (ℓ : ℝ) := by
      rw [show (2 * ℓ : ℂ) = ((2 * ℓ : ℕ) : ℂ) by push_cast; ring]
      simp
    rw [hnorm2ℓ]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  rw [hcanon]
  unfold kummerSignedDevZ220 kummerDev172
  exact add_le_add (hnorm _ _) (hnorm _ _)

/-- **Norm remainder ⟹ signed remainder (Phase 220):**
`KummerCharRemainder172 k → KummerSignedRemainder220 k`, with the same
constant and threshold. -/
theorem KummerSignedRemainder220_of_KummerCharRemainder172 {k : ℤ}
    (hk : k ≠ 0) (h : KummerCharRemainder172 k) :
    KummerSignedRemainder220 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  refine le_trans ?_ (hb X hX)
  apply Finset.sum_le_sum
  intro ℓ hℓ
  obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
  exact kummerSignedDev220_le_kummerDev172 hℓp h3 hk

/-- **Tier B assembly, signed form (Phase 220):**
`APDeviationHyp172 k + KummerSignedRemainder220 k ⟹
CorrectedAveragedChebotarev169 k`, by the unconditional per-level
signed bounds `abs_split_pair_signed_le220` and the negligible
exception sum `sum_exc_le169`.  This is the exact downstream
implication available for the signed remainder: it discharges the
Kummer part consumed by the corrected master, bypassing the
choice-dependent norm sums in `KMNCharRemainder169`. -/
theorem corrected169_of_APDev_signed220 {k : ℤ} (hk : k ≠ 0)
    (hAP : APDeviationHyp172 k) (hS : KummerSignedRemainder220 k) :
    CorrectedAveragedChebotarev169 k := by
  classical
  obtain ⟨C₁, hC₁, X₁, hAPb⟩ := hAP
  obtain ⟨C₂, hC₂, X₂, hSb⟩ := hS
  obtain ⟨Xe, hXe⟩ := sum_exc_le169 hk
  refine ⟨C₁ + C₂ + 1, by linarith, max (max X₁ X₂) Xe, fun X hX => ?_⟩
  have hX₁ : X₁ ≤ X :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX₂ : X₂ ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hXeX : Xe ≤ X := le_trans (le_max_right _ _) hX
  calc (∑ ℓ ∈ levelRange169 X,
        (|(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|))
      ≤ ∑ ℓ ∈ levelRange169 X,
          ((apDev172 X ℓ k + kummerSignedDev220 X ℓ k) +
            ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
              (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact abs_split_pair_signed_le220 hℓp h3 hk X
    _ = ((∑ ℓ ∈ levelRange169 X, apDev172 X ℓ k) +
          (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k)) +
          (∑ ℓ ∈ levelRange169 X,
            ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
              (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ (C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) +
          (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (add_le_add (hAPb X hX₁) (hSb X hX₂)) (hXe X hXeX)
    _ = (C₁ + C₂ + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Small-range AP variant (Phase 220):**
`APDevSmallHyp172 k + KummerSignedRemainder220 k ⟹
CorrectedAveragedChebotarev169 k` (the AP tail is Phase 172's
unconditional `tailAPDev172_le`, via `APDeviationHyp172_of_small172`). -/
theorem corrected169_of_APDevSmall_signed220 {k : ℤ} (hk : k ≠ 0)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainder220 k) :
    CorrectedAveragedChebotarev169 k :=
  corrected169_of_APDev_signed220 hk (APDeviationHyp172_of_small172 hAP) hS

/-- **Signed remainder ⟹ averaged UB (Phase 220):**
`APDeviationHyp172 k + KummerSignedRemainder220 k ⟹
UBAveragedHypFour k`, via `corrected169_of_APDev_signed220` and Phase
169's `UBAveragedHypFour_of_corrected169`. -/
theorem UBAveragedHypFour_of_APDev_signed220 {k : ℤ}
    (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hAP : APDeviationHyp172 k) (hS : KummerSignedRemainder220 k) :
    UBAveragedHypFour k :=
  UBAveragedHypFour_of_corrected169 hk hk1 hkm1
    (corrected169_of_APDev_signed220 hk hAP hS)

end ProofGen.Erdos479
