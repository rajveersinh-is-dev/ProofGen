module

public import ProofGen.Erdos479.Phase220Canonical
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Erdős Problem 479: Phase 221 — Dyadic Cauchy–Schwarz assembly for the signed Kummer remainder

## Background (research/kummer_hunt/KUM_A Idea 3, KUM_B R8)

Phase 220 (`Phase220Canonical.lean`) proved that the signed Kummer sums are
choice-independent and packaged them as `KummerSignedRemainder220 k`.
KUM_B R8 observes the Parseval identity over the exponent index `j`:
for class counts `N_v = #{p ∈ AP : z_p = v}` over `v ∈ μ_{2ℓ}`,

```
∑_{j<2ℓ} ‖S_j‖² = 2ℓ ∑_v N_v²,
∑_{j≠0} ‖S_j‖² = 2ℓ ∑_v (N_v - N/(2ℓ))²        (j = 0 removed)
```

where `S_j` are the Kummer character sums.  KUM_A Idea 3 turns this into
an assembly route: Cauchy–Schwarz in `j` bounds each signed term by the
square root of the `χ²` statistic `∑_v (N_v - N/(2ℓ))²`, Cauchy–Schwarz
in `ℓ` then needs the *summed* bound `∑_ℓ χ²_ℓ ≪ X^{3/2}/(log X)^6`
(the scaling recorded in KUM_A Idea 3, item (2)) to conclude
`∑_ℓ signedDev_ℓ ≪ X/(log X)²`.

**Correction to the sketched per-level arithmetic.**  Cauchy–Schwarz in
`j` gives `‖(2ℓ)⁻¹∑_{rest} S_j‖ ≤ √(χ²_ℓ)`, not
`(2ℓ)⁻¹√(2ℓ·χ²_ℓ) = √(χ²_ℓ/(2ℓ))` (the latter drops the
`√(card rest)` factor and is false for aligned `S_j`).  Consequently a
*uniform per-level* bound `χ²_ℓ ≤ X^{3/2}/(log X)^6` yields only
`X^{5/4}/(log X)²` after summing over the `≍√X log X` levels — too weak
by `X^{1/4}`.  The hypothesis that actually closes the argument with
these two Cauchy–Schwarz steps is the summed bound of KUM_A Idea 3;
that is the hypothesis `DyadicChiSqHyp221` below (stated exactly, with
the Phase 220 weights and index sets `E4' ℓ k`, `Ek' ℓ k`).

## What is proved here

1. `parseval_signed221`: the exact mean-square identity with `j = 0`
   removed, for an arbitrary family `z` whose values on the AP finset
   are `(2ℓ)`-th roots of unity (the hypothesis is exactly what
   `powResidueVal169_spec` supplies on its domain).  A corollary
   `parseval_signed221169` specialises to `kummerCharSum169`.
2. `signed_norm_le_sqrt_chiSq221`: Cauchy–Schwarz in `j` — each signed
   term `‖(2ℓ)⁻¹∑_{rest} S_j‖` (any `rest ⊆ {j ≠ 0}`) is at most
   `√(χ²_ℓ)`.
3. `dyadic_arith221` + `sum_sqrt_le_sqrt_card_mul221`: Cauchy–Schwarz
   in `ℓ` and the exact square-root/log arithmetic
   `√(2√X·logX · C·X√X/(logX)^6) = √(2C)·X/(logX)^{5/2} ≤ √(2C)·X/(logX)²`
   for `log X ≥ 1`, with explicit constants.
4. `KummerSignedRemainder220_of_dyadicChiSq221`:
   `DyadicChiSqHyp221 k → KummerSignedRemainder220 k` (for `k ≠ 0`).

`DyadicChiSqHyp221` is a named open hypothesis (BDH-strength, per
KUM_A Idea 8); Erdős 479 remains open and no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Roots of unity and class counts -/

/-- The primitive `(2ℓ)`-th root of unity `exp(2πi/m)` used to index
the residue classes `v ∈ μ_m` (Phase 221). -/
noncomputable def primRoot221 (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- `primRoot221 m` is a primitive `m`-th root of unity. -/
theorem primRoot221_isPrimitive {m : ℕ} (hm : m ≠ 0) :
    IsPrimitiveRoot (primRoot221 m) m :=
  Complex.isPrimitiveRoot_exp m hm

/-- The finset of all `m`-th roots of unity in `ℂ`, as the powers
`ζ^t`, `t < m`, of the primitive root. -/
noncomputable def rootsOfUnityFinset221 (m : ℕ) : Finset ℂ :=
  (Finset.range m).image fun t => (primRoot221 m) ^ t

/-- Every `m`-th root of unity lies in `rootsOfUnityFinset221 m`. -/
theorem mem_rootsOfUnityFinset221 {m : ℕ} (hm : m ≠ 0) {w : ℂ}
    (hw : w ^ m = 1) : w ∈ rootsOfUnityFinset221 m := by
  have : NeZero m := ⟨hm⟩
  obtain ⟨i, hi, hEq⟩ := (primRoot221_isPrimitive hm).eq_pow_of_pow_eq_one hw
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hEq⟩

/-- There are exactly `m` roots of unity in the finset. -/
theorem card_rootsOfUnityFinset221 {m : ℕ} (hm : m ≠ 0) :
    (rootsOfUnityFinset221 m).card = m := by
  have hinj : Set.InjOn (fun t => (primRoot221 m) ^ t) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < m := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < m := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    exact (primRoot221_isPrimitive hm).pow_inj hi' hj' hij
  unfold rootsOfUnityFinset221
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- The class count `N_v = #{p ∈ AP : z p ℓ a = v}` (as a real), for an
arbitrary family `z`, AP finset index data `X ℓ a E`, and residue `v`
(Phase 221). -/
noncomputable def residueCount221 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) (v : ℂ) : ℝ :=
  (((apFinset169 X ℓ E).filter fun p => z p ℓ a = v).card : ℝ)

/-- The per-level `χ²` statistic
`χ²_ℓ(z, a, E) = ∑_{v ∈ μ_{2ℓ}} (N_v - N/(2ℓ))²` (Phase 221), where
`N = #(apFinset169 X ℓ E)`.  This is KUM_A Idea 3's `χ²_ℓ(a)` and
KUM_B R8's right-hand side. -/
noncomputable def chiSq221 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
    (residueCount221 z X ℓ a E v -
      ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2

/-- The `χ²` statistic is nonnegative. -/
theorem chiSq221_nonneg (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : 0 ≤ chiSq221 z X ℓ a E := by
  unfold chiSq221
  exact Finset.sum_nonneg fun v _ => sq_nonneg _

/-- The class counts over all residues sum to the AP count:
`∑_{v ∈ μ_{2ℓ}} N_v = N`, provided every value `z p ℓ a` on the AP
finset is a `(2ℓ)`-th root of unity. -/
theorem sum_residueCount221 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} (hℓ : 0 < ℓ)
    {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ), residueCount221 z X ℓ a E v) =
      ((apFinset169 X ℓ E).card : ℝ) := by
  have hm : (2 * ℓ) ≠ 0 := by omega
  have hmaps : (apFinset169 X ℓ E : Set ℕ).MapsTo (fun p => z p ℓ a)
      (rootsOfUnityFinset221 (2 * ℓ) : Set ℂ) := by
    intro p hp
    exact Finset.mem_coe.mpr
      (mem_rootsOfUnityFinset221 hm (hz p (Finset.mem_coe.mp hp)))
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hR : ((apFinset169 X ℓ E).card : ℝ) =
      ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ), residueCount221 z X ℓ a E v := by
    unfold residueCount221
    rw [← Nat.cast_sum, ← hcard]
  exact hR.symm

/-! ## Orthogonality over the exponent index -/

/-- Pair orthogonality over exponents: for `u, v` both `m`-th roots of
unity (`m ≠ 0`), `∑_{j<m} u^j · conj(v^j)` is `m` if `u = v` and `0`
otherwise.  This is the geometric-sum orthogonality behind Parseval
(cf. Phase 131's character orthogonality). -/
theorem sum_pow_mul_conj_pow221 {m : ℕ} (hm : m ≠ 0) {u v : ℂ}
    (hu : u ^ m = 1) (hv : v ^ m = 1) :
    (∑ j ∈ Finset.range m, u ^ j * (starRingEnd ℂ) (v ^ j)) =
      if u = v then (m : ℂ) else 0 := by
  have hunorm : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hu hm
  have hvnorm : ‖v‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hv hm
  have hune : u ≠ 0 := by
    intro h
    rw [h] at hunorm
    simp at hunorm
  have hvne : v ≠ 0 := by
    intro h
    rw [h] at hvnorm
    simp at hvnorm
  have hmul : ∀ w : ℂ, ‖w‖ = 1 → w * (starRingEnd ℂ) w = 1 := by
    intro w hw
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  have hconju : (starRingEnd ℂ) u = u⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul u hunorm)
  have hconjv : (starRingEnd ℂ) v = v⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul v hvnorm)
  set w : ℂ := u * (starRingEnd ℂ) v with hwdef
  have hwm : w ^ m = 1 := by
    calc w ^ m = u ^ m * ((starRingEnd ℂ) v) ^ m := mul_pow u _ m
      _ = u ^ m * (starRingEnd ℂ) (v ^ m) := by rw [← map_pow]
      _ = 1 := by rw [hu, hv]; simp
  have hterm : ∀ j : ℕ, u ^ j * (starRingEnd ℂ) (v ^ j) = w ^ j := by
    intro j
    rw [map_pow, ← mul_pow]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  by_cases huv : u = v
  · subst huv
    have hw1 : w = 1 := by rw [hwdef]; exact hmul u hunorm
    rw [ite_eq_left rfl, hw1]
    simp
  · have hw1 : w ≠ 1 := by
      intro hw
      apply huv
      have h1 : u * v⁻¹ = 1 := by
        rw [← hconjv]
        exact hw
      exact (mul_inv_eq_one₀ hvne).mp h1
    have hsum0 : (∑ j ∈ Finset.range m, w ^ j) = 0 := by
      have hmulsum := geom_sum_mul w m
      rw [hwm] at hmulsum
      have h2 : (∑ j ∈ Finset.range m, w ^ j) * (w - 1) = 0 := by
        rw [hmulsum]; simp
      exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hw1)
    rw [ite_eq_right huv, hsum0]

/-! ## Counting equal pairs by residues -/

/-- Counting equal pairs by residues: the number of pairs
`(p, q)` in the AP finset with `z p ℓ a = z q ℓ a`, counted with
indicator weights in `ℂ`, is `∑_{v ∈ μ_{2ℓ}} N_v²`. -/
theorem sum_sq_residueCount221 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} (hℓ : 0 < ℓ)
    {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (residueCount221 z X ℓ a E v : ℂ) ^ 2) =
      ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
        if z p ℓ a = z q ℓ a then (1 : ℂ) else 0 := by
  classical
  have hm : (2 * ℓ) ≠ 0 := by omega
  -- Each squared count is a double indicator sum.
  have hsq : ∀ v : ℂ, (residueCount221 z X ℓ a E v : ℂ) ^ 2 =
      ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
        (if z p ℓ a = v then (1 : ℂ) else 0) *
          (if z q ℓ a = v then (1 : ℂ) else 0) := by
    intro v
    unfold residueCount221
    have hcount : (((apFinset169 X ℓ E).filter
        (fun p => z p ℓ a = v)).card : ℂ) =
        ∑ p ∈ apFinset169 X ℓ E, if z p ℓ a = v then (1 : ℂ) else 0 :=
      (Finset.sum_boole _ _).symm
    rw [show ((↑(((apFinset169 X ℓ E).filter
        (fun p => z p ℓ a = v)).card) : ℝ) : ℂ) =
        (((apFinset169 X ℓ E).filter (fun p => z p ℓ a = v)).card : ℂ) by push_cast; ring,
      hcount]
    rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun v _ => hsq v)]
  -- Swap the `v` sum innermost.
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  -- The inner residue sum is `1` iff the two values agree (and lie in `μ`).
  have hvp : z p ℓ a ∈ rootsOfUnityFinset221 (2 * ℓ) :=
    mem_rootsOfUnityFinset221 hm (hz p hp)
  by_cases hpq : z p ℓ a = z q ℓ a
  · rw [ite_eq_left hpq]
    have heq : ∀ v : ℂ,
        (if z p ℓ a = v then (1 : ℂ) else 0) *
          (if z q ℓ a = v then (1 : ℂ) else 0) =
        if z p ℓ a = v then (1 : ℂ) else 0 := by
      intro v
      by_cases hvv : z p ℓ a = v
      · rw [ite_eq_left hvv, ite_eq_left (hpq.symm.trans hvv), mul_one]
      · rw [ite_eq_right hvv, zero_mul]
    rw [Finset.sum_congr rfl (fun v _ => heq v), Finset.sum_ite_eq,
      ite_eq_left hvp]
  · rw [ite_eq_right hpq]
    exact Finset.sum_eq_zero fun v _ => by
      by_cases hvp2 : z p ℓ a = v
      · have hvq : z q ℓ a ≠ v := by
          intro h
          exact hpq (hvp2.trans h.symm)
        rw [ite_eq_right hvq, mul_zero]
      · rw [ite_eq_right hvp2, zero_mul]

/-! ## Parseval identities -/

/-- **Parseval over all exponents (Phase 221; KUM_B R8):**
`∑_{j<2ℓ} ‖S_j‖² = 2ℓ ∑_{v∈μ_{2ℓ}} N_v²`, for an arbitrary family
`z` with `(2ℓ)`-th-root values on the AP finset. -/
theorem parseval_all221 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} (hℓ : 0 < ℓ)
    {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ j ∈ Finset.range (2 * ℓ),
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (residueCount221 z X ℓ a E v) ^ 2 := by
  classical
  set m : ℕ := 2 * ℓ with hmdef
  have hm : m ≠ 0 := by omega
  -- Termwise: `‖S_j‖²` as a double sum in `ℂ`.
  have hterm : ∀ j : ℕ,
      ((‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
          (z p ℓ a) ^ j * (starRingEnd ℂ) ((z q ℓ a) ^ j) := by
    intro j
    have hns : ((‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ) : ℂ) =
        kummerCharSumZ220 z X ℓ a E j *
          (starRingEnd ℂ) (kummerCharSumZ220 z X ℓ a E j) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hns]
    unfold kummerCharSumZ220
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
  have hC : (((∑ j ∈ Finset.range m,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ)) : ℂ) =
      ((m : ℂ)) * ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
        if z p ℓ a = z q ℓ a then (1 : ℂ) else 0 := by
    calc (((∑ j ∈ Finset.range m,
            ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ)) : ℂ)
        = ∑ j ∈ Finset.range m, ∑ p ∈ apFinset169 X ℓ E,
            ∑ q ∈ apFinset169 X ℓ E,
            (z p ℓ a) ^ j * (starRingEnd ℂ) ((z q ℓ a) ^ j) := by
          push_cast
          apply Finset.sum_congr rfl
          intro j _
          rw [← Complex.ofReal_pow]
          exact hterm j
      _ = ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
            ∑ j ∈ Finset.range m,
            (z p ℓ a) ^ j * (starRingEnd ℂ) ((z q ℓ a) ^ j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          exact Finset.sum_comm
      _ = ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
            if z p ℓ a = z q ℓ a then (m : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro q hq
          exact sum_pow_mul_conj_pow221 hm (hz p hp) (hz q hq)
      _ = (m : ℂ) * ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
            if z p ℓ a = z q ℓ a then (1 : ℂ) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          by_cases hpq : z p ℓ a = z q ℓ a
          · rw [ite_eq_left hpq, ite_eq_left hpq, mul_one]
          · rw [ite_eq_right hpq, ite_eq_right hpq, mul_zero]
  have hcountC := sum_sq_residueCount221 hℓ hz
  have hC2 : (((∑ j ∈ Finset.range m,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ)) : ℂ) =
      (((2 * (ℓ : ℝ)) * ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (residueCount221 z X ℓ a E v) ^ 2 : ℝ) : ℂ) := by
    rw [hC, ← hcountC]
    push_cast
    rw [hmdef]
    push_cast
    ring_nf
  have hReal : (∑ j ∈ Finset.range m,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (residueCount221 z X ℓ a E v) ^ 2 := by
    exact_mod_cast hC2
  rw [hmdef] at hReal
  exact hReal

/-- **Signed Parseval identity (Phase 221; KUM_B R8 with `j = 0`
removed):**
`∑_{j≠0} ‖S_j‖² = 2ℓ · ∑_{v∈μ_{2ℓ}} (N_v - N/(2ℓ))²`.

Proof: the all-exponents identity gives
`∑_j ‖S_j‖² = 2ℓ∑_v N_v²`; removing `j = 0` subtracts
`‖S_0‖² = N²`; and
`2ℓ∑_v (N_v - N/(2ℓ))² = 2ℓ∑_v N_v² - N²` using
`∑_v N_v = N` and `#μ_{2ℓ} = 2ℓ`. -/
theorem parseval_signed221 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} (hℓ : 0 < ℓ)
    {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (residueCount221 z X ℓ a E v -
          ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 := by
  classical
  have hm : (2 * ℓ) ≠ 0 := by omega
  have h0mem : (0 : ℕ) ∈ Finset.range (2 * ℓ) :=
    Finset.mem_range.mpr (by omega)
  have hsplit := Finset.add_sum_erase (Finset.range (2 * ℓ))
    (fun j => ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) h0mem
  have hS0 : ‖kummerCharSumZ220 z X ℓ a E 0‖ ^ 2 =
      (((apFinset169 X ℓ E).card : ℝ)) ^ 2 := by
    rw [kummerCharSumZ220_zero]
    simp
  have hall := parseval_all221 hℓ hz
  -- The centred-square expansion.
  have hsumN := sum_residueCount221 hℓ hz
  have hcardRoots : (rootsOfUnityFinset221 (2 * ℓ)).card = 2 * ℓ :=
    card_rootsOfUnityFinset221 hm
  have hmR : ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) := by push_cast; ring
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hcentre : (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (residueCount221 z X ℓ a E v -
          ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) =
      (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (residueCount221 z X ℓ a E v) ^ 2) -
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (2 * (ℓ : ℝ)) := by
    have hexp : ∀ v : ℂ,
        (residueCount221 z X ℓ a E v -
          ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 =
        (residueCount221 z X ℓ a E v) ^ 2 -
          2 * (residueCount221 z X ℓ a E v) *
            (((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) +
          ((((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) := by
      intro v
      ring
    rw [Finset.sum_congr rfl (fun v _ => hexp v)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmid : (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        2 * residueCount221 z X ℓ a E v *
          (((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ)))) =
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (ℓ : ℝ) := by
      have h1 : (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
          2 * residueCount221 z X ℓ a E v *
            (((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ)))) =
          (2 * (((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ)))) *
            ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
              residueCount221 z X ℓ a E v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      rw [h1, hsumN]
      field_simp
    have hconst : (∑ _v ∈ rootsOfUnityFinset221 (2 * ℓ),
        ((((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)) =
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (2 * (ℓ : ℝ)) := by
      rw [Finset.sum_const, hcardRoots, nsmul_eq_mul]
      have hcast : (((2 * ℓ : ℕ) : ℝ)) = 2 * (ℓ : ℝ) := hmR
      rw [hcast]
      field_simp
    rw [hmid, hconst]
    field_simp
    ring
  rw [hcentre]
  -- `∑_{j≠0} = ∑_j - ‖S_0‖²`, then algebra.
  have hgoal : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      (∑ j ∈ Finset.range (2 * ℓ),
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) -
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 := by
    rw [← hS0]
    have := hsplit
    linarith [this]
  rw [hgoal, hall]
  field_simp

/-- **Signed Parseval for Phase 169's sums (Phase 221):** the identity
of `parseval_signed221` at `z = powResidueVal169`, i.e. for
`kummerCharSum169`. -/
theorem parseval_signed221169 {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (powResidueVal169 p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (residueCount221 powResidueVal169 X ℓ a E v -
          ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 :=
  parseval_signed221 hℓ hz

/-! ## Cauchy–Schwarz in the exponent index -/

/-- Triangle + Cauchy–Schwarz over a finset of exponents:
`‖∑_{j∈rest} S_j‖ ≤ √(card rest · ∑_{j∈rest} ‖S_j‖²)`. -/
theorem norm_sum_le_sqrt_card_mul221 {rest : Finset ℕ} {S : ℕ → ℂ} :
    ‖∑ j ∈ rest, S j‖ ≤
      Real.sqrt ((rest.card : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2) := by
  have hcs : (∑ j ∈ rest, ‖S j‖) ^ 2 ≤
      (rest.card : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq rest (fun _ => (1 : ℝ))
      (fun j => ‖S j‖)
    simpa using h
  have hnn : 0 ≤ ∑ j ∈ rest, ‖S j‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  calc ‖∑ j ∈ rest, S j‖ ≤ ∑ j ∈ rest, ‖S j‖ := norm_sum_le rest S
    _ = Real.sqrt ((∑ j ∈ rest, ‖S j‖) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((rest.card : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2) :=
        Real.sqrt_le_sqrt hcs

/-- **Cauchy–Schwarz in the exponent index (Phase 221):** every signed
term with index set `rest ⊆ {j ≠ 0}` is at most `√(χ²_ℓ)`:
`‖(2ℓ)⁻¹∑_{j∈rest} S_j‖ ≤ √(χ²_ℓ)`.  Indeed
`‖∑_{rest} S_j‖ ≤ √(card rest · ∑_{rest}‖S_j‖²)
≤ √((2ℓ)·(2ℓχ²_ℓ)) = 2ℓ√(χ²_ℓ)`, using Parseval
`parseval_signed221` for the last sum.  (This is the correct
Cauchy–Schwarz scaling; see the file header.) -/
theorem signed_norm_le_sqrt_chiSq221 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    (hℓ : 0 < ℓ) {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1)
    {rest : Finset ℕ} (hrest : rest ⊆ (Finset.range (2 * ℓ)).erase 0) :
    ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ rest, kummerCharSumZ220 z X ℓ a E j‖ ≤
      Real.sqrt (chiSq221 z X ℓ a E) := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have h2ℓR : (0 : ℝ) < 2 * (ℓ : ℝ) := by linarith
  have hcard : (rest.card : ℝ) ≤ 2 * (ℓ : ℝ) := by
    have h1 : rest.card ≤ 2 * ℓ := by
      calc rest.card ≤ ((Finset.range (2 * ℓ)).erase 0).card :=
            Finset.card_le_card hrest
        _ ≤ (Finset.range (2 * ℓ)).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ = 2 * ℓ := Finset.card_range _
    have h2 : ((rest.card : ℕ) : ℝ) ≤ (((2 * ℓ : ℕ)) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2
  have hsumle : (∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) ≤
      (2 * (ℓ : ℝ)) * chiSq221 z X ℓ a E := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hrest
      (f := fun j => ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2)
      (by intro j _ _; positivity)
    have hparse := parseval_signed221 hℓ hz
    unfold chiSq221
    rw [← hparse]
    exact hsub
  have hsqrtle : Real.sqrt ((rest.card : ℝ) *
        ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) ≤
      (2 * (ℓ : ℝ)) * Real.sqrt (chiSq221 z X ℓ a E) := by
    have hprod : (rest.card : ℝ) *
          ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 ≤
        (2 * (ℓ : ℝ)) * ((2 * (ℓ : ℝ)) * chiSq221 z X ℓ a E) :=
      mul_le_mul hcard hsumle
        (Finset.sum_nonneg fun j _ => sq_nonneg _) h2ℓR.le
    calc Real.sqrt ((rest.card : ℝ) *
          ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2)
        ≤ Real.sqrt ((2 * (ℓ : ℝ)) *
            ((2 * (ℓ : ℝ)) * chiSq221 z X ℓ a E)) :=
          Real.sqrt_le_sqrt hprod
      _ = (2 * (ℓ : ℝ)) * Real.sqrt (chiSq221 z X ℓ a E) := by
          have heq : (2 * (ℓ : ℝ)) * ((2 * (ℓ : ℝ)) * chiSq221 z X ℓ a E) =
              ((2 * (ℓ : ℝ)) ^ 2) * chiSq221 z X ℓ a E := by ring
          rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2ℓR.le]
  have hnormfactor : ‖(2 * ℓ : ℂ)⁻¹ *
        ∑ j ∈ rest, kummerCharSumZ220 z X ℓ a E j‖ =
      (2 * (ℓ : ℝ))⁻¹ *
        ‖∑ j ∈ rest, kummerCharSumZ220 z X ℓ a E j‖ := by
    rw [norm_mul, norm_inv]
    have hnorm2ℓ : ‖(2 * ℓ : ℂ)‖ = 2 * (ℓ : ℝ) := by
      rw [show (2 * ℓ : ℂ) = ((2 * ℓ : ℕ) : ℂ) by push_cast; ring]
      simp
    rw [hnorm2ℓ]
  calc ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ rest, kummerCharSumZ220 z X ℓ a E j‖
      = (2 * (ℓ : ℝ))⁻¹ *
          ‖∑ j ∈ rest, kummerCharSumZ220 z X ℓ a E j‖ := hnormfactor
    _ ≤ (2 * (ℓ : ℝ))⁻¹ *
          ((2 * (ℓ : ℝ)) * Real.sqrt (chiSq221 z X ℓ a E)) :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le_sqrt_card_mul221).trans hsqrtle)
          (inv_nonneg.mpr h2ℓR.le)
    _ = Real.sqrt (chiSq221 z X ℓ a E) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2ℓR.ne', one_mul]

/-- `powResidueVal169` values for `a = 4` on the `M4` AP finset are
`(2ℓ)`-th roots of unity (from `powResidueVal169_spec`). -/
theorem powResidueVal169_pow_four221 {ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    {X p : ℕ} (hp : p ∈ apFinset169 X ℓ (E4' ℓ k)) :
    (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha := four_intCast_ne_zero_of_not_mem_E4' hℓp k hpprime hpE
  exact (powResidueVal169_spec p ℓ (4 : ℤ) hℓp.pos hpprime hdvd ha).1

/-- `powResidueVal169` values for `a = k` on the `Mk` AP finset are
`(2ℓ)`-th roots of unity (from `powResidueVal169_spec`). -/
theorem powResidueVal169_pow_mk221 {ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) {X p : ℕ} (hp : p ∈ apFinset169 X ℓ (Ek' ℓ k)) :
    (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha := k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpprime hpE
  exact (powResidueVal169_spec p ℓ k hℓp.pos hpprime hdvd ha).1

/-- **Per-level signed deviation ≤ sum of square roots of `χ²`**
(Phase 221): for prime `ℓ ≥ 3` and `k ≠ 0`,
`kummerSignedDev220 X ℓ k ≤ √(χ²_ℓ^{(4)}) + √(χ²_ℓ^{(k)})`, where the
`χ²` are taken for `powResidueVal169` on the Phase 220 exception sets
`E4' ℓ k`, `Ek' ℓ k`.  The first term uses that the `a = 4` index set
`{j ≠ 0, ℓ}` is a subset of `{j ≠ 0}`. -/
theorem kummerSignedDev220_le_sqrt_chiSq_add221 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDev220 X ℓ k ≤
      Real.sqrt (chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) +
        Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) := by
  rw [← kummerSignedDevZ220_eq_canonical220 admissible220_powResidueVal169
    hℓp h3 hk X]
  unfold kummerSignedDevZ220
  exact add_le_add
    (signed_norm_le_sqrt_chiSq221 hℓp.pos
      (fun p hp => powResidueVal169_pow_four221 hℓp hp)
      (Finset.erase_subset _ _))
    (signed_norm_le_sqrt_chiSq221 hℓp.pos
      (fun p hp => powResidueVal169_pow_mk221 hℓp hk hp)
      (Finset.Subset.refl _))

/-! ## Cauchy–Schwarz in the level index and the exact arithmetic -/

/-- **Cauchy–Schwarz over levels (Phase 221):**
`∑_{ℓ∈s} √(f ℓ) ≤ √(card s · ∑_{ℓ∈s} f ℓ)` for nonnegative `f`. -/
theorem sum_sqrt_le_sqrt_card_mul221 {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ ℓ ∈ s, 0 ≤ f ℓ) :
    (∑ ℓ ∈ s, Real.sqrt (f ℓ)) ≤
      Real.sqrt ((s.card : ℝ) * ∑ ℓ ∈ s, f ℓ) := by
  have hcs : (∑ ℓ ∈ s, Real.sqrt (f ℓ)) ^ 2 ≤
      (s.card : ℝ) * ∑ ℓ ∈ s, f ℓ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
      (fun ℓ => Real.sqrt (f ℓ))
    have hsq : (∑ ℓ ∈ s, (Real.sqrt (f ℓ)) ^ 2) = ∑ ℓ ∈ s, f ℓ :=
      Finset.sum_congr rfl fun ℓ hℓ => Real.sq_sqrt (hf ℓ hℓ)
    simp only [one_mul, one_pow] at h
    rw [hsq] at h
    have hcard1 : (∑ _ℓ ∈ s, (1 : ℝ)) = (s.card : ℝ) := by simp
    rw [hcard1] at h
    exact h
  have hnn : 0 ≤ ∑ ℓ ∈ s, Real.sqrt (f ℓ) :=
    Finset.sum_nonneg fun ℓ _ => Real.sqrt_nonneg _
  calc (∑ ℓ ∈ s, Real.sqrt (f ℓ))
      = Real.sqrt ((∑ ℓ ∈ s, Real.sqrt (f ℓ)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((s.card : ℝ) * ∑ ℓ ∈ s, f ℓ) := Real.sqrt_le_sqrt hcs

/-- **Inverse-square-root sum (Phase 221; the `∑_{ℓ≤L} ℓ^{-1/2}` step
of the KUM_A sketch):** `∑_{n≤M} (√n)⁻¹ ≤ 2√M`.  Induction step:
`(√(M+1))⁻¹ ≤ 2(√(M+1) - √M)`, since
`1 = (√(M+1)-√M)(√(M+1)+√M) ≤ 2(√(M+1)-√M)·√(M+1)`. -/
theorem sum_sqrt_inv_range_le221 (M : ℕ) :
    (∑ n ∈ Finset.range (M + 1), (Real.sqrt (n : ℝ))⁻¹) ≤
      2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hcast : (((M + 1 : ℕ)) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    have hsqa : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have hsqb : (Real.sqrt ((M : ℝ) + 1)) ^ 2 = (M : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    have hale : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have hbpos : (0 : ℝ) < Real.sqrt ((M : ℝ) + 1) :=
      Real.sqrt_pos.mpr (by positivity)
    have hdiff : (Real.sqrt ((M : ℝ) + 1) - Real.sqrt (M : ℝ)) *
        (Real.sqrt ((M : ℝ) + 1) + Real.sqrt (M : ℝ)) = 1 := by
      have e : (Real.sqrt ((M : ℝ) + 1) - Real.sqrt (M : ℝ)) *
          (Real.sqrt ((M : ℝ) + 1) + Real.sqrt (M : ℝ)) =
          (Real.sqrt ((M : ℝ) + 1)) ^ 2 - (Real.sqrt (M : ℝ)) ^ 2 := by ring
      rw [e, hsqb, hsqa]
      ring
    have h1 : (1 : ℝ) ≤ 2 * (Real.sqrt ((M : ℝ) + 1) - Real.sqrt (M : ℝ)) *
        Real.sqrt ((M : ℝ) + 1) := by
      calc (1 : ℝ) = (Real.sqrt ((M : ℝ) + 1) - Real.sqrt (M : ℝ)) *
            (Real.sqrt ((M : ℝ) + 1) + Real.sqrt (M : ℝ)) := hdiff.symm
        _ ≤ (Real.sqrt ((M : ℝ) + 1) - Real.sqrt (M : ℝ)) *
            (2 * Real.sqrt ((M : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith [hale]) (sub_nonneg.mpr hale)
        _ = 2 * (Real.sqrt ((M : ℝ) + 1) - Real.sqrt (M : ℝ)) *
            Real.sqrt ((M : ℝ) + 1) := by ring
    have hkey : (Real.sqrt ((M : ℝ) + 1))⁻¹ ≤
        2 * (Real.sqrt ((M : ℝ) + 1) - Real.sqrt (M : ℝ)) :=
      (inv_le_iff_one_le_mul₀ hbpos).mpr h1
    rw [Finset.sum_range_succ, hcast]
    linarith [ih, hkey]

/-- **Inverse-square-root sum over the level range (Phase 221):**
`∑_{ℓ∈levelRange169 X} (√ℓ)⁻¹ ≤ 2√(√X·logX)`, by
`sum_sqrt_inv_range_le221` at `M = ⌊√X·logX⌋₊` and monotonicity. -/
theorem sum_sqrt_inv_levelRange_le221 (X : ℕ) :
    (∑ ℓ ∈ levelRange169 X, (Real.sqrt (ℓ : ℝ))⁻¹) ≤
      2 * Real.sqrt (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
  have hlognn : 0 ≤ Real.log (X : ℝ) := by
    rcases X with _ | n
    · simp
    · apply Real.log_nonneg
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hYnn : 0 ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) hlognn
  have hsub : levelRange169 X ⊆
      Finset.range (⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ + 1) := by
    intro ℓ hℓ
    have hℓY : (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
      (mem_levelRange169.mp hℓ).2.2.2
    rw [Finset.mem_range]
    have hle : ℓ ≤ ⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ :=
      (Nat.le_floor_iff hYnn).mpr hℓY
    omega
  calc (∑ ℓ ∈ levelRange169 X, (Real.sqrt (ℓ : ℝ))⁻¹)
      ≤ ∑ n ∈ Finset.range (⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ + 1),
          (Real.sqrt (n : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ ≤ 2 * Real.sqrt ((⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ) :=
        sum_sqrt_inv_range_le221 _
    _ ≤ 2 * Real.sqrt (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (Nat.floor_le hYnn)) (by norm_num)

/-- **Dyadic `χ²` hypothesis (Phase 221; open, named):** the
`χ²` statistics of `powResidueVal169`, summed over the Phase 220 level
range `levelRange169 X` (prime `3 ≤ ℓ ≤ √X·log X`), for both `a = 4`
(on `E4' ℓ k`) and `a = k` (on `Ek' ℓ k`), are each
`≤ C·X·√X/(log X)^6 = C·X^{3/2}/(log X)^6`.  This is the summed bound
of KUM_A Idea 3 item (ii); it is the scaling that closes the argument
under Cauchy–Schwarz in `j` and in `ℓ` (see the file header for why
the uniform per-level version does not). -/
def DyadicChiSqHyp221 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ∧
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Exact dyadic arithmetic (Phase 221):** if the level count is at
most `2√X·log X` (Phase 169's `card_levelRange169_le`) and each summed
`χ²` is at most `C·X√X/(log X)^6`, with `log X ≥ 1`, then
`√(card·sum₄) + √(card·sumₖ) ≤ (2√(2C))·X/(log X)²`.

Computation, per summand:
`card·sum ≤ (2√X·logX)·(CX√X/(logX)^6) = 2C·X²/(logX)^5
≤ 2C·X²/(logX)^4`, whose square root is `√(2C)·X/(logX)²`;
the last step uses `√X·√X = X` and `(log X)^5 ≥ (log X)^4` for
`log X ≥ 1`. -/
theorem dyadic_arith221 {X C cardR sum4 sumk : ℝ}
    (hX : 0 ≤ X) (hC : 0 ≤ C) (hlog1 : 1 ≤ Real.log X)
    (hcard : cardR ≤ 2 * (Real.sqrt X * Real.log X)) (_hcardnn : 0 ≤ cardR)
    (hsum4nn : 0 ≤ sum4) (hsumknn : 0 ≤ sumk)
    (hsum4 : sum4 ≤ C * X * Real.sqrt X / (Real.log X) ^ 6)
    (hsumk : sumk ≤ C * X * Real.sqrt X / (Real.log X) ^ 6) :
    Real.sqrt (cardR * sum4) + Real.sqrt (cardR * sumk) ≤
      (2 * Real.sqrt (2 * C)) * X / (Real.log X) ^ 2 := by
  have hLpos : (0 : ℝ) < Real.log X := by linarith
  have hLne : Real.log X ≠ 0 := ne_of_gt hLpos
  have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX
  have hterm : ∀ {s : ℝ}, 0 ≤ s → s ≤ C * X * Real.sqrt X / (Real.log X) ^ 6 →
      Real.sqrt (cardR * s) ≤ Real.sqrt (2 * C) * X / (Real.log X) ^ 2 := by
    intro s hsnn hsle
    have hboundnn : (0 : ℝ) ≤ 2 * (Real.sqrt X * Real.log X) :=
      by positivity
    have hprod : cardR * s ≤
        (2 * (Real.sqrt X * Real.log X)) *
          (C * X * Real.sqrt X / (Real.log X) ^ 6) :=
      mul_le_mul hcard hsle hsnn hboundnn
    have heq1 : (2 * (Real.sqrt X * Real.log X)) *
          (C * X * Real.sqrt X / (Real.log X) ^ 6) =
        2 * C * X ^ 2 / (Real.log X) ^ 5 := by
      calc (2 * (Real.sqrt X * Real.log X)) *
            (C * X * Real.sqrt X / (Real.log X) ^ 6)
          = 2 * C * X * (Real.sqrt X * Real.sqrt X) * Real.log X /
              (Real.log X) ^ 6 := by ring
        _ = 2 * C * X * X * Real.log X / (Real.log X) ^ 6 := by rw [hsX]
        _ = 2 * C * X ^ 2 / (Real.log X) ^ 5 := by
            field_simp
    have hle2 : 2 * C * X ^ 2 / (Real.log X) ^ 5 ≤
        2 * C * X ^ 2 / (Real.log X) ^ 4 := by
      have hnum : (0 : ℝ) ≤ 2 * C * X ^ 2 := by positivity
      have hpow : (Real.log X) ^ 4 ≤ (Real.log X) ^ 5 :=
        pow_le_pow_right₀ hlog1 (by norm_num)
      exact div_le_div_of_nonneg_left hnum (by positivity) hpow
    have hsqrt_eq : Real.sqrt (2 * C * X ^ 2 / (Real.log X) ^ 4) =
        Real.sqrt (2 * C) * X / (Real.log X) ^ 2 := by
      have hlog4 : (Real.log X) ^ 4 = ((Real.log X) ^ 2) ^ 2 := by ring
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hX, hlog4, Real.sqrt_sq (by positivity)]
    calc Real.sqrt (cardR * s)
        ≤ Real.sqrt ((2 * (Real.sqrt X * Real.log X)) *
            (C * X * Real.sqrt X / (Real.log X) ^ 6)) :=
          Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (2 * C * X ^ 2 / (Real.log X) ^ 5) := by rw [heq1]
      _ ≤ Real.sqrt (2 * C * X ^ 2 / (Real.log X) ^ 4) :=
          Real.sqrt_le_sqrt hle2
      _ = Real.sqrt (2 * C) * X / (Real.log X) ^ 2 := hsqrt_eq
  have h1 := hterm hsum4nn hsum4
  have h2 := hterm hsumknn hsumk
  have hsum : Real.sqrt (cardR * sum4) + Real.sqrt (cardR * sumk) ≤
      2 * (Real.sqrt (2 * C) * X / (Real.log X) ^ 2) := by linarith [h1, h2]
  refine hsum.trans_eq ?_
  ring

/-- `1 ≤ log X` for `X ≥ 16` (used in `dyadic_arith221`). -/
theorem one_le_log_of_ge_sixteen221 {X : ℕ} (hX : 16 ≤ X) :
    1 ≤ Real.log (X : ℝ) := by
  have h16 : (1 : ℝ) ≤ Real.log 16 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith [h]
  refine h16.trans ?_
  apply Real.log_le_log (by norm_num)
  exact_mod_cast hX

/-- **Dyadic assembly (Phase 221):** `DyadicChiSqHyp221 k` (for
`k ≠ 0`) implies the canonical signed remainder
`KummerSignedRemainder220 k` of Phase 220, with constant
`2√(2C)` and threshold `max X₀ 16`.  Per level this is
`kummerSignedDev220_le_sqrt_chiSq_add221` (Cauchy–Schwarz in `j`,
via Parseval); the level sum is Cauchy–Schwarz in `ℓ`
(`sum_sqrt_le_sqrt_card_mul221`) plus `dyadic_arith221`
(`card_levelRange169_le`: `#levels ≤ 2√X·logX`). -/
theorem KummerSignedRemainder220_of_dyadicChiSq221 {k : ℤ} (hk : k ≠ 0)
    (h : DyadicChiSqHyp221 k) : KummerSignedRemainder220 k := by
  obtain ⟨C, hC, X₀, hCbound⟩ := h
  have hCpos : (0 : ℝ) < 2 * Real.sqrt (2 * C) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨2 * Real.sqrt (2 * C), hCpos, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  obtain ⟨hsum4, hsumk⟩ := hCbound X hX₀
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
    card_levelRange169_le X hX16
  calc (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X,
          (Real.sqrt (chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) +
            Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact kummerSignedDev220_le_sqrt_chiSq_add221 hℓp h3 hk X
    _ = (∑ ℓ ∈ levelRange169 X,
          Real.sqrt (chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k))) +
        (∑ ℓ ∈ levelRange169 X,
          Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))) :=
        Finset.sum_add_distrib
    _ ≤ Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) +
        Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) :=
        add_le_add
          (sum_sqrt_le_sqrt_card_mul221 fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
          (sum_sqrt_le_sqrt_card_mul221 fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
    _ ≤ (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        dyadic_arith221 (Nat.cast_nonneg _) hC.le hlog1 hcard
          (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
          (Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
          hsum4 hsumk

end ProofGen.Erdos479
