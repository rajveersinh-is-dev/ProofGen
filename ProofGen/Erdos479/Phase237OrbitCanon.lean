module

public import ProofGen.Erdos479.Phase237OrbitRefutePow
public import ProofGen.Erdos479.Phase237OrbitWithin
public import ProofGen.Erdos479.Phase237RefuteFourPow

/-!
# Erdős Problem 479: the canonical orbit statistic and its refutation at `k = 4^a`

## Context

`Phase237OrbitWithin` defines the orbit-only aggregate

`orbitWeighted237 z X ℓ a E = ∑_d (1/φ(d))·(O_d(z) − φ(d)·N/(2ℓ))²`

and names the open hypothesis `OrbitKLogFive237 k` (the aggregate summed over the
levels is `O(X√X/(log X)^5)`).  In `Phase237OrbitRefutePow` it is shown that
`OrbitKLogFive237 (4^a)` is refutable from the *missing square clause*
`∀ p ∈ AP, (powResidueVal169 p 3 (4^a))^3 = 1`, and that this clause is **not**
derivable from the Phase 169 spec: `powResidueVal169` is a `Classical.choose`
whose predicate leaves `z^ℓ` undetermined (countermodel at `p = 7, ℓ = 3, a = 16`).

The *canonical* Phase 220 value `powResidueValC220` chooses the witness with
`z^ℓ = (a/p)` (the quadratic character), so for it the square clause is a
theorem (`powResidueValC220_pow_ell_eq_one_of_isSquare237`).

## What this file proves

* `OrbitKLogFiveCanon237`: the orbit statistic with `powResidueValC220`, the
  canonical analogue of `OrbitKLogFive237`.
* `orbitSquareClauseCanon237`: the square clause holds for the canonical value
  at every `a` (no hypothesis), and
  `not_orbitKLogFiveCanon237_four_pow237`: **unconditionally**
  `¬ OrbitKLogFiveCanon237 (4^a)` for every `a ≥ 1`.  (For the original
  statistic the same refutation is available only when `3 ∣ a`, or from the
  unproved clause; `Phase237RefutePow`.)
* The exact relation between the two values and statistics:
  - `powResidueVal169_eq_one_iff_powResidueValC220_eq_one237`: both are `1` at
    exactly the same primes (both satisfy `z = 1 ↔ a^((p−1)/(2ℓ)) = 1`);
  - `powResidueVal169_pow_ell_eq_or_neg_powResidueValC220_pow_ell237`:
    `z₁^ℓ = z₂^ℓ` or `z₁^ℓ = −z₂^ℓ` (both `ℓ`-th powers are `±1`);
  - `orbitCount235_eq_card_filter_orderOf237`: the orbit count `O_d` is exactly
    `#{p : orderOf (z p) = d}` (the statistics depend only on the order
    multiset of the values);
  - `orbitWeighted237_congr237`: pointwise agreement of the values gives
    literally equal statistics;
  - `orbitWeighted237_eq_of_forall_orderOf_eq237`: equal order multisets give
    equal statistics;
  - `orderOf_eq_iff_pow_three237`: at `ℓ = 3` and `k = 4^a` the order of the
    canonical value equals the order of the Phase 169 value iff the latter is a
    cube root of `1`; `orderOf_ne_iff_pow_three_eq_neg_one237` restates the
    discrepancy set as `{p : (powResidueVal169 p 3 (4^a))^3 = −1}` (the Phase 169
    value is then a primitive 6th root, the "other witness" with
    `z^3 = −(4/p)`);
  - `orbitWeighted237_eq_of_forall_pow_three237`: consequently at `ℓ = 3` and
    `k = 4^a` the two orbit statistics are equal whenever the Phase 169 value is
    a cube root of `1` everywhere, and `orbitWeighted237_three_eq_of_three_dvd237`
    covers unconditionally the case `3 ∣ a`.

Erdős 479 is **OPEN**: nothing here claims infinitude, and no open named
hypothesis is discharged.  The only hypothesis refuted is the named orbit
statistic at the special values `k = 4^a`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The canonical orbit statistic -/

/-- **Orbit-only `a = k` aggregate at the `(log X)^5` scale with the canonical
Phase 220 Kummer value (Phase 237):** verbatim `OrbitKLogFive237` with
`powResidueVal169` replaced by `powResidueValC220` (the witness whose `ℓ`-th
power is the quadratic character `(a/p)`). -/
def OrbitKLogFiveCanon237 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, orbitWeighted237 powResidueValC220 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-! ## 2. The square clause is unconditional for the canonical value -/

/-- The square clause at `ℓ = 3`, `k = 4^a` for the canonical value: every
`powResidueValC220 p 3 (4^a)` on the AP finset is a cube root of `1`.  This is
`OrbitSquareClause237` with `powResidueVal169` replaced by `powResidueValC220`;
it holds for every `a`, with no `3 ∣ a` needed, because `4^a = (2^a)^2` is a
square and the canonical value satisfies `z^ℓ = (a/p)`. -/
def OrbitSquareClauseCanon237 (a : ℕ) : Prop :=
  ∀ {X : ℕ} {p : ℕ}, p ∈ apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a)) →
    (powResidueValC220 p 3 ((4 : ℤ) ^ a)) ^ 3 = 1

/-- **The square clause holds for the canonical value at every `a`:** `4^a` is
a square mod `p` (`4^a = ((2^a))^2`) and `(powResidueValC220 p 3 (4^a))^3 =
(4^a/p) = 1` (`pow_l_eq_one_iff220`). -/
theorem orbitSquareClauseCanon237 (a : ℕ) : OrbitSquareClauseCanon237 a := by
  intro X p hp
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha_ne : (((4 : ℤ) ^ a : ℤ) : ZMod p) ≠ 0 :=
    k_intCast_ne_zero_of_not_mem_Ek' (by norm_num : Nat.Prime 3)
      (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0)) hpprime hpE
  have hsq : IsSquare (((4 : ℤ) ^ a : ℤ) : ZMod p) :=
    ⟨(2 : ZMod p) ^ a, by
      push_cast
      rw [← pow_two, ← pow_mul, mul_comm a 2, pow_mul]
      norm_num⟩
  exact powResidueValC220_pow_ell_eq_one_of_isSquare237 (by norm_num) hpprime hdvd ha_ne hsq

/-! ## 3. The orbit floor and the unconditional refutation -/

/-- Conditional form of `residueCount221_eq_zero_of_order237B` for an arbitrary
Kummer value `z`: if every value at `k = 4^a`, `ℓ = 3` is a cube root of `1`,
then residues of order `2` or `6` in `μ_6` are never Kummer values. -/
theorem residueCount221_eq_zero_of_order_of_pow_three237 {z : ℕ → ℕ → ℤ → ℂ} {a : ℕ}
    (h3 : ∀ {X : ℕ} {p : ℕ}, p ∈ apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a)) →
      (z p 3 ((4 : ℤ) ^ a)) ^ 3 = 1)
    {X : ℕ} {v : ℂ} (hord : orderOf v = 2 ∨ orderOf v = 6) :
    residueCount221 z X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) v = 0 := by
  unfold residueCount221
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hEq
  have h3p := h3 hp
  rw [hEq] at h3p
  have hdvd := orderOf_dvd_of_pow_eq_one h3p
  rcases hord with h | h <;> rw [h] at hdvd <;> norm_num at hdvd

/-- **The `ℓ = 3` orbit floor at `k = 4^a`** for a Kummer value `z` whose values
are all cube roots of `1`: the order-`2` and order-`6` classes of `μ_6` are
empty, so their two summands of the orbit aggregate total `N²/12`. -/
theorem sq_div_twelve_le_orbitWeighted_of_pow_three237 {z : ℕ → ℕ → ℤ → ℂ} {a : ℕ}
    (h3 : ∀ {X : ℕ} {p : ℕ}, p ∈ apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a)) →
      (z p 3 ((4 : ℤ) ^ a)) ^ 3 = 1)
    (X : ℕ) :
    ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 / 12 ≤
      orbitWeighted237 z X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) := by
  have hO2 : orbitCount235 z X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) 2 = 0 := by
    unfold orbitCount235
    refine Finset.sum_eq_zero (fun v hv => ?_)
    exact residueCount221_eq_zero_of_order_of_pow_three237 h3
      (Or.inl (Finset.mem_filter.mp hv).2)
  have hO6 : orbitCount235 z X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) 6 = 0 := by
    unfold orbitCount235
    refine Finset.sum_eq_zero (fun v hv => ?_)
    exact residueCount221_eq_zero_of_order_of_pow_three237 h3
      (Or.inr (Finset.mem_filter.mp hv).2)
  have hsub : ({2, 6} : Finset ℕ) ⊆ (2 * 3).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨by norm_num, by norm_num⟩
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg
    (s := ({2, 6} : Finset ℕ)) (t := (2 * 3).divisors)
    (f := fun d => (1 / (Nat.totient d : ℝ)) *
        (orbitCount235 z X 3 ((4 : ℤ) ^ a)
            (Ek' 3 ((4 : ℤ) ^ a)) d -
          (Nat.totient d : ℝ) *
            ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) /
            (2 * (3 : ℝ))) ^ 2)
    hsub (fun d _ _ => mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
  have hpair : (∑ d ∈ ({2, 6} : Finset ℕ),
      (1 / (Nat.totient d : ℝ)) *
        (orbitCount235 z X 3 ((4 : ℤ) ^ a)
            (Ek' 3 ((4 : ℤ) ^ a)) d -
          (Nat.totient d : ℝ) *
            ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) /
            (2 * (3 : ℝ))) ^ 2) =
      ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 / 12 := by
    rw [Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 6), hO2, hO6]
    have h2 : Nat.totient 2 = 1 := by decide
    have h6 : Nat.totient 6 = 2 := by decide
    rw [h2, h6]
    ring_nf
  change ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 / 12 ≤
    ∑ d ∈ (2 * 3).divisors,
      (1 / (Nat.totient d : ℝ)) *
        (orbitCount235 z X 3 ((4 : ℤ) ^ a)
            (Ek' 3 ((4 : ℤ) ^ a)) d -
          (Nat.totient d : ℝ) *
            ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) /
            (2 * (3 : ℝ))) ^ 2
  rw [← hpair]
  exact hmono

/-- The orbit floor at `k = 4^a` for the canonical value, unconditionally
(`orbitSquareClauseCanon237`). -/
theorem sq_div_twelve_le_orbitWeightedCanon_four_pow237 (a X : ℕ) :
    ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 / 12 ≤
      orbitWeighted237 powResidueValC220 X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) :=
  sq_div_twelve_le_orbitWeighted_of_pow_three237
    (z := powResidueValC220) (orbitSquareClauseCanon237 a) X

/-- **`OrbitKLogFiveCanon237 (4^a)` is false for every `a ≥ 1`,
unconditionally**: at `ℓ = 3` the canonical orbit aggregate is
`≥ N²/12 ≥ ((49/100)²/12)·X²/(logX)²`, which dominates `C·X√X/(logX)^5` since
`√X·(logX)^3 → ∞`.  This is `not_orbitKLogFive237_four_pow237_of_pow_three`
with the square clause discharged by `orbitSquareClauseCanon237`. -/
theorem not_orbitKLogFiveCanon237_four_pow237 (a : ℕ) (ha : 1 ≤ a) :
    ¬ OrbitKLogFiveCanon237 ((4 : ℤ) ^ a) := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨Xa, hA⟩ := apFinset169_three_Ek_four_pow_card_lower237 ha
  set c₀ : ℝ := (49 / 100) ^ 2 / 12 with hc₀def
  have hc₀pos : (0 : ℝ) < c₀ := by rw [hc₀def]; norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / c₀) ^ 2)
  set X : ℕ := max (max (max Xa X₀) 36) N with hXdef
  have hXa : Xa ≤ X := by
    apply le_trans (le_max_left Xa X₀)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hXX₀ : X₀ ≤ X := by
    apply le_trans (le_max_right Xa X₀)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hX36 : 36 ≤ X := by
    apply le_trans (le_max_right (max Xa X₀) 36)
    exact le_max_left _ _
  have hXN : N ≤ X := le_max_right _ _
  have hX16 : 16 ≤ X := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hSpos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXposR
  have hmem3 : 3 ∈ levelRange169 X := three_mem_levelRange237B hX36
  have hN3 : (49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) := hA X hXa
  have hfloor3 : ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 / 12 ≤
      orbitWeighted237 powResidueValC220 X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) :=
    sq_div_twelve_le_orbitWeightedCanon_four_pow237 a X
  have hsumge : orbitWeighted237 powResidueValC220 X 3 ((4 : ℤ) ^ a)
        (Ek' 3 ((4 : ℤ) ^ a)) ≤
      ∑ ℓ ∈ levelRange169 X,
        orbitWeighted237 powResidueValC220 X ℓ ((4 : ℤ) ^ a) (Ek' ℓ ((4 : ℤ) ^ a)) :=
    Finset.single_le_sum
      (f := fun ℓ => orbitWeighted237 powResidueValC220 X ℓ ((4 : ℤ) ^ a)
        (Ek' ℓ ((4 : ℤ) ^ a)))
      (fun ℓ _ => orbitWeighted237_nonneg _ _ _ _ _) hmem3
  have hsq : ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      ((apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))).card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) hXnn) hLpos.le) hN3 2
  have hbound := hb X hXX₀
  have hI : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    have h1 : ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 / 12 ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
      linarith [hsq, hfloor3, hsumge, hbound]
    have heq : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 =
        ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 / 12 := by
      rw [hc₀def]
      field_simp
    rwa [heq]
  have hI2 : c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hI (pow_nonneg hLpos.le 5)
    have e1 : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 5 =
        c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
      field_simp
    have e2 : (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) *
        (Real.log (X : ℝ)) ^ 5 = C * (X : ℝ) * Real.sqrt (X : ℝ) := by
      field_simp
    rwa [e1, e2] at hmul
  have hSX : c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ C := by
    have hSS : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt hXnn
    have h3 : (c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) *
          ((X : ℝ) * Real.sqrt (X : ℝ)) ≤
        C * ((X : ℝ) * Real.sqrt (X : ℝ)) := by
      calc (c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) *
              ((X : ℝ) * Real.sqrt (X : ℝ))
          = c₀ * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * (X : ℝ) *
              (Real.log (X : ℝ)) ^ 3 := by ring
        _ = c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by rw [hSS]; ring
        _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) := hI2
        _ = C * ((X : ℝ) * Real.sqrt (X : ℝ)) := by ring
    exact le_of_mul_le_mul_right h3 (mul_pos hXposR hSpos)
  have hNX : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXN
  have hSgt : C / c₀ < Real.sqrt (X : ℝ) := by
    rw [Real.lt_sqrt (div_nonneg hC.le hc₀pos.le)]
    linarith [hN, hNX]
  have hL3 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog1 3
    simpa using h
  have hgt : C < c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have h1 : C < c₀ * Real.sqrt (X : ℝ) := by
      have heq : c₀ * (C / c₀) = C := mul_div_cancel₀ C hc₀pos.ne'
      calc C = c₀ * (C / c₀) := heq.symm
        _ < c₀ * Real.sqrt (X : ℝ) := mul_lt_mul_of_pos_left hSgt hc₀pos
    have h2 : c₀ * Real.sqrt (X : ℝ) * 1 ≤
        c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hL3 (mul_nonneg hc₀pos.le (Real.sqrt_nonneg _))
    linarith [h1, h2]
  linarith [hSX, hgt]

/-! ## 4. Exact relation between the canonical and original values -/

/-- **The two chosen values are `1` at exactly the same primes:** both satisfy
the same Phase 169 clause `z = 1 ↔ a^((p-1)/(2ℓ)) = 1`.  (They may differ at
other primes: the Phase 169 predicate admits several witnesses,
`Phase237RefutePow`.) -/
theorem powResidueVal169_eq_one_iff_powResidueValC220_eq_one237 {p ℓ : ℕ} (hℓ : 0 < ℓ)
    (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueVal169 p ℓ a = 1 ↔ powResidueValC220 p ℓ a = 1 := by
  rw [(powResidueVal169_spec p ℓ a hℓ hp hdvd ha).2.1,
    (powResidueValC220_spec p ℓ a hℓ hp hdvd ha).2.1]

/-- **The two values have `ℓ`-th powers equal up to sign:** `z₁^ℓ = z₂^ℓ` or
`z₁^ℓ = −z₂^ℓ`, because both are `±1` (`powResidueVal169_pow_l_sq220` and
`z₂^(2ℓ) = 1`).  The canonical value is the one with `z₂^ℓ = (a/p)`; the
Phase 169 value is the "other witness" exactly when `z₁^ℓ = −z₂^ℓ`. -/
theorem powResidueVal169_pow_ell_eq_or_neg_powResidueValC220_pow_ell237 {p ℓ : ℕ}
    (hℓ : 0 < ℓ) (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    (powResidueVal169 p ℓ a) ^ ℓ = (powResidueValC220 p ℓ a) ^ ℓ ∨
      (powResidueVal169 p ℓ a) ^ ℓ = - (powResidueValC220 p ℓ a) ^ ℓ := by
  have h1 : ((powResidueVal169 p ℓ a) ^ ℓ) ^ 2 = 1 :=
    powResidueVal169_pow_l_sq220 hℓ hp hdvd ha
  have h2 : ((powResidueValC220 p ℓ a) ^ ℓ) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm ℓ 2]
    exact (powResidueValC220_spec p ℓ a hℓ hp hdvd ha).1
  rcases sq_eq_one_iff.mp h1 with h1' | h1' <;>
    rcases sq_eq_one_iff.mp h2 with h2' | h2' <;> simp [h1', h2']

/-- **An orbit count is an order-fibre count:** `O_d = #{p ∈ AP : orderOf (z p) = d}`
for every Kummer value `z` whose values are `2ℓ`-th roots of unity.  Hence the
orbit statistics depend only on the order multiset of the values. -/
theorem orbitCount235_eq_card_filter_orderOf237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (d : ℕ) :
    orbitCount235 z X ℓ a E d =
      (((apFinset169 X ℓ E).filter (fun p => orderOf (z p ℓ a) = d)).card : ℝ) := by
  have hm : 2 * ℓ ≠ 0 := by omega
  unfold orbitCount235
  calc ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
        residueCount221 z X ℓ a E v
      = ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
          ∑ p ∈ apFinset169 X ℓ E, (if z p ℓ a = v then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        unfold residueCount221
        exact Finset.natCast_card_filter _ _
    _ = ∑ p ∈ apFinset169 X ℓ E,
          ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
            (if z p ℓ a = v then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ p ∈ apFinset169 X ℓ E,
          (if z p ℓ a ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d)
            then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_ite_eq _ _ _
    _ = ∑ p ∈ apFinset169 X ℓ E, (if orderOf (z p ℓ a) = d then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hmem : z p ℓ a ∈ rootsOfUnityFinset221 (2 * ℓ) :=
          mem_rootsOfUnityFinset221 hm (hz p hp)
        have hiff : z p ℓ a ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter
              (fun v => orderOf v = d) ↔ orderOf (z p ℓ a) = d := by
          simp only [Finset.mem_filter, hmem, true_and]
        simp only [hiff]
    _ = (((apFinset169 X ℓ E).filter (fun p => orderOf (z p ℓ a) = d)).card : ℝ) :=
        Finset.sum_boole _ _

/-- **Pointwise value agreement gives equal class counts**, hence equal orbit
counts and equal orbit statistics (for any `ℓ`, `a`, `E`, with no root-of-unity
hypothesis needed). -/
theorem residueCount221_congr237 {z1 z2 : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (h : ∀ p ∈ apFinset169 X ℓ E, z1 p ℓ a = z2 p ℓ a) (v : ℂ) :
    residueCount221 z1 X ℓ a E v = residueCount221 z2 X ℓ a E v := by
  have hf : (apFinset169 X ℓ E).filter (fun p => z1 p ℓ a = v) =
      (apFinset169 X ℓ E).filter (fun p => z2 p ℓ a = v) := by
    apply Finset.filter_congr
    intro p hp
    rw [h p hp]
  unfold residueCount221
  rw [hf]

theorem orbitCount235_congr237 {z1 z2 : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (h : ∀ p ∈ apFinset169 X ℓ E, z1 p ℓ a = z2 p ℓ a) (d : ℕ) :
    orbitCount235 z1 X ℓ a E d = orbitCount235 z2 X ℓ a E d := by
  unfold orbitCount235
  exact Finset.sum_congr rfl (fun v _ => residueCount221_congr237 h v)

theorem orbitWeighted237_congr237 {z1 z2 : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (h : ∀ p ∈ apFinset169 X ℓ E, z1 p ℓ a = z2 p ℓ a) :
    orbitWeighted237 z1 X ℓ a E = orbitWeighted237 z2 X ℓ a E := by
  unfold orbitWeighted237
  apply Finset.sum_congr rfl
  intro d _
  rw [orbitCount235_congr237 h d]

/-- **Equal order multisets give equal orbit statistics**
(`orbitCount235_eq_card_filter_orderOf237` at both values). -/
theorem orbitWeighted237_eq_of_forall_orderOf_eq237 {z1 z2 : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz1 : ∀ p ∈ apFinset169 X ℓ E, (z1 p ℓ a) ^ (2 * ℓ) = 1)
    (hz2 : ∀ p ∈ apFinset169 X ℓ E, (z2 p ℓ a) ^ (2 * ℓ) = 1)
    (h : ∀ p ∈ apFinset169 X ℓ E, orderOf (z1 p ℓ a) = orderOf (z2 p ℓ a)) :
    orbitWeighted237 z1 X ℓ a E = orbitWeighted237 z2 X ℓ a E := by
  unfold orbitWeighted237
  apply Finset.sum_congr rfl
  intro d _
  have hO : orbitCount235 z1 X ℓ a E d = orbitCount235 z2 X ℓ a E d := by
    rw [orbitCount235_eq_card_filter_orderOf237 hℓ hz1 d,
      orbitCount235_eq_card_filter_orderOf237 hℓ hz2 d]
    have hf : (apFinset169 X ℓ E).filter (fun p => orderOf (z1 p ℓ a) = d) =
        (apFinset169 X ℓ E).filter (fun p => orderOf (z2 p ℓ a) = d) := by
      apply Finset.filter_congr
      intro p hp
      rw [h p hp]
    rw [hf]
  rw [hO]

/-- **At `ℓ = 3`, `k = 4^a`, the orders agree iff the Phase 169 value is a cube
root of `1`:** the canonical value always has order dividing `3`
(`orbitSquareClauseCanon237`), the Phase 169 value has order dividing `6`, and
both are `1` at the same primes. -/
theorem orderOf_eq_iff_pow_three237 {a X p : ℕ}
    (hp : p ∈ apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))) :
    orderOf (powResidueVal169 p 3 ((4 : ℤ) ^ a)) =
        orderOf (powResidueValC220 p 3 ((4 : ℤ) ^ a)) ↔
      (powResidueVal169 p 3 ((4 : ℤ) ^ a)) ^ 3 = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha_ne : (((4 : ℤ) ^ a : ℤ) : ZMod p) ≠ 0 :=
    k_intCast_ne_zero_of_not_mem_Ek' (by norm_num : Nat.Prime 3)
      (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0)) hpprime hpE
  have hsq : IsSquare (((4 : ℤ) ^ a : ℤ) : ZMod p) :=
    ⟨(2 : ZMod p) ^ a, by
      push_cast
      rw [← pow_two, ← pow_mul, mul_comm a 2, pow_mul]
      norm_num⟩
  have h2 : orderOf (powResidueValC220 p 3 ((4 : ℤ) ^ a)) ∣ 3 :=
    orderOf_dvd_of_pow_eq_one
      (powResidueValC220_pow_ell_eq_one_of_isSquare237 (by norm_num) hpprime hdvd ha_ne hsq)
  have hone : powResidueVal169 p 3 ((4 : ℤ) ^ a) = 1 ↔
      powResidueValC220 p 3 ((4 : ℤ) ^ a) = 1 :=
    powResidueVal169_eq_one_iff_powResidueValC220_eq_one237 (by norm_num) hpprime hdvd ha_ne
  constructor
  · intro heq
    rw [← heq] at h2
    exact orderOf_dvd_iff_pow_eq_one.mp h2
  · intro h3
    have hd3 : orderOf (powResidueVal169 p 3 ((4 : ℤ) ^ a)) ∣ 3 :=
      orderOf_dvd_iff_pow_eq_one.mpr h3
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd3 with h | h
    · have hz1 : powResidueVal169 p 3 ((4 : ℤ) ^ a) = 1 := by
        rw [← orderOf_eq_one_iff]
        exact h
      have hz2 : powResidueValC220 p 3 ((4 : ℤ) ^ a) = 1 := hone.mp hz1
      rw [h, orderOf_eq_one_iff.mpr hz2]
    · have hz1 : powResidueVal169 p 3 ((4 : ℤ) ^ a) ≠ 1 := by
        intro hz
        rw [hz, orderOf_one] at h
        omega
      have hz2 : powResidueValC220 p 3 ((4 : ℤ) ^ a) ≠ 1 := fun hz => hz1 (hone.mpr hz)
      have h2' : orderOf (powResidueValC220 p 3 ((4 : ℤ) ^ a)) = 3 := by
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h2 with h' | h'
        · exact absurd (orderOf_eq_one_iff.mp h') hz2
        · exact h'
      rw [h, h2']

/-- **The discrepancy set is exactly the set where the Phase 169 value is the
"other witness":** for `p` in the AP range, the orders differ iff
`(powResidueVal169 p 3 (4^a))^3 = −1`, i.e. iff it is a primitive 6th root
(with `z^3 = −(4/p)`, while the canonical value has `z^3 = (4/p)` and order in
`{1, 3}`). -/
theorem orderOf_ne_iff_pow_three_eq_neg_one237 {a X p : ℕ}
    (hp : p ∈ apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a))) :
    orderOf (powResidueVal169 p 3 ((4 : ℤ) ^ a)) ≠
        orderOf (powResidueValC220 p 3 ((4 : ℤ) ^ a)) ↔
      (powResidueVal169 p 3 ((4 : ℤ) ^ a)) ^ 3 = -1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha_ne : (((4 : ℤ) ^ a : ℤ) : ZMod p) ≠ 0 :=
    k_intCast_ne_zero_of_not_mem_Ek' (by norm_num : Nat.Prime 3)
      (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0)) hpprime hpE
  have h6 : ((powResidueVal169 p 3 ((4 : ℤ) ^ a)) ^ 3) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm 3 2]
    exact (powResidueVal169_spec p 3 ((4 : ℤ) ^ a) (by norm_num) hpprime hdvd ha_ne).1
  rw [ne_eq, orderOf_eq_iff_pow_three237 hp]
  rcases sq_eq_one_iff.mp h6 with h | h <;> rw [h] <;> norm_num

/-- **At `ℓ = 3`, `k = 4^a` the two orbit statistics agree whenever the
Phase 169 value is a cube root of `1` everywhere** (then both values have
orders in `{1, 3}` and the same order at each prime,
`orderOf_eq_iff_pow_three237`). -/
theorem orbitWeighted237_eq_of_forall_pow_three237 {a : ℕ} (X : ℕ)
    (h3 : ∀ p ∈ apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a)),
      (powResidueVal169 p 3 ((4 : ℤ) ^ a)) ^ 3 = 1) :
    orbitWeighted237 powResidueVal169 X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) =
      orbitWeighted237 powResidueValC220 X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) := by
  apply orbitWeighted237_eq_of_forall_orderOf_eq237 (by norm_num : 0 < 3)
  · intro p hp
    obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
    have ha_ne : (((4 : ℤ) ^ a : ℤ) : ZMod p) ≠ 0 :=
      k_intCast_ne_zero_of_not_mem_Ek' (by norm_num : Nat.Prime 3)
        (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0)) hpprime hpE
    exact (powResidueVal169_spec p 3 ((4 : ℤ) ^ a) (by norm_num) hpprime hdvd ha_ne).1
  · intro p hp
    obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
    have ha_ne : (((4 : ℤ) ^ a : ℤ) : ZMod p) ≠ 0 :=
      k_intCast_ne_zero_of_not_mem_Ek' (by norm_num : Nat.Prime 3)
        (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0)) hpprime hpE
    exact (powResidueValC220_spec p 3 ((4 : ℤ) ^ a) (by norm_num) hpprime hdvd ha_ne).1
  · intro p hp
    exact (orderOf_eq_iff_pow_three237 hp).mpr (h3 p hp)

/-- **Unconditional equality of the two orbit statistics at `ℓ = 3` when
`3 ∣ a`:** `4^a` is then a cube, so the Phase 169 value is a cube root of `1`
everywhere (`orbitSquareClause237_of_three_dvd`). -/
theorem orbitWeighted237_three_eq_of_three_dvd237 {a : ℕ} (h3a : 3 ∣ a) (X : ℕ) :
    orbitWeighted237 powResidueVal169 X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) =
      orbitWeighted237 powResidueValC220 X 3 ((4 : ℤ) ^ a) (Ek' 3 ((4 : ℤ) ^ a)) :=
  orbitWeighted237_eq_of_forall_pow_three237 X fun _ hp =>
    orbitSquareClause237_of_three_dvd h3a hp

end ProofGen.Erdos479

