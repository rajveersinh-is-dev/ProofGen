module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Erdős Problem 479: Phase 238 — wild Kummer conductor exponent

## Target (L1 of the `S1` lemma list, `research/accelerators/LITERATURE_FINDINGS.md` Round 7A)

For a character `χ` of `ℤ_[p]ˣ` of finite order dividing `m`, the conductor
exponent `𝔣_𝔭(χ)` (in the Hasse–Arf *upper* numbering: the least `n` with `χ`
trivial on `U^n = 1 + p^n ℤ_[p]`) satisfies

`𝔣_𝔭(χ) ≤ 2·v_𝔭(m) + 1`,   `v_𝔭(m) = e_𝔭·v_p(m)`

(`conductor_exponent_le_two_mul_valuation238`).  For `ℚ_p`, `e_𝔭 = 1` and
`v_𝔭(m)` is `(m : ℤ_[p]).valuation` (`vp`).

## Proof

1. **Binomial remainder estimate** (`valuation_binomial_remainder`): after
   removing the constant and linear terms from `(b + t)^m`, every remaining
   term `C(m,k)·b^k·t^{m−k}` (`k ≤ m−2`) has valuation `≥ 2·v(t)`, since
   `C(m,k) ∈ ℤ` has nonnegative valuation and `m − k ≥ 2`.  This is the
   `6 → m` generalisation of the sextic Hensel induction of the DZF file
   (Round 7A memo: the only new work for general `m` is
   `Σ_{k≥2} C(m,k) b^{m−k} t^k`).
2. **Newton step** (`valuation_newtonStep`): with `t = (a − b^m)/(m·b^{m−1})`
   and `v(b) = 0`, one has `v(t) = v(b^m − a) − v(m)`, and if
   `v(b^m − a) > 2v(m)` then the valuation of `(b + t)^m − a` strictly
   increases (`v(f(1)) > 2v(f′(1))` criterion).
3. **`m`-th power criterion** (`exists_pow_eq_of_dvd_sub_one`): if
   `p^{2e+1} ∣ 1 − x` with `e = v_𝔭(m)`, then `‖1 − x‖ < ‖m‖²`, and
   Mathlib's `hensels_lemma` applied to `X^m − x` at `1` produces `z` with
   `z^m = x`.
4. **Bookkeeping** (`conductor_exponent_le_two_mul_valuation238`): `χ^m = 1`
   kills `m`-th powers, and `U^{2e+1}` consists of `m`-th powers.

## Hasse–Arf bookkeeping

`herbrand`, `herbrand_succ`, `herbrand_strictMono`, `herbrand_unbounded`: the
Herbrand change of variable between lower and upper numbering.
`artinConductorLower_eq_herbrand` and `hasseArf_upper_partition`: under
Hasse–Arf integrality of the break at the conductor index, the upper levels
`k < φ(i₀)` lie below the conductor index and the lower Artin conductor equals
the upper break `φ(i₀) = Σ_{i<i₀} g_i/g_0`.  The two missing local inputs are
recorded as named `Prop`s (never axioms): `HasseArfIntegralityAtBreaks`
(integral upper jumps for abelian extensions) and `UpperNumberingConductorMatch`
(the local-CFT identification `U^n = G^n`).  The reduction consuming them is
`artinConductorLower_le_two_mul_valuation238`.

The local `p`-adic estimates (binomial remainder, Newton step, `m`-th power
criterion) and the wild conductor bound are fully proved; the global gluing of
the conductor into a discriminant bound (L2–L4) is out of scope for this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset Polynomial

/-! ## 1. The binomial remainder estimate -/

/-- `m.choose (m − 1) = m` for `m ≥ 1`. -/
lemma choose_pred_right238 {m : ℕ} (hm : 1 ≤ m) : m.choose (m - 1) = m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp [Nat.choose_succ_self_right]

/-- The binomial remainder identity: after removing the constant and linear
terms of `(b + t)^m`, the remainder is `Σ_{k < m−1} C(m,k)·b^k·t^{m−k}`. -/
theorem pow_add_sub_linear {p : ℕ} [Fact p.Prime] (b t : ℚ_[p]) {m : ℕ} (hm : 1 ≤ m) :
    (b + t) ^ m - b ^ m - m * b ^ (m - 1) * t =
      ∑ k ∈ range (m - 1), b ^ k * t ^ (m - k) * (m.choose k : ℚ_[p]) := by
  have h := add_pow b t m
  rw [sum_range_succ] at h
  have hlast : b ^ m * t ^ (m - m) * (m.choose m : ℚ_[p]) = b ^ m := by
    rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self]
    norm_num
  rw [hlast] at h
  have hsplit : (∑ k ∈ range m, b ^ k * t ^ (m - k) * (m.choose k : ℚ_[p]))
      = (∑ k ∈ range (m - 1), b ^ k * t ^ (m - k) * (m.choose k : ℚ_[p]))
        + b ^ (m - 1) * t * m := by
    have h1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    rw [h1, sum_range_succ]
    congr 1
    rw [Nat.add_sub_cancel_left, pow_one, Nat.add_sub_cancel, Nat.choose_succ_self_right]
  rw [hsplit] at h
  linear_combination h

/-- The valuation of a binomial coefficient `C(m,k) : ℚ_[p]` is nonnegative. -/
lemma valuation_choose_natCast {p : ℕ} [Fact p.Prime] (m k : ℕ) :
    0 ≤ ((m.choose k : ℕ) : ℚ_[p]).valuation := by
  rw [Padic.valuation_natCast]
  exact Int.natCast_nonneg _

/-- The `p`-adic valuation of a finite sum: if every nonzero term has valuation
at least `g`, then the sum is either zero or has valuation at least `g`. -/
lemma le_valuation_finset_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι}
    {f : ι → ℚ_[p]} {g : ℤ} (h : ∀ i ∈ s, f i ≠ 0 → g ≤ (f i).valuation) :
    (∑ i ∈ s, f i) = 0 ∨ g ≤ (∑ i ∈ s, f i).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert a s ha ih =>
      rw [forall_mem_insert] at h
      rw [sum_insert ha]
      by_cases hfa : f a = 0
      · rw [hfa, zero_add]
        exact ih h.2
      · rcases ih h.2 with h0 | hge
        · rw [h0, add_zero]
          exact Or.inr (h.1 hfa)
        · by_cases hsum : f a + ∑ i ∈ s, f i = 0
          · exact Or.inl hsum
          · refine Or.inr ?_
            have hmin := Padic.le_valuation_add (p := p) hsum
            calc g = min g g := (min_self g).symm
              _ ≤ min (f a).valuation (∑ i ∈ s, f i).valuation := min_le_min (h.1 hfa) hge
              _ ≤ (f a + ∑ i ∈ s, f i).valuation := hmin

/-- **Binomial remainder estimate.** If `v(b) ≥ 0` and `v(t) ≥ 0`, then the
remainder of `(b + t)^m` after the constant and linear terms is either zero or
has valuation at least `2·v(t)`. -/
theorem valuation_binomial_remainder {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m)
    {b t : ℚ_[p]} (hb : 0 ≤ b.valuation) (ht : 0 ≤ t.valuation) :
    ((b + t) ^ m - b ^ m - m * b ^ (m - 1) * t = 0) ∨
      2 * t.valuation ≤ ((b + t) ^ m - b ^ m - m * b ^ (m - 1) * t).valuation := by
  rw [pow_add_sub_linear b t hm]
  refine le_valuation_finset_sum (g := 2 * t.valuation) ?_
  intro k hk hterm
  rw [mem_range] at hk
  have hC : 0 ≤ (m.choose k : ℚ_[p]).valuation := valuation_choose_natCast m k
  have hbk : b ^ k ≠ 0 := by
    intro h0
    apply hterm
    rw [h0, zero_mul, zero_mul]
  have htk : t ^ (m - k) ≠ 0 := by
    intro h0
    apply hterm
    rw [h0, mul_zero, zero_mul]
  have hCk : ((m.choose k : ℕ) : ℚ_[p]) ≠ 0 := by
    have hpos : 0 < m.choose k := Nat.choose_pos (n := m) (k := k) (by omega)
    exact Nat.cast_ne_zero.mpr hpos.ne'
  calc 2 * t.valuation ≤ ((m - k : ℕ) : ℤ) * t.valuation := by
        have h2 : (2 : ℤ) ≤ ((m - k : ℕ) : ℤ) := by
          have : 2 ≤ m - k := by omega
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right h2 ht
    _ ≤ k * b.valuation + ((m - k : ℕ) : ℤ) * t.valuation := by
        have hkb : 0 ≤ k * b.valuation :=
          mul_nonneg (Int.natCast_nonneg k) hb
        omega
    _ ≤ k * b.valuation + ((m - k : ℕ) : ℤ) * t.valuation + (m.choose k : ℚ_[p]).valuation :=
        le_add_of_nonneg_right hC
    _ = (b ^ k * t ^ (m - k) * (m.choose k : ℚ_[p])).valuation := by
        rw [Padic.valuation_mul (mul_ne_zero hbk htk) hCk, Padic.valuation_mul hbk htk,
          Padic.valuation_pow, Padic.valuation_pow]

/-! ## 2. The Newton step -/

/-- The `p`-adic valuation is unchanged by negation. -/
lemma valuation_neg_eq {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h1 : (-1 : ℚ_[p]).valuation = 0 := by
      have h := Padic.valuation_mul (x := (-1 : ℚ_[p])) (y := (-1 : ℚ_[p]))
        (by norm_num) (by norm_num)
      rw [show (-1 : ℚ_[p]) * -1 = 1 by norm_num, Padic.valuation_one] at h
      omega
    rw [show -x = -1 * x by ring, Padic.valuation_mul (by norm_num) hx, h1, zero_add]

/-- **Newton step** for `X^m − a` at `b` with `v(b) = 0`: setting
`t = (a − b^m)/(m·b^{m−1})`, the valuation of `t` is
`v(b^m − a) − v(m)`; if `v(b^m − a) > 2v(m)` then `t` is integral, `b + t`
is still a unit, and either `(b + t)^m = a` or the valuation of the error
strictly increases. -/
theorem valuation_newtonStep {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m ≠ 0)
    {a b t : ℚ_[p]} (hb0 : b ≠ 0) (hb : b.valuation = 0)
    (ht : t = (a - b ^ m) / (m * b ^ (m - 1)))
    (h : 2 * (m : ℚ_[p]).valuation < (b ^ m - a).valuation) :
    t.valuation = (b ^ m - a).valuation - (m : ℚ_[p]).valuation ∧
      0 < t.valuation ∧
      (b + t).valuation = 0 ∧
      ((b + t) ^ m - a = 0 ∨ (b ^ m - a).valuation < ((b + t) ^ m - a).valuation) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  have hmq : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmv : 0 ≤ (m : ℚ_[p]).valuation := by
    rw [Padic.valuation_natCast]
    exact Int.natCast_nonneg _
  have hbpow : (b ^ (m - 1)).valuation = 0 := by
    rw [Padic.valuation_pow, hb, mul_zero]
  have hbpowne : b ^ (m - 1) ≠ 0 := pow_ne_zero _ hb0
  have hden : (m * b ^ (m - 1) : ℚ_[p]) ≠ 0 := mul_ne_zero hmq hbpowne
  have hdenval : (m * b ^ (m - 1) : ℚ_[p]).valuation = (m : ℚ_[p]).valuation := by
    rw [Padic.valuation_mul hmq hbpowne, hbpow, add_zero]
  have hane : a - b ^ m ≠ 0 := by
    intro h0
    have hz : (b ^ m - a).valuation = 0 := by
      rw [← neg_sub, h0, neg_zero, Padic.valuation_zero]
    omega
  -- valuation of t
  have htval : t.valuation = (a - b ^ m).valuation - (m : ℚ_[p]).valuation := by
    rw [ht, div_eq_mul_inv, Padic.valuation_mul hane (inv_ne_zero hden), Padic.valuation_inv,
      hdenval]
    ring
  have hna : (a - b ^ m).valuation = (b ^ m - a).valuation := by
    rw [show a - b ^ m = -(b ^ m - a) by ring, valuation_neg_eq]
  have htval' : t.valuation = (b ^ m - a).valuation - (m : ℚ_[p]).valuation := by
    rw [htval, hna]
  have htne : t ≠ 0 := by
    intro h0
    rw [h0, Padic.valuation_zero] at htval'
    omega
  have htpos : 0 < t.valuation := by omega
  have hbt : b + t ≠ 0 := by
    intro h0
    have ht_eq : t = -b := by linear_combination h0
    have : t.valuation = 0 := by rw [ht_eq, valuation_neg_eq, hb]
    omega
  have hbtval : (b + t).valuation = 0 := by
    have h1 : min b.valuation t.valuation ≤ (b + t).valuation :=
      Padic.le_valuation_add hbt
    rw [hb, min_eq_left htpos.le] at h1
    have h2 : (b + t).valuation ≤ 0 := by
      have h3 : min (b + t).valuation t.valuation ≤ b.valuation := by
        have hxy : (b + t) + (-t) ≠ 0 := by
          rw [add_neg_cancel_right]
          exact hb0
        have hle := Padic.le_valuation_add (p := p) hxy
        rwa [add_neg_cancel_right, valuation_neg_eq] at hle
      rw [hb] at h3
      rcases le_total (b + t).valuation t.valuation with hle | hle
      · rwa [min_eq_left hle] at h3
      · rw [min_eq_right hle] at h3
        omega
    omega
  have hlin : (m : ℚ_[p]) * b ^ (m - 1) * t = a - b ^ m := by
    rw [ht]
    field_simp
  have hkey : (b + t) ^ m - a = (b + t) ^ m - b ^ m - m * b ^ (m - 1) * t := by
    rw [hlin]
    ring
  refine ⟨htval', htpos, hbtval, ?_⟩
  rcases valuation_binomial_remainder hm1 (le_of_eq hb.symm) htpos.le with h0 | hge
  · exact Or.inl (by rw [hkey]; exact h0)
  · right
    rw [hkey]
    refine lt_of_lt_of_le ?_ hge
    -- v(b^m − a) < 2·v(t)
    have : 2 * t.valuation = 2 * ((b ^ m - a).valuation - (m : ℚ_[p]).valuation) := by
      rw [htval']
    omega

/-! ## 3. The `m`-th power criterion via Hensel -/

/-- `v_𝔭(m)`, the `𝔭`-adic valuation of a natural number for `𝔭 = (p)`, in the local
field `ℚ_p`: `v_𝔭(m) = e_𝔭·v_p(m)` with `e_𝔭 = 1`. -/
noncomputable def vp (p : ℕ) [Fact p.Prime] (m : ℕ) : ℕ := (m : ℤ_[p]).valuation

lemma vp_eq_multiplicity {p : ℕ} [Fact p.Prime] (m : ℕ) : vp p m = multiplicity p m := by
  have h : ((m : ℤ_[p]).valuation : ℤ) = (multiplicity p m : ℤ) := by
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  exact_mod_cast h

/-- **`m`-th power criterion.** If `p^{2v_𝔭(m)+1} ∣ 1 − x` then `x` is an `m`-th
power in `ℤ_[p]` (Hensel's lemma for `X^m − x` at `1`, where
`v(1 − x) > 2v(m) = 2v(f′(1))`). -/
theorem exists_pow_eq_of_dvd_sub_one {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m ≠ 0)
    {x : ℤ_[p]} (hx : (p : ℤ_[p]) ^ (2 * vp p m + 1) ∣ 1 - x) :
    ∃ z : ℤ_[p], z ^ m = x := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  have hmn : (m : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  -- norm of `1 − x` is small
  have h1x : ‖1 - x‖ ≤ (p : ℝ) ^ (-(((2 * vp p m + 1 : ℕ) : ℤ))) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow]
    simpa [Ideal.mem_span_singleton] using hx
  have hmv : ‖((m : ℤ_[p]))‖ = (p : ℝ) ^ (-((vp p m : ℕ) : ℤ)) := by
    rw [PadicInt.norm_eq_zpow_neg_valuation hmn]
    rfl
  have hsq : ‖((m : ℤ_[p]))‖ ^ 2 = (p : ℝ) ^ (-(((2 * vp p m : ℕ) : ℤ))) := by
    rw [hmv, sq, ← zpow_add₀ (by positivity : (p : ℝ) ≠ 0)]
    congr 1
    push_cast
    ring
  have hlt : (p : ℝ) ^ (-(((2 * vp p m + 1 : ℕ) : ℤ))) <
      (p : ℝ) ^ (-(((2 * vp p m : ℕ) : ℤ))) := by
    rw [zpow_lt_zpow_iff_right₀ hp1]
    push_cast
    omega
  have hnorm : ‖(1 - x : ℤ_[p])‖ < ‖((m : ℤ_[p]))‖ ^ 2 := by
    rw [hsq]
    exact lt_of_le_of_lt h1x hlt
  have hnorm' : ‖(X ^ m - C x : ℤ_[p][X]).aeval (1 : ℤ_[p])‖ <
      ‖((X ^ m - C x : ℤ_[p][X]).derivative).aeval (1 : ℤ_[p])‖ ^ 2 := by
    have hF : (X ^ m - C x : ℤ_[p][X]).aeval (1 : ℤ_[p]) = 1 - x := by simp
    have hD : ((X ^ m - C x : ℤ_[p][X]).derivative).aeval (1 : ℤ_[p]) = (m : ℤ_[p]) := by
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
      simp
    rw [hF, hD]
    exact hnorm
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := X ^ m - C x) (a := (1 : ℤ_[p])) hnorm'
  exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩

/-! ## 4. The conductor exponent of a character -/

/-- Membership in the `n`-th unit filtration `U^n = 1 + 𝔭^n` of `ℤ_[p]ˣ`. -/
def inUnitFiltration (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℤ_[p]ˣ) : Prop :=
  (p : ℤ_[p]) ^ n ∣ (u : ℤ_[p]) - 1

/-- The unit filtration is decreasing: `U^{n'} ⊆ U^n` for `n ≤ n'`. -/
lemma unitFiltration_antitone (p : ℕ) [Fact p.Prime] {n n' : ℕ} (h : n ≤ n')
    (u : ℤ_[p]ˣ) (hu : inUnitFiltration p n' u) : inUnitFiltration p n u := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
  rw [hr] at hu
  have hu' : (p : ℤ_[p]) ^ (n + r) ∣ (u : ℤ_[p]) - 1 := hu
  rw [pow_add] at hu'
  exact dvd_trans (dvd_mul_right _ _) hu'

/-- The conductor exponent `𝔣_𝔭(χ)` of a character of `ℤ_[p]ˣ`: the least `n`
such that `χ` is trivial on `U^n` (Hasse–Arf *upper* numbering, so that the
integrality of the jumps is built into the index set `ℕ`). -/
noncomputable def conductorExponent (p : ℕ) [Fact p.Prime] (χ : ℤ_[p]ˣ →* ℂˣ) : ℕ :=
  sInf {n : ℕ | ∀ u : ℤ_[p]ˣ, inUnitFiltration p n u → χ u = 1}

/-- The conductor exponent is attained (the defining set is nonempty): `χ` is
trivial on `U^{𝔣_𝔭(χ)}`. -/
theorem conductorExponent_spec {p : ℕ} [Fact p.Prime] {χ : ℤ_[p]ˣ →* ℂˣ}
    {n : ℕ} (hn : ∀ u : ℤ_[p]ˣ, inUnitFiltration p n u → χ u = 1) :
    ∀ u : ℤ_[p]ˣ, inUnitFiltration p (conductorExponent p χ) u → χ u = 1 := by
  have hne : {n : ℕ | ∀ u : ℤ_[p]ˣ, inUnitFiltration p n u → χ u = 1}.Nonempty := ⟨n, hn⟩
  exact Nat.sInf_mem hne

/-- **Wild conductor exponent bound (L1, local form).** For a character `χ` of
`ℤ_[p]ˣ` with `χ^m = 1`,

`𝔣_𝔭(χ) ≤ 2·v_𝔭(m) + 1`,

where `v_𝔭(m) = e_𝔭·v_p(m)` (`e_𝔭 = 1` for `ℚ_p`).  The bound `2v+1` is the
Hasse–Arf-normalized wild conductor bound: `U^{2v+1}` consists of `m`-th
powers, hence lies in the kernel of every character of order dividing `m`. -/
theorem conductor_exponent_le_two_mul_valuation238 {p : ℕ} [hp : Fact p.Prime]
    {m : ℕ} (hm : m ≠ 0) {χ : ℤ_[p]ˣ →* ℂˣ} (hχ : ∀ x, χ x ^ m = 1) :
    conductorExponent p χ ≤ 2 * vp p m + 1 := by
  apply Nat.sInf_le
  intro u hu
  -- `u` is an `m`-th power
  have hdvd : (p : ℤ_[p]) ^ (2 * vp p m + 1) ∣ 1 - (u : ℤ_[p]) := by
    rw [show (1 : ℤ_[p]) - u = -(u - 1) by ring]
    exact dvd_neg.mpr hu
  obtain ⟨z, hz⟩ := exists_pow_eq_of_dvd_sub_one (p := p) hm hdvd
  have hzu : IsUnit z := (isUnit_pow_iff hm).mp (hz ▸ u.isUnit)
  set w : ℤ_[p]ˣ := hzu.unit with hw
  have hwz : (w : ℤ_[p]) = z := IsUnit.unit_spec hzu
  have hwu : w ^ m = u := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hwz]
    exact hz
  rw [← hwu, map_pow, hχ w]

/-! ## 5. Hasse–Arf bookkeeping: lower versus upper numbering

The lower-numbering ramification filtration `G_i` of a local extension has
cardinalities `g i = #G_i`.  Herbrand's function `φ(i) = (Σ_{j<i} g_j)/g_0`
reparametrises it into the upper numbering `G^t`: `G^t = G_i` for
`φ(i) ≤ t < φ(i+1)`.  The upper numbering is the one in which local class field
theory identifies `G^n` with the unit group `U^n`; hence the conductor
`conductorExponent` defined in §4 is an upper-numbered conductor.  Hasse–Arf
says that for abelian extensions the breaks of `φ` are integral, which makes the
upper conductor an integer; the lower-numbered Artin conductor is
`Σ_{i<i₀} g_i/g_0 = φ(i₀)` for `i₀` the conductor index.

What is proved here: the Herbrand bookkeeping (`herbrand_succ`,
`herbrand_strictMono`, `herbrand_unbounded`) and the upper/lower partition at an
integral break (`hasseArf_upper_partition`).  What is missing from Mathlib (no
ramification groups, no local CFT) is recorded as the named `Prop`s
`HasseArfIntegralityAtBreaks` and `UpperNumberingConductorMatch`, and the
lower-numbered bound is reduced to them in
`artinConductorLower_le_two_mul_valuation238`.
-/

/-- The Herbrand function of a lower-numbering filtration with cardinalities
`g`: `φ(i) = (Σ_{j<i} g_j)/g_0`. -/
noncomputable def herbrand (g : ℕ → ℕ) (i : ℕ) : ℚ :=
  (∑ j ∈ Finset.range i, (g j : ℚ)) / (g 0 : ℚ)

/-- The lower-numbered Artin conductor of a character whose least trivial
ramification index is `i₀`: `Σ_{i<i₀} g_i/g_0`. -/
noncomputable def artinConductorLower (g : ℕ → ℕ) (i₀ : ℕ) : ℚ :=
  ∑ i ∈ Finset.range i₀, (g i : ℚ) / (g 0 : ℚ)

/-- Herbrand's increment is the reciprocal ramification index. -/
theorem herbrand_succ (g : ℕ → ℕ) (i : ℕ) :
    herbrand g (i + 1) - herbrand g i = (g i : ℚ) / (g 0 : ℚ) := by
  rw [herbrand, herbrand, Finset.sum_range_succ]
  ring

/-- The Herbrand function is strictly increasing when all cardinalities are
positive. -/
theorem herbrand_strictMono {g : ℕ → ℕ} (hg0 : 0 < g 0) (hg : ∀ i, 0 < g i) :
    StrictMono (herbrand g) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hgi : (0 : ℚ) < (g i : ℚ) := by exact_mod_cast hg i
  have hg0' : (0 : ℚ) < (g 0 : ℚ) := by exact_mod_cast hg0
  have h := herbrand_succ g i
  have : (0 : ℚ) < (g i : ℚ) / (g 0 : ℚ) := div_pos hgi hg0'
  linarith

/-- The Herbrand function is unbounded (the upper numbering is well-defined). -/
theorem herbrand_unbounded {g : ℕ → ℕ} (hg0 : 0 < g 0) (hg : ∀ i, 0 < g i) :
    ∀ k : ℕ, ∃ i : ℕ, (k : ℚ) < herbrand g i := by
  intro k
  refine ⟨(k + 1) * g 0, ?_⟩
  have hsum : ((k + 1) * g 0 : ℚ) ≤ ∑ j ∈ Finset.range ((k + 1) * g 0), (g j : ℚ) := by
    calc ((k + 1) * g 0 : ℚ) = ∑ j ∈ Finset.range ((k + 1) * g 0), (1 : ℚ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => by exact_mod_cast hg j
  have hg0' : (0 : ℚ) < (g 0 : ℚ) := by exact_mod_cast hg0
  rw [herbrand, lt_div_iff₀ hg0']
  have hk : (k : ℚ) < ((k + 1 : ℕ) : ℚ) := by push_cast; linarith
  have hmul := mul_lt_mul_of_pos_right hk hg0'
  push_cast at hmul
  linarith

/-- **Hasse–Arf integrality at the breaks (named missing lemma).** At every break
`i` of the lower-numbering ramification filtration (`G_i ≠ G_{i+1}`), the
Herbrand value `φ(i)` is an integer, i.e. the upper numbering has integral
jumps.  This is Hasse's theorem, transferred to the abelian case by Arf (Serre,
*Local Fields* IV §3).  Mathlib has no ramification groups, so it is recorded as
a `Prop` (a hypothesis, never an axiom). -/
def HasseArfIntegralityAtBreaks (g : ℕ → ℕ) : Prop :=
  ∀ i, g i ≠ g (i + 1) → ∃ K : ℕ, herbrand g i = K

/-- The lower Artin conductor is the Herbrand value at the conductor index. -/
theorem artinConductorLower_eq_herbrand (g : ℕ → ℕ) (i₀ : ℕ) :
    artinConductorLower g i₀ = herbrand g i₀ := by
  simp only [artinConductorLower, herbrand, div_eq_mul_inv]
  rw [Finset.sum_mul]

/-- **Hasse–Arf bookkeeping.** If the break at the conductor index is integral,
then every upper-numbering level `k < φ(i₀)` lies strictly below the conductor
index and every level `k ≥ φ(i₀)` contains it; hence the lower Artin conductor
`Σ_{i<i₀} g_i/g_0` equals the upper break `φ(i₀)`. -/
theorem hasseArf_upper_partition {g : ℕ → ℕ} (hg0 : 0 < g 0) (hg : ∀ i, 0 < g i)
    {i₀ K : ℕ} (hK : herbrand g i₀ = K) :
    artinConductorLower g i₀ = (K : ℚ) ∧
      (∀ k < K, ∀ i, herbrand g i ≤ k → i < i₀) ∧
      (∀ i, i₀ ≤ i → (K : ℚ) ≤ herbrand g i) := by
  have hmono := (herbrand_strictMono hg0 hg).monotone
  refine ⟨?_, ?_, ?_⟩
  · rw [artinConductorLower_eq_herbrand, hK]
  · intro k hk i hi
    by_contra hlt
    have hge : i₀ ≤ i := not_lt.mp hlt
    have hle := hmono hge
    rw [hK] at hle
    have h1 : (K : ℚ) ≤ (k : ℚ) := hle.trans hi
    have h2 : (k : ℚ) < (K : ℚ) := by exact_mod_cast hk
    linarith
  · intro i hi
    have hle := hmono hi
    rwa [hK] at hle

/-- **L3 (conductor identification) — named missing lemma.** `i₀` is the
conductor index of `χ` in the lower-numbering ramification filtration with
cardinalities `g = #G_i`, and the upper break `φ(i₀) = Σ_{i<i₀} g_i/g_0` equals
the upper-numbered conductor `𝔣_𝔭(χ)` computed from the unit filtration
`U^n = G^n`.  This is the local class-field-theory identification (Serre,
*Local Fields* XV §2); Mathlib has neither ramification groups nor local CFT, so
the identification is recorded as a `Prop` (a hypothesis, never an axiom). -/
def UpperNumberingConductorMatch (p : ℕ) [Fact p.Prime] (χ : ℤ_[p]ˣ →* ℂˣ)
    (g : ℕ → ℕ) (i₀ : ℕ) : Prop :=
  herbrand g i₀ = (conductorExponent p χ : ℚ)

/-- **Tame conductors are at most `1`.** If `χ` is trivial on the wild inertia
`U^1 = 1 + p ℤ_[p]`, then `𝔣_𝔭(χ) ≤ 1`. -/
theorem conductorExponent_le_one_of_trivial_on_wild {p : ℕ} [Fact p.Prime]
    {χ : ℤ_[p]ˣ →* ℂˣ} (h : ∀ u : ℤ_[p]ˣ, inUnitFiltration p 1 u → χ u = 1) :
    conductorExponent p χ ≤ 1 :=
  Nat.sInf_le h

/-- **Lower-numbered wild conductor bound.** If the upper break of the
lower-numbering filtration matches the upper-numbered conductor
(`UpperNumberingConductorMatch`, L3), then the lower Artin conductor inherits
the wild bound `2·v_𝔭(m) + 1` of
`conductor_exponent_le_two_mul_valuation238`. -/
theorem artinConductorLower_le_two_mul_valuation238 {p : ℕ} [hp : Fact p.Prime]
    {g : ℕ → ℕ} {i₀ : ℕ} {m : ℕ} (hm : m ≠ 0) {χ : ℤ_[p]ˣ →* ℂˣ}
    (hχ : ∀ x, χ x ^ m = 1) (hmatch : UpperNumberingConductorMatch p χ g i₀) :
    artinConductorLower g i₀ ≤ 2 * vp p m + 1 := by
  rw [artinConductorLower_eq_herbrand, hmatch]
  have h := conductor_exponent_le_two_mul_valuation238 (p := p) hm hχ
  exact_mod_cast h

end ProofGen.Erdos479
