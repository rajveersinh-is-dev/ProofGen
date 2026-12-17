module

public import ProofGen.Erdos479.Phase72Quartic

/-!
# Erdős Problem 479: Phase 73 — fully arithmetic `d₂` at `s = 2`

Phase 72 decided `Dep₁` only in the regime `(v₂m, v₂n) = (0, 1)` *with*
`(sqfInt k).natAbs ∣ oddPart(l)` (i.e. `√k ∈ Fcyc`).  This file removes
the remaining `∃`-over-`Fcyc` predicates from Phase 71's
`finrank_KMN_eq_arith_uncond` at `s = 2`, for every squarefree parity
case.  Write `l = lcm m n`, `e_m = l/m`, `e_n = l/n`,
`F = Fcyc m n k`, `a₁ = 4^{e_m}`, `a₂ = k^{e_n}` in `F`, and
`D(a) : |disc(sqfInt a)| ∣ 2l` (the (T-sq) test).

Case table (`s = 2`, so `v₂(l) = 1` and `8 ∤ 2l`):

* `(0,1)`: `e_m` even, `e_n` odd.
  `Dep₁ ↔ quarticArith l k` (Phase 72; now also without the
  `hkdvd` hypothesis: `Dep₁ ⇒ a₂` square `⇒ √k ∈ F`, and
  `quarticArith ⇒ D(k)` at `s = 2`).
  `Dep₂ ↔ D(k) ∨ D(-k)` (T-4(ii) on `a₂`; `a₁` is a rational fourth
  power, so the second disjunct is absorbed).
  Second factor: `1` if `quarticArith l k`, else `2` if
  `D(k) ∨ D(-k)`, else `4`.

* `(1,0)`: `e_m` odd, `e_n` even.
  `a₂` is a *rational* square with root `v = k^{e_n/2} ∈ ℚ`.
  `Dep₂` always holds (`v⁴ = a₂²`).
  By T-4(ii) applied to the rational roots `v` (for `a₂`) and
  `v/2^{e_m}` (for `a₂/a₁`), and rational-square scaling to the
  integer `J = k^{e_n/2}·2^{e_m}`:
  `Dep₁ ↔ D(v) ∨ D(-v) ∨ D(J) ∨ D(-J)`.
  Second factor: `1` if that disjunction, else `2`.

* `(1,1)`: `e_m`, `e_n` both odd.
  If `Dep₁` holds then `a₂` is a square, so `√k ∈ F`; let `u² = k`.
  First disjunct `↔ (√u) ∨ (√(-u)) ↔ quarticArith l k`.
  Second disjunct: the root of `a₂/a₁` is `u^{e_n}/2^{e_m}`, which
  differs from `2u` by a square in `F` (both exponents odd), so it
  is `↔ (√(2u)) ∨ (√(-2u)) ↔ quarticArith l (4k)` by Phase 72's
  criterion applied to `(2u)² = 4k`.
  `Dep₁ ↔ quarticArith l k ∨ quarticArith l (4k)`.
  `Dep₂`: T-4(ii) on the roots `a₂` and `a₂/2^{e_m}`, scaled to the
  integer `J₂ = k^{e_n}·2^{e_m}`:
  `Dep₂ ↔ D(k) ∨ D(-k) ∨ D(J₂) ∨ D(-J₂)`.
  Second factor: `1` / `2` / `4` accordingly.

The first factor is Phase 71's arithmetic form
`if Even e_m ∨ 8 ∣ 2l then 1 else 2` throughout.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField Topology

/-- **Generalized quartic arithmetic predicate.** For an integer `K`
written `K = sqfInt K · t²`, `quarticArith l K` says `sqfInt K = 1`
and `±t` passes (T-sq) against `2l`, or `sqfInt K = -1` and `2|t|`
passes (T-sq) against `2l`.  This is Phase 72's `dep1Arith` shape,
generalized from `K = k` to arbitrary integers `K`. -/
def quarticArith (l : ℕ) (K : ℤ) : Prop :=
  ∃ t : ℤ, K = sqfInt K * t ^ 2 ∧
    ((sqfInt K = 1 ∧
        ((quadDisc (sqfInt t)).natAbs ∣ 2 * l ∨
          (quadDisc (sqfInt (-t))).natAbs ∣ 2 * l)) ∨
      (sqfInt K = -1 ∧
        (quadDisc (sqfInt (2 * ((t.natAbs : ℤ))))).natAbs ∣ 2 * l))

/-- Phase 72's `dep1Arith m n k` is `quarticArith (lcm m n) k`. -/
theorem dep1Arith_eq_quarticArith {m n : ℕ} {k : ℤ} :
    dep1Arith m n k = quarticArith (Nat.lcm m n) k := rfl

/-- `quarticArith` implies the (T-sq) test for its own radicand, when
`4 ∣ 2l` (true at `s = 2`): the `sqfInt = 1` case has discriminant
`1`, and the `sqfInt = -1` case has discriminant `-4`. -/
theorem dvd_of_quarticArith {l : ℕ} {K : ℤ} (h4 : 4 ∣ 2 * l)
    (h : quarticArith l K) : (quadDisc (sqfInt K)).natAbs ∣ 2 * l := by
  obtain ⟨t, -, hcase⟩ := h
  rcases hcase with ⟨hd1, -⟩ | ⟨hdm1, -⟩
  · rw [hd1, quadDisc_one]
    simp
  · rw [hdm1, quadDisc_neg_one]
    simpa using h4

/-- **Square roots of `K` in `Fcyc` from (T-sq).** If `D(K)` holds then
`√(sqfInt K) ∈ Fcyc` by (T-sq) sufficiency, and rational-square
scaling along `K = sqfInt K · t²` gives `√K ∈ Fcyc`. -/
theorem exists_sq_algebraMap_of_dvd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 K : ℤ} (hK : K ≠ 0)
    (h : (quadDisc (sqfInt K)).natAbs ∣ 2 * Nat.lcm m n) :
    ∃ u : Fcyc m n k0,
      u ^ 2 = algebraMap ℚ (Fcyc m n k0) ((K : ℤ) : ℚ) ∧ u ≠ 0 := by
  classical
  have hsqrtF : ∃ y : Fcyc m n k0, y ^ 2 =
      algebraMap ℚ (Fcyc m n k0) (((sqfInt K : ℤ)) : ℚ) := by
    apply (exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond
      (k := k0) hm hn (sqfInt_ne_zero K)).mpr
    rwa [sqfInt_sqfInt]
  obtain ⟨t, ht⟩ := exists_sq_mul_sqfInt hK
  have ht0 : t ≠ 0 := fun h0 => hK (by rw [ht, h0]; simp)
  have hkQ : ((K : ℤ) : ℚ) = ((sqfInt K : ℤ) : ℚ) * (((t : ℤ)) : ℚ) ^ 2 := by
    exact_mod_cast ht
  obtain ⟨u, hu⟩ := (exists_sq_algebraMap_iff_of_mul_sq
    (by exact_mod_cast ht0) hkQ).mpr hsqrtF
  have hkF : algebraMap ℚ (Fcyc m n k0) (((K : ℤ)) : ℚ) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ
      (Fcyc m n k0))).mpr (by exact_mod_cast hK)
  have hu0 : u ≠ 0 := fun h0 => hkF (by rw [← hu, h0]; simp)
  exact ⟨u, hu, hu0⟩

/-- **Quartic criterion in `Fcyc`, generalized.** For `u ∈ Fcyc` with
`u² = K ∈ ℤ`, `u` or `-u` is a square in `Fcyc` iff
`quarticArith (lcm m n) K`.  This is Phase 72's
`exists_sq_sqrt_or_neg_cycloAdj_iff` transported to `Fcyc` via
`exists_sq_sqrt_or_neg_fcyc_iff` and the unconditional (T-sq). -/
theorem exists_sq_or_neg_iff_quarticArith {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 K : ℤ} (hK : K ≠ 0) {u : Fcyc m n k0}
    (hu : u ^ 2 = algebraMap ℚ (Fcyc m n k0) (((K : ℤ)) : ℚ)) (hu0 : u ≠ 0) :
    ((∃ y : Fcyc m n k0, y ^ 2 = u) ∨ (∃ y : Fcyc m n k0, y ^ 2 = -u)) ↔
      quarticArith (Nat.lcm m n) K := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have huC : (((u : KMN m n k0) : ℂ)) ^ 2 = (K : ℂ) := by
    have h := congrArg (fun w : Fcyc m n k0 => (((w : KMN m n k0) : ℂ))) hu
    simpa using h
  have huC0 : (((u : KMN m n k0) : ℂ)) ≠ 0 := by
    intro h
    apply hu0
    apply Subtype.ext
    apply Subtype.ext
    simpa using h
  have humem : (((u : KMN m n k0) : ℂ)) ∈
      cycloAdj (zetaC (Nat.lcm m n)) :=
    coe_mem_cycloAdj_zetaC_of_mem_fcyc u.2
  rw [exists_sq_sqrt_or_neg_fcyc_iff,
    exists_sq_sqrt_or_neg_cycloAdj_iff (by omega : 2 * Nat.lcm m n ≠ 0)
      (zetaC_prim hl_ne) hK huC huC0 humem]
  have htest : ∀ a : ℤ, a ≠ 0 →
      ((∃ y ∈ cycloAdj (zetaC (Nat.lcm m n)), y ^ 2 = ((a : ℤ) : ℂ)) ↔
        (quadDisc (sqfInt a)).natAbs ∣ 2 * Nat.lcm m n) := by
    intro a ha
    rw [← exists_sq_fcyc_iff_mem_cycloAdj (m := m) (n := n) (k := k0) (d := a)]
    exact exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond (k := k0) hm hn ha
  constructor
  · rintro ⟨t, ht, hcase⟩
    have ht0 : t ≠ 0 := fun h0 => hK (by rw [ht, h0]; simp)
    rcases hcase with ⟨hd1, htest'⟩ | ⟨hdm1, atest⟩
    · refine ⟨t, ht, Or.inl ⟨hd1, ?_⟩⟩
      rcases htest' with h | h
      · exact Or.inl ((htest t ht0).mp h)
      · exact Or.inr ((htest (-t) (neg_ne_zero.mpr ht0)).mp h)
    · refine ⟨t, ht, Or.inr ⟨hdm1, ?_⟩⟩
      have hne : (2 * ((t.natAbs : ℤ))) ≠ 0 :=
        mul_ne_zero (by norm_num) (by exact_mod_cast Int.natAbs_ne_zero.mpr ht0)
      exact (htest (2 * ((t.natAbs : ℤ))) hne).mp atest
  · rintro ⟨t, ht, hcase⟩
    have ht0 : t ≠ 0 := fun h0 => hK (by rw [ht, h0]; simp)
    rcases hcase with ⟨hd1, htest'⟩ | ⟨hdm1, atest⟩
    · refine ⟨t, ht, Or.inl ⟨hd1, ?_⟩⟩
      rcases htest' with h | h
      · exact Or.inl ((htest t ht0).mpr h)
      · exact Or.inr ((htest (-t) (neg_ne_zero.mpr ht0)).mpr h)
    · refine ⟨t, ht, Or.inr ⟨hdm1, ?_⟩⟩
      have hne : (2 * ((t.natAbs : ℤ))) ≠ 0 :=
        mul_ne_zero (by norm_num) (by exact_mod_cast Int.natAbs_ne_zero.mpr ht0)
      exact (htest (2 * ((t.natAbs : ℤ))) hne).mpr atest

/-- Parity of `l/a` read off `2`-adic factorization: `l/a` is even iff
`a` carries strictly less `2`-adic valuation than `l`. -/
theorem even_div_iff_factorization_lt {a l : ℕ} (ha : a ≠ 0) (hl : l ≠ 0)
    (hdvd : a ∣ l) : Even (l / a) ↔ a.factorization 2 < l.factorization 2 := by
  have he0 : l / a ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl) hdvd)
      (Nat.pos_of_ne_zero ha)).ne'
  have hmul : a * (l / a) = l := Nat.mul_div_cancel' hdvd
  have hfact : a.factorization 2 + (l / a).factorization 2 =
      l.factorization 2 := by
    conv_rhs => rw [← hmul]
    rw [Nat.factorization_mul ha he0]
    simp [Finsupp.add_apply]
  have hiff : Even (l / a) ↔ 0 < (l / a).factorization 2 := by
    constructor
    · intro hev
      exact Nat.prime_two.factorization_pos_of_dvd he0 (even_iff_two_dvd.mp hev)
    · intro hpos
      apply even_iff_two_dvd.mpr
      by_contra hnd
      have h0 := Nat.factorization_eq_zero_of_not_dvd hnd
      omega
  rw [hiff]
  constructor <;> intro h <;> omega

/-- T-4(ii) with a prescribed square root: if `u² = a`, then `a` is a
fourth power iff `u` or `-u` is a square. -/
theorem exists_pow_four_eq_iff_of_sq_eq {F : Type*} [Field F] {a u : F}
    (hu : u ^ 2 = a) :
    (∃ c : F, a = c ^ 4) ↔ ((∃ y : F, y ^ 2 = u) ∨ ∃ y : F, y ^ 2 = -u) := by
  have h := exists_pow_four_eq_sq_iff (F := F) (a := u)
  rw [hu] at h
  constructor
  · rintro ⟨c, hc⟩
    exact h.mp ⟨c, hc.symm⟩
  · intro hc
    obtain ⟨x, hx⟩ := h.mpr hc
    exact ⟨x, hx.symm⟩

/-- Absorption: if `a₁` is a fourth power, the disjunct `a₂ = c⁴·a₁`
in a dependence test is redundant. -/
theorem exists_pow_four_or_mul_iff_of_pow_four {F : Type*} [Field F]
    {a1 a2 : F} (hr : ∃ r : F, r ^ 4 = a1) :
    (∃ c : F, a2 = c ^ 4 ∨ a2 = c ^ 4 * a1) ↔ ∃ c : F, a2 = c ^ 4 := by
  obtain ⟨r, hr⟩ := hr
  constructor
  · rintro ⟨c, hc | hc⟩
    · exact ⟨c, hc⟩
    · refine ⟨c * r, ?_⟩
      rw [mul_pow, hr]
      exact hc
  · rintro ⟨c, hc⟩
    exact ⟨c, Or.inl hc⟩

/-- Squareness is unchanged by multiplying the radicand by a square
(in any field). -/
theorem exists_sq_iff_of_eq_mul_sq {F : Type*} [Field F] {r1 r2 s : F}
    (hs : s ≠ 0) (h : r2 = r1 * s ^ 2) :
    (∃ y : F, y ^ 2 = r2) ↔ ∃ y : F, y ^ 2 = r1 := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y / s, ?_⟩
    rw [div_pow, hy, h]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hs)
  · rintro ⟨y, hy⟩
    refine ⟨y * s, ?_⟩
    rw [mul_pow, hy, h]

/-- `algebraMap (4^e)` is the square of `algebraMap (2^e)`. -/
theorem algebraMap_four_pow_eq_sq {F : Type*} [Field F] [Algebra ℚ F] (e : ℕ) :
    algebraMap ℚ F ((4 : ℚ) ^ e) = (algebraMap ℚ F ((2 : ℚ) ^ e)) ^ 2 := by
  have h4eq : ((2 : ℚ) ^ e) ^ 2 = (4 : ℚ) ^ e := by
    rw [← pow_mul, mul_comm e 2, pow_mul]
    norm_num
  rw [← map_pow, h4eq]

/-- If `e` is even, `4^e` is a fourth power over `ℚ`. -/
theorem exists_pow_four_algebraMap_four_pow_of_even {F : Type*} [Field F]
    [Algebra ℚ F] {e : ℕ} (he : Even e) :
    ∃ x : F, x ^ 4 = algebraMap ℚ F ((4 : ℚ) ^ e) := by
  obtain ⟨j, hj⟩ := he
  have h4Q : ((2 : ℚ) ^ j) ^ 4 = (4 : ℚ) ^ e := by
    rw [hj, ← pow_mul, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  exact ⟨algebraMap ℚ F ((2 : ℚ) ^ j), by rw [← map_pow, h4Q]⟩

/-- Odd power, positive sign: `k^e` is a square in `Fcyc` iff `D(k)`. -/
theorem exists_sq_algebraMap_pow_iff_dvd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} (hk0 : k0 ≠ 0) {e : ℕ} (he : Odd e) :
    (∃ y : Fcyc m n k0, y ^ 2 =
      algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ e)) ↔
      (quadDisc (sqfInt k0)).natAbs ∣ 2 * Nat.lcm m n := by
  have h1 : (∃ y : Fcyc m n k0, y ^ 2 =
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ e)) ↔
      ∃ y : Fcyc m n k0, y ^ 2 =
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ)) :=
    exists_sq_algebraMap_pow_iff_of_odd (by exact_mod_cast hk0) he
  exact h1.trans
    (exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond (k := k0) hm hn hk0)

/-- Odd power, negative sign: `-k^e` is a square in `Fcyc` iff `D(-k)`. -/
theorem exists_sq_neg_algebraMap_pow_iff_dvd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} (hk0 : k0 ≠ 0) {e : ℕ} (he : Odd e) :
    (∃ y : Fcyc m n k0, y ^ 2 =
      -algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ e)) ↔
      (quadDisc (sqfInt (-k0))).natAbs ∣ 2 * Nat.lcm m n := by
  have heq : -algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ e) =
      algebraMap ℚ (Fcyc m n k0) ((((-k0 : ℤ)) : ℚ) ^ e) := by
    have hcast : ((((-k0 : ℤ)) : ℚ)) ^ e = -(((k0 : ℤ) : ℚ) ^ e) := by
      simpa using he.neg_pow (((k0 : ℤ) : ℚ))
    rw [hcast, map_neg]
  rw [heq]
  have h1 : (∃ y : Fcyc m n k0, y ^ 2 =
        algebraMap ℚ (Fcyc m n k0) ((((-k0 : ℤ)) : ℚ) ^ e)) ↔
      ∃ y : Fcyc m n k0, y ^ 2 =
        algebraMap ℚ (Fcyc m n k0) ((((-k0 : ℤ)) : ℚ)) :=
    exists_sq_algebraMap_pow_iff_of_odd
      (by exact_mod_cast neg_ne_zero.mpr hk0) he
  exact h1.trans
    (exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond (k := k0) hm hn
      (neg_ne_zero.mpr hk0))

/-- Rational scaling to an integer: `K / 2^e` is a square in `Fcyc`
iff `D(K·2^e)`. -/
theorem exists_sq_algebraMap_div_pow_two_iff_dvd {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k0 K : ℤ} (hK : K ≠ 0) (e : ℕ) :
    (∃ y : Fcyc m n k0, y ^ 2 =
      algebraMap ℚ (Fcyc m n k0) (((K : ℤ) : ℚ) / ((2 : ℚ) ^ e))) ↔
      (quadDisc (sqfInt (K * (2 : ℤ) ^ e))).natAbs ∣ 2 * Nat.lcm m n := by
  have hJne : K * (2 : ℤ) ^ e ≠ 0 :=
    mul_ne_zero hK (pow_ne_zero _ (by norm_num))
  have h2ne : ((2 : ℚ) ^ e) ≠ 0 := pow_ne_zero _ (by norm_num)
  have heq : (((K * (2 : ℤ) ^ e : ℤ)) : ℚ) =
      (((K : ℤ) : ℚ) / ((2 : ℚ) ^ e)) * (((2 : ℚ) ^ e)) ^ 2 := by
    push_cast
    field_simp
  have hscale := exists_sq_algebraMap_iff_of_mul_sq (F := Fcyc m n k0)
    h2ne heq
  exact hscale.symm.trans
    (exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond (k := k0) hm hn hJne)

/-- Rational scaling to an integer, negative sign: `-K / 2^e` is a
square in `Fcyc` iff `D(-(K·2^e))`. -/
theorem exists_sq_neg_algebraMap_div_pow_two_iff_dvd {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k0 K : ℤ} (hK : K ≠ 0) (e : ℕ) :
    (∃ y : Fcyc m n k0, y ^ 2 =
      -algebraMap ℚ (Fcyc m n k0) (((K : ℤ) : ℚ) / ((2 : ℚ) ^ e))) ↔
      (quadDisc (sqfInt (-(K * (2 : ℤ) ^ e)))).natAbs ∣ 2 * Nat.lcm m n := by
  have heq : -algebraMap ℚ (Fcyc m n k0) (((K : ℤ) : ℚ) / ((2 : ℚ) ^ e)) =
      algebraMap ℚ (Fcyc m n k0) ((((-K : ℤ)) : ℚ) / ((2 : ℚ) ^ e)) := by
    rw [← map_neg]
    congr 1
    push_cast
    rw [neg_div]
  rw [heq]
  have h := exists_sq_algebraMap_div_pow_two_iff_dvd hm hn (k0 := k0)
    (neg_ne_zero.mpr hK) e
  simpa [neg_mul] using h

/-- **Odd/odd square scaling to `2u`.** For odd `e_m, e_n` the radicands
`u^{e_n}/2^{e_m}` and `2u` differ by a square in any field
(`q = 2^{(e_m+1)/2}/u^{(e_n-1)/2}`), likewise with a sign.  Hence
squareness of either is equivalent to squareness of `±2u`. -/
theorem exists_sq_div_pow_two_iff_both {F : Type*} [Field F] {u : F}
    (hu0 : u ≠ 0) (h2 : (2 : F) ≠ 0) {e_m e_n : ℕ} (hm_odd : Odd e_m)
    (hn_odd : Odd e_n) :
    ((∃ y : F, y ^ 2 = u ^ e_n / (2 : F) ^ e_m) ↔
        ∃ y : F, y ^ 2 = 2 * u) ∧
      ((∃ y : F, y ^ 2 = -(u ^ e_n / (2 : F) ^ e_m)) ↔
        ∃ y : F, y ^ 2 = -(2 * u)) := by
  obtain ⟨a, ha⟩ := hm_odd
  obtain ⟨b, hb⟩ := hn_odd
  set q : F := (2 : F) ^ (a + 1) / u ^ b with hqdef
  have hq0 : q ≠ 0 :=
    div_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hu0)
  have heq : (2 : F) * u = (u ^ e_n / (2 : F) ^ e_m) * q ^ 2 := by
    have hupow : u ^ (2 * b + 1) = u ^ (2 * b) * u := pow_succ _ _
    have h2pow : ((2 : F) ^ (a + 1)) ^ 2 = (2 : F) ^ (2 * a + 1) * 2 := by
      calc ((2 : F) ^ (a + 1)) ^ 2 = (2 : F) ^ (2 * a + 2) := by
            rw [← pow_mul]
            congr 1
            ring
        _ = (2 : F) ^ (2 * a + 1) * 2 := by
            rw [show 2 * a + 2 = (2 * a + 1) + 1 from by ring, pow_succ]
    have hub : (u ^ b) ^ 2 = u ^ (2 * b) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [ha, hb, hqdef, div_pow, hupow, h2pow, hub, div_mul_div_comm]
    have hnum : (u ^ (2 * b) * u) * ((2 : F) ^ (2 * a + 1) * 2) =
        (2 * u) * ((2 : F) ^ (2 * a + 1) * u ^ (2 * b)) := by ring
    rw [hnum, mul_div_cancel_right₀ _
      (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hu0))]
  refine ⟨(exists_sq_iff_of_eq_mul_sq hq0 heq).symm, ?_⟩
  have heqneg : -(2 * u) = (-(u ^ e_n / (2 : F) ^ e_m)) * q ^ 2 := by
    rw [heq]
    ring
  exact (exists_sq_iff_of_eq_mul_sq hq0 heqneg).symm

/-- First dependence disjunct via `√k`: if `u² = k` in `Fcyc` and `e`
is odd, `k^e` is a fourth power in `Fcyc` iff `quarticArith l k`.
(T-4(ii) on the root `u^e`, odd-power preservation, Phase 72.) -/
theorem exists_pow_four_algebraMap_pow_iff_quarticArith {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k0 : ℤ} (hk0 : k0 ≠ 0) {u : Fcyc m n k0}
    (hu : u ^ 2 = algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ))) (hu0 : u ≠ 0)
    {e : ℕ} (he : Odd e) :
    (∃ c : Fcyc m n k0,
      algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ e) = c ^ 4) ↔
      quarticArith (Nat.lcm m n) k0 := by
  have ht2 : (u ^ e) ^ 2 =
      algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ e) := by
    rw [← pow_mul, mul_comm e 2, pow_mul, hu, map_pow]
  have hstep := exists_pow_four_eq_iff_of_sq_eq ht2
  have hodd1 : (∃ y : Fcyc m n k0, y ^ 2 = u ^ e) ↔
      ∃ y : Fcyc m n k0, y ^ 2 = u :=
    exists_sq_pow_iff_of_odd_field hu0 he
  have hodd2 : (∃ y : Fcyc m n k0, y ^ 2 = -(u ^ e)) ↔
      ∃ y : Fcyc m n k0, y ^ 2 = -u := by
    rw [← he.neg_pow]
    exact exists_sq_pow_iff_of_odd_field (neg_ne_zero.mpr hu0) he
  exact hstep.trans ((or_congr hodd1 hodd2).trans
    (exists_sq_or_neg_iff_quarticArith hm hn hk0 hu hu0))

/-- **Case A `Dep₁`** (`e_m` even, `e_n` odd): `Dep₁ ↔ quarticArith l k`,
with no `hkdvd` hypothesis (Phase 72 needed `(sqfInt k).natAbs ∣
oddPart(l)`; here `Dep₁` itself forces `√k ∈ Fcyc`, and the converse
uses `quarticArith ⇒ D(k)` at `4 ∣ 2l`). -/
theorem dep1_iff_quarticArith_of_even_odd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} (hk0 : k0 ≠ 0) (heven_m : Even (Nat.lcm m n / m))
    (hodd_n : Odd (Nat.lcm m n / n)) (h4 : 4 ∣ 2 * Nat.lcm m n) :
    (∃ c : Fcyc m n k0,
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      quarticArith (Nat.lcm m n) k0 := by
  classical
  have habsorb : (∃ c : Fcyc m n k0,
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      ∃ c : Fcyc m n k0,
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4 :=
    exists_pow_four_or_mul_iff_of_pow_four
      (exists_pow_four_algebraMap_four_pow_of_even heven_m)
  rw [habsorb]
  constructor
  · intro hdep
    have ha2sq : ∃ y : Fcyc m n k0, y ^ 2 =
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) := by
      obtain ⟨c, hc⟩ := hdep
      refine ⟨c ^ 2, ?_⟩
      have e4 : (c ^ 2) ^ 2 = c ^ 4 := by rw [← pow_mul]
      rw [e4]
      exact hc.symm
    have hDk := (exists_sq_algebraMap_pow_iff_dvd hm hn hk0 hodd_n).mp ha2sq
    obtain ⟨u, hu, hu0⟩ := exists_sq_algebraMap_of_dvd hm hn hk0 hDk
    exact (exists_pow_four_algebraMap_pow_iff_quarticArith hm hn hk0 hu hu0
      hodd_n).mp hdep
  · intro hq
    have hDk := dvd_of_quarticArith h4 hq
    obtain ⟨u, hu, hu0⟩ := exists_sq_algebraMap_of_dvd hm hn hk0 hDk
    exact (exists_pow_four_algebraMap_pow_iff_quarticArith hm hn hk0 hu hu0
      hodd_n).mpr hq

/-- **Case A `Dep₂`** (`e_m` even, `e_n` odd):
`Dep₂ ↔ D(k) ∨ D(-k)`.  Absorption reduces to `a₂²` a fourth power;
T-4(ii) reduces that to `±a₂` a square; odd-power preservation and
(T-sq) finish.  This evaluates `Dep₂` also when `√k ∉ Fcyc`. -/
theorem dep2_iff_dvd_or_dvd_of_even_odd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} (hk0 : k0 ≠ 0) (heven_m : Even (Nat.lcm m n / m))
    (hodd_n : Odd (Nat.lcm m n / n)) :
    (∃ c : Fcyc m n k0,
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 ∨
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      ((quadDisc (sqfInt k0)).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-k0))).natAbs ∣ 2 * Nat.lcm m n) := by
  classical
  have habsorb : (∃ c : Fcyc m n k0,
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 ∨
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      ∃ c : Fcyc m n k0,
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 :=
    exists_pow_four_or_mul_iff_of_pow_four
      (exists_pow_four_algebraMap_four_pow_of_even heven_m)
  rw [habsorb]
  have hT4 := exists_pow_four_eq_iff_of_sq_eq (F := Fcyc m n k0)
    (a := (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2)
    (u := algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) rfl
  rw [hT4]
  exact or_congr (exists_sq_algebraMap_pow_iff_dvd hm hn hk0 hodd_n)
    (exists_sq_neg_algebraMap_pow_iff_dvd hm hn hk0 hodd_n)

/-- **Case B `Dep₂`** (`e_n` even): `Dep₂` always holds, since `a₂`
is the rational square `v²` with `v = k^{e_n/2} ∈ ℚ`, and
`v⁴ = a₂²`. -/
theorem dep2_of_even {m n : ℕ} {k0 : ℤ} (heven_n : Even (Nat.lcm m n / n)) :
    ∃ c : Fcyc m n k0,
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 ∨
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m)) := by
  obtain ⟨j, hj⟩ := heven_n
  have hv2 : (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ j)) ^ 2 =
      algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) := by
    rw [← map_pow]
    congr 1
    rw [← pow_mul, mul_comm j 2, two_mul, ← hj]
  refine ⟨algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ j), Or.inl ?_⟩
  rw [← hv2, ← pow_mul]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Case B `Dep₁`** (`e_m` odd — unused — and `e_n` even):
`Dep₁ ↔ D(v) ∨ D(-v) ∨ D(J) ∨ D(-J)` where `v = k^{e_n/2}` and
`J = v·2^{e_m}`.  T-4(ii) on the rational roots `v` of `a₂` and
`v/2^{e_m}` of `a₂/a₁`, plus (T-sq) and rational-square scaling. -/
theorem dep1_iff_dvd_of_odd_even {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} (hk0 : k0 ≠ 0) (heven_n : Even (Nat.lcm m n / n)) :
    (∃ c : Fcyc m n k0,
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      ((quadDisc (sqfInt (k0 ^ (Nat.lcm m n / n / 2)))).natAbs ∣
          2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k0 ^ (Nat.lcm m n / n / 2))))).natAbs ∣
          2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (k0 ^ (Nat.lcm m n / n / 2) *
          (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k0 ^ (Nat.lcm m n / n / 2) *
          (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) := by
  classical
  obtain ⟨j, hj⟩ := heven_n
  have hj2 : Nat.lcm m n / n / 2 = j := by omega
  have ha1ne : algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr
      (pow_ne_zero _ (by norm_num))
  have ha1eq : algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) =
      (algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m))) ^ 2 :=
    algebraMap_four_pow_eq_sq _
  have hv2 : (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ j)) ^ 2 =
      algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) := by
    rw [← map_pow]
    congr 1
    rw [← pow_mul, mul_comm j 2, two_mul, ← hj]
  have hw2 : (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ j) /
        algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m))) ^ 2 =
      algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) /
        algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) := by
    rw [div_pow, hv2, ← ha1eq]
  have hcast : (((k0 ^ j : ℤ)) : ℚ) = ((k0 : ℤ) : ℚ) ^ j := by simp
  have hdisj1 : (∃ c : Fcyc m n k0,
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4) ↔
      ((quadDisc (sqfInt (k0 ^ (Nat.lcm m n / n / 2)))).natAbs ∣
          2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k0 ^ (Nat.lcm m n / n / 2))))).natAbs ∣
          2 * Nat.lcm m n) := by
    have hv_sq : (∃ y : Fcyc m n k0, y ^ 2 =
          algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ j)) ↔
        (quadDisc (sqfInt (k0 ^ (Nat.lcm m n / n / 2)))).natAbs ∣
          2 * Nat.lcm m n := by
      rw [hj2, ← hcast]
      exact exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond (k := k0)
        hm hn (pow_ne_zero j hk0)
    have hv_negsq : (∃ y : Fcyc m n k0, y ^ 2 =
          -(algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ j))) ↔
        (quadDisc (sqfInt (-(k0 ^ (Nat.lcm m n / n / 2))))).natAbs ∣
          2 * Nat.lcm m n := by
      have hcastneg : (((-(k0 ^ j) : ℤ)) : ℚ) =
          -(((k0 : ℤ) : ℚ) ^ j) := by simp
      rw [hj2, ← map_neg, ← hcastneg]
      exact exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond (k := k0)
        hm hn (neg_ne_zero.mpr (pow_ne_zero j hk0))
    exact (exists_pow_four_eq_iff_of_sq_eq hv2).trans
      (or_congr hv_sq hv_negsq)
  have hdisj2 : (∃ c : Fcyc m n k0,
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      ((quadDisc (sqfInt (k0 ^ (Nat.lcm m n / n / 2) *
          (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k0 ^ (Nat.lcm m n / n / 2) *
          (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) := by
    have hdiv : (∃ c : Fcyc m n k0,
          algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
            c ^ 4 * algebraMap ℚ (Fcyc m n k0)
              ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
        ∃ c : Fcyc m n k0,
          algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) /
            algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) = c ^ 4 := by
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [hc]
        exact mul_div_cancel_right₀ _ ha1ne
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [← hc, div_mul_cancel₀ _ ha1ne]
    have hwF : algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ j) /
          algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m)) =
        algebraMap ℚ (Fcyc m n k0)
          ((((k0 : ℤ) : ℚ) ^ j) / ((2 : ℚ) ^ (Nat.lcm m n / m))) :=
      (map_div₀ _ _ _).symm
    have hw_sq : (∃ y : Fcyc m n k0, y ^ 2 =
          algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ j) /
            algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m))) ↔
        (quadDisc (sqfInt (k0 ^ (Nat.lcm m n / n / 2) *
          (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n := by
      rw [hj2, hwF, ← hcast]
      exact exists_sq_algebraMap_div_pow_two_iff_dvd hm hn (k0 := k0)
        (pow_ne_zero j hk0) (Nat.lcm m n / m)
    have hw_negsq : (∃ y : Fcyc m n k0, y ^ 2 =
          -(algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ j) /
            algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m)))) ↔
        (quadDisc (sqfInt (-(k0 ^ (Nat.lcm m n / n / 2) *
          (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n := by
      rw [hj2, hwF, ← hcast]
      exact exists_sq_neg_algebraMap_div_pow_two_iff_dvd hm hn (k0 := k0)
        (pow_ne_zero j hk0) (Nat.lcm m n / m)
    exact hdiv.trans ((exists_pow_four_eq_iff_of_sq_eq hw2).trans
      (or_congr hw_sq hw_negsq))
  have hdistr : (∃ c : Fcyc m n k0,
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      ((∃ c : Fcyc m n k0,
          algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
            c ^ 4) ∨
        (∃ c : Fcyc m n k0,
          algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
            c ^ 4 * algebraMap ℚ (Fcyc m n k0)
              ((4 : ℚ) ^ (Nat.lcm m n / m)))) := by
    constructor
    · rintro ⟨c, hc | hc⟩
      · exact Or.inl ⟨c, hc⟩
      · exact Or.inr ⟨c, hc⟩
    · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
      · exact ⟨c, Or.inl hc⟩
      · exact ⟨c, Or.inr hc⟩
  exact hdistr.trans ((or_congr hdisj1 hdisj2).trans or_assoc)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Case C `Dep₂`** (`e_m`, `e_n` odd — only `e_n` odd is used):
`Dep₂ ↔ D(k) ∨ D(-k) ∨ D(J₂) ∨ D(-J₂)` where `J₂ = k^{e_n}·2^{e_m}`.
T-4(ii) on the roots `a₂` (first disjunct) and `a₂/2^{e_m}` (second
disjunct), odd-power preservation, (T-sq), and rational-square
scaling to `J₂`. -/
theorem dep2_iff_dvd_of_odd_odd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} (hk0 : k0 ≠ 0) (hodd_n : Odd (Nat.lcm m n / n)) :
    (∃ c : Fcyc m n k0,
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 ∨
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      ((quadDisc (sqfInt k0)).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-k0))).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (k0 ^ (Nat.lcm m n / n) *
          (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k0 ^ (Nat.lcm m n / n) *
          (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) := by
  classical
  have ha1ne : algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr
      (pow_ne_zero _ (by norm_num))
  have ha1eq : algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) =
      (algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m))) ^ 2 :=
    algebraMap_four_pow_eq_sq _
  have hcast : (((k0 ^ (Nat.lcm m n / n) : ℤ)) : ℚ) =
      ((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n) := by simp
  have hdisj1 : (∃ c : Fcyc m n k0,
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4) ↔
      ((quadDisc (sqfInt k0)).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-k0))).natAbs ∣ 2 * Nat.lcm m n) := by
    have hT4 := exists_pow_four_eq_iff_of_sq_eq (F := Fcyc m n k0)
      (a := (algebraMap ℚ (Fcyc m n k0)
        (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2)
      (u := algebraMap ℚ (Fcyc m n k0)
        (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) rfl
    exact hT4.trans (or_congr
      (exists_sq_algebraMap_pow_iff_dvd hm hn hk0 hodd_n)
      (exists_sq_neg_algebraMap_pow_iff_dvd hm hn hk0 hodd_n))
  have hdisj2 : (∃ c : Fcyc m n k0,
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      ((quadDisc (sqfInt (k0 ^ (Nat.lcm m n / n) *
          (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k0 ^ (Nat.lcm m n / n) *
          (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) := by
    have hdiv : (∃ c : Fcyc m n k0,
          (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
            c ^ 4 * algebraMap ℚ (Fcyc m n k0)
              ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
        ∃ c : Fcyc m n k0,
          (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 /
            algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) = c ^ 4 := by
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [hc]
        exact mul_div_cancel_right₀ _ ha1ne
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [← hc, div_mul_cancel₀ _ ha1ne]
    have ht2 : (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) /
          algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m))) ^ 2 =
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 /
          algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) := by
      rw [div_pow, ← ha1eq]
    have htF : algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) /
          algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m)) =
        algebraMap ℚ (Fcyc m n k0)
          ((((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) / ((2 : ℚ) ^ (Nat.lcm m n / m))) :=
      (map_div₀ _ _ _).symm
    have ht_sq : (∃ y : Fcyc m n k0, y ^ 2 =
          algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) /
            algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m))) ↔
        (quadDisc (sqfInt (k0 ^ (Nat.lcm m n / n) *
          (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n := by
      rw [htF, ← hcast]
      exact exists_sq_algebraMap_div_pow_two_iff_dvd hm hn (k0 := k0)
        (pow_ne_zero _ hk0) (Nat.lcm m n / m)
    have ht_negsq : (∃ y : Fcyc m n k0, y ^ 2 =
          -(algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) /
            algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m)))) ↔
        (quadDisc (sqfInt (-(k0 ^ (Nat.lcm m n / n) *
          (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n := by
      rw [htF, ← hcast]
      exact exists_sq_neg_algebraMap_div_pow_two_iff_dvd hm hn (k0 := k0)
        (pow_ne_zero _ hk0) (Nat.lcm m n / m)
    exact hdiv.trans ((exists_pow_four_eq_iff_of_sq_eq ht2).trans
      (or_congr ht_sq ht_negsq))
  have hdistr : (∃ c : Fcyc m n k0,
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 ∨
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      ((∃ c : Fcyc m n k0,
          (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
            c ^ 4) ∨
        (∃ c : Fcyc m n k0,
          (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
            c ^ 4 * algebraMap ℚ (Fcyc m n k0)
              ((4 : ℚ) ^ (Nat.lcm m n / m)))) := by
    constructor
    · rintro ⟨c, hc | hc⟩
      · exact Or.inl ⟨c, hc⟩
      · exact Or.inr ⟨c, hc⟩
    · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
      · exact ⟨c, Or.inl hc⟩
      · exact ⟨c, Or.inr hc⟩
  exact hdistr.trans ((or_congr hdisj1 hdisj2).trans or_assoc)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Case C `Dep₁`** (`e_m`, `e_n` odd):
`Dep₁ ↔ quarticArith l k ∨ quarticArith l (4k)`.
`Dep₁` forces `a₂` a square, hence `√k =: u ∈ Fcyc`.  The first
disjunct is the `√√k` test (`quarticArith l k`, as in Case A); the
second has root `u^{e_n}/2^{e_m}`, which differs from `2u` by a
square (`exists_sq_div_pow_two_iff_both`), giving the quartic test
for `(2u)² = 4k`.  Conversely each quartic disjunct implies `D(k)`
at `4 ∣ 2l` (using `sqfInt (4k) = sqfInt k`), hence `u ∈ Fcyc`. -/
theorem dep1_iff_quarticArith_or_of_odd_odd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} (hk0 : k0 ≠ 0) (hodd_m : Odd (Nat.lcm m n / m))
    (hodd_n : Odd (Nat.lcm m n / n)) (h4 : 4 ∣ 2 * Nat.lcm m n) :
    (∃ c : Fcyc m n k0,
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4 * algebraMap ℚ (Fcyc m n k0)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      (quarticArith (Nat.lcm m n) k0 ∨
        quarticArith (Nat.lcm m n) (4 * k0)) := by
  classical
  have ha1ne : algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr
      (pow_ne_zero _ (by norm_num))
  have ha1eq : algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) =
      (algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m))) ^ 2 :=
    algebraMap_four_pow_eq_sq _
  have hsqf4 : sqfInt (4 * k0) = sqfInt k0 := by
    have e4 : (4 : ℤ) * k0 = k0 * (2 : ℤ) ^ 2 := by ring
    rw [e4]
    exact sqfInt_mul_sq (by norm_num)
  have hsFeq : algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m)) =
      (2 : Fcyc m n k0) ^ (Nat.lcm m n / m) := by simp
  have h2Fne : (2 : Fcyc m n k0) ≠ 0 := by simp
  constructor
  · -- Forward: `Dep₁` forces `√k ∈ Fcyc`.
    intro hdep
    have ha2sq : ∃ y : Fcyc m n k0, y ^ 2 =
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) := by
      obtain ⟨c, hc | hc⟩ := hdep
      · refine ⟨c ^ 2, ?_⟩
        have e4 : (c ^ 2) ^ 2 = c ^ 4 := by rw [← pow_mul]
        rw [e4]
        exact hc.symm
      · refine ⟨c ^ 2 * algebraMap ℚ (Fcyc m n k0)
          ((2 : ℚ) ^ (Nat.lcm m n / m)), ?_⟩
        have e4 : (c ^ 2) ^ 2 = c ^ 4 := by rw [← pow_mul]
        rw [mul_pow, e4, ← ha1eq]
        exact hc.symm
    have hDk := (exists_sq_algebraMap_pow_iff_dvd hm hn hk0 hodd_n).mp ha2sq
    obtain ⟨u, hu, hu0⟩ := exists_sq_algebraMap_of_dvd hm hn hk0 hDk
    have ht2 : (u ^ (Nat.lcm m n / n)) ^ 2 =
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) := by
      rw [← pow_mul, mul_comm (Nat.lcm m n / n) 2, pow_mul, hu, map_pow]
    obtain ⟨c, hc | hc⟩ := hdep
    · exact Or.inl
        ((exists_pow_four_algebraMap_pow_iff_quarticArith hm hn hk0 hu hu0
          hodd_n).mp ⟨c, hc⟩)
    · -- Second disjunct: root `u^{e_n}/2^{e_m}`, scaled to `2u`.
      have hfourdiv : ∃ c : Fcyc m n k0,
          algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) /
            algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) = c ^ 4 :=
        ⟨c, by rw [hc]; exact mul_div_cancel_right₀ _ ha1ne⟩
      have hw2 : (u ^ (Nat.lcm m n / n) /
            algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m))) ^ 2 =
          algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) /
            algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) := by
        rw [div_pow, ht2, ← ha1eq]
      have hw_or := (exists_pow_four_eq_iff_of_sq_eq hw2).mp hfourdiv
      rw [hsFeq] at hw_or
      have hboth := exists_sq_div_pow_two_iff_both (F := Fcyc m n k0)
        hu0 h2Fne hodd_m hodd_n
      have h2u_or : (∃ y : Fcyc m n k0, y ^ 2 = 2 * u) ∨
          (∃ y : Fcyc m n k0, y ^ 2 = -(2 * u)) := by
        rcases hw_or with h | h
        · exact Or.inl (hboth.1.mp h)
        · exact Or.inr (hboth.2.mp h)
      have hKne : (4 * k0 : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hk0
      have hu2 : (2 * u) ^ 2 =
          algebraMap ℚ (Fcyc m n k0) ((((4 * k0 : ℤ))) : ℚ) := by
        rw [show (2 * u) ^ 2 = (4 : Fcyc m n k0) * (u ^ 2) by ring, hu]
        simp
      have hu20 : (2 * u) ≠ 0 := mul_ne_zero h2Fne hu0
      exact Or.inr
        ((exists_sq_or_neg_iff_quarticArith hm hn hKne hu2 hu20).mp h2u_or)
  · -- Backward: each quartic disjunct gives `D(k)`, hence `u ∈ Fcyc`.
    intro hq
    have hDk : (quadDisc (sqfInt k0)).natAbs ∣ 2 * Nat.lcm m n := by
      rcases hq with hq | hq
      · exact dvd_of_quarticArith h4 hq
      · have hd := dvd_of_quarticArith h4 hq
        rwa [hsqf4] at hd
    obtain ⟨u, hu, hu0⟩ := exists_sq_algebraMap_of_dvd hm hn hk0 hDk
    have ht2 : (u ^ (Nat.lcm m n / n)) ^ 2 =
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) := by
      rw [← pow_mul, mul_comm (Nat.lcm m n / n) 2, pow_mul, hu, map_pow]
    have hw2 : (u ^ (Nat.lcm m n / n) /
          algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m))) ^ 2 =
        algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) /
          algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) := by
      rw [div_pow, ht2, ← ha1eq]
    rcases hq with hq | hq
    · obtain ⟨c, hc⟩ :=
        (exists_pow_four_algebraMap_pow_iff_quarticArith hm hn hk0 hu hu0
          hodd_n).mpr hq
      exact ⟨c, Or.inl hc⟩
    · -- `quarticArith l (4k)`: `2u` test, scaled back to the root.
      have hKne : (4 * k0 : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hk0
      have hu2 : (2 * u) ^ 2 =
          algebraMap ℚ (Fcyc m n k0) ((((4 * k0 : ℤ))) : ℚ) := by
        rw [show (2 * u) ^ 2 = (4 : Fcyc m n k0) * (u ^ 2) by ring, hu]
        simp
      have hu20 : (2 * u) ≠ 0 := mul_ne_zero h2Fne hu0
      have h2u_or := (exists_sq_or_neg_iff_quarticArith hm hn hKne hu2 hu20).mpr hq
      have hboth := exists_sq_div_pow_two_iff_both (F := Fcyc m n k0)
        hu0 h2Fne hodd_m hodd_n
      have hw_or : (∃ y : Fcyc m n k0, y ^ 2 =
            u ^ (Nat.lcm m n / n) /
              algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m))) ∨
          (∃ y : Fcyc m n k0, y ^ 2 =
            -(u ^ (Nat.lcm m n / n) /
              algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (Nat.lcm m n / m)))) := by
        rw [hsFeq]
        rcases h2u_or with h | h
        · exact Or.inl (hboth.1.mpr h)
        · exact Or.inr (hboth.2.mpr h)
      obtain ⟨c, hc⟩ := (exists_pow_four_eq_iff_of_sq_eq hw2).mpr hw_or
      refine ⟨c, Or.inr ?_⟩
      rw [← hc, div_mul_cancel₀ _ ha1ne]

/-- **The arithmetic second factor at `s = 2`.** Built only from
`Even`/`Odd` of `l/m`, `l/n` and (T-sq) divisibility conditions
`|disc(sqfInt a)| ∣ 2l` for explicit integers `a`, plus the
`quarticArith` predicates of Phase 72 shape.  No existential over
`Fcyc` occurs.

Case table (see file header): branch 1 is `(0,1)`, branch 2 is
`(1,0)`, branch 3 is `(1,1)`; the final `1` is unreachable at
`s = 2` for squarefree `m, n` (both exponents cannot be even when
`v₂(l) = 1`). -/
noncomputable def d2SecondArith (m n : ℕ) (k : ℤ) : ℕ :=
  if Even (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n) then
    (if quarticArith (Nat.lcm m n) k then 1
     else if ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n) then 2
     else 4)
  else if Odd (Nat.lcm m n / m) ∧ Even (Nat.lcm m n / n) then
    (if ((quadDisc (sqfInt (k ^ (Nat.lcm m n / n / 2)))).natAbs ∣
          2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n / 2))))).natAbs ∣
          2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (k ^ (Nat.lcm m n / n / 2) *
          (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n / 2) *
          (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) then 1
     else 2)
  else if Odd (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n) then
    (if (quarticArith (Nat.lcm m n) k ∨
        quarticArith (Nat.lcm m n) (4 * k)) then 1
     else if ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
          (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
          (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) then 2
     else 4)
  else 1

/-- **Fully arithmetic `d₂`.** At `s = 1` the (T-sq) test `D(k)`; at
`s = 2` Phase 71's arithmetic first factor times `d2SecondArith`.
No existential over `Fcyc` occurs anywhere. -/
noncomputable def d2arith (m n : ℕ) (k : ℤ) : ℕ :=
  if (2 * Nat.lcm m n).factorization 2 = 1 then
    (if (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n then 1 else 2)
  else
    (if Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n then 1 else 2) *
      d2SecondArith m n k

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Headline: fully arithmetic degree formula.** For squarefree
`m, n ≠ 0`, `k ≠ 0`, under Phase 69's hypothesis `hr`:
`[K_{m,n} : ℚ] = φ(2l) · l_odd · gcd_odd · d2arith m n k`, where
`d2arith` is the explicit arithmetic expression above — the
`Dep₁`/`Dep₂` existentials of Phase 71's `s = 2` branch are fully
evaluated in every squarefree parity case at `s = 2` (Cases A/B/C
of the file header), with no residual named predicate. -/
theorem finrank_KMN_eq_arithComplete {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient *
        ((Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) *
          (Nat.gcd m n / 2 ^ ((Nat.gcd m n).factorization 2))) *
        d2arith m n k := by
  classical
  rw [finrank_KMN_eq_arith_uncond hm hn hm_sq hn_sq hk hr]
  rcases factorization_two_mul_lcm_cases hm hn hm_sq hn_sq with
    ⟨hs1, -⟩ | ⟨hs2, -⟩
  · -- `s = 1`: both sides are the (T-sq) test `D(k)`.
    have hd2 : d2arith m n k =
        (if (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n then 1 else 2) := by
      unfold d2arith
      rw [ite_eq_left hs1]
    rw [hd2, ite_eq_left hs1]
  · -- `s = 2`: evaluate `Dep₁`/`Dep₂` by parity case.
    have hsne : ¬ (2 * Nat.lcm m n).factorization 2 = 1 := by
      rw [hs2]; norm_num
    have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
    have hd2 : d2arith m n k =
        (if Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n then 1 else 2) *
          d2SecondArith m n k := by
      unfold d2arith
      rw [ite_eq_right hsne]
    have hmul2 : (2 * Nat.lcm m n).factorization 2 =
        1 + (Nat.lcm m n).factorization 2 := by
      rw [Nat.factorization_mul (by norm_num) hl_ne]
      simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
    have hl1 : (Nat.lcm m n).factorization 2 = 1 := by omega
    have h4dvd : 4 ∣ 2 * Nat.lcm m n := by
      have h := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
        (mul_ne_zero (by norm_num) hl_ne)).mpr
        (show 2 ≤ (2 * Nat.lcm m n).factorization 2 by rw [hs2])
      simpa using h
    have hmle : m.factorization 2 ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hm).mp hm_sq 2
    have hnle : n.factorization 2 ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hn).mp hn_sq 2
    have hlmax : (Nat.lcm m n).factorization 2 =
        max (m.factorization 2) (n.factorization 2) := by
      rw [Nat.factorization_lcm hm hn]
      simp [Finsupp.sup_apply]
    have hm01 : m.factorization 2 = 0 ∨ m.factorization 2 = 1 := by omega
    have hn01 : n.factorization 2 = 0 ∨ n.factorization 2 = 1 := by omega
    rw [hd2, ite_eq_right hsne]
    rcases hm01 with hm0 | hm1 <;> rcases hn01 with hn0 | hn1
    · -- `(0,0)` is impossible at `s = 2`.
      exfalso
      rw [hm0, hn0] at hlmax
      simp at hlmax
      omega
    · -- Case A `(0,1)`: `e_m` even, `e_n` odd.
      have heven_m : Even (Nat.lcm m n / m) :=
        (even_div_iff_factorization_lt hm hl_ne (Nat.dvd_lcm_left m n)).mpr
          (by rw [hm0, hl1]; norm_num)
      have hodd_n : Odd (Nat.lcm m n / n) :=
        Nat.not_even_iff_odd.mp (fun hev =>
          absurd ((even_div_iff_factorization_lt hn hl_ne
            (Nat.dvd_lcm_right m n)).mp hev) (by rw [hn1, hl1]; norm_num))
      have hDep1 := dep1_iff_quarticArith_of_even_odd hm hn hk heven_m hodd_n
        h4dvd
      have hDep2 := dep2_iff_dvd_or_dvd_of_even_odd hm hn hk heven_m hodd_n
      have hsecond : d2SecondArith m n k =
          (if quarticArith (Nat.lcm m n) k then 1
           else if ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n) then 2
           else 4) := by
        unfold d2SecondArith
        rw [ite_eq_left ⟨heven_m, hodd_n⟩]
      rw [hsecond]
      simp only [hDep1, hDep2]
    · -- Case B `(1,0)`: `e_m` odd, `e_n` even.
      have hodd_m : Odd (Nat.lcm m n / m) :=
        Nat.not_even_iff_odd.mp (fun hev =>
          absurd ((even_div_iff_factorization_lt hm hl_ne
            (Nat.dvd_lcm_left m n)).mp hev) (by rw [hm1, hl1]; norm_num))
      have heven_n : Even (Nat.lcm m n / n) :=
        (even_div_iff_factorization_lt hn hl_ne (Nat.dvd_lcm_right m n)).mpr
          (by rw [hn0, hl1]; norm_num)
      have hDep1 := dep1_iff_dvd_of_odd_even hm hn hk heven_n
      have hDep2true := dep2_of_even (k0 := k) heven_n
      have hsecond : d2SecondArith m n k =
          (if ((quadDisc (sqfInt (k ^ (Nat.lcm m n / n / 2)))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n / 2))))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (k ^ (Nat.lcm m n / n / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣
                2 * Nat.lcm m n) then 1
           else 2) := by
        unfold d2SecondArith
        rw [ite_eq_right (fun h => (Nat.not_even_iff_odd.mpr hodd_m) h.1),
          ite_eq_left ⟨hodd_m, heven_n⟩]
      rw [hsecond]
      simp only [hDep1]
      by_cases ha : ((quadDisc (sqfInt (k ^ (Nat.lcm m n / n / 2)))).natAbs ∣
            2 * Nat.lcm m n ∨
          (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n / 2))))).natAbs ∣
            2 * Nat.lcm m n ∨
          (quadDisc (sqfInt (k ^ (Nat.lcm m n / n / 2) *
            (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
          (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n / 2) *
            (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n)
      · rw [ite_eq_left ha, ite_eq_left ha]
      · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_left hDep2true]
    · -- Case C `(1,1)`: `e_m`, `e_n` both odd.
      have hodd_m : Odd (Nat.lcm m n / m) :=
        Nat.not_even_iff_odd.mp (fun hev =>
          absurd ((even_div_iff_factorization_lt hm hl_ne
            (Nat.dvd_lcm_left m n)).mp hev) (by rw [hm1, hl1]; norm_num))
      have hodd_n : Odd (Nat.lcm m n / n) :=
        Nat.not_even_iff_odd.mp (fun hev =>
          absurd ((even_div_iff_factorization_lt hn hl_ne
            (Nat.dvd_lcm_right m n)).mp hev) (by rw [hn1, hl1]; norm_num))
      have hDep1 := dep1_iff_quarticArith_or_of_odd_odd hm hn hk hodd_m hodd_n
        h4dvd
      have hDep2 := dep2_iff_dvd_of_odd_odd hm hn hk hodd_n
      have hsecond : d2SecondArith m n k =
          (if (quarticArith (Nat.lcm m n) k ∨
              quarticArith (Nat.lcm m n) (4 * k)) then 1
           else if ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
                (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
                (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣
                2 * Nat.lcm m n) then 2
           else 4) := by
        unfold d2SecondArith
        rw [ite_eq_right (fun h => (Nat.not_even_iff_odd.mpr hodd_m) h.1),
          ite_eq_right (fun h => (Nat.not_even_iff_odd.mpr hodd_n) h.2),
          ite_eq_left ⟨hodd_m, hodd_n⟩]
      rw [hsecond]
      simp only [hDep1, hDep2]

/-- **Corollary at `s = 2`.** Unfolding of `d2arith` in the `s = 2`
branch: first factor times `d2SecondArith`. -/
theorem finrank_KMN_eq_arithComplete_of_factorization_two_eq_two {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ))
    (hs : (2 * Nat.lcm m n).factorization 2 = 2) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient *
        ((Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) *
          (Nat.gcd m n / 2 ^ ((Nat.gcd m n).factorization 2))) *
        ((if Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n then 1 else 2) *
          d2SecondArith m n k) := by
  rw [finrank_KMN_eq_arithComplete hm hn hm_sq hn_sq hk hr]
  unfold d2arith
  rw [ite_eq_right (by rw [hs]; norm_num)]

end ProofGen.Erdos479
