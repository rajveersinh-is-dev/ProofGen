module

public import ProofGen.Erdos479.Phase240K2MNDegree
public import ProofGen.Erdos479.Phase239K2MN
public import ProofGen.Erdos479.Phase86LevelResiduals
public import ProofGen.Erdos479.Phase73ArithComplete

/-!
# Erdős Problem 479: Phase 240 (arithmetic) — base-2 arithmetic `2`-part `d2arithTwo`

Base-2 analogue of the arithmetic `2`-part chain (`d2arith`,
`finrank_KMN_eq_arithComplete`, Phases 70-73 / 81-86), on top of the
base-2 degree chain of `Phase240K2MNDegree`.

## Main results

* `d2arithTwo` : the explicit arithmetic expression for the `2`-step
  `d₂' = [Fcyc2⟮2^{e₂}, k^{e₂}⟯ : Fcyc2]`, `e₂ = l / 2^{v₂(l)}`.
* `exists_sq_fcyc2_iff_natAbs_quadDisc_sqfInt_dvd240` : the (T-sq)
  square test in `Fcyc2 = ℚ(ζ_l)` at base 2
  (`(quadDisc (sqfInt a)).natAbs ∣ l`).
* `d2prime_eq240` : the `2`-step degree equals `d2arithTwo`.
* `finrank_K2MN_eq_arithTwo240` : the headline
  `[K2MN : ℚ] = φ(l) · oddPart(l) · oddPart(gcd) · d2arithTwo`.

No infinitude claim is made: Erdős 479 is **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-! ## 1. The arithmetic `2`-part `d2arithTwo`

Base-2 mirror of `d2arith` (`Phase73ArithComplete.lean:914`): the
quartic tests of the base-4 expression collapse to the quadratic
tests `√2`, `√k`, `√(2k)` in `Fcyc2 = ℚ(ζ_l)`:

* `√2 ∈ Fcyc2 ↔ 8 ∣ l`,
* `√k ∈ Fcyc2 ↔ |quadDisc(sqfInt k)| ∣ l`,
* `√(2k) ∈ Fcyc2 ↔ |quadDisc(sqfInt (2k))| ∣ l`.

With `[2] = 1 ↔ 8 ∣ l` and `[k] = 1 ↔ |quadDisc (sqfInt k)| ∣ l` the
`2`-step is `2^(dim span{[2],[k]})` cut down by the parity of `m, n`. -/
noncomputable def d2arithTwo (m n : ℕ) (k : ℤ) : ℕ :=
  if ¬ 2 ∣ m ∧ ¬ 2 ∣ n then 1
  else if 2 ∣ m ∧ ¬ 2 ∣ n then (if 8 ∣ Nat.lcm m n then 1 else 2)
  else if ¬ 2 ∣ m ∧ 2 ∣ n then
    (if (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n then 1 else 2)
  else if 8 ∣ Nat.lcm m n then
    (if (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n then 1 else 2)
  else if (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n then 2
  else if (quadDisc (sqfInt (2 * k))).natAbs ∣ Nat.lcm m n then 2 else 4

/-! ## 2. The (T-sq) square test in `Fcyc2 = ℚ(ζ_l)`

Base-2 port of the bridge `Fcyc`-square-tests `↔` square roots in
`ℚ(ζ_{2l}) ⊆ ℂ` (`Phase71SquareTests.lean:1580-1662`) and of the
(T-sq) equivalence `exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond`
(`Phase71SquareTests.lean:2296`), with `2l → l` and
`zetaK ↦ zeta2K` (whose coercion to `ℂ` is `zeta2C l = (zetaC l)²`). -/

/-- Elements of `Fcyc2` coerce into `ℚ(ζ_l) ⊆ ℂ`. -/
theorem coe_mem_cycloAdj_zeta2C_of_mem_fcyc2 {m n : ℕ} {k : ℤ}
    {z : K2MN m n k} (hz : z ∈ Fcyc2 m n k) :
    ((z : ℂ)) ∈ cycloAdj (zeta2C (Nat.lcm m n)) := by
  have hz' : z ∈ IntermediateField.adjoin ℚ {zeta2K m n k} := hz
  have key : ∀ w : K2MN m n k, w ∈ IntermediateField.adjoin ℚ {zeta2K m n k} →
      ((w : ℂ)) ∈ cycloAdj (zeta2C (Nat.lcm m n)) := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw =>
        rw [Set.mem_singleton_iff] at hw
        subst hw
        have hv : ((zeta2K m n k : K2MN m n k) : ℂ) = zeta2C (Nat.lcm m n) := rfl
        rw [hv]
        exact IntermediateField.subset_adjoin ℚ ({zeta2C (Nat.lcm m n)} : Set ℂ)
          (Set.mem_singleton _)
    | algebraMap r =>
        exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ ihx ihy =>
        simpa using add_mem ihx ihy
    | inv x _ ihx =>
        simpa using inv_mem ihx
    | mul x y _ _ ihx ihy =>
        simpa using mul_mem ihx ihy
  exact key z hz'

/-- Elements of `ℚ(ζ_l) ⊆ ℂ` lift to `Fcyc2`. -/
theorem exists_fcyc2_val_eq_of_mem_cycloAdj {m n : ℕ} {k : ℤ} {x : ℂ}
    (hx : x ∈ cycloAdj (zeta2C (Nat.lcm m n))) :
    ∃ y : Fcyc2 m n k, (((y : K2MN m n k) : ℂ)) = x := by
  have hx' : x ∈ IntermediateField.adjoin ℚ {zeta2C (Nat.lcm m n)} := hx
  have key : ∀ w : ℂ, w ∈ IntermediateField.adjoin ℚ {zeta2C (Nat.lcm m n)} →
      ∃ y : Fcyc2 m n k, (((y : K2MN m n k) : ℂ)) = w := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw =>
        rw [Set.mem_singleton_iff] at hw
        subst hw
        refine ⟨⟨zeta2K m n k, IntermediateField.subset_adjoin ℚ
          ({zeta2K m n k} : Set (K2MN m n k)) (Set.mem_singleton _)⟩, ?_⟩
        rfl
    | algebraMap r =>
        refine ⟨algebraMap ℚ (Fcyc2 m n k) r, ?_⟩
        simp
    | add x y _ _ ihx ihy =>
        obtain ⟨u, hu⟩ := ihx
        obtain ⟨v, hv⟩ := ihy
        refine ⟨u + v, ?_⟩
        simp only [IntermediateField.coe_add, hu, hv]
    | inv x _ ihx =>
        obtain ⟨u, hu⟩ := ihx
        refine ⟨u⁻¹, ?_⟩
        simp only [IntermediateField.coe_inv, hu]
    | mul x y _ _ ihx ihy =>
        obtain ⟨u, hu⟩ := ihx
        obtain ⟨v, hv⟩ := ihy
        refine ⟨u * v, ?_⟩
        simp only [IntermediateField.coe_mul, hu, hv]
  exact key x hx'

/-- **Bridge (base 2).** Square roots of integers in `Fcyc2` are exactly
square roots in `cycloAdj (zeta2C l) ⊆ ℂ`. -/
theorem exists_sq_fcyc2_iff_mem_cycloAdj {m n : ℕ} {k : ℤ} {d : ℤ} :
    (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k) (d : ℚ)) ↔
      ∃ x ∈ cycloAdj (zeta2C (Nat.lcm m n)), x ^ 2 = (d : ℂ) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨((x : K2MN m n k) : ℂ), coe_mem_cycloAdj_zeta2C_of_mem_fcyc2 x.2, ?_⟩
    have h2 := congrArg (fun y : Fcyc2 m n k => (((y : K2MN m n k) : ℂ))) hx
    simp only [IntermediateField.coe_pow] at h2
    have hcast : ((algebraMap ℚ (Fcyc2 m n k) ((d : ℤ) : ℚ) : K2MN m n k) : ℂ) =
        (d : ℂ) := by simp
    rwa [hcast] at h2
  · rintro ⟨x, hxmem, hxsq⟩
    obtain ⟨y, hy⟩ := exists_fcyc2_val_eq_of_mem_cycloAdj hxmem
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, hy]
    rw [hxsq]
    simp

/-- **(T-sq) for `Fcyc2`, arbitrary integer radicand** (base-2 port of
`exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond`
with `2l → l`). -/
theorem exists_sq_fcyc2_iff_natAbs_quadDisc_sqfInt_dvd240 {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} {a : ℤ} (ha : a ≠ 0) :
    (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k) (a : ℚ)) ↔
      (quadDisc (sqfInt a)).natAbs ∣ Nat.lcm m n := by
  obtain ⟨t, ht⟩ := exists_sq_mul_sqfInt ha
  have ht0 : t ≠ 0 := fun h => ha (by rw [ht, h]; simp)
  have htQ : (a : ℚ) = ((sqfInt a : ℤ) : ℚ) * (((t : ℤ) : ℚ)) ^ 2 := by
    exact_mod_cast ht
  have hscale : (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k) (a : ℚ)) ↔
      ∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k) ((sqfInt a : ℤ) : ℚ) :=
    exists_sq_algebraMap_iff_of_mul_sq (by exact_mod_cast ht0) htQ
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  rw [hscale, exists_sq_fcyc2_iff_mem_cycloAdj]
  exact exists_sq_mem_cycloAdj_iff twoPartSqNecessity_proved hl (zeta2C_prim hl)
    (squarefree_sqfInt a) (sqfInt_ne_zero a)

/-- `√2 ∈ Fcyc2 ↔ 8 ∣ l` (`quadDisc 2 = 8`). -/
theorem exists_sq_fcyc2_two_iff240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} :
    (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k) (2 : ℚ)) ↔
      8 ∣ Nat.lcm m n := by
  have h := exists_sq_fcyc2_iff_natAbs_quadDisc_sqfInt_dvd240 hm hn
    (k := k) (a := 2) (by norm_num)
  have hsq : sqfInt (2 : ℤ) = 2 :=
    sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using Nat.prime_two.squarefree)
  rwa [hsq, quadDisc_two] at h

/-- `√k ∈ Fcyc2 ↔ |quadDisc (sqfInt k)| ∣ l`. -/
theorem exists_sq_fcyc2_k_iff240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hk : k ≠ 0) :
    (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k) (k : ℚ)) ↔
      (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n :=
  exists_sq_fcyc2_iff_natAbs_quadDisc_sqfInt_dvd240 hm hn hk

/-- `√(2k) ∈ Fcyc2 ↔ |quadDisc (sqfInt (2k))| ∣ l`. -/
theorem exists_sq_fcyc2_two_mul_k_iff240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hk : k ≠ 0) :
    (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k) (2 * k : ℚ)) ↔
      (quadDisc (sqfInt (2 * k))).natAbs ∣ Nat.lcm m n := by
  have h := exists_sq_fcyc2_iff_natAbs_quadDisc_sqfInt_dvd240 hm hn
    (k := k) (a := 2 * k) (by omega)
  have hcast : ((2 * k : ℤ) : ℚ) = (2 : ℚ) * (k : ℚ) := by push_cast; ring
  rwa [hcast] at h

/-! ## 3. Power relations for the `2`-primary generators

With `e₂ = l / 2^{v₂ l}` and `A = twoK^{e₂}`, `B = kK^{e₂}`:

* `A² = 2^{2e₂/m}`, `B² = k^{2e₂/n}` (so `A², B² ∈ ℚ`),
* `2e₂/m` is odd iff `m` is even, `2e₂/n` is odd iff `n` is even,
* `A ∈ Fcyc2` for odd `m`, `B ∈ Fcyc2` for odd `n`.
-/

section PowerRelations

/-- `l = lcm m n ≠ 0`. -/
theorem hl_ne_240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : Nat.lcm m n ≠ 0 := by
  simp [Nat.lcm_eq_zero_iff, hm, hn]

/-- `e₂ = l / 2^{v₂ l} ≠ 0`. -/
theorem e2_ne_zero_240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2) ≠ 0 := by
  have hl : Nat.lcm m n ≠ 0 := hl_ne_240 hm hn
  have h2pow : 2 ^ (Nat.lcm m n).factorization 2 ∣ Nat.lcm m n := Nat.ordProj_dvd _ 2
  exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl) h2pow)
    (pow_pos (by norm_num) _)).ne'

/-- `e₂ = l / 2^{v₂ l}` is odd. -/
theorem odd_e2_240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Odd (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) := by
  set l := Nat.lcm m n with hldef
  have hl : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have he2 : l / 2 ^ l.factorization 2 ≠ 0 := by
    have h2pow : 2 ^ l.factorization 2 ∣ l := Nat.ordProj_dvd _ 2
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl) h2pow)
      (pow_pos (by norm_num) _)).ne'
  have hfact0 : (l / 2 ^ l.factorization 2).factorization 2 = 0 := by
    rw [Nat.factorization_div (Nat.ordProj_dvd l 2), Finsupp.tsub_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.sub_self]
  rw [← Nat.not_even_iff_odd]
  intro hev
  have hpos : 0 < (l / 2 ^ l.factorization 2).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd he2 (even_iff_two_dvd.mp hev)
  rw [hfact0] at hpos
  exact lt_irrefl 0 hpos

/-- `(2 : ℕ).factorization p = 0` for `p ≠ 2`. -/
theorem factorization_two_of_ne {p : ℕ} (hp : p ≠ 2) : (2 : ℕ).factorization p = 0 := by
  rcases eq_or_ne p 1 with rfl | hp1
  · exact Nat.factorization_eq_zero_of_not_prime 2 Nat.not_prime_one
  · exact Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
      · exact hp1 h
      · exact hp h)

/-- `m ∣ 2·e₂` for squarefree `m`. -/
theorem dvd_two_mul_e2_240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hm_sq : Squarefree m) :
    m ∣ 2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) := by
  set l := Nat.lcm m n with hldef
  set s := l.factorization 2 with hsdef
  set e2 := l / 2 ^ s with he2def
  have hl : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have he2 : e2 ≠ 0 := by
    rw [he2def]
    exact e2_ne_zero_240 hm hn
  have h2e2 : 2 * e2 ≠ 0 := by positivity
  have hmle : ∀ p : ℕ, m.factorization p ≤ l.factorization p := by
    have h := (Nat.factorization_le_iff_dvd hm hl).mpr (Nat.dvd_lcm_left m n)
    exact fun p => h p
  have he2fact : ∀ p : ℕ, e2.factorization p = l.factorization p - s * (2 : ℕ).factorization p := by
    intro p
    rw [he2def, Nat.factorization_div (Nat.ordProj_dvd l 2), Finsupp.tsub_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hsdef]
  rw [← Nat.factorization_le_iff_dvd hm h2e2]
  intro p
  have h2e2fact : (2 * e2).factorization p =
      (2 : ℕ).factorization p + e2.factorization p := by
    rw [Nat.factorization_mul (by norm_num) he2, Finsupp.add_apply]
  rw [h2e2fact, he2fact p]
  by_cases hp2 : p = 2
  · subst hp2
    have hm2 : m.factorization 2 ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hm).mp hm_sq 2
    have hself : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    have he22 : e2.factorization 2 = 0 := by
      rw [he2fact 2, hsdef, hself, Nat.mul_one, Nat.sub_self]
    rw [hself, hsdef, Nat.mul_one, Nat.sub_self, Nat.add_zero]
    exact hm2
  · rw [factorization_two_of_ne hp2, Nat.zero_add, mul_zero, Nat.sub_zero]
    exact hmle p

/-- `2e₂/m` is odd when `m` is even (squarefree `m`). -/
theorem odd_two_mul_e2_div_m_of_dvd240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (h2m : 2 ∣ m) :
    Odd (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) := by
  obtain ⟨t, rfl⟩ := h2m
  have ht0 : t ≠ 0 := by rintro rfl; exact hm rfl
  have hmul : (2 * t) * (2 * (Nat.lcm (2 * t) n / 2 ^ ((Nat.lcm (2 * t) n).factorization 2)) /
      (2 * t)) = 2 * (Nat.lcm (2 * t) n / 2 ^ ((Nat.lcm (2 * t) n).factorization 2)) :=
    Nat.mul_div_cancel' (dvd_two_mul_e2_240 hm hn hm_sq)
  have htodd : Odd t := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    obtain ⟨c, hc⟩ := hev
    have h4 : (2 : ℕ) * 2 ∣ 2 * t := ⟨c, by rw [hc]; ring⟩
    have hu : IsUnit (2 : ℕ) := hm_sq 2 h4
    have h2 : (2 : ℕ) = 1 := Nat.isUnit_iff.mp hu
    omega
  have htel : t * (2 * (Nat.lcm (2 * t) n / 2 ^ ((Nat.lcm (2 * t) n).factorization 2)) /
      (2 * t)) = Nat.lcm (2 * t) n / 2 ^ ((Nat.lcm (2 * t) n).factorization 2) := by
    have h2 : 2 * (t * (2 * (Nat.lcm (2 * t) n / 2 ^ ((Nat.lcm (2 * t) n).factorization 2)) /
        (2 * t))) =
        2 * (Nat.lcm (2 * t) n / 2 ^ ((Nat.lcm (2 * t) n).factorization 2)) := by
      calc 2 * (t * (2 * (Nat.lcm (2 * t) n / 2 ^ ((Nat.lcm (2 * t) n).factorization 2)) /
            (2 * t))) =
          (2 * t) * (2 * (Nat.lcm (2 * t) n / 2 ^ ((Nat.lcm (2 * t) n).factorization 2)) /
            (2 * t)) := by ring
        _ = 2 * (Nat.lcm (2 * t) n / 2 ^ ((Nat.lcm (2 * t) n).factorization 2)) := hmul
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2
  have hodd := odd_e2_240 hm hn
  rw [← htel] at hodd
  exact (Nat.odd_mul.mp hodd).2

/-- `2e₂/m` is even when `m` is odd (squarefree `m`). -/
theorem even_two_mul_e2_div_m_of_not_dvd240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (h2m : ¬ 2 ∣ m) :
    Even (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) := by
  have hmodd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact h2m
  have hmul : m * (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) =
      2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) :=
    Nat.mul_div_cancel' (dvd_two_mul_e2_240 hm hn hm_sq)
  rcases Nat.even_or_odd
    (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) with hev | hodd
  · exact hev
  · exfalso
    have h1 : Odd (m * (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) :=
      Nat.odd_mul.mpr ⟨hmodd, hodd⟩
    rw [hmul] at h1
    exact (Nat.not_odd_iff_even.mpr (even_two.mul_right _)) h1

/-- `2e₂/n` is odd when `n` is even (squarefree `n`). -/
theorem odd_two_mul_e2_div_n_of_dvd240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hn_sq : Squarefree n) (h2n : 2 ∣ n) :
    Odd (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n) := by
  have h := odd_two_mul_e2_div_m_of_dvd240 hn hm hn_sq h2n
  rwa [Nat.lcm_comm n m] at h

/-- `2e₂/n` is even when `n` is odd (squarefree `n`). -/
theorem even_two_mul_e2_div_n_of_not_dvd240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hn_sq : Squarefree n) (h2n : ¬ 2 ∣ n) :
    Even (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n) := by
  have h := even_two_mul_e2_div_m_of_not_dvd240 hn hm hn_sq h2n
  rwa [Nat.lcm_comm n m] at h

/-- `(2^{1/m})^{e₂}` squared is the rational `2^{2e₂/m}`. -/
theorem twoK_pow_e2_sq240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (k : ℤ) :
    (twoK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))) ^ 2 =
      algebraMap ℚ (K2MN m n k)
        ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) := by
  set e2 := Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2) with he2def
  have hmul : m * (2 * e2 / m) = 2 * e2 := Nat.mul_div_cancel' (dvd_two_mul_e2_240 hm hn hm_sq)
  calc (twoK m n k ^ e2) ^ 2 = twoK m n k ^ (2 * e2) := by rw [pow_mul]; ring
    _ = (twoK m n k ^ m) ^ (2 * e2 / m) := by rw [← pow_mul, hmul]
    _ = (2 : K2MN m n k) ^ (2 * e2 / m) := by rw [twoK_pow hm k]
    _ = algebraMap ℚ (K2MN m n k) ((2 : ℚ) ^ (2 * e2 / m)) := by simp

/-- `(k^{1/n})^{e₂}` squared is the rational `k^{2e₂/n}`. -/
theorem kK_pow_e2_sq240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0) :
    (kK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))) ^ 2 =
      algebraMap ℚ (K2MN m n k)
        ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n)) := by
  set e2 := Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2) with he2def
  have hdvd : n ∣ 2 * e2 := by
    have h := dvd_two_mul_e2_240 hn hm hn_sq
    rwa [Nat.lcm_comm n m] at h
  have hmul : n * (2 * e2 / n) = 2 * e2 := Nat.mul_div_cancel' hdvd
  calc (kK m n k ^ e2) ^ 2 = kK m n k ^ (2 * e2) := by rw [pow_mul]; ring
    _ = (kK m n k ^ n) ^ (2 * e2 / n) := by rw [← pow_mul, hmul]
    _ = (((k : ℤ) : K2MN m n k)) ^ (2 * e2 / n) := by rw [kK_pow hn hk]
    _ = algebraMap ℚ (K2MN m n k) ((k : ℚ) ^ (2 * e2 / n)) := by
          rw [← Int.cast_pow]
          simp

/-- `(2^{1/m})^{e₂} ∈ Fcyc2` for odd `m`. -/
theorem twoK_pow_e2_mem_fcyc2_240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (h2m : ¬ 2 ∣ m) (k : ℤ) :
    twoK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) ∈ Fcyc2 m n k := by
  set e2 := Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2) with he2def
  have hodd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact h2m
  have hdvd : m ∣ e2 :=
    (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_right
      (by rw [mul_comm]; exact dvd_two_mul_e2_240 hm hn hm_sq)
  have hmul : m * (e2 / m) = e2 := Nat.mul_div_cancel' hdvd
  have hval : twoK m n k ^ e2 = algebraMap ℚ (K2MN m n k) ((2 : ℚ) ^ (e2 / m)) := by
    calc twoK m n k ^ e2 = (twoK m n k ^ m) ^ (e2 / m) := by rw [← pow_mul, hmul]
      _ = (2 : K2MN m n k) ^ (e2 / m) := by rw [twoK_pow hm k]
      _ = algebraMap ℚ (K2MN m n k) ((2 : ℚ) ^ (e2 / m)) := by simp
  rw [hval]
  exact IntermediateField.algebraMap_mem _ _

/-- `(k^{1/n})^{e₂} ∈ Fcyc2` for odd `n`. -/
theorem kK_pow_e2_mem_fcyc2_240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hn_sq : Squarefree n) (h2n : ¬ 2 ∣ n) {k : ℤ} (hk : k ≠ 0) :
    kK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) ∈ Fcyc2 m n k := by
  set e2 := Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2) with he2def
  have hodd : Odd n := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact h2n
  have hdvd : n ∣ e2 := by
    have h := dvd_two_mul_e2_240 hn hm hn_sq
    rw [Nat.lcm_comm n m] at h
    exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_right (by rw [mul_comm]; exact h)
  have hmul : n * (e2 / n) = e2 := Nat.mul_div_cancel' hdvd
  have hval : kK m n k ^ e2 = algebraMap ℚ (K2MN m n k) ((k : ℚ) ^ (e2 / n)) := by
    calc kK m n k ^ e2 = (kK m n k ^ n) ^ (e2 / n) := by rw [← pow_mul, hmul]
      _ = (((k : ℤ) : K2MN m n k)) ^ (e2 / n) := by rw [kK_pow hn hk]
      _ = algebraMap ℚ (K2MN m n k) ((k : ℚ) ^ (e2 / n)) := by
            rw [← Int.cast_pow]
            simp
  rw [hval]
  exact IntermediateField.algebraMap_mem _ _

end PowerRelations

/-! ## 4. The quadratic pair formula

For `α² = a₁`, `β² = a₂` (`a₁, a₂ ≠ 0`) in an extension `E/F`:

`[F⟮α,β⟯ : F] = (1 if a₁ is a square, else 2) · (1 if a₂ or a₁a₂ is a square, else 2)`

(the base-2 mirror of `finrank_adjoin_pair_four`, `Phase70TwoPart.lean:533`,
with the quartic dependence replaced by the quadratic descent at 2
`exists_pow_eq_mul_pow_of_mem_adjoin_pow`).

The `2`-primary step of the `K2MN` tower only needs the `s = 1` case,
so everything here is at `q = 2`, `s = 1`. -/

section QuadraticPair

/-- `-1` is a primitive `2`-nd root of unity in any field with `2 ≠ 0`. -/
theorem isPrimitiveRoot_neg_one_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsPrimitiveRoot (-1 : F) 2 := by
  constructor
  · norm_num
  · intro t ht
    rcases Nat.even_or_odd t with hev | hodd
    · exact even_iff_two_dvd.mp hev
    · exfalso
      rw [hodd.neg_one_pow] at ht
      exact h2 (by linear_combination -ht)

/-- If `a₁ ≠ 0` is a square, then `a₁a₂` is a square iff `a₂` is. -/
theorem exists_sq_mul_iff_of_exists_sq {F : Type*} [Field F] {a1 a2 : F}
    (ha1 : a1 ≠ 0) (h1 : ∃ x : F, x ^ 2 = a1) :
    (∃ x : F, x ^ 2 = a1 * a2) ↔ (∃ x : F, x ^ 2 = a2) := by
  obtain ⟨u, hu⟩ := h1
  have hu0 : u ≠ 0 := by
    rintro h0
    exact ha1 (by rw [← hu, h0]; simp)
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v / u, ?_⟩
    rw [div_pow, hv, hu]
    exact mul_div_cancel_left₀ a2 ha1
  · rintro ⟨v, hv⟩
    exact ⟨u * v, by rw [mul_pow, hu, hv]⟩

/-- **Descent at 2.** If `α² = a₁` in `E/F` and `a₂` is a square in `F⟮α⟯`,
then `a₂` or `a₁a₂` is a square in `F`. -/
theorem exists_sq_mem_adjoin_sq_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a1 a2 : F} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η 2) {α : E} (hαint : IsIntegral F α)
    (hα2 : α ^ 2 = algebraMap F E a1) :
    (∃ y : IntermediateField.adjoin F {α}, y ^ 2 = algebraMap F _ a2) ↔
      (∃ x : F, x ^ 2 = a2) ∨ ∃ x : F, x ^ 2 = a1 * a2 := by
  constructor
  · rintro ⟨y, hy⟩
    have hy' : y ^ (2 ^ 1) = algebraMap F (IntermediateField.adjoin F {α}) a2 := by
      simpa using hy
    have hη' : IsPrimitiveRoot η (2 ^ 1) := by simpa using hη
    obtain ⟨i, hi2, c, hc⟩ := exists_pow_eq_mul_pow_of_mem_adjoin_pow
      Nat.prime_two (by norm_num) ha1 ha2 η hη' hαint hα2 hy'
    rw [show (2:ℕ) ^ 1 = 2 from rfl] at hi2 hc
    interval_cases i
    · left
      exact ⟨c, by simpa using hc.symm⟩
    · right
      refine ⟨c * a1, ?_⟩
      rw [mul_pow, hc]
      ring
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · exact ⟨algebraMap F _ x, by rw [← map_pow, hx]⟩
    · refine ⟨algebraMap F _ x / ⟨α, IntermediateField.subset_adjoin F _ (Set.mem_singleton α)⟩, ?_⟩
      have hα' : ((⟨α, IntermediateField.subset_adjoin F _ (Set.mem_singleton α)⟩ :
            IntermediateField.adjoin F {α}) ^ 2) = algebraMap F _ a1 := by
        apply Subtype.ext
        exact hα2
      have ha1L : algebraMap F (IntermediateField.adjoin F {α}) a1 ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F _)).mpr ha1
      rw [div_pow, ← map_pow, hx, hα', map_mul]
      exact mul_div_cancel_left₀ (algebraMap F (IntermediateField.adjoin F {α}) a2) ha1L

set_option synthInstance.maxHeartbeats 200000 in
/-- **Quadratic pair formula.** `[F⟮α,β⟯ : F]` for `α² = a₁`, `β² = a₂`. -/
theorem finrank_adjoin_pair_sq_sq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a1 a2 : F} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η 2)
    {α β : E} (hαint : IsIntegral F α) (hβint : IsIntegral F β)
    (hα2 : α ^ 2 = algebraMap F E a1) (hβ2 : β ^ 2 = algebraMap F E a2) :
    Module.finrank F (IntermediateField.adjoin F {α, β}) =
      (if ∃ x : F, x ^ 2 = a1 then 1 else 2) *
        (if (∃ x : F, x ^ 2 = a2) ∨ (∃ x : F, x ^ 2 = a1 * a2) then 1 else 2) := by
  classical
  have hαdeg : Module.finrank F (IntermediateField.adjoin F {α}) =
      if ∃ x : F, x ^ 2 = a1 then 1 else 2 :=
    finrank_adjoin_prime_pow_order Nat.prime_two ha1 η hη hαint hα2
  have htower : Module.finrank F (IntermediateField.adjoin F {α, β}) =
      Module.finrank F (IntermediateField.adjoin F {α}) *
        Module.finrank (IntermediateField.adjoin F {α})
          (IntermediateField.adjoin (IntermediateField.adjoin F {α}) {β}) := by
    rw [Module.finrank_mul_finrank F (IntermediateField.adjoin F {α})
      (IntermediateField.adjoin (IntermediateField.adjoin F {α}) {β})]
    rw [← IntermediateField.adjoin_simple_adjoin_simple F α β]
    rfl
  have hβrel : Module.finrank (IntermediateField.adjoin F {α})
      (IntermediateField.adjoin (IntermediateField.adjoin F {α}) {β}) =
      if (∃ x : F, x ^ 2 = a2) ∨ (∃ x : F, x ^ 2 = a1 * a2) then 1 else 2 := by
    have hβintL : IsIntegral (IntermediateField.adjoin F {α}) β := hβint.tower_top
    have hηL : IsPrimitiveRoot (algebraMap F (IntermediateField.adjoin F {α}) η) 2 :=
      hη.map_of_injective (FaithfulSMul.algebraMap_injective F (IntermediateField.adjoin F {α}))
    have hβ2L : β ^ 2 = algebraMap (IntermediateField.adjoin F {α}) E
        (algebraMap F (IntermediateField.adjoin F {α}) a2) := by
      rw [hβ2]
      exact IsScalarTower.algebraMap_apply F (IntermediateField.adjoin F {α}) E a2
    have ha2L : algebraMap F (IntermediateField.adjoin F {α}) a2 ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F _)).mpr ha2
    rw [finrank_adjoin_prime_pow_order Nat.prime_two ha2L _ hηL hβintL hβ2L]
    congr 1
    exact propext (exists_sq_mem_adjoin_sq_iff ha1 ha2 η hη hαint hα2)
  rw [htower, hαdeg, hβrel]

end QuadraticPair

/-! ## 5. The `2`-step degree `d2prime_eq240`

`d₂' = [Fcyc2⟮2^{e₂}, k^{e₂}⟯ : Fcyc2]` (`e₂ = l / 2^{v₂ l}`) is the
quadratic pair formula (§4) at `η = -1`, with †he square tests of §2:
`√2 ∈ Fcyc2 ↔ 8 ∣ l`, `√k ∈ Fcyc2 ↔ |quadDisc (sqfInt k)| ∣ l`,
`√(2k) ∈ Fcyc2 ↔ |quadDisc (sqfInt (2k))| ∣ l`. The exponents
`2e₂/m`, `2e₂/n` are odd exactly when `m`, resp. `n`, is even. -/

section TwoStep

/-- `d2arithTwo` in the odd-odd branch. -/
theorem d2arithTwo_odd_odd {m n : ℕ} {k : ℤ} (hm : ¬ 2 ∣ m) (hn : ¬ 2 ∣ n) :
    d2arithTwo m n k = 1 := by
  simp [d2arithTwo, hm, hn]

/-- `d2arithTwo` in the even-odd branch. -/
theorem d2arithTwo_even_odd {m n : ℕ} {k : ℤ} (hm : 2 ∣ m) (hn : ¬ 2 ∣ n) :
    d2arithTwo m n k = if 8 ∣ Nat.lcm m n then 1 else 2 := by
  simp [d2arithTwo, hm, hn]

/-- `d2arithTwo` in the odd-even branch. -/
theorem d2arithTwo_odd_even {m n : ℕ} {k : ℤ} (hm : ¬ 2 ∣ m) (hn : 2 ∣ n) :
    d2arithTwo m n k =
      if (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n then 1 else 2 := by
  simp [d2arithTwo, hm, hn]

/-- `d2arithTwo` in the even-even branch. -/
theorem d2arithTwo_even_even {m n : ℕ} {k : ℤ} (hm : 2 ∣ m) (hn : 2 ∣ n) :
    d2arithTwo m n k =
      if 8 ∣ Nat.lcm m n then
        (if (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n then 1 else 2)
      else if (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n then 2
      else if (quadDisc (sqfInt (2 * k))).natAbs ∣ Nat.lcm m n then 2 else 4 := by
  simp [d2arithTwo, hm, hn]

/-- For odd `e`, `c^e = c · (c^{e/2})²`. -/
theorem pow_eq_self_mul_sq_of_odd_240 {c : ℚ} {e : ℕ} (he : Odd e) :
    c ^ e = c * (c ^ (e / 2)) ^ 2 := by
  obtain ⟨t, ht⟩ := he
  have heq : e / 2 = t := by omega
  rw [heq, ht, pow_add, pow_one, mul_comm 2 t, pow_mul]
  ring

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **`2`-step degree (base 2).** The `2`-primary step degree
`[Fcyc2⟮2^{e₂}, k^{e₂}⟯ : Fcyc2]` equals `d2arithTwo m n k`. -/
theorem d2prime_eq240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc2 m n k)] [NumberField (K2MN m n k)] :
    Module.finrank (Fcyc2 m n k)
        (IntermediateField.adjoin (Fcyc2 m n k)
          {twoK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)),
           kK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))}) =
      d2arithTwo m n k := by
  classical
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  -- integrality of the `2`-primary generators over `Fcyc2`
  have hαint : IsIntegral (Fcyc2 m n k)
      (twoK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (twoK m n k)).pow _).tower_top
  have hβint : IsIntegral (Fcyc2 m n k)
      (kK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (kK m n k)).pow _).tower_top
  -- `-1` is a primitive square root of unity
  have hη : IsPrimitiveRoot (-1 : Fcyc2 m n k) 2 :=
    isPrimitiveRoot_neg_one_two (by norm_num)
  -- the squares are rational
  have hα2 : (twoK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))) ^ 2 =
      algebraMap (Fcyc2 m n k) (K2MN m n k)
        (algebraMap ℚ (Fcyc2 m n k)
          ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m))) := by
    rw [twoK_pow_e2_sq240 hm hn hm_sq k]
    exact IsScalarTower.algebraMap_apply ℚ (Fcyc2 m n k) (K2MN m n k) _
  have hβ2 : (kK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))) ^ 2 =
      algebraMap (Fcyc2 m n k) (K2MN m n k)
        (algebraMap ℚ (Fcyc2 m n k)
          ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) := by
    rw [kK_pow_e2_sq240 hm hn hn_sq hk]
    exact IsScalarTower.algebraMap_apply ℚ (Fcyc2 m n k) (K2MN m n k) _
  have ha1 : algebraMap ℚ (Fcyc2 m n k)
      ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ (Fcyc2 m n k))).mpr
      (pow_ne_zero _ (by norm_num))
  have ha2 : algebraMap ℚ (Fcyc2 m n k)
      ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ (Fcyc2 m n k))).mpr
      (pow_ne_zero _ hkQ)
  -- quadratic pair formula
  have hpair := finrank_adjoin_pair_sq_sq (F := Fcyc2 m n k) (E := K2MN m n k)
    ha1 ha2 (-1) hη hαint hβint hα2 hβ2
  rw [hpair]
  by_cases h2m : 2 ∣ m
  · by_cases h2n : 2 ∣ n
    · -- `m`, `n` even: `2e₂/m`, `2e₂/n` odd
      rw [d2arithTwo_even_even h2m h2n]
      have ha_odd : Odd (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) :=
        odd_two_mul_e2_div_m_of_dvd240 hm hn hm_sq h2m
      have hb_odd : Odd (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n) :=
        odd_two_mul_e2_div_n_of_dvd240 hm hn hn_sq h2n
      have hA : (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
          ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m))) ↔
          8 ∣ Nat.lcm m n := by
        rw [exists_sq_algebraMap_pow_iff_of_odd (by norm_num) ha_odd]
        exact exists_sq_fcyc2_two_iff240 hm hn
      have hP : (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
          ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) ↔
          (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n := by
        rw [exists_sq_algebraMap_pow_iff_of_odd hkQ hb_odd]
        exact exists_sq_fcyc2_k_iff240 hm hn hk
      have hR : (∃ x : Fcyc2 m n k, x ^ 2 =
          algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) *
          algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) ↔
          (quadDisc (sqfInt (2 * k))).natAbs ∣ Nat.lcm m n := by
        have hmul : (∃ x : Fcyc2 m n k, x ^ 2 =
            algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) *
            algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) ↔
            ∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
              ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) *
               (k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n)) := by
          simp only [← map_mul]
        rw [hmul]
        have hdecomp : (2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) *
            (k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n) =
            (((2 * k : ℤ)) : ℚ) *
              ((2 : ℚ) ^ ((2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) / 2) *
               (k : ℚ) ^ ((2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n) / 2)) ^ 2 := by
          have hcast : (((2 * k : ℤ)) : ℚ) = (2 : ℚ) * (k : ℚ) := by push_cast; ring
          rw [hcast, pow_eq_self_mul_sq_of_odd_240 ha_odd,
            pow_eq_self_mul_sq_of_odd_240 hb_odd]
          ring
        rw [exists_sq_algebraMap_iff_of_mul_sq
          (s := (2 : ℚ) ^ ((2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) / 2) *
            (k : ℚ) ^ ((2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n) / 2))
          (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hkQ)) hdecomp]
        have hcast : ((2 * k : ℤ) : ℚ) = 2 * (k : ℚ) := by push_cast; ring
        rw [hcast]
        exact exists_sq_fcyc2_two_mul_k_iff240 hm hn hk
      by_cases h8 : 8 ∣ Nat.lcm m n
      · have hR8 : (∃ x : Fcyc2 m n k, x ^ 2 =
            algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) *
            algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) ↔
            (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
              ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) :=
          exists_sq_mul_iff_of_exists_sq ha1 (hA.mpr h8)
        rw [hA, hR8, hP]
        simp [h8]
      · by_cases hK : (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n
        · rw [hA, hP, hR]
          simp [h8, hK]
        · by_cases h2K : (quadDisc (sqfInt (2 * k))).natAbs ∣ Nat.lcm m n
          · rw [hA, hP, hR]
            simp [h8, hK, h2K]
          · rw [hA, hP, hR]
            simp [h8, hK, h2K]
    · -- `m` even, `n` odd: `2e₂/m` odd, `2e₂/n` even
      rw [d2arithTwo_even_odd h2m h2n]
      have ha_odd : Odd (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) :=
        odd_two_mul_e2_div_m_of_dvd240 hm hn hm_sq h2m
      have hb_even : Even (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n) :=
        even_two_mul_e2_div_n_of_not_dvd240 hm hn hn_sq h2n
      have hA : (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
          ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m))) ↔
          8 ∣ Nat.lcm m n := by
        rw [exists_sq_algebraMap_pow_iff_of_odd (by norm_num) ha_odd]
        exact exists_sq_fcyc2_two_iff240 hm hn
      have hB : (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
            ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) ∨
          ∃ x : Fcyc2 m n k, x ^ 2 =
            algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) *
            algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n)) :=
        Or.inl (exists_sq_algebraMap_pow_of_even hb_even)
      rw [hA, ite_eq_left hB, mul_one]
      simp
  · by_cases h2n : 2 ∣ n
    · -- `m` odd, `n` even: `2e₂/m` even, `2e₂/n` odd
      rw [d2arithTwo_odd_even h2m h2n]
      have ha_even : Even (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) :=
        even_two_mul_e2_div_m_of_not_dvd240 hm hn hm_sq h2m
      have hb_odd : Odd (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n) :=
        odd_two_mul_e2_div_n_of_dvd240 hm hn hn_sq h2n
      have hA : ∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
          ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) :=
        exists_sq_algebraMap_pow_of_even ha_even
      have hP : (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
          ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) ↔
          (quadDisc (sqfInt k)).natAbs ∣ Nat.lcm m n := by
        rw [exists_sq_algebraMap_pow_iff_of_odd hkQ hb_odd]
        exact exists_sq_fcyc2_k_iff240 hm hn hk
      have hR : (∃ x : Fcyc2 m n k, x ^ 2 =
            algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) *
            algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) ↔
          (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
            ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) :=
        exists_sq_mul_iff_of_exists_sq ha1 hA
      rw [hR, hP, ite_eq_left hA]
      simp
    · -- `m`, `n` odd: `2e₂/m`, `2e₂/n` even
      rw [d2arithTwo_odd_odd h2m h2n]
      have ha_even : Even (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m) :=
        even_two_mul_e2_div_m_of_not_dvd240 hm hn hm_sq h2m
      have hb_even : Even (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n) :=
        even_two_mul_e2_div_n_of_not_dvd240 hm hn hn_sq h2n
      have hA : ∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
          ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) :=
        exists_sq_algebraMap_pow_of_even ha_even
      have hB : (∃ x : Fcyc2 m n k, x ^ 2 = algebraMap ℚ (Fcyc2 m n k)
            ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n))) ∨
          ∃ x : Fcyc2 m n k, x ^ 2 =
            algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / m)) *
            algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (2 * (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) / n)) :=
        Or.inl (exists_sq_algebraMap_pow_of_even hb_even)
      rw [ite_eq_left hA, ite_eq_left hB]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Headline (base 2).** `[K2MN : ℚ] = φ(l) · oddPart(l) · oddPart(g) · d2arithTwo`
with `l = lcm m n`, `g = gcd m n`. -/
theorem finrank_K2MN_eq_arithTwo240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc2 m n k)] [NumberField (K2MN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank ℚ (K2MN m n k) =
      (Nat.lcm m n).totient * oddPart (Nat.lcm m n) * oddPart (Nat.gcd m n) *
        d2arithTwo m n k := by
  rw [← Module.finrank_mul_finrank ℚ (Fcyc2 m n k) (K2MN m n k),
    finrank_fcyc2_239 hm hn k,
    finrank_fcyc2_K2MN_eq_d2_mul_oddPart240 hm hn hm_sq hn_sq hk hr,
    d2prime_eq240 hm hn hm_sq hn_sq hk]
  ring

end TwoStep

end ProofGen.Erdos479
