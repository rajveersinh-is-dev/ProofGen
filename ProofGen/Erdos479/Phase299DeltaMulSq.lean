module

public import ProofGen.Erdos479.Phase183HrAllIff
public import ProofGen.Erdos479.Phase75Delta

/-!
# Erdős Problem 479: Phase 299 — square-factor descent for `DeltaBasePosFour`

Structural descent lemmas relating `k` and `k * t ^ 2` (`t ≠ 0`).

The motivating targets were
`HrAll (k * t ^ 2) ↔ HrAll k` and
`DeltaBasePosFour (k * t ^ 2) → DeltaBasePosFour k`.
**The first is false as stated**: `HrAll` is *not* invariant under
multiplying `k` by a square.  The scout's reasoning ("`valGcd (k * t ^ 2)`
has the same odd part as `valGcd k`") is wrong: `valGcd` can change from
`1` to `3` (odd part `1` to `3`).  Concrete counterexample, proved below:
`HrAll 9` holds but `HrAll 1` fails (`9 = 1 * 3 ^ 2`).  The nearest true
form is proved in `hrAll_mul_sq_iff_of_no_odd_dvd`: when `t` has no odd
prime factor, the odd-prime valuations of `k` are untouched and the
equivalence does hold.

The second target's proof plan also breaks: `d2arith` is built from
`quarticArith` (a *fourth-power* test), which is not invariant under
multiplying the radicand by a square: `quarticArith 2 1` holds while
`quarticArith 2 4` fails (`4 = 1 * 2 ^ 2`).  The correct invariance is
under multiplication by a *fourth* power: `quarticArith_mul_pow_four`
and `d2arith_mul_pow_four`, giving the fourth-power descent
`deltaBasePosFour_of_mul_pow_four`.

These are structural descent lemmas only.  They do not prove
`DeltaBasePosFour` for any new `k` and give no infinitude.  Erdős 479
remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Part 1: `HrAll` is not invariant under square factors -/

/-- `3` is not a divisor of `2`, in `ℤ`. -/
theorem not_int_dvd_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ ((q : ℤ) ∣ (2 : ℤ)) := by
  intro hd
  have hd' : q ∣ 2 := by exact_mod_cast hd
  have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hd'
  have hge : 2 ≤ q := hq.two_le
  exact hq2 (by omega)

/-- `HrAll 9` holds: the odd prime `3` has valuation `2` in `9`, and no
odd prime divides `2`. -/
theorem hrAll_nine : HrAll (9 : ℤ) := by
  intro q hq hq2
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  haveI : Fact (3 : ℕ).Prime := ⟨by norm_num⟩
  have hval : padicValRat 3 ((9 : ℤ) : ℚ) = 2 := by
    have h9 : ((9 : ℤ) : ℚ) = ((3 : ℕ) : ℚ) ^ 2 := by norm_num
    rw [h9, padicValRat.pow, padicValRat.self (p := 3) (by norm_num)]
    norm_num
  rw [hval]
  exact not_int_dvd_two hq hq2

/-- **Counterexample to the proposed equivalence.**  `HrAll` is not
invariant under multiplying `k` by a square: `9 = 1 * 3 ^ 2`, but
`HrAll 9` holds and `HrAll 1` fails. -/
theorem hrAll_mul_sq_iff_counterexample :
    ¬ (HrAll ((1 : ℤ) * (3 : ℤ) ^ 2) ↔ HrAll 1) := by
  intro h
  have h9 : HrAll ((1 : ℤ) * (3 : ℤ) ^ 2) := by simpa using hrAll_nine
  exact not_hrAll_one (h.mp h9)

/-! ## Part 2: the nearest true form of the `HrAll` descent -/

/-- Multiplying `k` by `t ^ 2` only changes the `r`-adic valuation of `k`
by `2 · v_r(t)`.  When the odd prime `r` does not divide `t`, the
valuation of `k * t ^ 2` at `r` equals that of `k`. -/
theorem padicValRat_mul_sq_of_not_dvd {k t : ℤ} {r : ℕ} (hr : r.Prime)
    (hrt : ¬ r ∣ t.natAbs) :
    padicValRat r (((k * t ^ 2 : ℤ)) : ℚ) = padicValRat r (k : ℚ) := by
  haveI : Fact r.Prime := ⟨hr⟩
  have ht : t ≠ 0 := by rintro rfl; exact hrt (by simp)
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hcast : (((k * t ^ 2 : ℤ)) : ℚ) = (k : ℚ) * ((t : ℚ)) ^ 2 := by
      push_cast; ring
    rw [hcast, padicValRat.mul (by exact_mod_cast hk)
        (pow_ne_zero 2 (by exact_mod_cast ht)),
      padicValRat.pow, padicValRat_int_eq_zero_of_not_dvd hrt]
    ring

/-- **Nearest true form of the `HrAll` square descent.**  If `t ≠ 0` has
no odd prime factor, then multiplying `k` by `t ^ 2` leaves the
odd-prime valuations of `k` untouched, hence preserves `HrAll`.

The unrestricted statement `HrAll (k * t ^ 2) ↔ HrAll k` is false
(`hrAll_mul_sq_iff_counterexample`). -/
theorem hrAll_mul_sq_iff_of_no_odd_dvd {k t : ℤ} (_ht : t ≠ 0)
    (hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ t.natAbs) :
    HrAll (k * t ^ 2) ↔ HrAll k := by
  constructor
  · intro h q hq hq2
    obtain ⟨r, hr, hr2, hndvd⟩ := h q hq hq2
    have hrt : ¬ r ∣ t.natAbs := hodd r hr hr2
    have hval := padicValRat_mul_sq_of_not_dvd (k := k) (t := t) hr hrt
    have hne : padicValRat r (k : ℚ) ≠ 0 := by
      rw [← hval]
      intro h0
      exact hndvd (by rw [h0]; exact dvd_zero (q : ℤ))
    have hkr : r ∣ k.natAbs := by
      rw [padicValRat_int_eq_natCast_valAt] at hne
      have h2 : valAt k r ≠ 0 := by
        intro hh; exact hne (by simp [hh])
      exact Nat.multiplicity_dvd_of_ne_zero h2
    refine ⟨r, hr, hr2, ?_⟩
    rw [hval] at hndvd
    exact hndvd
  · intro h q hq hq2
    obtain ⟨r, hr, hr2, hndvd⟩ := h q hq hq2
    have hrt : ¬ r ∣ t.natAbs := hodd r hr hr2
    have hval := padicValRat_mul_sq_of_not_dvd (k := k) (t := t) hr hrt
    exact ⟨r, hr, hr2, by rw [hval]; exact hndvd⟩

/-! ## Part 3: `quarticArith` is invariant under fourth powers, not squares -/

/-- The inner condition of `quarticArith` at a prescribed square root
`u` of `K` (`K = sqfInt K * u ^ 2`). -/
def quarticCond (l : ℕ) (K u : ℤ) : Prop :=
  (sqfInt K = 1 ∧
      ((quadDisc (sqfInt u)).natAbs ∣ 2 * l ∨
        (quadDisc (sqfInt (-u))).natAbs ∣ 2 * l)) ∨
    (sqfInt K = -1 ∧
      (quadDisc (sqfInt (2 * ((u.natAbs : ℤ))))).natAbs ∣ 2 * l)

/-- `quarticCond` only depends on the sign of the root. -/
theorem quarticCond_neg {l : ℕ} {K u : ℤ} :
    quarticCond l K (-u) ↔ quarticCond l K u := by
  unfold quarticCond
  simp only [Int.natAbs_neg, neg_neg]
  constructor <;> intro h <;> tauto

/-- Two square roots of the same `K` give the same `quarticCond`
(`sqfInt` is never `0`, so the square factors cancel and the roots are
`±` each other). -/
theorem quarticCond_congr_witness {l : ℕ} {K u v : ℤ}
    (hu : K = sqfInt K * u ^ 2) (hv : K = sqfInt K * v ^ 2) :
    quarticCond l K u ↔ quarticCond l K v := by
  have hsq : u ^ 2 = v ^ 2 := by
    have h : sqfInt K * u ^ 2 = sqfInt K * v ^ 2 := by rw [← hu, ← hv]
    exact mul_left_cancel₀ (sqfInt_ne_zero K) h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [h]
  · rw [h, quarticCond_neg]

/-- `quarticArith` evaluated at a prescribed root: given any `u` with
`K = sqfInt K * u ^ 2`, the existential in `quarticArith` is equivalent
to `quarticCond l K u`. -/
theorem quarticArith_iff_cond {l : ℕ} {K u : ℤ} (hu : K = sqfInt K * u ^ 2) :
    quarticArith l K ↔ quarticCond l K u := by
  constructor
  · rintro ⟨v, hv, hc⟩
    exact (quarticCond_congr_witness hv hu).mp hc
  · rintro hc
    exact ⟨u, hu, hc⟩

/-- `quarticCond` is unchanged when the radicand is multiplied by a
fourth power and the root by the corresponding square. -/
theorem quarticCond_mul_pow_four {l : ℕ} {K u s : ℤ} (hs : s ≠ 0) :
    quarticCond l (K * s ^ 4) (u * s ^ 2) ↔ quarticCond l K u := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hsna : ((s.natAbs : ℤ)) ≠ 0 := by
    have h : s.natAbs ≠ 0 := fun h0 => hs (Int.natAbs_eq_zero.mp h0)
    exact_mod_cast h
  have hK : sqfInt (K * s ^ 4) = sqfInt K := by
    rw [show K * s ^ 4 = K * (s ^ 2) ^ 2 by ring]
    exact sqfInt_mul_sq (d := K) (t := s ^ 2) hs2
  have hu : sqfInt (u * s ^ 2) = sqfInt u := sqfInt_mul_sq (d := u) (t := s) hs
  have hune : sqfInt (-(u * s ^ 2)) = sqfInt (-u) := by
    rw [show -(u * s ^ 2) = (-u) * s ^ 2 by ring]
    exact sqfInt_mul_sq (d := -u) (t := s) hs
  have hu2 : sqfInt (2 * (((u * s ^ 2).natAbs : ℤ))) =
      sqfInt (2 * ((u.natAbs : ℤ))) := by
    have hna : (u * s ^ 2).natAbs = u.natAbs * s.natAbs ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
    rw [hna]
    have hcast : 2 * (((u.natAbs * s.natAbs ^ 2 : ℕ) : ℤ)) =
        2 * (u.natAbs : ℤ) * (s.natAbs : ℤ) ^ 2 := by push_cast; ring
    rw [hcast]
    exact sqfInt_mul_sq hsna
  unfold quarticCond
  rw [hK, hu, hune, hu2]

/-- **Fourth-power invariance of `quarticArith`.**  Multiplying the
radicand by `s ^ 4` (`s ≠ 0`) does not change `quarticArith`.  This is
the correct replacement for the false square invariance (see
`quarticArith_not_sq_invariant`). -/
theorem quarticArith_mul_pow_four {l : ℕ} {K s : ℤ} (hs : s ≠ 0) :
    quarticArith l (K * s ^ 4) ↔ quarticArith l K := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rcases eq_or_ne K 0 with rfl | hK0
  · rw [zero_mul]
  · obtain ⟨u, hu⟩ := exists_sq_mul_sqfInt hK0
    have hsq : sqfInt (K * s ^ 4) = sqfInt K := by
      rw [show K * s ^ 4 = K * (s ^ 2) ^ 2 by ring]
      exact sqfInt_mul_sq hs2
    have hu' : K * s ^ 4 = sqfInt (K * s ^ 4) * (u * s ^ 2) ^ 2 := by
      rw [hsq, show s ^ 4 = (s ^ 2) ^ 2 by ring,
        show (u * s ^ 2) ^ 2 = u ^ 2 * (s ^ 2) ^ 2 by ring,
        ← mul_assoc, ← hu]
    rw [quarticArith_iff_cond hu, quarticArith_iff_cond hu']
    exact quarticCond_mul_pow_four hs

theorem sqfInt_one_299 : sqfInt (1 : ℤ) = 1 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simp)

theorem sqfInt_four_299 : sqfInt (4 : ℤ) = 1 := by
  rw [show (4 : ℤ) = 1 * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (d := 1) (t := 2) (by norm_num)]
  exact sqfInt_one_299

theorem sqfInt_two_299 : sqfInt (2 : ℤ) = 2 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using Nat.squarefree_two)

theorem sqfInt_neg_two_299 : sqfInt (-2 : ℤ) = -2 := by
  rw [sqfInt_neg (by norm_num), sqfInt_two_299]

/-- **Square invariance fails for `quarticArith`**: `2` is in the fourth
power condition at `K = 1` but not at `K = 4 = 1 * 2 ^ 2`. -/
theorem quarticArith_not_sq_invariant :
    quarticArith 2 (1 : ℤ) ∧ ¬ quarticArith 2 (4 : ℤ) := by
  constructor
  · refine ⟨1, by rw [sqfInt_one_299]; ring,
      Or.inl ⟨sqfInt_one_299, Or.inl ?_⟩⟩
    rw [sqfInt_one_299, quadDisc_one]
    norm_num
  · rintro ⟨t, ht, hc⟩
    have ht2 : t ^ 2 = 4 := by
      rw [sqfInt_four_299] at ht
      simpa using ht.symm
    have h2 : t ^ 2 = (2 : ℤ) ^ 2 := by rw [ht2]; norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
    · subst h
      norm_num [sqfInt_two_299, sqfInt_neg_two_299, sqfInt_four_299,
        quadDisc_two, quadDisc_neg_two] at hc
    · subst h
      norm_num [sqfInt_two_299, sqfInt_neg_two_299, sqfInt_four_299,
        quadDisc_two, quadDisc_neg_two] at hc

/-! ## Part 4: fourth-power descent for `DeltaBasePosFour`

`d2arith` is *not* invariant under square multiplication (its
`quarticArith` component is a fourth-power test, see
`quarticArith_not_sq_invariant`), so the proposed
`DeltaBasePosFour (k * t ^ 2) → DeltaBasePosFour k` cannot be proved
that way.  What *is* invariant is multiplication by a fourth power
`k → k * s ^ 4`; the corresponding descent is proved here. -/

/-- Multiplying by a fourth power does not change `sqfInt`. -/
theorem sqfInt_mul_pow_four {d s : ℤ} (hs : s ≠ 0) :
    sqfInt (d * s ^ 4) = sqfInt d := by
  rw [show d * s ^ 4 = d * (s ^ 2) ^ 2 by ring]
  exact sqfInt_mul_sq (pow_ne_zero 2 hs)

/-- `d2arith` is invariant under multiplying `k` by a fourth power. -/
theorem d2arith_mul_pow_four (m n : ℕ) {k s : ℤ} (hs : s ≠ 0) :
    d2arith m n (k * s ^ 4) = d2arith m n k := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hsq4 : sqfInt (k * s ^ 4) = sqfInt k := sqfInt_mul_pow_four hs
  have hsq4neg : sqfInt (-(k * s ^ 4)) = sqfInt (-k) := by
    rw [show -(k * s ^ 4) = (-k) * s ^ 4 by ring]
    exact sqfInt_mul_pow_four hs
  have heq : ∀ a : ℕ, (s ^ 4) ^ a = (s ^ a) ^ 4 := by
    intro a
    calc (s ^ 4) ^ a = s ^ (4 * a) := by rw [pow_mul]
      _ = s ^ (a * 4) := by rw [mul_comm]
      _ = (s ^ a) ^ 4 := by rw [pow_mul]
  have hprod : ∀ a b : ℕ,
      sqfInt ((k * s ^ 4) ^ a * 2 ^ b) = sqfInt (k ^ a * 2 ^ b) := by
    intro a b
    rw [show (k * s ^ 4) ^ a * 2 ^ b = (k ^ a * 2 ^ b) * (s ^ a) ^ 4 by
      rw [mul_pow, heq]; ring]
    exact sqfInt_mul_pow_four (d := k ^ a * 2 ^ b) (s := s ^ a) (pow_ne_zero a hs)
  have hprodneg : ∀ a b : ℕ,
      sqfInt (-((k * s ^ 4) ^ a * 2 ^ b)) = sqfInt (-(k ^ a * 2 ^ b)) := by
    intro a b
    rw [show -((k * s ^ 4) ^ a * 2 ^ b) = (-(k ^ a * 2 ^ b)) * (s ^ a) ^ 4 by
      rw [mul_pow, heq]; ring]
    exact sqfInt_mul_pow_four (d := -(k ^ a * 2 ^ b)) (s := s ^ a) (pow_ne_zero a hs)
  have hkpow : ∀ a : ℕ, sqfInt ((k * s ^ 4) ^ a) = sqfInt (k ^ a) := by
    intro a; simpa using hprod a 0
  have hkpowneg : ∀ a : ℕ, sqfInt (-((k * s ^ 4) ^ a)) = sqfInt (-(k ^ a)) := by
    intro a; simpa using hprodneg a 0
  have hquart : ∀ l : ℕ, quarticArith l (k * s ^ 4) ↔ quarticArith l k :=
    fun l => quarticArith_mul_pow_four hs
  have hquart4 : ∀ l : ℕ, quarticArith l (4 * (k * s ^ 4)) ↔ quarticArith l (4 * k) := by
    intro l
    rw [show 4 * (k * s ^ 4) = (4 * k) * s ^ 4 by ring]
    exact quarticArith_mul_pow_four hs
  unfold d2arith d2SecondArith
  simp only [hsq4, hsq4neg, hkpow, hkpowneg, hprod, hprodneg, hquart, hquart4]

/-- The arithmetic density `arithC` only depends on `k` through
`d2arith`, hence is invariant under fourth powers of `k`. -/
theorem arithC_mul_pow_four (m n : ℕ) {k s : ℤ} (hs : s ≠ 0) :
    arithC (k * s ^ 4) m n = arithC k m n := by
  unfold arithC
  rw [d2arith_mul_pow_four m n hs]

/-- `deltaSumOver` is invariant under fourth powers of `k`. -/
theorem deltaSumOver_mul_pow_four (P : Finset ℕ) {k s : ℤ} (hs : s ≠ 0) :
    deltaSumOver (k * s ^ 4) P = deltaSumOver k P := by
  unfold deltaSumOver
  refine Finset.sum_congr rfl ?_
  intro S4 h4
  refine Finset.sum_congr rfl ?_
  intro Sk hk
  rw [arithC_mul_pow_four _ _ hs]

/-- **Nearest true form of the `DeltaBasePosFour` descent.**  Descent
along a *fourth* power `k → k * s ^ 4`: if the base sum is positive at
`k * s ^ 4`, it is positive at `k` with the same cutoff (which already
exceeds `max 2 k.natAbs`).

The stated square version is not available: `d2arith` is not invariant
under square multiplication. -/
theorem deltaBasePosFour_of_mul_pow_four {k s : ℤ} (hs : s ≠ 0)
    (h : DeltaBasePosFour (k * s ^ 4)) : DeltaBasePosFour k := by
  obtain ⟨yB, hyB, hpos⟩ := h
  have hna : k.natAbs ≤ (k * s ^ 4).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    have hnz : s.natAbs ≠ 0 := fun h0 => hs (Int.natAbs_eq_zero.mp h0)
    calc k.natAbs = k.natAbs * 1 := (mul_one _).symm
      _ ≤ k.natAbs * s.natAbs ^ 4 :=
          Nat.mul_le_mul_left _
            (Nat.one_le_pow 4 _ (Nat.pos_of_ne_zero hnz))
  refine ⟨yB, ?_, ?_⟩
  · exact le_trans (max_le_max le_rfl hna) hyB
  · rwa [← deltaSumOver_mul_pow_four (primeSetUpTo yB) hs]

end ProofGen.Erdos479
