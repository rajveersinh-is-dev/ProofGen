module

public import ProofGen.Erdos479.Phase251WithinMin
public import ProofGen.Erdos479.Phase229DSq
public import ProofGen.Erdos479.Phase253OrbitDensityZero
public import ProofGen.Erdos479.Phase237RefuteFourB

/-!
# Erdős Problem 479: Phase 265 — the twist-class maximum of the within part,
the exact collision identity, and the max-route no-go

Plan source: `research/wave19/NEXT_WITHIN2.md` moves N1 and N4.

## What this file does

`Phase251WithinMin` proved the exact twist-class **minimum** of the within part
of the `a = 4` statistic over `μ_ℓ` (`isLeast_twistClassWithinFour251`).  This
file proves the complementary exact object, the twist-class **maximum**
(`isGreatest_withinMax251`, the first `IsGreatest` of the project):

* `withinMaxFour251 X ℓ k = ∑_d O_d²(φ_d − 1)/φ_d`, with `O_d` the order-`d`
  orbit count (`orbitCountNatFour237`): inside a class the centred squares are
  maximised by concentrating all `O_d` primes on a single residue.
* the exact spread inequality `withinExcessFour251_le_withinMax_sub_remainder`:
  the excess is at most max minus min;
* the exact collision normal form `excess_eq_sum_collision265`:
  `excess = Σ_d [Σ_v (N_v − ⌊O_d/φ_d⌋)² − (O_d mod φ_d)]`, a sum of local
  energies around the floor of the class mean (plan N4);
* the max-based sufficient condition `WithinMaxLogFive251` and its implication
  `withinExcessLogFive251_of_withinMax251` of the open within wall;
* the **no-go** `not_withinExcess_of_maxBound265`: `WithinMaxLogFive251` is
  false at every `k ≠ 0`, because at `ℓ = 3` the maximum is `O₃²/2` and the
  proved cube densities give `O₃·logX/X → 1/3`, which beats every
  `C·X√X/(log X)^5`.

## Honesty notes

The `IsGreatest` and the collision identity are unconditional finite algebra.
`WithinExcessLogFive251` (equivalently `WithinFourLogFive237`) remains an
**open, named** hypothesis: the no-go refutes only the max-based sufficient
condition, not the wall itself.  Erdős 479 remains **OPEN**: no infinitude of
any `A(k)` is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

open scoped Topology

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

/-! ## 1. The twist-class maximum of the within part -/

/-- **The maximum of the within part over the twist class:** per order class,
the concentrated value `O_d²(φ_d − 1)/φ_d` (`O_d` the order-`d` orbit count). -/
noncomputable def withinMaxFour251 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ d ∈ ℓ.divisors,
    (orbitCountNatFour237 X ℓ k d : ℝ) ^ 2 *
      ((Nat.totient d : ℝ) - 1) / (Nat.totient d : ℝ)

/-- The maximum is nonnegative (each summand is a square times
`(φ_d − 1)/φ_d ≥ 0`, since `φ_d ≥ 1` for `d > 0`). -/
theorem withinMaxFour251_nonneg (X ℓ : ℕ) (k : ℤ) : 0 ≤ withinMaxFour251 X ℓ k := by
  unfold withinMaxFour251
  apply Finset.sum_nonneg
  intro d hd
  obtain ⟨hdvd, hℓ0⟩ := Nat.mem_divisors.mp hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hℓ0)
  have hφ1 : (1 : ℝ) ≤ Nat.totient d := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)

/-- **The maximum at `ℓ = 3`:** only the class `d = 3` contributes
(`φ(1) = 1` kills `d = 1`, `φ(3) = 2`), so `withinMax = O₃²/2`. -/
theorem withinMaxFour251_three265 (X : ℕ) (k : ℤ) :
    withinMaxFour251 X 3 k = (orbitCountNatFour237 X 3 k 3 : ℝ) ^ 2 / 2 := by
  unfold withinMaxFour251
  rw [divisors_three237, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3),
    Nat.totient_one, Nat.totient_prime (by norm_num : Nat.Prime 3)]
  norm_num

/-- **Universal upper bound inside one order class:** for nonnegative counts
`N v` on a class `s` of size `φ` with total `O`,
`∑_v (N v − O/φ)² ≤ O²(φ − 1)/φ`.
Indeed `∑_v (N v − O/φ)² = ∑_v (N v)² − O²/φ` (`sum_sq_sub_mean228`) and
`∑_v (N v)² ≤ (∑_v N v)² = O²` (`Finset.sum_sq_le_sq_sum_of_nonneg`). -/
theorem sum_sq_sub_mean_le_max265 {α : Type*} {s : Finset α} {N : α → ℝ} {φ O : ℕ}
    (hN : ∀ v ∈ s, 0 ≤ N v) (hφ : 0 < φ) (hcard : s.card = φ)
    (hsum : ∑ v ∈ s, N v = (O : ℝ)) :
    ∑ v ∈ s, (N v - (O : ℝ) / (φ : ℝ)) ^ 2 ≤
      (O : ℝ) ^ 2 * ((φ : ℝ) - 1) / (φ : ℝ) := by
  have hφR : (0 : ℝ) < (φ : ℝ) := by exact_mod_cast hφ
  have hcardR : (s.card : ℝ) = (φ : ℝ) := by exact_mod_cast hcard
  have hid := sum_sq_sub_mean228 s N hφR.ne' hcardR hsum
  have hsq : ∑ v ∈ s, (N v) ^ 2 ≤ (O : ℝ) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg hN
    rwa [hsum] at this
  rw [hid]
  have hfinal : (O : ℝ) ^ 2 - (O : ℝ) ^ 2 / (φ : ℝ) =
      (O : ℝ) ^ 2 * ((φ : ℝ) - 1) / (φ : ℝ) := by
    field_simp
  rw [← hfinal]
  linarith [hsq]

/-! ## 2. The exact collision identity (N4)

Per class `d`, with `O = qφ + r` (`q = O/φ`, `r = O % φ`) and class counts `N v`
summing to `O`:
`∑_v (N v − O/φ)² − r(φ − r)/φ = ∑_v (N v − q)² − r`,
i.e. the excess over the balanced twist is the collision energy around the
floor mean minus the remainder.  Summing over the classes gives
`excess_eq_sum_collision265`. -/

/-- **Per-class collision identity:** the difference between the centred energy
and the integer remainder is the floor-mean collision energy minus `O % φ`. -/
theorem excess_class_eq265 {α : Type*} {s : Finset α} {N : α → ℝ} {φ O : ℕ}
    (hφ : 0 < φ) (hcard : s.card = φ) (hsum : ∑ v ∈ s, N v = (O : ℝ)) :
    (∑ v ∈ s, (N v - (O : ℝ) / (φ : ℝ)) ^ 2) -
        (((O % φ) * (φ - O % φ) : ℕ) : ℝ) / (φ : ℝ) =
      (∑ v ∈ s, (N v - ((O / φ : ℕ) : ℝ)) ^ 2) - ((O % φ : ℕ) : ℝ) := by
  have hφR : (0 : ℝ) < (φ : ℝ) := by exact_mod_cast hφ
  -- `O` in quotient/remainder form
  have hO : (O : ℝ) = ((O / φ : ℕ) : ℝ) * (φ : ℝ) + ((O % φ : ℕ) : ℝ) := by
    calc (O : ℝ) = ((φ * (O / φ) + O % φ : ℕ) : ℝ) := by rw [Nat.div_add_mod]
      _ = ((O / φ : ℕ) : ℝ) * (φ : ℝ) + ((O % φ : ℕ) : ℝ) := by push_cast; ring
  -- the deviation from the floor mean sums to the remainder
  have hkey : ∑ v ∈ s, (N v - ((O / φ : ℕ) : ℝ)) = ((O % φ : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, hcard, nsmul_eq_mul]
    linarith [hO]
  -- expanding around the floor mean
  have hexp : ∑ v ∈ s, (N v - (O : ℝ) / (φ : ℝ)) ^ 2 =
      ∑ v ∈ s, (N v - ((O / φ : ℕ) : ℝ)) ^ 2 - ((O % φ : ℕ) : ℝ) ^ 2 / (φ : ℝ) := by
    have hOdiv : (O : ℝ) / (φ : ℝ) =
        ((O / φ : ℕ) : ℝ) + ((O % φ : ℕ) : ℝ) / (φ : ℝ) := by
      rw [hO]
      field_simp
    rw [hOdiv]
    have hterm : ∀ v, (N v - (((O / φ : ℕ) : ℝ) + ((O % φ : ℕ) : ℝ) / (φ : ℝ))) ^ 2 =
        (N v - ((O / φ : ℕ) : ℝ)) ^ 2 -
          2 * (((O % φ : ℕ) : ℝ) / (φ : ℝ)) * (N v - ((O / φ : ℕ) : ℝ)) +
          (((O % φ : ℕ) : ℝ) / (φ : ℝ)) ^ 2 := fun v => by ring
    rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hkey, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp
    ring
  rw [hexp]
  have hrem : (((O % φ) * (φ - O % φ) : ℕ) : ℝ) =
      ((O % φ : ℕ) : ℝ) * ((φ : ℝ) - ((O % φ : ℕ) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.mod_lt O hφ).le]
  rw [hrem]
  field_simp
  ring

/-- **The exact collision normal form of the within excess (N4):**
`excess = Σ_d [Σ_v (N_v − ⌊O_d/φ_d⌋)² − (O_d mod φ_d)]`, where `N_v` is the
`a = 4` class count and `O_d` the order-`d` orbit count. -/
theorem excess_eq_sum_collision265 (X ℓ : ℕ) (k : ℤ) :
    withinExcessFour251 X ℓ k =
      ∑ d ∈ ℓ.divisors,
        ((∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
            ((residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v : ℝ) -
              ((orbitCountNatFour237 X ℓ k d / Nat.totient d : ℕ) : ℝ)) ^ 2) -
          ((orbitCountNatFour237 X ℓ k d % Nat.totient d : ℕ) : ℝ)) := by
  unfold withinExcessFour251 withinOrbitFour237 withinRemainderFour237
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hdvd, hℓ0⟩ := Nat.mem_divisors.mp hd
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  have hφpos : 0 < Nat.totient d :=
    Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hdvd hℓpos)
  have hcard : ((rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d)).card =
      Nat.totient d := card_filter_orderOf237 hℓ0 hd
  have hsum : ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v =
      (orbitCountNatFour237 X ℓ k d : ℝ) := by
    rw [← orbitCountFour237_eq_orbitCountNatFour237]
    rfl
  have hmean : orbitCountFour237 X ℓ k d / (Nat.totient d : ℝ) =
      (orbitCountNatFour237 X ℓ k d : ℝ) / (Nat.totient d : ℝ) := by
    rw [orbitCountFour237_eq_orbitCountNatFour237]
  rw [hmean]
  exact excess_class_eq265 hφpos hcard hsum

/-! ## 3. The maximum is attained: `IsGreatest` over the twist class -/

/-- **Upper bound on the twist class:** the within value of every admissible
per-prime unit twist is at most `withinMaxFour251`. -/
theorem within_twist_le_withinMax265 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) {u : ℕ → ℕ}
    (hu : ∀ p, Nat.Coprime (u p) (2 * ℓ)) :
    (∑ d ∈ ℓ.divisors,
      ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
        (residueCount221 (twistZ220 powResidueVal169 (fun p _ _ => u p))
            X ℓ (4 : ℤ) (E4' ℓ k) v -
          (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
            residueCount221 (twistZ220 powResidueVal169 (fun p _ _ => u p))
              X ℓ (4 : ℤ) (E4' ℓ k) v) /
            (Nat.totient d : ℝ)) ^ 2) ≤
      withinMaxFour251 X ℓ k := by
  unfold withinMaxFour251
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hdvd, hℓ0⟩ := Nat.mem_divisors.mp hd
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  have hφpos : 0 < Nat.totient d := Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hdvd hℓ)
  have hcard : ((rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d)).card =
      Nat.totient d := card_filter_orderOf237 hℓ0 hd
  have hsum : ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      residueCount221 (twistZ220 powResidueVal169 (fun p _ _ => u p))
        X ℓ (4 : ℤ) (E4' ℓ k) v = (orbitCountNatFour237 X ℓ k d : ℝ) := by
    rw [sum_class_twist_eq237 hℓ (fun p hp => powResidueVal169_four_pow_ell223 hℓp hp) hu d,
      orbitCountFour237_eq_orbitCountNatFour237]
  rw [hsum]
  exact sum_sq_sub_mean_le_max265
    (fun v _ => by unfold residueCount221; positivity) hφpos hcard hsum

/-- The order of a Kummer value divides `ℓ`. -/
theorem orderOf_mem_divisors265 {X ℓ p : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hp : p ∈ apFinset169 X ℓ (E4' ℓ k)) :
    orderOf (powResidueVal169 p ℓ (4 : ℤ)) ∈ ℓ.divisors :=
  Nat.mem_divisors.mpr
    ⟨orderOf_dvd_of_pow_eq_one (powResidueVal169_four_pow_ell223 hℓp hp), hℓp.pos.ne'⟩

/-- **A chosen representative of each order class of `μ_ℓ`** (`1` for
non-divisors of `ℓ`): the residue on which the twist concentrates the class. -/
noncomputable def maxRep265 {ℓ : ℕ} (hℓp : ℓ.Prime) (d : ℕ) : ℂ :=
  if hd : d ∈ ℓ.divisors then
    Classical.choose (Finset.card_pos (s := classFinsetFour237 ℓ d) |>.mp (by
      rw [card_classFinsetFour237 hℓp.pos hd]
      exact Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hℓp.pos)))
  else 1

theorem maxRep265_mem {ℓ : ℕ} (hℓp : ℓ.Prime) {d : ℕ} (hd : d ∈ ℓ.divisors) :
    maxRep265 hℓp d ∈ classFinsetFour237 ℓ d := by
  unfold maxRep265
  rw [dite_eq_left hd]
  exact Classical.choose_spec _

theorem orderOf_maxRep265 {ℓ : ℕ} (hℓp : ℓ.Prime) {d : ℕ} (hd : d ∈ ℓ.divisors) :
    orderOf (maxRep265 hℓp d) = d :=
  (mem_classFinsetFour237.mp (maxRep265_mem hℓp hd)).2

/-- **Existence of the concentrating unit exponent:** some `w` coprime to `2ℓ`
sends `powResidueVal169 p ℓ 4` to the class representative of its order. -/
theorem exists_maxTwistUnit265 {X ℓ p : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (hp : p ∈ apFinset169 X ℓ (E4' ℓ k)) :
    ∃ w : ℕ, Nat.Coprime w (2 * ℓ) ∧
      powResidueVal169 p ℓ (4 : ℤ) ^ w =
        maxRep265 hℓp (orderOf (powResidueVal169 p ℓ (4 : ℤ))) := by
  have hd := orderOf_mem_divisors265 hℓp hp
  refine exists_unit_pow_eq_of_orderOf_eq237 (m := 2 * ℓ)
    (by have h := hℓp.pos; omega)
    (by rw [mul_comm 2 ℓ, pow_mul, powResidueVal169_four_pow_ell223 hℓp hp, one_pow]) ?_ ?_
  · rw [mul_comm 2 ℓ, pow_mul,
      classFinsetFour237_pow_eq_one237 (maxRep265_mem hℓp hd), one_pow]
  · rw [orderOf_maxRep265 hℓp hd]

/-- **The concentrating twist exponent of `p`:** a unit exponent sending
`powResidueVal169 p ℓ 4` to the class representative `maxRep265` of its order
(junk `1` outside the AP finset). -/
noncomputable def maxTwistU265 (X ℓ : ℕ) (hℓp : ℓ.Prime) (k : ℤ) (p : ℕ) : ℕ :=
  if hp : p ∈ apFinset169 X ℓ (E4' ℓ k) then
    Classical.choose (exists_maxTwistUnit265 hℓp k hp)
  else 1

theorem coprime_maxTwistU265 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) (p : ℕ) :
    Nat.Coprime (maxTwistU265 X ℓ hℓp k p) (2 * ℓ) := by
  unfold maxTwistU265
  split
  · exact (Classical.choose_spec
      (exists_maxTwistUnit265 hℓp k ‹p ∈ apFinset169 X ℓ (E4' ℓ k)›)).1
  · exact Nat.coprime_one_left _

theorem maxTwistU265_pow_eq265 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) {p : ℕ}
    (hp : p ∈ apFinset169 X ℓ (E4' ℓ k)) :
    powResidueVal169 p ℓ (4 : ℤ) ^ maxTwistU265 X ℓ hℓp k p =
      maxRep265 hℓp (orderOf (powResidueVal169 p ℓ (4 : ℤ))) := by
  unfold maxTwistU265
  rw [dite_eq_left hp]
  exact (Classical.choose_spec (exists_maxTwistUnit265 hℓp k hp)).2

/-- **The class counts of the concentrating twist are the target fibre sizes.** -/
theorem residueCount_maxTwist265 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) (v : ℂ) :
    residueCount221 (twistZ220 powResidueVal169 (fun p _ _ => maxTwistU265 X ℓ hℓp k p))
        X ℓ (4 : ℤ) (E4' ℓ k) v =
      (((apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => maxRep265 hℓp (orderOf (powResidueVal169 p ℓ (4 : ℤ))) = v)).card : ℝ) := by
  unfold residueCount221
  have hfilter : (apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => twistZ220 powResidueVal169
          (fun p _ _ => maxTwistU265 X ℓ hℓp k p) p ℓ (4 : ℤ) = v) =
      (apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => maxRep265 hℓp (orderOf (powResidueVal169 p ℓ (4 : ℤ))) = v) := by
    apply Finset.filter_congr
    intro p hp
    rw [show twistZ220 powResidueVal169 (fun p _ _ => maxTwistU265 X ℓ hℓp k p) p ℓ (4 : ℤ) =
        powResidueVal169 p ℓ (4 : ℤ) ^ maxTwistU265 X ℓ hℓp k p from rfl,
      maxTwistU265_pow_eq265 hℓp k hp]
  rw [hfilter]

/-- The number of AP primes whose value has order `d` is the natural orbit
count (the order-`d` prime class is the union of the `d`-fibres). -/
theorem card_filter_orderOf_eq_orbitCountNat265 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) (d : ℕ) :
    ((apFinset169 X ℓ (E4' ℓ k)).filter
      (fun p => orderOf (powResidueVal169 p ℓ (4 : ℤ)) = d)).card =
      orbitCountNatFour237 X ℓ k d := by
  rw [orbitCountNatFour237, orbitCountNatFourZ237]
  have hmaps : ∀ p ∈ (apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => orderOf (powResidueVal169 p ℓ (4 : ℤ)) = d),
      powResidueVal169 p ℓ (4 : ℤ) ∈
        (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨mem_rootsOfUnityFinset221 hℓp.pos.ne' (powResidueVal169_four_pow_ell223 hℓp hp.1),
      hp.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro v hv
  congr 1
  rw [Finset.filter_filter]
  apply Finset.filter_congr
  intro p hp
  have hv' : orderOf v = d := (Finset.mem_filter.mp hv).2
  constructor
  · rintro ⟨-, h2⟩
    exact h2
  · intro h2
    exact ⟨by rw [h2, hv'], h2⟩

/-- **The fibre count of the concentrating twist, per class:** on the class `d`,
the count is `O_d` at the representative and `0` elsewhere. -/
theorem residueCount_maxTwist_eq_if265 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) {d : ℕ}
    (hd : d ∈ ℓ.divisors) {v : ℂ} (hv : v ∈ classFinsetFour237 ℓ d) :
    residueCount221 (twistZ220 powResidueVal169 (fun p _ _ => maxTwistU265 X ℓ hℓp k p))
        X ℓ (4 : ℤ) (E4' ℓ k) v =
      if v = maxRep265 hℓp d then (orbitCountNatFour237 X ℓ k d : ℝ) else 0 := by
  rw [residueCount_maxTwist265 hℓp k v]
  by_cases hvd : v = maxRep265 hℓp d
  · rw [ite_eq_left hvd]
    have hfilter : (apFinset169 X ℓ (E4' ℓ k)).filter
          (fun p => maxRep265 hℓp (orderOf (powResidueVal169 p ℓ (4 : ℤ))) = v) =
        (apFinset169 X ℓ (E4' ℓ k)).filter
          (fun p => orderOf (powResidueVal169 p ℓ (4 : ℤ)) = d) := by
      apply Finset.filter_congr
      intro p hp
      constructor
      · intro h
        have h' : orderOf (maxRep265 hℓp (orderOf (powResidueVal169 p ℓ (4 : ℤ)))) =
            orderOf v := by rw [h]
        rw [orderOf_maxRep265 hℓp (orderOf_mem_divisors265 hℓp hp),
          (mem_classFinsetFour237.mp hv).2] at h'
        exact h'
      · intro h
        rw [h, hvd]
    rw [hfilter]
    exact_mod_cast card_filter_orderOf_eq_orbitCountNat265 hℓp k d
  · rw [ite_eq_right hvd, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp h
    apply hvd
    have h' : orderOf (maxRep265 hℓp (orderOf (powResidueVal169 p ℓ (4 : ℤ)))) =
        orderOf v := by rw [h]
    rw [orderOf_maxRep265 hℓp (orderOf_mem_divisors265 hℓp hp),
      (mem_classFinsetFour237.mp hv).2] at h'
    rw [← h, h']

/-- **The concentrating twist attains the maximum.** -/
theorem within_maxTwist_eq265 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    (∑ d ∈ ℓ.divisors,
      ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
        (residueCount221 (twistZ220 powResidueVal169
            (fun p _ _ => maxTwistU265 X ℓ hℓp k p))
            X ℓ (4 : ℤ) (E4' ℓ k) v -
          (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
            residueCount221 (twistZ220 powResidueVal169
              (fun p _ _ => maxTwistU265 X ℓ hℓp k p))
              X ℓ (4 : ℤ) (E4' ℓ k) v) /
            (Nat.totient d : ℝ)) ^ 2) =
      withinMaxFour251 X ℓ k := by
  unfold withinMaxFour251
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hdvd, hℓ0⟩ := Nat.mem_divisors.mp hd
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  have hφpos : 0 < Nat.totient d := Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hdvd hℓ)
  have hφR : (Nat.totient d : ℝ) ≠ 0 := by exact_mod_cast hφpos.ne'
  have hcard : ((rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d)).card =
      Nat.totient d := card_filter_orderOf237 hℓ0 hd
  have hsum : ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      residueCount221 (twistZ220 powResidueVal169
        (fun p _ _ => maxTwistU265 X ℓ hℓp k p)) X ℓ (4 : ℤ) (E4' ℓ k) v =
      (orbitCountNatFour237 X ℓ k d : ℝ) := by
    rw [sum_class_twist_eq237 hℓ (fun p hp => powResidueVal169_four_pow_ell223 hℓp hp)
      (fun p => coprime_maxTwistU265 hℓp k p) d, orbitCountFour237_eq_orbitCountNatFour237]
  have hid := sum_sq_sub_mean228 ((rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d))
    (residueCount221 (twistZ220 powResidueVal169
      (fun p _ _ => maxTwistU265 X ℓ hℓp k p)) X ℓ (4 : ℤ) (E4' ℓ k))
    hφR (by exact_mod_cast hcard) hsum
  have hMsq : ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      (residueCount221 (twistZ220 powResidueVal169
        (fun p _ _ => maxTwistU265 X ℓ hℓp k p)) X ℓ (4 : ℤ) (E4' ℓ k) v) ^ 2 =
      (orbitCountNatFour237 X ℓ k d : ℝ) ^ 2 := by
    rw [Finset.sum_eq_single (maxRep265 hℓp d)]
    · rw [residueCount_maxTwist_eq_if265 hℓp k hd (maxRep265_mem hℓp hd), ite_eq_left rfl]
    · intro v hv hne
      rw [residueCount_maxTwist_eq_if265 hℓp k hd hv, ite_eq_right hne]
      simp
    · intro h
      exact absurd (maxRep265_mem hℓp hd) h
  rw [hsum, hid, hMsq]
  field_simp

/-- **The maximum lies in the twist class.** -/
theorem withinMax_mem_twistClass265 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    withinMaxFour251 X ℓ k ∈ twistClassWithinFour251 X ℓ k :=
  ⟨maxTwistU265 X ℓ hℓp k, coprime_maxTwistU265 hℓp k, (within_maxTwist_eq265 hℓp k).symm⟩

/-- **The twist-class maximum of the within part** (`IsGreatest`), the exact
complement of `isLeast_twistClassWithinFour251`. -/
theorem isGreatest_withinMax251 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    IsGreatest (twistClassWithinFour251 X ℓ k) (withinMaxFour251 X ℓ k) :=
  ⟨withinMax_mem_twistClass265 hℓp k,
    fun _ ⟨u, hu, hval⟩ => hval ▸ within_twist_le_withinMax265 hℓp k hu⟩

/-! ## 4. The max-based sufficient condition and its refutation (N1 no-go) -/

/-- **The sufficient condition read off the maximum:** the summed maximum is at
the `(log X)^5` scale. -/
def WithinMaxLogFive251 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, withinMaxFour251 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **The excess is at most max minus min** (the canonical within value is one
point of the twist class). -/
theorem withinExcessFour251_le_withinMax_sub_remainder {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    withinExcessFour251 X ℓ k ≤ withinMaxFour251 X ℓ k - withinRemainderFour237 X ℓ k := by
  have hmem : withinOrbitFour237 X ℓ k ∈ twistClassWithinFour251 X ℓ k := by
    have hz : twistZ220 powResidueVal169 (fun p _ _ => (1 : ℕ)) = powResidueVal169 := by
      funext p ℓ' a
      exact pow_one _
    refine ⟨fun _ => 1, fun p => Nat.coprime_one_left _, ?_⟩
    rw [hz]
    unfold withinOrbitFour237
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro v hv
    simp only [orbitCountFour237]
  have hle := (isGreatest_withinMax251 hℓp k).2 hmem
  unfold withinExcessFour251
  linarith

/-- **The excess is at most the maximum** (the remainder is nonnegative). -/
theorem withinExcessFour251_le_withinMax265 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    withinExcessFour251 X ℓ k ≤ withinMaxFour251 X ℓ k :=
  (withinExcessFour251_le_withinMax_sub_remainder hℓp k).trans
    (by linarith [withinRemainderFour237_nonneg X ℓ k])

/-- **The max-based sufficient condition implies the within wall.** -/
theorem withinExcessLogFive251_of_withinMax251 {k : ℤ} (h : WithinMaxLogFive251 k) :
    WithinExcessLogFive251 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  calc (∑ ℓ ∈ levelRange169 X, withinExcessFour251 X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X, withinMaxFour251 X ℓ k :=
        Finset.sum_le_sum (fun ℓ hℓ =>
          withinExcessFour251_le_withinMax265 (mem_levelRange169.mp hℓ).2.2.1 k)
    _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := hb X hX

/-- At `ℓ = 3`, the `d = 3` orbit count is the nonprincipal AP count
`N − N₁` (`d = 1` carries `N₁`). -/
theorem orbitCountNatFour_three_eq_card_sub265 (X : ℕ) (k : ℤ) :
    (orbitCountNatFour237 X 3 k 3 : ℝ) =
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) - (cubeCount225 X k 1 : ℝ) := by
  have hsum := sum_orbitCountFour237 (by norm_num : Nat.Prime 3) k X
  rw [divisors_three237, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3)] at hsum
  have h1 : orbitCountFour237 X 3 k 1 = (cubeCount225 X k 1 : ℝ) := by
    rw [orbitCountFour_one237 (by norm_num) X k, residueCount221_three_eq_cubeCount226]
  have h3 : orbitCountFour237 X 3 k 3 = (orbitCountNatFour237 X 3 k 3 : ℝ) :=
    orbitCountFour237_eq_orbitCountNatFour237 X 3 k 3
  rw [h1, h3] at hsum
  linarith

/-- **The `d = 3` orbit count has the lumped nonprincipal density:**
`O₃·logX/X → 1/3` (`tendsto_cubeNonprincipal229`). -/
theorem tendsto_orbitCountNatFour_three_scaled265 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (orbitCountNatFour237 X 3 k 3 : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 3)) := by
  have heq : (fun X : ℕ =>
        (orbitCountNatFour237 X 3 k 3 : ℝ) * Real.log (X : ℝ) / (X : ℝ)) =
      (fun X : ℕ => (((apFinset169 X 3 (E4' 3 k)).card : ℝ) - (cubeCount225 X k 1 : ℝ)) *
        Real.log (X : ℝ) / (X : ℝ)) := by
    funext X
    rw [orbitCountNatFour_three_eq_card_sub265]
  rw [heq]
  exact tendsto_cubeNonprincipal229 hk

/-- **Eventual lower bound on `O₃`:** `X/(6 logX) ≤ O₃` eventually, from the
limit `1/3 > 1/6`. -/
theorem eventually_orbitCountNatFour_three_lower265 {k : ℤ} (hk : k ≠ 0) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (X : ℝ) / (6 * Real.log (X : ℝ)) ≤ (orbitCountNatFour237 X 3 k 3 : ℝ) := by
  have hlim := tendsto_orbitCountNatFour_three_scaled265 hk
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 6 : ℝ) < (orbitCountNatFour237 X 3 k 3 : ℝ) * Real.log (X : ℝ) / (X : ℝ) :=
    hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 6 : ℝ) < 1 / 3))
  filter_upwards [hev, Filter.eventually_ge_atTop 16] with X hX hX16
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := by omega
    exact_mod_cast this
  have h1 : (1 / 6 : ℝ) * (X : ℝ) ≤
      (orbitCountNatFour237 X 3 k 3 : ℝ) * Real.log (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hX.le (Nat.cast_nonneg X)
    field_simp at hmul
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 6 * Real.log (X : ℝ))]
  nlinarith

/-- **The max-based sufficient condition is false** for every `k ≠ 0`
(plan N1 no-go): at `ℓ = 3` the maximum is `O₃²/2 ≍ X²/(logX)²`, which beats
every `C·X√X/(log X)^5`.  This refutes the sufficient condition, not the within
wall `WithinExcessLogFive251`. -/
theorem not_withinExcess_of_maxBound265 {k : ℤ} (hk : k ≠ 0) :
    ¬ WithinMaxLogFive251 k := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (eventually_orbitCountNatFour_three_lower265 hk)
  obtain ⟨W, hW⟩ := exists_nat_gt ((72 * C) ^ 2)
  set X : ℕ := max N₀ (max X₀ (max 36 W)) with hXdef
  have hXN₀ : N₀ ≤ X := by rw [hXdef]; exact le_max_left _ _
  have hX₀ : X₀ ≤ X := by
    rw [hXdef]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hX36 : 36 ≤ X := by
    rw [hXdef]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hXW : W ≤ X := by
    rw [hXdef]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hXgt : (72 * C) ^ 2 < (X : ℝ) := by
    have hWX : (W : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXW
    linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := by omega
    exact_mod_cast this
  have hsqrtpos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 (by omega)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  -- the `ℓ = 3` maximum is `O₃²/2`, at least `X²/(72 log²X)`
  have hlow : (X : ℝ) ^ 2 / (72 * (Real.log (X : ℝ)) ^ 2) ≤ withinMaxFour251 X 3 k := by
    have hO3 : (X : ℝ) / (6 * Real.log (X : ℝ)) ≤ (orbitCountNatFour237 X 3 k 3 : ℝ) :=
      hN₀ X hXN₀
    have hsq : (X : ℝ) ^ 2 / (72 * (Real.log (X : ℝ)) ^ 2) =
        ((X : ℝ) / (6 * Real.log (X : ℝ))) ^ 2 / 2 := by
      field_simp
      ring
    rw [withinMaxFour251_three265, hsq]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hO3 2) (by norm_num)
  -- the sum bound
  have hhi : withinMaxFour251 X 3 k ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    have hsingle : withinMaxFour251 X 3 k ≤ ∑ ℓ ∈ levelRange169 X, withinMaxFour251 X ℓ k :=
      Finset.single_le_sum (f := fun ℓ => withinMaxFour251 X ℓ k)
        (fun ℓ _ => withinMaxFour251_nonneg X ℓ k) (three_mem_levelRange237B hX36)
    exact le_trans hsingle (hb X hX₀)
  -- the strict gap: `72C < √X·log³X`
  have hmain : 72 * C < Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have hsqrt : 72 * C < Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 72 * C)]
      exact Real.sqrt_lt_sqrt (by positivity) hXgt
    have hlog3 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog1 3
      simpa using h
    have hmul := mul_lt_mul hsqrt hlog3 (by norm_num : (0 : ℝ) < 1) hsqrtpos.le
    simpa using hmul
  have hgap : C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 <
      (X : ℝ) ^ 2 / (72 * (Real.log (X : ℝ)) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg X)
    have hmul := mul_lt_mul_of_pos_left hmain
      (show (0 : ℝ) < (X : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 by positivity)
    have hL : C * (X : ℝ) * Real.sqrt (X : ℝ) * (72 * (Real.log (X : ℝ)) ^ 2) =
        ((X : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) * (72 * C) := by ring
    have hR : (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 5 =
        ((X : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) *
          (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) := by
      rw [show ((X : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) *
            (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) =
          (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
            ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 3) by ring, hsqX]
      ring
    rw [hL, hR]
    exact hmul
  linarith

end ProofGen.Erdos479
