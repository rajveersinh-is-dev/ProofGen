module

public import ProofGen.Erdos479.Phase235OrbitKummer
public import ProofGen.Erdos479.Phase237OrbitWithin
public import ProofGen.Erdos479.Phase229WeakKummer
public import Mathlib.Data.Int.CardIntervalMod

/-!
# Erdős Problem 479: Phase 237 (sub-file) — twist normal form of the Kummer statistic

## What this file does

This file is the "twist normal form" companion of `Phase237OrbitWithin`.  The
starting point is the exact orbit/within splitting of the Kummer Pearson
statistic

```
χ²(z) = within(z) + orbit(z)
```

(`chiSq221_eq_withinOrbit_add_orbitWeighted237`), where the orbit part
`orbitWeighted237` only sees the order-class counts `O_d = ∑_{orderOf v = d} N_v`
and the within part is the sum of the centred squares inside each order class.
Phase 235 proved that a *global* unit twist permutes each order class and hence
leaves orbit counts and `χ²` invariant; the question here is what the *whole
twist class* (all admissible per-prime unit twists) can do.

## Main statements

### 1. Unit powers are transitive on an order class (`exists_unit_pow_eq_of_orderOf_eq237`)

For `m ≠ 0`, `v, w ∈ ℂ` with `v^m = w^m = 1` and `orderOf v = orderOf w`, there is
a unit `u` (`Nat.Coprime u m`) with `v ^ u = w`.  This is the exact finite-group
statement behind "order classes are the orbits of the unit action": the Galois
group `(ZMod m)^×` acts transitively on the primitive `d`-th roots for each
`d ∣ m`.  The proof lifts the unit `i` with `v^i = w` (`IsPrimitiveRoot`,
`i` coprime to `orderOf v`) along the surjection `(ZMod m)^× → (ZMod d)^×`
(`ZMod.unitsMap_surjective`).

### 2. Twist normal form: the orbit part is the minimum over the real relaxation

For an admissible per-prime twist `u` (all `u p ℓ a` coprime to `2ℓ`):

* `orbitCount235_twist_eq237`: `O_d(z^u) = O_d(z)` (each value keeps its order);
* `orbitWeighted237_twist_eq237`: `orbit(z^u) = orbit(z)` — the orbit part is
  constant on the twist class;
* `chiSq221_twist_eq_within_add_orbit237`:
  `χ²(z^u) = within(z^u) + orbit(z)`;
* `orbitWeighted237_le_chiSq221_twist237`: `orbit(z) ≤ χ²(z^u)`: the orbit part
  is a lower bound for `χ²` on the whole twist class;
* `orbitWeighted237_le_sum_sq_of_classSums237` + `exists_classSums_sum_sq_eq_orbitWeighted237`:
  over *real* class-count vectors with the same order-class sums, `orbit(z)` is
  exactly the minimum of `∑_v (n_v − N/m)²`, attained at the uniform vector
  `n_v = O_d/φ(d)`.  This is the exact "min" identity available in the
  definitions; with integer counts the minimum can be strictly larger (§3).

### 3. The integer defect: a corrected remainder term

For integer counts `n : Fin φ → ℕ` with `∑ n_i = O` and real mean `O/φ`,

`∑_i (n_i − O/φ)² ≥ (O % φ)·(φ − O % φ)/φ`

(`int_remainder_le_sum_sq_sub237`, and `int_remainder_le_sum_sq_sub_finset237`
on a general finset), so a twist, which only redistributes the integer class
counts inside each order class, leaves at least
`(O_d % φ_d)(φ_d − O_d % φ_d)/φ_d` inside class `d`.  Summing over the classes
gives the remainder term `withinRemainder237` with
`withinRemainder237_le_withinOrbit237 : withinRemainder237 ≤ withinOrbit237`
and hence `orbit_add_withinRemainder_le_chiSq_twist237`:
`orbit(z) + withinRemainder237(z) ≤ χ²(z^u)` for every admissible twist `u`.
The defect is at most a quarter of the level:
`withinRemainder237_le237 : withinRemainder237 ≤ ℓ/2 = (2ℓ)/4`.

The minimum of `χ²` over the twist class is therefore squeezed between
`orbit + withinRemainder` and `orbit + (2ℓ)/4`: the upper bound requires the
balanced redistribution to be realised by a twist (a matching argument) and is
**not** proved here.  The research memo `research/wave2/DISC_B_kummer.md`
(Idea 6) states the inequality in the opposite direction
(`χ² ≥ orbit + 2ℓ/4`); that direction is false (an empty AP finset gives
`χ² = 0`), the corrected statement is the one proved here.

### 4. The signed remainder is a twist-class invariant

`kummerSignedDevZ220_twist_eq220` (Phase 220) already proves that the signed
deviation is unchanged by every admissible per-prime twist, although the
individual character sums move.  We re-export it in twist-class form:
`kummerSignedDev_twist_eq_twist237` (any two admissible twists of the same
admissible family have the same signed deviation).

## Honesty notes

All statements here are finite algebra/group theory, fully proved.  No growth,
boundedness or equidistribution statement is claimed, `OrbitKLogFive237` and
`OrbitFourLogFive237` (Phase 237) remain open named hypotheses, and Erdős 479
remains **OPEN**: no infinitude of any `A(k)` is proved.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

/-! ## 1. Unit powers are transitive on an order class -/

/-- **Transitivity of unit powers on an order class of `μ_m`:** if
`v^m = w^m = 1` and `orderOf v = orderOf w`, then some unit exponent `u`
(`Nat.Coprime u m`) sends `v` to `w`. -/
theorem exists_unit_pow_eq_of_orderOf_eq237 {m : ℕ} (hm : m ≠ 0) {v w : ℂ}
    (hv : v ^ m = 1) (hw : w ^ m = 1) (h : orderOf v = orderOf w) :
    ∃ u : ℕ, Nat.Coprime u m ∧ v ^ u = w := by
  haveI : NeZero m := ⟨hm⟩
  have hdv : orderOf v ∣ m := orderOf_dvd_of_pow_eq_one hv
  have hdpos : 0 < orderOf v := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hm)
  haveI : NeZero (orderOf v) := ⟨hdpos.ne'⟩
  have hvd : IsPrimitiveRoot v (orderOf v) := IsPrimitiveRoot.orderOf v
  have hwd : IsPrimitiveRoot w (orderOf v) := h.symm ▸ IsPrimitiveRoot.orderOf w
  obtain ⟨i, hi_lt, hi⟩ := hvd.eq_pow_of_pow_eq_one (h.symm ▸ pow_orderOf_eq_one w)
  have hcop : Nat.Coprime i (orderOf v) := by
    have h1 : IsPrimitiveRoot (v ^ i) (orderOf v) := hi.symm ▸ hwd
    rwa [hvd.pow_iff_coprime hdpos i] at h1
  -- lift the unit `i` mod `orderOf v` to a unit mod `m`
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective hdv (ZMod.unitOfCoprime i hcop)
  refine ⟨(U : ZMod m).val, ZMod.val_coe_unit_coprime U, ?_⟩
  have hmod : (U : ZMod m).val ≡ i [MOD orderOf v] := by
    have h1 : ((U : ZMod m).cast : ZMod (orderOf v)) =
        ((ZMod.unitOfCoprime i hcop : (ZMod (orderOf v))ˣ) : ZMod (orderOf v)) := by
      have := congrArg (fun x : (ZMod (orderOf v))ˣ => (x : ZMod (orderOf v))) hU
      rwa [ZMod.unitsMap_val] at this
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_eq_val] at h1
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  calc v ^ (U : ZMod m).val = v ^ ((U : ZMod m).val % orderOf v) :=
        pow_eq_pow_mod _ (pow_orderOf_eq_one v)
    _ = v ^ (i % orderOf v) := by rw [hmod]
    _ = v ^ i := by rw [Nat.mod_eq_of_lt hi_lt]
    _ = w := hi

/-! ## 2. Per-prime twists: the orbit part is twist-invariant -/

/-- **Fiberwise identity for class counts:** if every value `z p ℓ a` on the AP
finset is an `m`-th root of unity (`m ≠ 0`), then for any predicate `S` on `ℂ`
the `S`-weighted mass of the class counts is the number of primes whose value
satisfies `S`:
`∑_{v ∈ μ_m, S v} N_v = #{p ∈ AP : S (z p ℓ a)}`. -/
theorem sum_filter_residueCount237 {m : ℕ} (hm : m ≠ 0) {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ m = 1)
    (S : ℂ → Prop) (inst : DecidablePred S) :
    ∑ v ∈ @Finset.filter ℂ S inst (rootsOfUnityFinset221 m), residueCount221 z X ℓ a E v =
      ∑ p ∈ apFinset169 X ℓ E, if S (z p ℓ a) then (1 : ℝ) else 0 := by
  have hmem : ∀ p ∈ apFinset169 X ℓ E, z p ℓ a ∈ rootsOfUnityFinset221 m :=
    fun p hp => mem_rootsOfUnityFinset221 hm (hz p hp)
  have hN : ∀ v, residueCount221 z X ℓ a E v =
      ∑ p ∈ apFinset169 X ℓ E, if z p ℓ a = v then (1 : ℝ) else 0 := by
    intro v
    rw [residueCount221, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  calc ∑ v ∈ @Finset.filter ℂ S inst (rootsOfUnityFinset221 m), residueCount221 z X ℓ a E v
      = ∑ v ∈ @Finset.filter ℂ S inst (rootsOfUnityFinset221 m),
          ∑ p ∈ apFinset169 X ℓ E, if z p ℓ a = v then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun v _ => hN v)
    _ = ∑ p ∈ apFinset169 X ℓ E,
          ∑ v ∈ @Finset.filter ℂ S inst (rootsOfUnityFinset221 m),
            if z p ℓ a = v then (1 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ p ∈ apFinset169 X ℓ E, if S (z p ℓ a) then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_filter, hmem p hp, true_and]

/-- **Orbit counts are invariant under per-prime unit twists:** for
`u p ℓ a` a unit mod `2ℓ`, each value `z p ℓ a` keeps its order
(`orderOf_pow_unit235`), so the mass on each order class is unchanged:
`O_d(z^u) = O_d(z)`. -/
theorem orbitCount235_twist_eq237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    {u : ℕ → ℕ → ℤ → ℕ} (hℓ : 0 < ℓ)
    (hu : ∀ p, Nat.Coprime (u p ℓ a) (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (d : ℕ) :
    orbitCount235 (twistZ220 z u) X ℓ a E d = orbitCount235 z X ℓ a E d := by
  have hm : 2 * ℓ ≠ 0 := by omega
  have hz' : ∀ p ∈ apFinset169 X ℓ E,
      (twistZ220 z u p ℓ a) ^ (2 * ℓ) = 1 := by
    intro p hp
    change ((z p ℓ a) ^ (u p ℓ a)) ^ (2 * ℓ) = 1
    rw [← pow_mul, mul_comm (u p ℓ a) (2 * ℓ), pow_mul, hz p hp, one_pow]
  unfold orbitCount235
  have h1 := sum_filter_residueCount237 (m := 2 * ℓ) hm hz'
    (fun v => orderOf v = d) (fun a => instDecidableEqNat (orderOf a) d)
  have h2 := sum_filter_residueCount237 (m := 2 * ℓ) hm hz
    (fun v => orderOf v = d) (fun a => instDecidableEqNat (orderOf a) d)
  have h3 : (∑ p ∈ apFinset169 X ℓ E,
        if orderOf (twistZ220 z u p ℓ a) = d then (1 : ℝ) else 0) =
      ∑ p ∈ apFinset169 X ℓ E, if orderOf (z p ℓ a) = d then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    have hord : orderOf (twistZ220 z u p ℓ a) = orderOf (z p ℓ a) :=
      orderOf_pow_unit235 (hu p) (hz p hp)
    by_cases hc : orderOf (z p ℓ a) = d
    · rw [ite_eq_left hc, ite_eq_left (hord.trans hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hord.symm.trans h'))]
  exact h1.trans (h3.trans h2.symm)

/-- **The orbit part is constant on the twist class:**
`orbit(z^u) = orbit(z)` for every admissible per-prime unit twist. -/
theorem orbitWeighted237_twist_eq237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ → ℕ → ℤ → ℕ} (hℓ : 0 < ℓ)
    (hu : ∀ p, Nat.Coprime (u p ℓ a) (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    orbitWeighted237 (twistZ220 z u) X ℓ a E = orbitWeighted237 z X ℓ a E := by
  unfold orbitWeighted237
  apply Finset.sum_congr rfl
  intro d _
  rw [orbitCount235_twist_eq237 hℓ hu hz d]

/-- **`χ²` under a per-prime twist:** `χ²(z^u) = within(z^u) + orbit(z)`: the
orbit part is twist-invariant, so all twist-dependence sits in the within part. -/
theorem chiSq221_twist_eq_within_add_orbit237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ → ℕ → ℤ → ℕ} (hℓ : 0 < ℓ)
    (hu : ∀ p, Nat.Coprime (u p ℓ a) (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    chiSq221 (twistZ220 z u) X ℓ a E =
      withinOrbit237 (twistZ220 z u) X ℓ a E + orbitWeighted237 z X ℓ a E := by
  have hz' : ∀ p ∈ apFinset169 X ℓ E,
      (twistZ220 z u p ℓ a) ^ (2 * ℓ) = 1 := by
    intro p hp
    change ((z p ℓ a) ^ (u p ℓ a)) ^ (2 * ℓ) = 1
    rw [← pow_mul, mul_comm (u p ℓ a) (2 * ℓ), pow_mul, hz p hp, one_pow]
  rw [chiSq221_eq_withinOrbit_add_orbitWeighted237 hℓ hz',
    orbitWeighted237_twist_eq237 hℓ hu hz]

/-- **The orbit part is a lower bound for `χ²`:** `orbit(z) ≤ χ²(z)`. -/
theorem orbitWeighted237_le_chiSq221 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    orbitWeighted237 z X ℓ a E ≤ chiSq221 z X ℓ a E := by
  rw [chiSq221_eq_withinOrbit_add_orbitWeighted237 hℓ hz]
  linarith [withinOrbit237_nonneg z X ℓ a E]

/-- **The orbit part is a lower bound for `χ²` on the whole twist class:**
`orbit(z) ≤ χ²(z^u)` for every admissible per-prime unit twist `u`. -/
theorem orbitWeighted237_le_chiSq221_twist237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ → ℕ → ℤ → ℕ} (hℓ : 0 < ℓ)
    (hu : ∀ p, Nat.Coprime (u p ℓ a) (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    orbitWeighted237 z X ℓ a E ≤ chiSq221 (twistZ220 z u) X ℓ a E := by
  rw [chiSq221_twist_eq_within_add_orbit237 hℓ hu hz]
  linarith [withinOrbit237_nonneg (twistZ220 z u) X ℓ a E]

/-! ## 3. The exact minimum over the real relaxation of the twist class -/

/-- **The orbit part is a lower bound for any real class-count vector with the
same order-class sums:** if `∑_{orderOf v = d} n v = O_d` for every `d`, then
`∑_v (n v − N/(2ℓ))² ≥ orbitWeighted237`.  (This is the relaxation of the twist
class in which the counts `n v` may be any reals.) -/
theorem orbitWeighted237_le_sum_sq_of_classSums237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ) {n : ℂ → ℝ}
    (hsum : ∀ d ∈ (2 * ℓ).divisors,
      ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d), n v =
        orbitCount235 z X ℓ a E d) :
    orbitWeighted237 z X ℓ a E ≤
      ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (n v - ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 := by
  have hm : 2 * ℓ ≠ 0 := by omega
  have h := sum_centered_eq_within_add_orbit237 (m := 2 * ℓ) hm
    (s := rootsOfUnityFinset221 (2 * ℓ)) (f := n)
    (N := ((apFinset169 X ℓ E).card : ℝ))
    (fun v hv => pow_eq_one_of_mem_rootsOfUnityFinset221 hv)
    (fun d hd => by rw [card_filter_orderOf237 hm hd])
  rw [show ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) by push_cast; ring] at h
  have hwithin : 0 ≤ ∑ d ∈ (2 * ℓ).divisors,
      ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
        (n v - (∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
          n v) / (Nat.totient d : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have horbit : (∑ d ∈ (2 * ℓ).divisors, (1 / (Nat.totient d : ℝ)) *
      ((∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d), n v) -
        (Nat.totient d : ℝ) * ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) =
      orbitWeighted237 z X ℓ a E := by
    unfold orbitWeighted237
    apply Finset.sum_congr rfl
    intro d hd
    rw [hsum d hd]
  rw [horbit] at h
  linarith [h]

/-- **The uniform class-count vector attains the orbit part:** with
`n v = O_{orderOf v}/φ(orderOf v)` the class sums are `O_d` and the centred
square sum is exactly `orbitWeighted237`.  Together with
`orbitWeighted237_le_sum_sq_of_classSums237` this is the exact minimum
statement over the real relaxation. -/
theorem exists_classSums_sum_sq_eq_orbitWeighted237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ) :
    ∃ n : ℂ → ℝ,
      (∀ d ∈ (2 * ℓ).divisors,
        ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d), n v =
          orbitCount235 z X ℓ a E d) ∧
      ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (n v - ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 =
        orbitWeighted237 z X ℓ a E := by
  have hm : 2 * ℓ ≠ 0 := by omega
  have hφ : ∀ d ∈ (2 * ℓ).divisors, (Nat.totient d : ℝ) ≠ 0 := by
    intro d hd
    have hdpos : 0 < d :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm)
    exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
  have hsumf : ∀ d ∈ (2 * ℓ).divisors,
      ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
        orbitCount235 z X ℓ a E (orderOf v) / (Nat.totient (orderOf v) : ℝ) =
          orbitCount235 z X ℓ a E d := by
    intro d hd
    calc ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
          orbitCount235 z X ℓ a E (orderOf v) / (Nat.totient (orderOf v) : ℝ)
        = ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
            orbitCount235 z X ℓ a E d / (Nat.totient d : ℝ) := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [(Finset.mem_filter.mp hv).2]
      _ = orbitCount235 z X ℓ a E d := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_orderOf237 hm hd, mul_comm,
            div_mul_cancel₀ _ (hφ d hd)]
  refine ⟨fun v => orbitCount235 z X ℓ a E (orderOf v) / (Nat.totient (orderOf v) : ℝ),
    ?_, ?_⟩
  · exact hsumf
  · have h := sum_centered_eq_within_add_orbit237 (m := 2 * ℓ) hm
      (s := rootsOfUnityFinset221 (2 * ℓ))
      (f := fun v => orbitCount235 z X ℓ a E (orderOf v) / (Nat.totient (orderOf v) : ℝ))
      (N := ((apFinset169 X ℓ E).card : ℝ))
      (fun v hv => pow_eq_one_of_mem_rootsOfUnityFinset221 hv)
      (fun d hd => by rw [card_filter_orderOf237 hm hd])
    rw [show ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) by push_cast; ring] at h
    have hwithin : (∑ d ∈ (2 * ℓ).divisors,
        ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
          (orbitCount235 z X ℓ a E (orderOf v) / (Nat.totient (orderOf v) : ℝ) -
            (∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
              orbitCount235 z X ℓ a E (orderOf v) / (Nat.totient (orderOf v) : ℝ)) /
            (Nat.totient d : ℝ)) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      apply Finset.sum_eq_zero
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [hsumf d hd, hv.2]
      ring
    have horbit : (∑ d ∈ (2 * ℓ).divisors, (1 / (Nat.totient d : ℝ)) *
        ((∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
            orbitCount235 z X ℓ a E (orderOf v) / (Nat.totient (orderOf v) : ℝ)) -
          (Nat.totient d : ℝ) * ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) =
        orbitWeighted237 z X ℓ a E := by
      unfold orbitWeighted237
      apply Finset.sum_congr rfl
      intro d hd
      rw [hsumf d hd]
    rw [hwithin, zero_add, horbit] at h
    exact h

/-! ## 4. The integer defect: the minimum over the twist class is not the orbit part -/

/-- **Integer defect of the uniform expectation:** for `φ > 0`, nonnegative
integers `n i` with `∑ n i = O` and real mean `O/φ`,
`∑_i (n i − O/φ)² ≥ (O % φ)(φ − O % φ)/φ`.  This is the exact obstruction to
"the orbit part is the minimum over the twist class": the class counts are
integers, so a twist can only redistribute each order class's mass, leaving at
least `(O % φ)(φ − O % φ)/φ` inside every class.  (The bound is that of the
balanced vector; attainment is not formalised here.) -/
theorem int_remainder_le_sum_sq_sub237 {φ : ℕ} (hφ : 0 < φ) (n : Fin φ → ℕ) (O : ℕ)
    (hO : ∑ i, n i = O) :
    (((O % φ) * (φ - O % φ) : ℕ) : ℝ) / φ ≤
      ∑ i, ((n i : ℝ) - (O : ℝ) / φ) ^ 2 := by
  have hφR : (0 : ℝ) < φ := by exact_mod_cast hφ
  set q := O / φ with hq
  set r := O % φ with hr
  have hOeq : O = q * φ + r := by
    have h := (Nat.div_add_mod O φ).symm
    rw [← hq, ← hr, mul_comm φ q] at h
    exact h
  -- per-term inequality `n² + q(q+1) ≥ (2q+1)n`, from `d(d−1) ≥ 0` at `d = n − q`
  have hkey : ∀ d : ℤ, 0 ≤ d * (d - 1) := by
    intro d
    by_cases h : d ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have htermZ : ∀ i, ((n i : ℤ)) ^ 2 + (q : ℤ) * ((q : ℤ) + 1) ≥
      (2 * (q : ℤ) + 1) * (n i : ℤ) := by
    intro i
    have hd := hkey ((n i : ℤ) - q)
    nlinarith
  have hterm : ∀ i, (n i : ℝ) ^ 2 + (q : ℝ) * ((q : ℝ) + 1) ≥
      (2 * (q : ℝ) + 1) * (n i : ℝ) := by
    intro i
    have h := htermZ i
    have h' : (0 : ℝ) ≤ ((n i : ℝ)) ^ 2 + (q : ℝ) * ((q : ℝ) + 1) -
        (2 * (q : ℝ) + 1) * (n i : ℝ) := by
      have h'' : (0 : ℤ) ≤ ((n i : ℤ)) ^ 2 + (q : ℤ) * ((q : ℤ) + 1) -
          (2 * (q : ℤ) + 1) * (n i : ℤ) := by linarith
      exact_mod_cast h''
    linarith
  have hsum : ∑ i, (n i : ℝ) = (O : ℝ) := by
    rw [← hO, Nat.cast_sum]
  have hsumIneq : ∑ i, ((n i : ℝ) ^ 2 + (q : ℝ) * ((q : ℝ) + 1)) ≥
      ∑ i, ((2 * (q : ℝ) + 1) * (n i : ℝ)) := Finset.sum_le_sum (fun i _ => hterm i)
  have hsumIneq2 : ∑ i, (n i : ℝ) ^ 2 + φ * ((q : ℝ) * ((q : ℝ) + 1)) ≥
      (2 * (q : ℝ) + 1) * (O : ℝ) := by
    have h1 := hsumIneq
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rwa [← Finset.mul_sum, hsum] at h1
  have hO' : (O : ℝ) = (q : ℝ) * φ + r := by
    have : (O : ℝ) = ((q * φ + r : ℕ) : ℝ) := by rw [← hOeq]
    push_cast at this ⊢
    linarith
  have hsq : ∑ i, (n i : ℝ) ^ 2 ≥ (q : ℝ) ^ 2 * φ + 2 * (q : ℝ) * r + r := by
    nlinarith
  have hexp : ∑ i, ((n i : ℝ) - (O : ℝ) / φ) ^ 2 =
      (∑ i, (n i : ℝ) ^ 2) - (O : ℝ) ^ 2 / φ := by
    have h1 : ∑ i, ((n i : ℝ) - (O : ℝ) / φ) ^ 2 =
        ∑ i, ((n i : ℝ) ^ 2 - 2 * ((O : ℝ) / φ) * (n i : ℝ) + ((O : ℝ) / φ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hrem : (((O % φ) * (φ - O % φ) : ℕ) : ℝ) = r * ((φ : ℝ) - r) := by
    rw [← hr, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt O hφ))]
  rw [hrem, hexp]
  have hsplit : ((O : ℝ) ^ 2 / φ + r * ((φ : ℝ) - r) / φ) - (O : ℝ) ^ 2 / φ =
      r * ((φ : ℝ) - r) / φ := by ring
  have hmain : (O : ℝ) ^ 2 / φ + r * ((φ : ℝ) - r) / φ ≤ ∑ i, (n i : ℝ) ^ 2 := by
    have h1 : (O : ℝ) ^ 2 / φ = (q : ℝ) ^ 2 * φ + 2 * (q : ℝ) * r + r ^ 2 / φ := by
      rw [hO']
      field_simp
      ring
    have h2 : r * ((φ : ℝ) - r) / φ = r - r ^ 2 / φ := by
      field_simp
    rw [h1, h2]
    linarith
  linarith

/-! ## 5. The signed remainder is a twist-class invariant -/

/-- **The signed deviation depends only on the twist class:** any two
admissible per-prime unit twists of an admissible family have the same signed
deviation (Phase 220's `kummerSignedDevZ220_twist_eq220`), although the
individual character sums `S_j` move (`kummerCharSumZ220_twist`).  In contrast
`χ²` is not twist-class invariant: `χ²(z^u) = within(z^u) + orbit(z)` moves with
the within part (`chiSq221_twist_eq_within_add_orbit237`), and only the orbit
part is constant. -/
theorem kummerSignedDev_twist_eq_twist237 {z : ℕ → ℕ → ℤ → ℂ} (hz : Admissible220 z)
    {u u' : ℕ → ℕ → ℤ → ℕ}
    (hu : ∀ p ℓ (a : ℤ), ℓ.Prime → 3 ≤ ℓ → Nat.Coprime (u p ℓ a) (2 * ℓ))
    (hu' : ∀ p ℓ (a : ℤ), ℓ.Prime → 3 ≤ ℓ → Nat.Coprime (u' p ℓ a) (2 * ℓ))
    {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDevZ220 (twistZ220 z u) X ℓ k =
      kummerSignedDevZ220 (twistZ220 z u') X ℓ k := by
  rw [kummerSignedDevZ220_twist_eq220 hz hu hℓp hℓ3 hk X,
    kummerSignedDevZ220_twist_eq220 hz hu' hℓp hℓ3 hk X]

/-! ## 6. The integer defect inside every order class -/

/-- **Integer defect on a general finset:** for a finset `s` of positive size and
natural numbers `N v`, `∑_{v∈s} (N v − O/s.card)² ≥ (O % s.card)(s.card − O % s.card)/s.card`
where `O = ∑ N v`. -/
theorem int_remainder_le_sum_sq_sub_finset237 {α : Type*} {s : Finset α}
    (hs : 0 < s.card) (N : α → ℕ) :
    ((((∑ v ∈ s, N v) % s.card) * (s.card - (∑ v ∈ s, N v) % s.card) : ℕ) : ℝ) /
        s.card ≤
      ∑ v ∈ s, ((N v : ℝ) - ((∑ v ∈ s, N v : ℕ) : ℝ) / s.card) ^ 2 := by
  let e : s ≃ Fin s.card := Finset.equivFinOfCardEq rfl
  have hsum₁ : ∑ v ∈ s, ((N v : ℝ) - ((∑ v ∈ s, N v : ℕ) : ℝ) / s.card) ^ 2 =
      ∑ i : Fin s.card,
        ((N (e.symm i) : ℝ) - ((∑ v ∈ s, N v : ℕ) : ℝ) / s.card) ^ 2 := by
    rw [← Finset.sum_coe_sort (s := s)]
    exact Fintype.sum_equiv e
      (fun v : s => ((N ↑v : ℝ) - ((∑ v ∈ s, N v : ℕ) : ℝ) / s.card) ^ 2)
      (fun i => ((N (e.symm i) : ℝ) - ((∑ v ∈ s, N v : ℕ) : ℝ) / s.card) ^ 2)
      (fun v => by simp)
  have hsum₂ : (∑ i : Fin s.card, N (e.symm i)) = ∑ v ∈ s, N v := by
    rw [← Finset.sum_coe_sort (s := s)]
    exact (Fintype.sum_equiv e (fun v : s => N ↑v) (fun i => N (e.symm i)) (fun v => by simp)).symm
  have h := int_remainder_le_sum_sq_sub237 hs (fun i => N (e.symm i)) (∑ v ∈ s, N v) hsum₂
  rwa [hsum₁]

/-- **Natural orbit count:** the number of primes whose value has order `d`
(`O_d` as a natural number). -/
noncomputable def orbitCountNat237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ)
    (d : ℕ) : ℕ :=
  ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
    ((apFinset169 X ℓ E).filter fun p => z p ℓ a = v).card

/-- `orbitCount235` is the cast of the natural orbit count. -/
theorem orbitCount235_eq_orbitCountNat237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) (d : ℕ) :
    orbitCount235 z X ℓ a E d = (orbitCountNat237 z X ℓ a E d : ℝ) := by
  unfold orbitCount235 orbitCountNat237 residueCount221
  push_cast
  rfl

/-- **The integer defect per order class:** inside an order class the centred
squares exceed `(O_d % φ_d)(φ_d − O_d % φ_d)/φ_d` because the class counts are
integers. -/
theorem class_remainder_le_withinSum237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (hℓ : 0 < ℓ) {d : ℕ} (hd : d ∈ (2 * ℓ).divisors) :
    ((((orbitCountNat237 z X ℓ a E d) % Nat.totient d) *
        (Nat.totient d - orbitCountNat237 z X ℓ a E d % Nat.totient d) : ℕ) : ℝ) /
        Nat.totient d ≤
      ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
        (residueCount221 z X ℓ a E v - orbitCount235 z X ℓ a E d / (Nat.totient d : ℝ)) ^ 2 := by
  have hm : 2 * ℓ ≠ 0 := by omega
  have hdpos : 0 < d :=
    Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm)
  have hφpos : 0 < Nat.totient d := Nat.totient_pos.mpr hdpos
  have hcard : ((rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d)).card =
      Nat.totient d := card_filter_orderOf237 hm hd
  have h := int_remainder_le_sum_sq_sub_finset237
    (s := (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d))
    (N := fun v => ((apFinset169 X ℓ E).filter fun p => z p ℓ a = v).card)
    (by rw [hcard]; exact hφpos)
  have hsumN : ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
      ((apFinset169 X ℓ E).filter fun p => z p ℓ a = v).card = orbitCountNat237 z X ℓ a E d := rfl
  rw [hcard, hsumN] at h
  have hcast : ((orbitCountNat237 z X ℓ a E d : ℕ) : ℝ) = orbitCount235 z X ℓ a E d :=
    (orbitCount235_eq_orbitCountNat237 z X ℓ a E d).symm
  rw [hcast] at h
  have hR : ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
      (residueCount221 z X ℓ a E v - orbitCount235 z X ℓ a E d / (Nat.totient d : ℝ)) ^ 2 =
      ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
      ((((apFinset169 X ℓ E).filter fun p => z p ℓ a = v).card : ℝ) -
        orbitCount235 z X ℓ a E d / (Nat.totient d : ℝ)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro v _
    rfl
  rw [hR]
  exact h

/-- **The remainder term of the twist normal form:** the sum over the order
classes of the largest integer defect `(O_d % φ_d)(φ_d − O_d % φ_d)/φ_d`. -/
noncomputable def withinRemainder237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  ∑ d ∈ (2 * ℓ).divisors,
    (((orbitCountNat237 z X ℓ a E d) % Nat.totient d) *
        (Nat.totient d - orbitCountNat237 z X ℓ a E d % Nat.totient d) : ℕ) /
      (Nat.totient d : ℝ)

/-- **The within part is at least the integer remainder:**
`withinRemainder237 ≤ withinOrbit237`. -/
theorem withinRemainder237_le_withinOrbit237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (hℓ : 0 < ℓ) :
    withinRemainder237 z X ℓ a E ≤ withinOrbit237 z X ℓ a E := by
  unfold withinRemainder237 withinOrbit237
  apply Finset.sum_le_sum
  intro d hd
  exact class_remainder_le_withinSum237 hℓ hd

/-- **The natural orbit count is twist-invariant:** `O_d(z^u) = O_d(z)` in `ℕ`. -/
theorem orbitCountNat237_twist_eq237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ → ℕ → ℤ → ℕ} (hℓ : 0 < ℓ)
    (hu : ∀ p, Nat.Coprime (u p ℓ a) (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (d : ℕ) :
    orbitCountNat237 (twistZ220 z u) X ℓ a E d = orbitCountNat237 z X ℓ a E d := by
  apply Nat.cast_injective (R := ℝ)
  rw [← orbitCount235_eq_orbitCountNat237, ← orbitCount235_eq_orbitCountNat237,
    orbitCount235_twist_eq237 hℓ hu hz d]

/-- **The remainder term is twist-invariant.** -/
theorem withinRemainder237_twist_eq237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ → ℕ → ℤ → ℕ} (hℓ : 0 < ℓ)
    (hu : ∀ p, Nat.Coprime (u p ℓ a) (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    withinRemainder237 (twistZ220 z u) X ℓ a E = withinRemainder237 z X ℓ a E := by
  unfold withinRemainder237
  apply Finset.sum_congr rfl
  intro d _
  rw [orbitCountNat237_twist_eq237 hℓ hu hz d]

/-- **Twist normal form (integer lower bound):** for every admissible per-prime
unit twist, `orbit + withinRemainder ≤ χ²(z^u)`.  Combined with the exact real
relaxation minimum (`orbitWeighted237_le_sum_sq_of_classSums237`,
`exists_classSums_sum_sq_eq_orbitWeighted237`) this pins the minimum of `χ²`
over the twist class between `orbit + withinRemainder` and `orbit + (2ℓ)/4`
(the upper bound needs the balanced redistribution to be realised by a twist,
which is not proved here). -/
theorem orbit_add_withinRemainder_le_chiSq_twist237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} {u : ℕ → ℕ → ℤ → ℕ} (hℓ : 0 < ℓ)
    (hu : ∀ p, Nat.Coprime (u p ℓ a) (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    orbitWeighted237 z X ℓ a E + withinRemainder237 z X ℓ a E ≤
      chiSq221 (twistZ220 z u) X ℓ a E := by
  have hz' : ∀ p ∈ apFinset169 X ℓ E,
      (twistZ220 z u p ℓ a) ^ (2 * ℓ) = 1 := by
    intro p hp
    change ((z p ℓ a) ^ (u p ℓ a)) ^ (2 * ℓ) = 1
    rw [← pow_mul, mul_comm (u p ℓ a) (2 * ℓ), pow_mul, hz p hp, one_pow]
  have h1 : withinRemainder237 z X ℓ a E ≤ withinOrbit237 (twistZ220 z u) X ℓ a E := by
    rw [← withinRemainder237_twist_eq237 hℓ hu hz]
    exact withinRemainder237_le_withinOrbit237 hℓ
  have h2 := chiSq221_twist_eq_within_add_orbit237 hℓ hu hz
  linarith

/-- **`r(φ − r) ≤ φ²/4`:** the integer defect is at most a quarter of the class. -/
theorem remainder_mul_le_sq_div_four237 (φ r : ℕ) (hr : r ≤ φ) :
    ((r * (φ - r) : ℕ) : ℝ) ≤ (φ : ℝ) ^ 2 / 4 := by
  have hr' : ((φ - r : ℕ) : ℝ) = (φ : ℝ) - r := by
    rw [Nat.cast_sub hr]
  rw [Nat.cast_mul, hr']
  nlinarith [sq_nonneg ((φ : ℝ) - 2 * r)]

/-- **The remainder term is at most `ℓ/2 = (2ℓ)/4`:** summing the class defects
`(O_d % φ_d)(φ_d − O_d % φ_d)/φ_d ≤ φ_d/4` over `d ∣ 2ℓ` and using
`∑_{d ∣ 2ℓ} φ(d) = 2ℓ`.  This is the correct direction of the memo's `2ℓ/4`
constant: it bounds the defect from above. -/
theorem withinRemainder237_le237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hℓ : 0 < ℓ) :
    withinRemainder237 z X ℓ a E ≤ (ℓ : ℝ) / 2 := by
  have hm : 2 * ℓ ≠ 0 := by omega
  have hsum : ∑ d ∈ (2 * ℓ).divisors, (Nat.totient d : ℝ) = ((2 * ℓ : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, Nat.sum_totient]
  unfold withinRemainder237
  calc ∑ d ∈ (2 * ℓ).divisors,
        (((orbitCountNat237 z X ℓ a E d % Nat.totient d) *
          (Nat.totient d - orbitCountNat237 z X ℓ a E d % Nat.totient d) : ℕ) : ℝ) /
          (Nat.totient d : ℝ)
      ≤ ∑ d ∈ (2 * ℓ).divisors, (Nat.totient d : ℝ) / 4 := by
        apply Finset.sum_le_sum
        intro d hd
        have hdpos : 0 < Nat.totient d :=
          Nat.totient_pos.mpr
            (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm))
        have hφR : (0 : ℝ) < Nat.totient d := by exact_mod_cast hdpos
        have hrle : orbitCountNat237 z X ℓ a E d % Nat.totient d ≤ Nat.totient d :=
          (Nat.mod_lt _ hdpos).le
        have h := remainder_mul_le_sq_div_four237 (Nat.totient d)
          (orbitCountNat237 z X ℓ a E d % Nat.totient d) hrle
        rw [div_le_iff₀ hφR]
        calc (((orbitCountNat237 z X ℓ a E d % Nat.totient d) *
              (Nat.totient d - orbitCountNat237 z X ℓ a E d % Nat.totient d) : ℕ) : ℝ)
            ≤ (Nat.totient d : ℝ) ^ 2 / 4 := h
          _ = (Nat.totient d : ℝ) / 4 * Nat.totient d := by ring
    _ = (ℓ : ℝ) / 2 := by
        rw [← Finset.sum_div, hsum]
        have h2l : ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) := by rw [Nat.cast_mul]; norm_num
        rw [h2l]
        ring

/-! ## 7. The twist matching: the balanced redistribution is realisable -/

/-- The order-`d` class of `μ_{2ℓ}` (one orbit of the unit action). -/
noncomputable def classFinset237 (ℓ d : ℕ) : Finset ℂ :=
  (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d)

/-- The primes of the AP finset whose Kummer value has order `d`. -/
noncomputable def primeClass237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ)
    (d : ℕ) : Finset ℕ :=
  (apFinset169 X ℓ E).filter (fun p => orderOf (z p ℓ a) = d)

theorem mem_classFinset237 {ℓ d : ℕ} {v : ℂ} :
    v ∈ classFinset237 ℓ d ↔ v ∈ rootsOfUnityFinset221 (2 * ℓ) ∧ orderOf v = d :=
  Finset.mem_filter

theorem mem_primeClass237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    {d p : ℕ} :
    p ∈ primeClass237 z X ℓ a E d ↔ p ∈ apFinset169 X ℓ E ∧ orderOf (z p ℓ a) = d :=
  Finset.mem_filter

theorem classFinset237_pow_eq_one237 {ℓ d : ℕ} {v : ℂ} (hv : v ∈ classFinset237 ℓ d) :
    v ^ (2 * ℓ) = 1 :=
  pow_eq_one_of_mem_rootsOfUnityFinset221 (mem_classFinset237.mp hv).1

theorem orderOf_coe_classFinset237 {ℓ d : ℕ} (v : classFinset237 ℓ d) :
    orderOf (v : ℂ) = d :=
  (mem_classFinset237.mp v.2).2

/-- The order-`d` class of `μ_{2ℓ}` has `φ(d)` elements. -/
theorem card_classFinset237 {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd : d ∈ (2 * ℓ).divisors) :
    (classFinset237 ℓ d).card = Nat.totient d :=
  card_filter_orderOf237 (by omega) hd

/-- Distinct order classes of primes are disjoint. -/
theorem primeClass237_disjoint237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    {d d' p : ℕ} (h : p ∈ primeClass237 z X ℓ a E d)
    (h' : p ∈ primeClass237 z X ℓ a E d') : d = d' := by
  rw [← (mem_primeClass237.mp h).2, ← (mem_primeClass237.mp h').2]

theorem orderOf_mem_divisors237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hℓ : 0 < ℓ) (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1)
    {p : ℕ} (hp : p ∈ apFinset169 X ℓ E) :
    orderOf (z p ℓ a) ∈ (2 * ℓ).divisors :=
  Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (hz p hp), by omega⟩

/-- The natural orbit count is the cardinality of the prime class. -/
theorem primeClass237_card237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hℓ : 0 < ℓ) (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (d : ℕ) :
    (primeClass237 z X ℓ a E d).card = orbitCountNat237 z X ℓ a E d := by
  have hmaps : ∀ p ∈ primeClass237 z X ℓ a E d, z p ℓ a ∈ classFinset237 ℓ d := by
    intro p hp
    obtain ⟨hpAP, hpd⟩ := mem_primeClass237.mp hp
    exact mem_classFinset237.mpr
      ⟨mem_rootsOfUnityFinset221 (by omega) (hz p hpAP), hpd⟩
  have hfib : ∀ v ∈ classFinset237 ℓ d,
      ((primeClass237 z X ℓ a E d).filter (fun p => z p ℓ a = v)).card =
        ((apFinset169 X ℓ E).filter (fun p => z p ℓ a = v)).card := by
    intro v hv
    congr 1
    rw [primeClass237, Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    constructor
    · exact fun h => h.2
    · intro hpv
      exact ⟨by rw [hpv, (mem_classFinset237.mp hv).2], hpv⟩
  rw [orbitCountNat237, Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl (fun v hv => hfib v hv)

/-- **Fibre count of the residue map on `Fin O`:** among `i < O`, exactly
`O/φ + [j < O % φ]` indices satisfy `i % φ = j`. -/
theorem card_filter_fin_mod237 {φ O : ℕ} (hφ : 0 < φ) (j : Fin φ) :
    ((Finset.univ : Finset (Fin O)).filter (fun i => i.val % φ = j.val)).card =
      O / φ + if j.val < O % φ then 1 else 0 := by
  rw [Finset.card_filter]
  rw [Fin.sum_univ_eq_sum_range (fun t => if t % φ = j.val then (1 : ℕ) else 0)]
  rw [← Finset.card_filter, ← Nat.count_eq_card_filter_range]
  have hmod : ∀ i : ℕ, (i % φ = j.val) ↔ i ≡ j.val [MOD φ] := by
    intro i
    rw [Nat.ModEq, Nat.mod_eq_of_lt j.isLt]
  simp only [hmod]
  rw [Nat.count_modEq_card (b := O) (r := φ) hφ j.val, Nat.mod_eq_of_lt j.isLt]

/-- **The balanced vector's exact centred-square sum (quotient/remainder form):**
for `O = qφ + r`, `r < φ`, the vector `j ↦ q + [j < r]` on `Fin φ` has
`∑_j (c_j − O/φ)² = r(φ − r)/φ`. -/
theorem sum_sq_balanced_qr237 {φ : ℕ} (hφ : 0 < φ) {q r : ℕ} (hr : r < φ) :
    ∑ j : Fin φ,
        (((q + if j.val < r then 1 else 0 : ℕ) : ℝ) - ((q * φ + r : ℕ) : ℝ) / φ) ^ 2 =
      ((r * (φ - r) : ℕ) : ℝ) / φ := by
  have hφR : (0 : ℝ) < φ := by exact_mod_cast hφ
  have hrange : (Finset.range φ).filter (fun i => i < r) = Finset.range r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hind : ∑ j : Fin φ, (if j.val < r then (1 : ℝ) else 0) = r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then (1 : ℝ) else 0)]
    rw [← Finset.sum_filter, hrange, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hsum : ∑ j : Fin φ, (((q + if j.val < r then 1 else 0 : ℕ) : ℝ)) =
      (q * φ + r : ℕ) := by
    have hterm : ∀ j : Fin φ, (((q + if j.val < r then 1 else 0 : ℕ) : ℝ)) =
        (q : ℝ) + (if j.val < r then (1 : ℝ) else 0) := by
      intro j
      push_cast
      rfl
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hind,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hsq : ∑ j : Fin φ, (((q + if j.val < r then 1 else 0 : ℕ) : ℝ)) ^ 2 =
      (q : ℝ) ^ 2 * φ + (2 * (q : ℝ) + 1) * r := by
    have hterm : ∀ j : Fin φ, (((q + if j.val < r then 1 else 0 : ℕ) : ℝ)) ^ 2 =
        (q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * (if j.val < r then (1 : ℝ) else 0) := by
      intro j
      push_cast
      by_cases h : j.val < r <;> simp only [h, ite_true, ite_false] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib,
      ← Finset.mul_sum, hind, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hm : ((φ : ℕ) : ℝ) ≠ 0 := hφR.ne'
  have hid := sum_sq_sub_mean228 (Finset.univ : Finset (Fin φ))
    (fun j => (((q + if j.val < r then 1 else 0 : ℕ) : ℝ))) hm (by simp) hsum
  rw [hsq] at hid
  rw [hid]
  have hO : ((q * φ + r : ℕ) : ℝ) = (q : ℝ) * φ + r := by
    push_cast
    ring
  have hcast : ((r * (φ - r) : ℕ) : ℝ) = r * ((φ : ℝ) - r) := by
    rw [Nat.cast_mul, Nat.cast_sub hr.le]
  rw [hO, hcast]
  field_simp
  ring

/-- **The balanced vector's exact centred-square sum:** the vector
`j ↦ O/φ + [j < O % φ]` on `Fin φ` has `∑_j (c_j − O/φ)² = (O % φ)(φ − O % φ)/φ`. -/
theorem sum_sq_balanced237 {φ : ℕ} (hφ : 0 < φ) (O : ℕ) :
    ∑ j : Fin φ,
        (((O / φ + if j.val < O % φ then 1 else 0 : ℕ) : ℝ) - (O : ℝ) / φ) ^ 2 =
      ((O % φ * (φ - O % φ) : ℕ) : ℝ) / φ := by
  rw [show (O : ℝ) = ((O / φ * φ + O % φ : ℕ) : ℝ) by
    rw [mul_comm (O / φ) φ, Nat.div_add_mod]]
  exact sum_sq_balanced_qr237 hφ (Nat.mod_lt _ hφ)

section TwistMatching237

variable {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}

/-- The order-`d` class of `μ_{2ℓ}`, enumerated by `Fin (φ d)`. -/
noncomputable def classEquiv237 (hℓ : 0 < ℓ) {d : ℕ} (hd : d ∈ (2 * ℓ).divisors) :
    classFinset237 ℓ d ≃ Fin (Nat.totient d) :=
  Finset.equivFinOfCardEq (card_classFinset237 hℓ hd)

/-- The primes of class `d`, enumerated by `Fin (O_d)`. -/
noncomputable def primeEquiv237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (d : ℕ) :
    primeClass237 z X ℓ a E d ≃ Fin (orbitCountNat237 z X ℓ a E d) :=
  Finset.equivFinOfCardEq (primeClass237_card237 hℓ hz d)

/-- The balanced slot assigned to a prime of class `d`: the slot
`index(p) % φ(d)`. -/
noncomputable def classTarget237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) {d : ℕ}
    (hd : d ∈ (2 * ℓ).divisors) (p : ℕ) (hp : p ∈ primeClass237 z X ℓ a E d) :
    classFinset237 ℓ d :=
  (classEquiv237 hℓ hd).symm
    ⟨(primeEquiv237 hℓ hz d ⟨p, hp⟩).val % Nat.totient d,
      Nat.mod_lt _ (Nat.totient_pos.mpr
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)))⟩

/-- **The slot of a prime, read through the enumerations:** the target slot of
`p` is the `j`-slot iff `index(p) % φ(d) = j`. -/
theorem classTarget237_eq_iff (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1)
    {d : ℕ} (hd : d ∈ (2 * ℓ).divisors) {p : ℕ} (hp : p ∈ primeClass237 z X ℓ a E d)
    (v : classFinset237 ℓ d) :
    (classTarget237 hℓ hz hd p hp : ℂ) = (v : ℂ) ↔
      (primeEquiv237 hℓ hz d ⟨p, hp⟩).val % Nat.totient d =
        (classEquiv237 hℓ hd v).val := by
  rw [← Subtype.ext_iff]
  unfold classTarget237
  rw [Equiv.symm_apply_eq]
  exact Fin.ext_iff

/-- **The balanced target of a prime (global form):** the sum over the order
classes of the class target, with the classes' disjointness making exactly one
term survive.  Junk (`0`) outside the AP finset. -/
noncomputable def target237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (p : ℕ) : ℂ :=
  ∑ x ∈ (2 * ℓ).divisors.attach,
    if hp : p ∈ primeClass237 z X ℓ a E x.1 then
      ((classTarget237 hℓ hz x.2 p hp : classFinset237 ℓ x.1) : ℂ)
    else 0

/-- **The global target is the class target of the prime's own class.** -/
theorem target237_eq_classTarget237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1)
    {d : ℕ} (hd : d ∈ (2 * ℓ).divisors) {p : ℕ} (hp : p ∈ primeClass237 z X ℓ a E d) :
    target237 hℓ hz p = (classTarget237 hℓ hz hd p hp : ℂ) := by
  unfold target237
  rw [Finset.sum_eq_single (a := ⟨d, hd⟩)]
  · rw [dif_pos hp]
  · intro x _ hx
    rw [dif_neg]
    intro hmem
    exact hx (Subtype.ext (primeClass237_disjoint237 hmem hp))
  · intro h
    exact absurd (Finset.mem_attach _ _) h

/-- **The target keeps the order:** `orderOf (target p) = orderOf (z p)`. -/
theorem orderOf_target237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) {p : ℕ}
    (hp : p ∈ apFinset169 X ℓ E) :
    orderOf (target237 hℓ hz p) = orderOf (z p ℓ a) := by
  have hd := orderOf_mem_divisors237 hℓ hz hp
  have hmem : p ∈ primeClass237 z X ℓ a E (orderOf (z p ℓ a)) :=
    mem_primeClass237.mpr ⟨hp, rfl⟩
  rw [target237_eq_classTarget237 hℓ hz hd hmem]
  exact orderOf_coe_classFinset237 _

/-- **The target is a root of unity:** `target p ^ (2ℓ) = 1` on the AP finset. -/
theorem target237_pow_eq_one237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) {p : ℕ}
    (hp : p ∈ apFinset169 X ℓ E) : target237 hℓ hz p ^ (2 * ℓ) = 1 := by
  have hd := orderOf_mem_divisors237 hℓ hz hp
  have hmem : p ∈ primeClass237 z X ℓ a E (orderOf (z p ℓ a)) :=
    mem_primeClass237.mpr ⟨hp, rfl⟩
  rw [target237_eq_classTarget237 hℓ hz hd hmem]
  exact classFinset237_pow_eq_one237 (classTarget237 hℓ hz hd p hmem).2

/-- **A unit exponent realising the target:** for `p` in the AP finset there is
`w` coprime to `2ℓ` with `z p ^ w = target p`. -/
theorem exists_twistUnit237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) {p : ℕ}
    (hp : p ∈ apFinset169 X ℓ E) :
    ∃ w : ℕ, Nat.Coprime w (2 * ℓ) ∧ z p ℓ a ^ w = target237 hℓ hz p :=
  exists_unit_pow_eq_of_orderOf_eq237 (m := 2 * ℓ) (by omega) (hz p hp)
    (target237_pow_eq_one237 hℓ hz hp) (orderOf_target237 hℓ hz hp).symm

/-- The chosen unit exponent of `p` (from `exists_twistUnit237`). -/
noncomputable def twistUnit237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (p : ℕ)
    (hp : p ∈ apFinset169 X ℓ E) : ℕ :=
  Classical.choose (exists_twistUnit237 hℓ hz hp)

/-- The twist exponent of `p` (junk `1` outside the AP finset). -/
noncomputable def twistU237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (p : ℕ) : ℕ :=
  if hp : p ∈ apFinset169 X ℓ E then twistUnit237 hℓ hz p hp else 1

theorem coprime_twistU237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (p : ℕ) :
    Nat.Coprime (twistU237 hℓ hz p) (2 * ℓ) := by
  unfold twistU237
  split
  · exact (Classical.choose_spec (exists_twistUnit237 hℓ hz ‹p ∈ apFinset169 X ℓ E›)).1
  · exact Nat.coprime_one_left _

theorem twistU237_pow_eq_target237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) {p : ℕ}
    (hp : p ∈ apFinset169 X ℓ E) :
    z p ℓ a ^ twistU237 hℓ hz p = target237 hℓ hz p := by
  unfold twistU237
  rw [dif_pos hp]
  exact (Classical.choose_spec (exists_twistUnit237 hℓ hz hp)).2

/-- **The twisted class count is the target fibre:** the twist `p ↦ z p ^ u p`
sends `p` to `target p`, so the class counts of the twisted family are the
fiber sizes of the target assignment. -/
theorem residueCount_twist_eq_target237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (v : ℂ) :
    residueCount221 (twistZ220 z (fun p _ _ => twistU237 hℓ hz p)) X ℓ a E v =
      (((apFinset169 X ℓ E).filter (fun p => target237 hℓ hz p = v)).card : ℝ) := by
  unfold residueCount221
  have hfilter : (apFinset169 X ℓ E).filter
        (fun p => twistZ220 z (fun p _ _ => twistU237 hℓ hz p) p ℓ a = v) =
      (apFinset169 X ℓ E).filter (fun p => target237 hℓ hz p = v) := by
    apply Finset.filter_congr
    intro p hp
    rw [show twistZ220 z (fun p _ _ => twistU237 hℓ hz p) p ℓ a =
      (z p ℓ a) ^ twistU237 hℓ hz p from rfl, twistU237_pow_eq_target237 hℓ hz hp]
  rw [hfilter]

/-- **Cardinality of an equiv-preimage filter:** if `P` on `s` matches `Q` on
`Fin n` through `e : s ≃ Fin n`, the filtered cardinalities agree. -/
theorem card_filter_equiv237 {α : Type*} {s : Finset α} {n : ℕ} (e : s ≃ Fin n)
    (P : α → Prop) (Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x : s, P (x : α) ↔ Q (e x)) :
    (s.filter P).card = ((Finset.univ : Finset (Fin n)).filter Q).card := by
  refine Finset.card_bij (fun x hx => e ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (h ⟨x, hx.1⟩).mp hx.2⟩
  · intro x1 hx1 x2 hx2 heq
    exact congrArg Subtype.val (e.injective heq)
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨((e.symm y : s) : α), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨(e.symm y).2, (h (e.symm y)).mpr (by simpa using hy.2)⟩
    · exact (congrArg e (Subtype.ext rfl)).trans (e.apply_symm_apply y)

/-- **The target fibre count is balanced:** for `v` in class `d`, the number of
primes of the AP finset with target `v` is `O_d/φ(d)` or one more for the first
`O_d % φ(d)` slots. -/
theorem card_filter_target237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1)
    {d : ℕ} (hd : d ∈ (2 * ℓ).divisors) (v : classFinset237 ℓ d) :
    ((apFinset169 X ℓ E).filter (fun p => target237 hℓ hz p = (v : ℂ))).card =
      orbitCountNat237 z X ℓ a E d / Nat.totient d +
        if (classEquiv237 hℓ hd v).val < orbitCountNat237 z X ℓ a E d % Nat.totient d
          then 1 else 0 := by
  have hAP : (apFinset169 X ℓ E).filter (fun p => target237 hℓ hz p = (v : ℂ)) =
      (primeClass237 z X ℓ a E d).filter (fun p => target237 hℓ hz p = (v : ℂ)) := by
    rw [primeClass237, Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    constructor
    · intro h
      refine ⟨?_, h⟩
      have h1 := (orderOf_target237 hℓ hz hp).symm
      rw [h, orderOf_coe_classFinset237 v] at h1
      exact h1
    · intro h
      exact h.2
  rw [hAP]
  have hφ : 0 < Nat.totient d :=
    Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega))
  have heqv : ((primeClass237 z X ℓ a E d).filter
        (fun p => target237 hℓ hz p = (v : ℂ))).card =
      ((Finset.univ : Finset (Fin (orbitCountNat237 z X ℓ a E d))).filter
        (fun i => i.val % Nat.totient d = (classEquiv237 hℓ hd v).val)).card := by
    refine card_filter_equiv237 (primeEquiv237 hℓ hz d) _ _ ?_
    intro x
    rw [target237_eq_classTarget237 hℓ hz hd x.2]
    exact classTarget237_eq_iff hℓ hz hd x.2 v
  rw [heqv]
  exact card_filter_fin_mod237 hφ (classEquiv237 hℓ hd v)

/-- **The twist attains the remainder bound:** the within part of `χ²` under the
balanced twist `p ↦ z p ^ u p` (which sends every prime of the AP finset to its
class target) is exactly `withinRemainder237`.  Inside every order class `d` the
target fibre counts are `O_d/φ(d)` or one more for the first `O_d % φ(d)` slots
(`card_filter_target237`), whose centred-square sum is
`(O_d % φ_d)(φ_d − O_d % φ_d)/φ_d` (`sum_sq_balanced237`); summing over the
classes gives the remainder term. -/
theorem withinOrbit_twist_eq_remainder237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    withinOrbit237 (twistZ220 z (fun p _ _ => twistU237 hℓ hz p)) X ℓ a E =
      withinRemainder237 z X ℓ a E := by
  unfold withinOrbit237 withinRemainder237
  apply Finset.sum_congr rfl
  intro d hd
  have hφ : 0 < Nat.totient d :=
    Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega))
  have hO : orbitCount235 (twistZ220 z (fun p _ _ => twistU237 hℓ hz p)) X ℓ a E d =
      (orbitCountNat237 z X ℓ a E d : ℝ) := by
    rw [orbitCount235_twist_eq237 hℓ (fun p => coprime_twistU237 hℓ hz p) hz d,
      orbitCount235_eq_orbitCountNat237]
  calc ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
        (residueCount221 (twistZ220 z (fun p _ _ => twistU237 hℓ hz p)) X ℓ a E v -
          orbitCount235 (twistZ220 z (fun p _ _ => twistU237 hℓ hz p)) X ℓ a E d /
            (Nat.totient d : ℝ)) ^ 2
      = ∑ v : classFinset237 ℓ d,
          (((((apFinset169 X ℓ E).filter (fun p => target237 hℓ hz p = (v : ℂ))).card : ℕ) : ℝ) -
            (orbitCountNat237 z X ℓ a E d : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
        rw [← Finset.sum_coe_sort]
        apply Finset.sum_congr rfl
        intro v _
        rw [residueCount_twist_eq_target237 hℓ hz (v : ℂ), hO]
    _ = ∑ v : classFinset237 ℓ d,
          (((orbitCountNat237 z X ℓ a E d / Nat.totient d +
              (if (classEquiv237 hℓ hd v).val < orbitCountNat237 z X ℓ a E d % Nat.totient d
                then 1 else 0) : ℕ) : ℝ) -
            (orbitCountNat237 z X ℓ a E d : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [card_filter_target237 hℓ hz hd v]
    _ = ∑ j : Fin (Nat.totient d),
          (((orbitCountNat237 z X ℓ a E d / Nat.totient d +
              if j.val < orbitCountNat237 z X ℓ a E d % Nat.totient d then 1 else 0 : ℕ) : ℝ) -
            (orbitCountNat237 z X ℓ a E d : ℝ) / (Nat.totient d : ℝ)) ^ 2 :=
        Fintype.sum_equiv (classEquiv237 hℓ hd) _ _ (fun v => rfl)
    _ = (((orbitCountNat237 z X ℓ a E d) % Nat.totient d) *
          (Nat.totient d - orbitCountNat237 z X ℓ a E d % Nat.totient d) : ℕ) /
          (Nat.totient d : ℝ) := sum_sq_balanced237 hφ _

end TwistMatching237

end ProofGen.Erdos479
