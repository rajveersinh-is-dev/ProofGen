module

public import ProofGen.Erdos479.Phase227EqualValueK
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Erdős Problem 479: Phase 235 — unit-orbit invariance of the Kummer statistic

## Target

The computational note `research/wave1/DISC_3_computational.md` §2.5 (Idea 1)
observes that the *labelled* Kummer Pearson statistic `χ²` grows with `X`
while the *normalized* Pearson aggregate over the orbits of `μ_{2ℓ}` under the
unit group `(ℤ/2ℓ)^×` stays `O(1)` (wave-2 computation: the unnormalized
aggregate grows like `Θ(N)`): the labelled excess is a least-primitive-root
labelling artifact.  This file formalises what is provable from the definitions
alone, in the choice-free language of Phase 220/221.

## What is proved here

### 1. Unit twists permute the character sums (Tier A)

For a *global* unit `u` (`Nat.Coprime u (2ℓ)`), the twist
`z^u = twistZ220 z (fun _ _ _ => u)` acts on the exponent index by
`j ↦ (u·j) % 2ℓ`, which is a permutation of `Finset.range (2ℓ)`
(`sum_range_unitMulIdx235`).  Hence

* `kummerCharSumZ220_constTwist235`:
  `S_j(z^u) = S_{(u·j) mod 2ℓ}(z)`,
* `sum_erase_norm_sq_twist235`: `∑_{j≠0} ‖S_j(z^u)‖² = ∑_{j≠0} ‖S_j(z)‖²`.

### 2. The class counts are permuted, and `χ²` is twist-invariant (Tier A)

`N_v = #{p : z_p = v}` satisfies `N_{v^u}(z^u) = N_v(z)` for `v ∈ μ_{2ℓ}`
(`residueCount221_twist235`), because `x ↦ x^u` is injective on the
`(2ℓ)`-th roots of unity when `gcd(u, 2ℓ) = 1`
(`pow_eq_pow_unit_of_root235`).  Consequently the multiset `{N_v}` is
permuted (`sum_rootsOfUnityFinset221_pow_unit235`) and

* `chiSq221_twist_invariant235`:
  `chiSq221 (z^u) X ℓ a E = chiSq221 z X ℓ a E`,

first via Parseval (`parseval_signed221` applied to both families) and,
independently, via the class counts.  For an `Admissible220` family this
gives `chiSq221_twist_invariant_admissible235`.

### 3. The exact Parseval decomposition: raw norms versus the canonical `χ²` (Tier A)

With `N = #(apFinset169 X ℓ E)` (`N ≠ 0` not required):

```
∑_{j<2ℓ} ‖S_j‖²  =  2ℓ·χ² + N²        (sum_norm_sq_eq_two_mul_chiSq_add_card_sq235)
∑_{j≠0} ‖S_j‖²   =  2ℓ·χ²             (sum_norm_sq_erase_eq_two_mul_chiSq235)
χ²               =  ∑_v N_v² − N²/(2ℓ) (chiSq221_eq_sum_sq_sub235)
```

so the discrepancy between the raw norm sum and the canonical Pearson
aggregate is exactly the principal term `‖S_0‖² = N²`
(`sum_norm_sq_sub_two_mul_chiSq235`): any growth of the raw sum at fixed `ℓ`
is the principal floor `N²`, not character bias.  Normalising,
`(∑_j ‖S_j‖²)/(2ℓ) = χ² + N²/(2ℓ)` (`raw_normalized_eq_chiSq_add_floor235`),
and for two families the floor cancels:
`(∑_j ‖S_j(z)‖² − ∑_j ‖S_j(z')‖²)/(2ℓ) = χ²(z) − χ²(z')`
(`raw_normalized_sub_eq_chiSq_sub235`).

### 4. The unit-orbit aggregate (Tier B)

`orbitCount235` is the mass of `N_v` on the order class `orderOf v = d`
(the unit orbit of `v`), and `orbitPearson235` is its Pearson aggregate
against the uniform expectation `φ(d)·N/(2ℓ)`.  Order classes are preserved
by unit twists, so both are twist-invariant
(`orbitCount235_twist_eq235`, `orbitPearson235_twist_eq235`).

## Honesty notes

`χ²` *is* already a symmetric function of the class counts, hence already
choice-free under global twists; the computational observation is that the
*within-orbit* part of `χ²` carries the growth seen under the least-primitive-
root labelling, while the *normalized* orbit aggregate stays `O(1)` (the
unnormalized `orbitPearson235` itself grows like `Θ(N)`; for `a = 4` the
relevant aggregate is taken over the `μ_ℓ` orbit, since `4` being a square
forces the order-2/order-2ℓ orbits empty).  This file proves the
invariance and the exact floor decomposition; it does **not** prove any growth
or boundedness statement about the orbit or within-orbit terms (that is
`research` evidence, not proof).  Erdős 479 remains open; no infinitude is
claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The unit action on exponent indices -/

/-- The unit action on exponent indices `j < m`: `j ↦ (u·j) % m`. -/
def unitMulIdx235 (m u j : ℕ) : ℕ := (u * j) % m

theorem unitMulIdx235_zero (m u : ℕ) : unitMulIdx235 m u 0 = 0 := by
  simp [unitMulIdx235]

theorem unitMulIdx235_lt {m u j : ℕ} (hm : 0 < m) : unitMulIdx235 m u j < m :=
  Nat.mod_lt _ hm

/-- The unit action is injective on `{0, …, m−1}` when `gcd(u, m) = 1`. -/
theorem unitMulIdx235_injective {m u : ℕ} (hm : m ≠ 0) (hu : Nat.Coprime u m) :
    Function.Injective (fun j : Fin m =>
      (⟨unitMulIdx235 m u j.val, unitMulIdx235_lt (Nat.pos_of_ne_zero hm)⟩ : Fin m)) := by
  intro j j' h
  have hval : unitMulIdx235 m u j.val = unitMulIdx235 m u j'.val := congrArg Fin.val h
  have hmod : u * j.val ≡ u * j'.val [MOD m] := hval
  have hcancel := Nat.ModEq.cancel_left_of_coprime hu.symm hmod
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hcancel j.isLt j'.isLt)

/-- **Reindexing by a unit (Tier A):** for `gcd(u, m) = 1`,
`∑_{j<m} f((u·j) % m) = ∑_{j<m} f j`. -/
theorem sum_range_unitMulIdx235 {M : Type*} [AddCommMonoid M] {m u : ℕ} (hm : m ≠ 0)
    (hu : Nat.Coprime u m) (f : ℕ → M) :
    ∑ j ∈ Finset.range m, f (unitMulIdx235 m u j) = ∑ j ∈ Finset.range m, f j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (unitMulIdx235 m u j)),
    ← Fin.sum_univ_eq_sum_range f]
  let σ : Fin m → Fin m :=
    fun j => ⟨unitMulIdx235 m u j.val, unitMulIdx235_lt (Nat.pos_of_ne_zero hm)⟩
  have hinj : Function.Injective σ := unitMulIdx235_injective hm hu
  have hσ : Function.Bijective σ :=
    ⟨hinj, (Finite.injective_iff_surjective (f := σ)).mp hinj⟩
  exact Fintype.sum_equiv (Equiv.ofBijective σ hσ) (fun j : Fin m => f (unitMulIdx235 m u j.val))
    (fun j : Fin m => f j.val) (fun j => rfl)

/-- **Reindexing by a unit, `j = 0` removed (Tier A):**
`∑_{j≠0, j<m} f((u·j) % m) = ∑_{j≠0, j<m} f j`. -/
theorem sum_erase_unitMulIdx235 {M : Type*} [AddCommGroup M] {m u : ℕ} (hm : m ≠ 0)
    (hu : Nat.Coprime u m) (f : ℕ → M) :
    ∑ j ∈ (Finset.range m).erase 0, f (unitMulIdx235 m u j) =
      ∑ j ∈ (Finset.range m).erase 0, f j := by
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (Nat.pos_of_ne_zero hm)
  have h1 := Finset.add_sum_erase (Finset.range m) (fun j => f (unitMulIdx235 m u j)) h0
  have h2 := Finset.add_sum_erase (Finset.range m) f h0
  have hz : f (unitMulIdx235 m u 0) = f 0 := by rw [unitMulIdx235_zero]
  have hfull := sum_range_unitMulIdx235 hm hu f
  rw [← h1, ← h2, hz] at hfull
  exact add_left_cancel hfull

/-! ## 2. Twisting permutes the character sums -/

/-- **Twisted character sums (Tier A):** for a global unit `u`,
`S_j(z^u) = S_{(u·j) mod 2ℓ}(z)`, provided the values of `z` on the AP
finset are `(2ℓ)`-th roots of unity. -/
theorem kummerCharSumZ220_constTwist235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (j : ℕ) :
    kummerCharSumZ220 (twistZ220 z (fun _ _ _ => u)) X ℓ a E j =
      kummerCharSumZ220 z X ℓ a E (unitMulIdx235 (2 * ℓ) u j) := by
  rw [kummerCharSumZ220_twist]
  apply Finset.sum_congr rfl
  intro p hp
  exact pow_eq_pow_mod (u * j) (hz p hp)

/-- **The signed norm sum is twist-invariant (Tier A):**
`∑_j ‖S_j(z^u)‖² = ∑_j ‖S_j(z)‖²` for `gcd(u, 2ℓ) = 1`. -/
theorem sum_norm_sq_range_twist235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ} (hℓ : 0 < ℓ) (hu : Nat.Coprime u (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    ∑ j ∈ Finset.range (2 * ℓ),
        ‖kummerCharSumZ220 (twistZ220 z (fun _ _ _ => u)) X ℓ a E j‖ ^ 2 =
      ∑ j ∈ Finset.range (2 * ℓ), ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 := by
  have hm : 2 * ℓ ≠ 0 := by omega
  have hterm : ∀ j ∈ Finset.range (2 * ℓ),
      ‖kummerCharSumZ220 (twistZ220 z (fun _ _ _ => u)) X ℓ a E j‖ ^ 2 =
        (fun k => ‖kummerCharSumZ220 z X ℓ a E k‖ ^ 2) (unitMulIdx235 (2 * ℓ) u j) := by
    intro j _
    rw [kummerCharSumZ220_constTwist235 hz j]
  rw [Finset.sum_congr rfl hterm]
  exact sum_range_unitMulIdx235 hm hu (fun k => ‖kummerCharSumZ220 z X ℓ a E k‖ ^ 2)

/-- **The `j ≠ 0` norm sum is twist-invariant (Tier A).** -/
theorem sum_erase_norm_sq_twist235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ} (hℓ : 0 < ℓ) (hu : Nat.Coprime u (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumZ220 (twistZ220 z (fun _ _ _ => u)) X ℓ a E j‖ ^ 2 =
      ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 := by
  have hm : 2 * ℓ ≠ 0 := by omega
  have hterm : ∀ j ∈ (Finset.range (2 * ℓ)).erase 0,
      ‖kummerCharSumZ220 (twistZ220 z (fun _ _ _ => u)) X ℓ a E j‖ ^ 2 =
        (fun k => ‖kummerCharSumZ220 z X ℓ a E k‖ ^ 2) (unitMulIdx235 (2 * ℓ) u j) := by
    intro j _
    rw [kummerCharSumZ220_constTwist235 hz j]
  rw [Finset.sum_congr rfl hterm]
  exact sum_erase_unitMulIdx235 hm hu (fun k => ‖kummerCharSumZ220 z X ℓ a E k‖ ^ 2)

/-- **Parseval bridge (Tier A):** `2ℓ·χ²` is the norm sum over `j ≠ 0`. -/
theorem two_mul_chiSq_eq_sum_norm_sq_erase235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    (2 * (ℓ : ℝ)) * chiSq221 z X ℓ a E =
      ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 := by
  unfold chiSq221
  exact (parseval_signed221 hℓ hz).symm

/-- **`χ²` is invariant under global unit twists (Tier A):**
`chiSq221 (z^u) = chiSq221 z` for `gcd(u, 2ℓ) = 1`, via Parseval and the
permutation of the character sums. -/
theorem chiSq221_twist_invariant235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ} (hℓ : 0 < ℓ) (hu : Nat.Coprime u (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    chiSq221 (twistZ220 z (fun _ _ _ => u)) X ℓ a E = chiSq221 z X ℓ a E := by
  have hne : (2 * (ℓ : ℝ)) ≠ 0 := by
    have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    positivity
  have hz' : ∀ p ∈ apFinset169 X ℓ E,
      (twistZ220 z (fun _ _ _ => u) p ℓ a) ^ (2 * ℓ) = 1 := by
    intro p hp
    show ((z p ℓ a) ^ u) ^ (2 * ℓ) = 1
    rw [← pow_mul, mul_comm u (2 * ℓ), pow_mul, hz p hp, one_pow]
  apply mul_left_cancel₀ hne
  rw [two_mul_chiSq_eq_sum_norm_sq_erase235 hℓ hz', sum_erase_norm_sq_twist235 hℓ hu hz,
    ← two_mul_chiSq_eq_sum_norm_sq_erase235 hℓ hz]

/-- **`χ²` twist-invariance for an admissible family (Tier A):** an
`Admissible220` family with nonvanishing `a` on the AP finset is covered by
`chiSq221_twist_invariant235` at every prime level `ℓ ≥ 3`. -/
theorem chiSq221_twist_invariant_admissible235 {z : ℕ → ℕ → ℤ → ℂ} (hz : Admissible220 z)
    {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} {u : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    (hu : Nat.Coprime u (2 * ℓ))
    (ha : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    chiSq221 (twistZ220 z (fun _ _ _ => u)) X ℓ a E = chiSq221 z X ℓ a E := by
  apply chiSq221_twist_invariant235 hℓp.pos hu
  intro p hp
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  exact (hz p ℓ a hℓp hℓ3 hpprime hdvd (ha p hp)).1

/-! ## 3. Unit powers on the roots of unity -/

/-- Every element of `μ_m` has `m`-th power one. -/
theorem pow_eq_one_of_mem_rootsOfUnityFinset221 {m : ℕ} {v : ℂ}
    (hv : v ∈ rootsOfUnityFinset221 m) : v ^ m = 1 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · obtain ⟨t, -, hEq⟩ := Finset.mem_image.mp hv
    rw [← hEq, ← pow_mul, mul_comm, pow_mul,
      ((primRoot221_isPrimitive hm.ne').pow_eq_one_iff_dvd m).mpr dvd_rfl, one_pow]

/-- **Power maps on roots of unity are injective for unit exponents:** for
`v, w ∈ μ_m` and `gcd(u, m) = 1`, `v^u = w^u` forces `v = w`. -/
theorem pow_eq_pow_unit_of_root235 {m u : ℕ} (hm : m ≠ 0) (hu : Nat.Coprime u m)
    {v w : ℂ} (hv : v ^ m = 1) (hw : w ^ m = 1) (h : v ^ u = w ^ u) : v = w := by
  have hvne : v ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm] at hv
    exact zero_ne_one hv
  have hwne : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm] at hw
    exact zero_ne_one hw
  have hdiv : (v / w) ^ u = 1 := by
    rw [div_pow, h, div_self (pow_ne_zero u hwne)]
  have hdivm : (v / w) ^ m = 1 := by
    rw [div_pow, hv, hw, div_one]
  have h1 : orderOf (v / w) ∣ u := orderOf_dvd_iff_pow_eq_one.mpr hdiv
  have h2 : orderOf (v / w) ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hdivm
  have h3 : orderOf (v / w) ∣ Nat.gcd u m := Nat.dvd_gcd h1 h2
  rw [hu] at h3
  have h4 : v / w = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)
  exact (div_eq_one_iff_eq hwne).mp h4

/-- **The sum over `μ_m` is invariant under unit power maps (Tier A):**
`∑_{v ∈ μ_m} f(v^u) = ∑_{v ∈ μ_m} f v` for `gcd(u, m) = 1`. -/
theorem sum_rootsOfUnityFinset221_pow_unit235 {M : Type*} [AddCommMonoid M] {m u : ℕ}
    (hm : m ≠ 0) (hu : Nat.Coprime u m) (f : ℂ → M) :
    ∑ v ∈ rootsOfUnityFinset221 m, f (v ^ u) = ∑ v ∈ rootsOfUnityFinset221 m, f v := by
  have hinj : ∀ x ∈ Finset.range m, ∀ y ∈ Finset.range m,
      (primRoot221 m) ^ x = (primRoot221 m) ^ y → x = y := by
    intro x hx y hy hxy
    exact (primRoot221_isPrimitive hm).pow_inj (Finset.mem_range.mp hx)
      (Finset.mem_range.mp hy) hxy
  have hR : ∑ v ∈ rootsOfUnityFinset221 m, f v =
      ∑ t ∈ Finset.range m, f ((primRoot221 m) ^ t) := by
    rw [rootsOfUnityFinset221]
    exact Finset.sum_image hinj
  have hL : ∑ v ∈ rootsOfUnityFinset221 m, f (v ^ u) =
      ∑ t ∈ Finset.range m, f (((primRoot221 m) ^ t) ^ u) := by
    rw [rootsOfUnityFinset221]
    exact Finset.sum_image hinj
  rw [hL, hR]
  have hterm : ∀ t ∈ Finset.range m,
      f ((primRoot221 m ^ t) ^ u) = f ((primRoot221 m) ^ unitMulIdx235 m u t) := by
    intro t _
    have h1 : (primRoot221 m ^ t) ^ u = primRoot221 m ^ (u * t) := by
      rw [← pow_mul, mul_comm]
    rw [h1, unitMulIdx235, pow_eq_pow_mod (u * t)
      (((primRoot221_isPrimitive hm).pow_eq_one_iff_dvd m).mpr dvd_rfl)]
  rw [Finset.sum_congr rfl hterm]
  exact sum_range_unitMulIdx235 hm hu (fun t => f ((primRoot221 m) ^ t))

/-! ## 4. The class counts are permuted -/

/-- **Class counts under a unit twist (Tier A):**
`N_{v^u}(z^u) = N_v(z)` for `v ∈ μ_{2ℓ}`: `x ↦ x^u` is injective on `μ_{2ℓ}`. -/
theorem residueCount221_twist235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ} (hℓ : 0 < ℓ) (hu : Nat.Coprime u (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1)
    {v : ℂ} (hv : v ∈ rootsOfUnityFinset221 (2 * ℓ)) :
    residueCount221 (twistZ220 z (fun _ _ _ => u)) X ℓ a E (v ^ u) =
      residueCount221 z X ℓ a E v := by
  unfold residueCount221 twistZ220
  have hf : (apFinset169 X ℓ E).filter
        (fun p => z p ℓ a ^ (fun _ _ _ => u) p ℓ a = v ^ u) =
      (apFinset169 X ℓ E).filter (fun p => z p ℓ a = v) := by
    apply Finset.filter_congr
    intro p hp
    constructor
    · intro hpu
      exact pow_eq_pow_unit_of_root235 (by omega) hu (hz p hp)
        (pow_eq_one_of_mem_rootsOfUnityFinset221 hv) hpu
    · intro hpv
      rw [hpv]
  exact_mod_cast congrArg Finset.card hf

/-- **`χ²` is invariant under unit twists, via the class counts (Tier A)**:
an independent proof of `chiSq221_twist_invariant235` from
`residueCount221_twist235` and the permutation of `μ_{2ℓ}`. -/
theorem chiSq221_twist_eq_counts235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ} (hℓ : 0 < ℓ) (hu : Nat.Coprime u (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    chiSq221 (twistZ220 z (fun _ _ _ => u)) X ℓ a E = chiSq221 z X ℓ a E := by
  have hm : 2 * ℓ ≠ 0 := by omega
  unfold chiSq221
  have hperm := sum_rootsOfUnityFinset221_pow_unit235 (M := ℝ) hm hu
    (fun w => (residueCount221 (twistZ220 z (fun _ _ _ => u)) X ℓ a E w -
      ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)
  rw [← hperm]
  exact Finset.sum_congr rfl (fun v hv => by rw [residueCount221_twist235 hℓ hu hz hv])

/-! ## 5. The exact Parseval decomposition: raw norms versus `χ²` -/

/-- **`χ²` in terms of squared class counts (Tier A):**
`χ² = ∑_v N_v² − N²/(2ℓ)`, from Parseval (all exponents minus `j = 0`). -/
theorem chiSq221_eq_sum_sq_sub235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    chiSq221 z X ℓ a E =
      (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ), (residueCount221 z X ℓ a E v) ^ 2) -
        ((apFinset169 X ℓ E).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hne : (2 * (ℓ : ℝ)) ≠ 0 := by positivity
  have h0 : ‖kummerCharSumZ220 z X ℓ a E 0‖ ^ 2 =
      ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
    rw [kummerCharSumZ220_zero]
    simp
  have hsplit := Finset.add_sum_erase (Finset.range (2 * ℓ))
    (fun j => ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2)
    (Finset.mem_range.mpr (by omega : 0 < 2 * ℓ))
  rw [h0] at hsplit
  have hall := parseval_all221 hℓ hz
  have hsigned := two_mul_chiSq_eq_sum_norm_sq_erase235 hℓ hz
  have h2 : (2 * (ℓ : ℝ)) * chiSq221 z X ℓ a E =
      (2 * (ℓ : ℝ)) *
        (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ), (residueCount221 z X ℓ a E v) ^ 2) -
        ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
    linarith
  have hgoal : (2 * (ℓ : ℝ)) *
        ((∑ v ∈ rootsOfUnityFinset221 (2 * ℓ), (residueCount221 z X ℓ a E v) ^ 2) -
          ((apFinset169 X ℓ E).card : ℝ) ^ 2 / (2 * (ℓ : ℝ))) =
      (2 * (ℓ : ℝ)) *
        (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ), (residueCount221 z X ℓ a E v) ^ 2) -
        ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
    field_simp
  exact mul_left_cancel₀ hne (h2.trans hgoal.symm)

/-- **The raw norm sum is the canonical `χ²` plus the principal floor
(Tier A):** `∑_{j<2ℓ} ‖S_j‖² = 2ℓ·χ² + N²`. -/
theorem sum_norm_sq_eq_two_mul_chiSq_add_card_sq235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    ∑ j ∈ Finset.range (2 * ℓ), ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 =
      2 * (ℓ : ℝ) * chiSq221 z X ℓ a E + ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hne : (2 * (ℓ : ℝ)) ≠ 0 := by positivity
  rw [parseval_all221 hℓ hz, chiSq221_eq_sum_sq_sub235 hℓ hz]
  field_simp
  ring

/-- **The `j ≠ 0` norm sum is exactly `2ℓ·χ²` (Tier A).** -/
theorem sum_norm_sq_erase_eq_two_mul_chiSq235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 =
      2 * (ℓ : ℝ) * chiSq221 z X ℓ a E :=
  (two_mul_chiSq_eq_sum_norm_sq_erase235 hℓ hz).symm

/-- **The discrepancy is exactly the `j = 0` term (Tier A):**
`∑_j ‖S_j‖² − 2ℓ·χ² = ‖S_0‖² = N²`. -/
theorem sum_norm_sq_sub_two_mul_chiSq235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ j ∈ Finset.range (2 * ℓ), ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) -
        2 * (ℓ : ℝ) * chiSq221 z X ℓ a E =
      ‖kummerCharSumZ220 z X ℓ a E 0‖ ^ 2 := by
  rw [sum_norm_sq_eq_two_mul_chiSq_add_card_sq235 hℓ hz, kummerCharSumZ220_zero,
    Complex.norm_natCast]
  ring

/-- **Normalised raw statistic = `χ²` + floor (Tier A):**
`(∑_j ‖S_j‖²)/(2ℓ) = χ² + N²/(2ℓ)`. -/
theorem raw_normalized_eq_chiSq_add_floor235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ j ∈ Finset.range (2 * ℓ), ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) / (2 * (ℓ : ℝ)) =
      chiSq221 z X ℓ a E + ((apFinset169 X ℓ E).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hne : (2 * (ℓ : ℝ)) ≠ 0 := by positivity
  rw [sum_norm_sq_eq_two_mul_chiSq_add_card_sq235 hℓ hz]
  field_simp

/-- **The floor cancels between labellings (Tier A):** for two families with
root-of-unity values on the same AP finset,
`(∑‖S_j(z)‖² − ∑‖S_j(z')‖²)/(2ℓ) = χ²(z) − χ²(z')`: the principal floor
`N²/(2ℓ)` does not depend on the labelling. -/
theorem raw_normalized_sub_eq_chiSq_sub235 {z z' : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1)
    (hz' : ∀ p ∈ apFinset169 X ℓ E, (z' p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ j ∈ Finset.range (2 * ℓ), ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) / (2 * (ℓ : ℝ)) -
        (∑ j ∈ Finset.range (2 * ℓ), ‖kummerCharSumZ220 z' X ℓ a E j‖ ^ 2) /
          (2 * (ℓ : ℝ)) =
      chiSq221 z X ℓ a E - chiSq221 z' X ℓ a E := by
  rw [raw_normalized_eq_chiSq_add_floor235 hℓ hz,
    raw_normalized_eq_chiSq_add_floor235 hℓ hz']
  ring

/-- **Raw growth at fixed `ℓ` is exactly `χ²` growth modulo the floor
(Tier A):** after a unit twist, `(∑_j ‖S_j‖²)/(2ℓ) − N²/(2ℓ) = χ²`.
Combined with `sum_norm_sq_range_twist235`, the normalised raw sum itself is
twist-invariant. -/
theorem raw_normalized_twist_sub_floor235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ} (hℓ : 0 < ℓ) (hu : Nat.Coprime u (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ j ∈ Finset.range (2 * ℓ),
        ‖kummerCharSumZ220 (twistZ220 z (fun _ _ _ => u)) X ℓ a E j‖ ^ 2) /
          (2 * (ℓ : ℝ)) - ((apFinset169 X ℓ E).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) =
      chiSq221 z X ℓ a E := by
  have hz' : ∀ p ∈ apFinset169 X ℓ E,
      (twistZ220 z (fun _ _ _ => u) p ℓ a) ^ (2 * ℓ) = 1 := by
    intro p hp
    show ((z p ℓ a) ^ u) ^ (2 * ℓ) = 1
    rw [← pow_mul, mul_comm u (2 * ℓ), pow_mul, hz p hp, one_pow]
  rw [raw_normalized_eq_chiSq_add_floor235 hℓ hz',
    chiSq221_twist_invariant235 hℓ hu hz]
  ring

/-! ## 6. The unit-orbit aggregate -/

/-- **Unit-orbit count (Tier B):** the mass of `N_v` on the orbit of `v` under
the unit group, indexed by the order `d = orderOf v` (the orbits of `μ_{2ℓ}`
under `(ℤ/2ℓ)^×` are exactly the order classes). -/
noncomputable def orbitCount235 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ)
    (d : ℕ) : ℝ :=
  ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
    residueCount221 z X ℓ a E v

/-- **Orbit Pearson aggregate (Tier B):** the Pearson statistic of the orbit
counts against the uniform expectation `φ(d)·N/(2ℓ)` (`φ(d)` = size of the
order-`d` orbit in `μ_{2ℓ}`). -/
noncomputable def orbitPearson235 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) : ℝ :=
  ∑ d ∈ (2 * ℓ).divisors,
    (orbitCount235 z X ℓ a E d -
      (Nat.totient d : ℝ) * ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2

/-- **A sum over a set closed under a unit power map is invariant (Tier A):**
if `s ⊆ μ_m` is closed under `v ↦ v^u` and `gcd(u, m) = 1`, then
`∑_{v∈s} f(v^u) = ∑_{v∈s} f v`. -/
theorem sum_pow_unit_of_closed235 {M : Type*} [AddCommMonoid M] {m u : ℕ} (hm : m ≠ 0)
    (hu : Nat.Coprime u m) {s : Finset ℂ} (hroot : ∀ v ∈ s, v ^ m = 1)
    (hclosed : ∀ v ∈ s, v ^ u ∈ s) (f : ℂ → M) :
    ∑ v ∈ s, f (v ^ u) = ∑ v ∈ s, f v := by
  have hinjOn : ∀ v1 ∈ s, ∀ v2 ∈ s, v1 ^ u = v2 ^ u → v1 = v2 :=
    fun v1 hv1 v2 hv2 heq =>
      pow_eq_pow_unit_of_root235 hm hu (hroot v1 hv1) (hroot v2 hv2) heq
  refine Finset.sum_nbij (fun v => v ^ u) hclosed hinjOn ?_ ?_
  · intro b hb
    have hsub : s.image (· ^ u) ⊆ s := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact hclosed v hv
    have hcard : (s.image (· ^ u)).card = s.card :=
      Finset.card_image_of_injOn hinjOn
    have himage : s.image (· ^ u) = s := Finset.eq_of_subset_of_card_le hsub hcard.ge
    have hb' : b ∈ s.image (· ^ u) := by rw [himage]; exact hb
    obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hb'
    exact ⟨v, hv, hvu⟩
  · intro v _
    rfl

/-- **Order classes are preserved by unit powers:** for `v ∈ μ_m` and
`gcd(u, m) = 1`, `orderOf (v^u) = orderOf v`. -/
theorem orderOf_pow_unit235 {m u : ℕ} (hu : Nat.Coprime u m) {v : ℂ}
    (hv : v ^ m = 1) : orderOf (v ^ u) = orderOf v := by
  have hdvd : orderOf v ∣ m := orderOf_dvd_of_pow_eq_one hv
  have hcop : Nat.Coprime u (orderOf v) := hu.coprime_dvd_right hdvd
  apply Nat.dvd_antisymm
  · exact orderOf_pow_dvd (x := v) u
  · have h : orderOf v ∣ u * orderOf (v ^ u) :=
      orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact pow_orderOf_eq_one (v ^ u))
    exact hcop.symm.dvd_of_dvd_mul_left h

/-- **Orbit counts are twist-invariant (Tier B):** `O_d(z^u) = O_d(z)`. -/
theorem orbitCount235_twist_eq235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    {u : ℕ} (hℓ : 0 < ℓ) (hu : Nat.Coprime u (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) (d : ℕ) :
    orbitCount235 (twistZ220 z (fun _ _ _ => u)) X ℓ a E d = orbitCount235 z X ℓ a E d := by
  have hm : 2 * ℓ ≠ 0 := by omega
  unfold orbitCount235
  have hroot : ∀ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
      v ^ (2 * ℓ) = 1 := fun v hv =>
    pow_eq_one_of_mem_rootsOfUnityFinset221 (Finset.mem_filter.mp hv).1
  have hclosed : ∀ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
      v ^ u ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d) := by
    intro v hv
    obtain ⟨hvroot, hvd⟩ := Finset.mem_filter.mp hv
    have hvpow : v ^ (2 * ℓ) = 1 := pow_eq_one_of_mem_rootsOfUnityFinset221 hvroot
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact mem_rootsOfUnityFinset221 hm (by
        rw [← pow_mul, mul_comm u (2 * ℓ), pow_mul, hvpow, one_pow])
    · rw [orderOf_pow_unit235 hu hvpow, hvd]
  have hperm := sum_pow_unit_of_closed235 hm hu hroot hclosed
    (fun w => residueCount221 (twistZ220 z (fun _ _ _ => u)) X ℓ a E w)
  rw [← hperm]
  exact Finset.sum_congr rfl
    (fun v hv => by rw [residueCount221_twist235 hℓ hu hz (Finset.mem_filter.mp hv).1])

/-- **The orbit Pearson aggregate is twist-invariant (Tier B).** -/
theorem orbitPearson235_twist_eq235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ} (hℓ : 0 < ℓ) (hu : Nat.Coprime u (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    orbitPearson235 (twistZ220 z (fun _ _ _ => u)) X ℓ a E = orbitPearson235 z X ℓ a E := by
  unfold orbitPearson235
  exact Finset.sum_congr rfl (fun d _ => by rw [orbitCount235_twist_eq235 hℓ hu hz d])

/-- **The orbit counts partition `N` (Tier B):** `∑_d O_d = N`, since every
`v ∈ μ_{2ℓ}` has order dividing `2ℓ` and `∑_v N_v = N`. -/
theorem sum_orbitCount235 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hℓ : 0 < ℓ) (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    ∑ d ∈ (2 * ℓ).divisors, orbitCount235 z X ℓ a E d =
      ((apFinset169 X ℓ E).card : ℝ) := by
  have hm : 2 * ℓ ≠ 0 := by omega
  unfold orbitCount235
  rw [Finset.sum_fiberwise_of_maps_to (fun v hv =>
    Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one
      (pow_eq_one_of_mem_rootsOfUnityFinset221 hv), hm⟩)]
  exact sum_residueCount221 hℓ hz
