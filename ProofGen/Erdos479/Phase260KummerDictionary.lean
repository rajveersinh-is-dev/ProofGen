module

public import ProofGen.Erdos479.Phase259AnovaTwoWay
public import ProofGen.Erdos479.Phase249OrbitCheap
public import ProofGen.Erdos479.Phase237OrbitCanon

/-!
# Erdős Problem 479: Phase 260 — the Kummer dictionary and the sign-layer audit

Implementation of `research/wave16/WALL_kummer_R2.md` items **I4** (the
marginal dictionary `OW_muL = ℓ/(ℓ−1)·axis²` and the named compatibility
`MuLSquareCompat237`) and **I5** (the sign-layer large-sieve audit).

## Part 1: the `μ_ℓ` dictionary (I4)

For a prime level `ℓ` and a family whose values on the AP are `ℓ`-th roots of
unity, the `μ_ℓ` orbit aggregate of `orbitWeightedMuL237` collapses to a single
square (`orbitWeightedMuL_eq_axis237`):

`OW_muL = ℓ/(ℓ−1) · (S₁ − N/ℓ)²`,

where `S₁` is the class count of `1` (`kummerAxisDev237` is `S₁ − N/ℓ`).
Consequently the base-2 3-DOF `k`-marginal `v²/(ℓ−1)` is `OW_muL/ℓ`
(`axisDevTwoRight_sq_eq_kummerMuL_of_compat`), and with the two named
compatibility inputs the 3-DOF identity is rewritten in Kummer form
(`orbitWeighted2D_eq_threeDOF_via_kummerMuL`).

## Part 2: `MuLSquareCompat237` (the compatibility gap)

`MuLSquareCompat237 k` is stated exactly as in the memo: the `μ_ℓ` aggregate of
`z²` for the Phase 169 value equals the `μ_ℓ` aggregate of the base-2 value.
By Part 1 this is **equivalent** to the agreement of the squared `1`-fibre
deviations (`muLSquareCompat237_iff_oneFibre`) — the only compatibility that the
in-tree `1`-fibre relation (`powResidueVal169_eq_one_iff_powResidueValC220_eq_one237`,
Phase 237) could conceivably provide.  It is **not proved**: the two families are
only known to share the `1`-fibre (up to the `±` ambiguity of
`powResidueVal169_pow_ell_eq_or_neg_powResidueValC220_pow_ell237`), and the AP
sets differ (`2ℓ ∣ p−1` vs `ℓ ∣ p−1`).

## Part 3: the sign-layer large-sieve audit (I5)

The large sieve at the moduli `2ℓ` (`largeSieve_prim_sharp`, Phase 133) gives at
best the scale `X² log X` for the sign main term, while the Kummer remainder
needs `X^{3/2}/log³ X`.  The excess factor is exactly `√X·log⁴ X`
(`signLayerSieveScale_eq_excess_mul_target`), which is unbounded
(`tendsto_signLayerExcess_atTop`): no constant multiple of the target
dominates the large-sieve scale (`not_eventually_const_target_ge_sieve`).
The estimate itself is recorded as a named Prop
(`SignLayerLargeSieveBound237`), which is *weaker* than the target
(`signLayerTargetBound_implies_largeSieve`).  This is not a proof of
impossibility: it says the large sieve alone cannot close the quadratic layer.

Erdős 479 remains **OPEN**: nothing here bounds any character sum.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The `μ_ℓ` dictionary: `OW_muL = ℓ/(ℓ−1)·axis²` -/

/-- **The `μ_ℓ` axis deviation** `S₁ − N/ℓ` of a family `z` on the AP with
exception set `E`: the deviation of the order-`1` class count from its uniform
mean. -/
noncomputable def kummerAxisDev237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  orbitCount235 z X ℓ a E 1 - ((apFinset169 X ℓ E).card : ℝ) / (ℓ : ℝ)

/-- **Dictionary theorem (memo `WALL_kummer_R2.md` §3.4).** For a prime level
`ℓ` and a family whose AP values are `ℓ`-th roots of unity, the `μ_ℓ` orbit
aggregate is `ℓ/(ℓ−1)` times the squared axis deviation:

`orbitWeightedMuL237 z X ℓ a E = ℓ/(ℓ−1) · (S₁ − N/ℓ)²`.

This is pure finite-sum algebra: the divisors of `ℓ` are `{1, ℓ}`, the two class
sums add to `N`, and `(S_ℓ − (ℓ−1)N/ℓ)² = (S₁ − N/ℓ)²`. -/
theorem orbitWeightedMuL_eq_axis237 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    {z : ℕ → ℕ → ℤ → ℂ} {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ℓ = 1) :
    orbitWeightedMuL237 z X ℓ a E =
      ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) *
        (kummerAxisDev237 z X ℓ a E) ^ 2 := by
  have hm : ℓ ≠ 0 := hℓp.pos.ne'
  have hℓ2 : 2 ≤ ℓ := hℓp.two_le
  -- the class counts over `μ_ℓ` sum to the AP count
  have hN : (∑ v ∈ rootsOfUnityFinset221 ℓ, residueCount221 z X ℓ a E v) =
      ((apFinset169 X ℓ E).card : ℝ) := by
    have hmaps : (apFinset169 X ℓ E : Set ℕ).MapsTo (fun p => z p ℓ a)
        (rootsOfUnityFinset221 ℓ : Set ℂ) := by
      intro p hp
      exact Finset.mem_coe.mpr
        (mem_rootsOfUnityFinset221 hm (hz p (Finset.mem_coe.mp hp)))
    have hcard := Finset.card_eq_sum_card_fiberwise hmaps
    have hR : ((apFinset169 X ℓ E).card : ℝ) =
        ∑ v ∈ rootsOfUnityFinset221 ℓ, residueCount221 z X ℓ a E v := by
      unfold residueCount221
      rw [← Nat.cast_sum, ← hcard]
    exact hR.symm
  -- partition `μ_ℓ` by order
  have hpart : (∑ d ∈ ℓ.divisors,
        ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
          residueCount221 z X ℓ a E v) =
      ∑ v ∈ rootsOfUnityFinset221 ℓ, residueCount221 z X ℓ a E v := by
    refine Finset.sum_fiberwise_of_maps_to (fun v hv => ?_) _
    exact Nat.mem_divisors.mpr
      ⟨orderOf_dvd_of_pow_eq_one (pow_eq_one_of_mem_rootsOfUnityFinset221 hv), hm⟩
  -- identify the two orbit counts with the two class sums
  have hO1 : orbitCount235 z X ℓ a E 1 =
      ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = 1),
        residueCount221 z X ℓ a E v := by
    unfold orbitCount235
    rw [filter_orderOf_two_mul_eq249 hℓp (one_dvd ℓ)]
  have hOl : orbitCount235 z X ℓ a E ℓ =
      ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = ℓ),
        residueCount221 z X ℓ a E v := by
    unfold orbitCount235
    rw [filter_orderOf_two_mul_eq249 hℓp (dvd_refl ℓ)]
  have hpair : (1 : ℕ) ≠ ℓ := by omega
  have hsplit : orbitCount235 z X ℓ a E 1 + orbitCount235 z X ℓ a E ℓ =
      ((apFinset169 X ℓ E).card : ℝ) := by
    rw [hO1, hOl, ← hN]
    rw [hℓp.divisors, Finset.sum_pair hpair] at hpart
    exact hpart
  have hφ1 : (Nat.totient 1 : ℝ) = 1 := by simp
  have hφl : (Nat.totient ℓ : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.totient_prime hℓp, Nat.cast_sub hℓp.one_lt.le, Nat.cast_one]
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.one_lt
    linarith
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
  unfold orbitWeightedMuL237 kummerAxisDev237
  rw [hℓp.divisors, Finset.sum_pair hpair, hφ1, hφl]
  rw [← hO1, ← hOl]
  have hS : orbitCount235 z X ℓ a E ℓ =
      ((apFinset169 X ℓ E).card : ℝ) - orbitCount235 z X ℓ a E 1 := by
    linarith
  rw [hS]
  field_simp
  ring

/-! ## 2. The compatibility gap `MuLSquareCompat237` -/

/-- **Named compatibility (open, never an axiom; memo §3.5, literal form):**
the `μ_ℓ` class-count aggregate of `z²` for the Phase 169 value agrees with
that of the base-2 `k`-coordinate (up to a unit twist, so the orbit aggregates
agree). -/
def MuLSquareCompat237 (k : ℤ) : Prop :=
  ∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    orbitWeightedMuL237 (kummerSqVal powResidueVal169) X ℓ k (Ek' ℓ k) =
      orbitWeightedMuL237 powResidueValTwo X ℓ k (apFinsetTwo X ℓ k)

/-- **Same-AP repair of `MuLSquareCompat237`:** both families are aggregated on
the common AP `apFinset169 X ℓ (Ek' ℓ k)`.  This removes the second, AP-side gap
of the memo (the memo's literal form compares `2ℓ ∣ p−1` with `ℓ ∣ p−1`). -/
def MuLSquareCompatSameAP237 (k : ℤ) : Prop :=
  ∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    orbitWeightedMuL237 (kummerSqVal powResidueVal169) X ℓ k (Ek' ℓ k) =
      orbitWeightedMuL237 powResidueValTwo X ℓ k (Ek' ℓ k)

/-- On the `a = k` AP, `(powResidueVal169 p ℓ k)²` is an `ℓ`-th root of unity. -/
theorem kummerSqVal169_pow_eq_one_of_mem_ap {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) {p : ℕ} (hp : p ∈ apFinset169 X ℓ (Ek' ℓ k)) :
    ((kummerSqVal powResidueVal169) p ℓ k) ^ ℓ = 1 := by
  obtain ⟨hp2, hX, hpp, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have hk0 : (k : ZMod p) ≠ 0 := k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpp hpE
  have h2ℓ : (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 :=
    (powResidueVal169_spec p ℓ k hℓp.pos hpp hdvd hk0).1
  change ((powResidueVal169 p ℓ k) ^ 2) ^ ℓ = 1
  rw [← pow_mul]
  exact h2ℓ

/-- On the `Ek'` AP, `powResidueValTwo p ℓ k` is an `ℓ`-th root of unity
(`p ∤ k` there, so the character value has its full spec). -/
theorem powResidueValTwo_pow_eq_one_of_mem_Ek' {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) {p : ℕ} (hp : p ∈ apFinset169 X ℓ (Ek' ℓ k)) :
    (powResidueValTwo p ℓ k) ^ ℓ = 1 := by
  obtain ⟨hp2, hX, hpp, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have hk0 : (k : ZMod p) ≠ 0 := k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpp hpE
  exact (powResidueValTwo_spec p ℓ k hℓp.pos hpp
    (dvd_trans (dvd_mul_left ℓ 2) hdvd) hk0).1

/-- On the base-2 AP, `powResidueValTwo p ℓ k` is an `ℓ`-th root of unity. -/
theorem powResidueValTwo_pow_eq_one_of_mem_apTwo {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    {p : ℕ} (hp : p ∈ apFinsetTwo X ℓ k) :
    (powResidueValTwo p ℓ k) ^ ℓ = 1 := by
  obtain ⟨hp3, hX, hpp, hp2k, hdvd⟩ := mem_apFinsetTwo.mp hp
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0
    exact hp2k (dvd_mul_of_dvd_right hd 2)
  exact (powResidueValTwo_spec p ℓ k hℓp.pos hpp hdvd hk0).1

/-- **Every prime of the memo's AP divides `k`:** for `k ≠ 0`,
`p ∈ apFinset169 X ℓ (apFinsetTwo X ℓ k)` forces `(p : ℤ) ∣ 2 * k` (hence
`(k : ZMod p) = 0`).  This is why the base-2 value has no root-of-unity spec on
that AP and why `MuLSquareCompat237` cannot be reduced to a `1`-fibre statement
without an extra input. -/
theorem dvd_two_mul_k_of_mem_apFinset169_apFinsetTwo {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    {p : ℕ} (hp : p ∈ apFinset169 X ℓ (apFinsetTwo X ℓ k)) :
    (p : ℤ) ∣ 2 * k := by
  by_contra hd
  obtain ⟨hp2, hX, hpp, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have hp3 : 3 ≤ p := by
    have hpne2 : p ≠ 2 := by
      intro h2
      have hpos : 0 < p - 1 := by have := hpp.two_le; omega
      have hle := Nat.le_of_dvd hpos hdvd
      have h2l := hℓp.two_le
      omega
    have := hpp.two_le
    omega
  exact hpE (mem_apFinsetTwo.mpr ⟨hp3, hX, hpp, hd, dvd_trans (dvd_mul_left ℓ 2) hdvd⟩)

/-- **Aggregate compatibility is `1`-fibre compatibility.** For two families
whose AP values are `ℓ`-th roots of unity, the equality of the `μ_ℓ` aggregates
is equivalent to the equality of the squared axis deviations (dictionary
theorem, applied twice). -/
theorem orbit_eq_iff_axisSq_eq {z₁ z₂ : ℕ → ℕ → ℤ → ℂ} {a : ℤ}
    {E₁ E₂ : ℕ → ℕ → Finset ℕ}
    (hz₁ : ∀ (X ℓ : ℕ), ℓ.Prime → 3 ≤ ℓ →
      ∀ p ∈ apFinset169 X ℓ (E₁ X ℓ), (z₁ p ℓ a) ^ ℓ = 1)
    (hz₂ : ∀ (X ℓ : ℕ), ℓ.Prime → 3 ≤ ℓ →
      ∀ p ∈ apFinset169 X ℓ (E₂ X ℓ), (z₂ p ℓ a) ^ ℓ = 1) :
    (∀ (X ℓ : ℕ), ℓ.Prime → 3 ≤ ℓ →
      orbitWeightedMuL237 z₁ X ℓ a (E₁ X ℓ) =
        orbitWeightedMuL237 z₂ X ℓ a (E₂ X ℓ)) ↔
    (∀ (X ℓ : ℕ), ℓ.Prime → 3 ≤ ℓ →
      (kummerAxisDev237 z₁ X ℓ a (E₁ X ℓ)) ^ 2 =
        (kummerAxisDev237 z₂ X ℓ a (E₂ X ℓ)) ^ 2) := by
  constructor
  · intro h X ℓ hℓp h3
    have hOW := h X ℓ hℓp h3
    rw [orbitWeightedMuL_eq_axis237 hℓp (hz₁ X ℓ hℓp h3),
      orbitWeightedMuL_eq_axis237 hℓp (hz₂ X ℓ hℓp h3)] at hOW
    have hc : ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ≠ 0 := by
      apply div_ne_zero
      · exact_mod_cast hℓp.pos.ne'
      · have : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.one_lt
        linarith
    exact mul_left_cancel₀ hc hOW
  · intro h X ℓ hℓp h3
    rw [orbitWeightedMuL_eq_axis237 hℓp (hz₁ X ℓ hℓp h3),
      orbitWeightedMuL_eq_axis237 hℓp (hz₂ X ℓ hℓp h3), h X ℓ hℓp h3]

/-- **`MuLSquareCompat237` implies `1`-fibre compatibility** (given that the
base-2 values on the memo's AP are `ℓ`-th roots of unity, which is exactly the
input that `dvd_two_mul_k_of_mem_apFinset169_apFinsetTwo` shows is not
automatic).  The converse is the same equivalence. -/
theorem muLSquareCompat237_iff_oneFibre {k : ℤ} (hk : k ≠ 0)
    (hz₂ : ∀ (X ℓ : ℕ), ℓ.Prime → 3 ≤ ℓ →
      ∀ p ∈ apFinset169 X ℓ (apFinsetTwo X ℓ k), (powResidueValTwo p ℓ k) ^ ℓ = 1) :
    MuLSquareCompat237 k ↔
      ∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
        (kummerAxisDev237 (kummerSqVal powResidueVal169) X ℓ k (Ek' ℓ k)) ^ 2 =
          (kummerAxisDev237 powResidueValTwo X ℓ k (apFinsetTwo X ℓ k)) ^ 2 :=
  orbit_eq_iff_axisSq_eq (a := k)
    (E₁ := fun _ ℓ => Ek' ℓ k) (E₂ := fun X ℓ => apFinsetTwo X ℓ k)
    (fun _ _ hℓp _ _ hp => kummerSqVal169_pow_eq_one_of_mem_ap hℓp hk hp) hz₂

/-- **`MuLSquareCompatSameAP237` is exactly `1`-fibre compatibility** (no extra
input: on the common AP both families are `ℓ`-th roots of unity). -/
theorem muLSquareCompatSameAP237_iff_oneFibre {k : ℤ} (hk : k ≠ 0) :
    MuLSquareCompatSameAP237 k ↔
      ∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
        (kummerAxisDev237 (kummerSqVal powResidueVal169) X ℓ k (Ek' ℓ k)) ^ 2 =
          (kummerAxisDev237 powResidueValTwo X ℓ k (Ek' ℓ k)) ^ 2 :=
  orbit_eq_iff_axisSq_eq (a := k)
    (E₁ := fun _ ℓ => Ek' ℓ k) (E₂ := fun _ ℓ => Ek' ℓ k)
    (fun _ _ hℓp _ _ hp => kummerSqVal169_pow_eq_one_of_mem_ap hℓp hk hp)
    (fun _ _ hℓp _ _ hp => powResidueValTwo_pow_eq_one_of_mem_Ek' hℓp hk hp)

/-- **Named compatibility (open, never an axiom): the AP comparison.** The
base-2 right axis deviation `v = L_{1,ℓ} − N/ℓ` equals the `μ_ℓ` axis deviation
of `powResidueValTwo` on the common AP.  The two AP finsets differ
(`2ℓ ∣ p−1` for `apFinset169` vs `ℓ ∣ p−1` for `apFinsetTwo`), so this is a
second, independent gap (memo §3.5). -/
def KummerAxisCompat237 (k : ℤ) : Prop :=
  ∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    axisDevTwoRight k X ℓ =
      kummerAxisDev237 powResidueValTwo X ℓ k (Ek' ℓ k)

/-- **The `k`-marginal of the 3-DOF identity is the `μ_ℓ` marginal divided by
`ℓ`:** under the AP compatibility, `v²/(ℓ−1) = OW_muL/ℓ`, i.e.
`OW_muL = ℓ/(ℓ−1)·v²` (memo §3.4). -/
theorem axisDevTwoRight_sq_eq_kummerMuL_of_compat {k : ℤ} (hk : k ≠ 0)
    (hcompat : KummerAxisCompat237 k) {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    axisDevTwoRight k X ℓ ^ 2 / ((ℓ : ℝ) - 1) =
      orbitWeightedMuL237 powResidueValTwo X ℓ k (Ek' ℓ k) / (ℓ : ℝ) := by
  rw [orbitWeightedMuL_eq_axis237 hℓp
      (fun p hp => powResidueValTwo_pow_eq_one_of_mem_Ek' hℓp hk hp),
    hcompat X ℓ hℓp h3]
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.one_lt
    linarith
  field_simp

/-- **The 3-DOF identity in Kummer form** (conditional on the two named
compatibilities): the base-2 orbit statistic is the left axis marginal plus the
`μ_ℓ` aggregate of `z²` divided by `ℓ`, plus the interaction square. -/
theorem orbitWeighted2D_eq_threeDOF_via_kummerMuL {k : ℤ} (hk : k ≠ 0)
    (hcompat : MuLSquareCompatSameAP237 k) (haxis : KummerAxisCompat237 k)
    {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k =
      axisDevTwoLeft k X ℓ ^ 2 / ((ℓ : ℝ) - 1) +
        orbitWeightedMuL237 (kummerSqVal powResidueVal169) X ℓ k (Ek' ℓ k) / (ℓ : ℝ) +
        ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 * interactionResTwo k X ℓ ^ 2 := by
  rw [orbitWeighted2D_eq_threeDOF257 hℓp h3, add_div,
    axisDevTwoRight_sq_eq_kummerMuL_of_compat hk haxis hℓp h3,
    hcompat X ℓ hℓp h3]

/-! ## 3. The sign-layer large-sieve audit (I5)

The sharp large sieve at the moduli `2ℓ` with `Q = √X log X` controls the sign
main term `S X` only at the scale `X² log X`, while the Kummer remainder needs
`X^{3/2}/log³ X`.  The two scales differ by exactly `√X log⁴ X`, which is
unbounded: the large sieve alone cannot close the quadratic layer.  The two
estimates are recorded as the named Props `SignLayerLargeSieveBound237` and
`SignLayerTargetBound237` on an abstract sign main term `S` (in the memo
`S X = ∑_ℓ D_ℓ²/(2ℓ)` with `D_ℓ = ∑_{p ≡ 1 (2ℓ), p ≤ X} (k/p)`); the target
bound implies the large-sieve one, and neither is proved here. -/

/-- **Large-sieve scale** `X² log X`: at `Q = √X log X` the sharp large sieve
(`largeSieve_prim_sharp`, Phase 133) controls the sign main term only at this
scale, up to a constant (memo `WALL_kummer_R2.md` §5.2). -/
noncomputable def signLayerSieveScale (X : ℕ) : ℝ :=
  (X : ℝ) ^ 2 * Real.log (X : ℝ)

/-- **Kummer target scale** `X·√X/log³X = X^{3/2}/(log X)³`: the size the
Kummer remainder needs. -/
noncomputable def signLayerTargetScale (X : ℕ) : ℝ :=
  (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3

/-- **Excess factor** `√X·log⁴X` of the large-sieve scale over the target. -/
noncomputable def signLayerExcess (X : ℕ) : ℝ :=
  Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4

/-- **Reciprocal shortfall** `1/(√X·log⁴X)`: the factor by which the large
sieve falls short of the target. -/
noncomputable def signLayerShortfall (X : ℕ) : ℝ :=
  1 / (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4)

/-- The target scale is nonnegative (for a natural-number argument
`log X ≥ 0`). -/
theorem signLayerTargetScale_nonneg (X : ℕ) : 0 ≤ signLayerTargetScale X := by
  unfold signLayerTargetScale
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hL0 : 0 ≤ Real.log (X : ℝ) := by
    rcases Nat.eq_zero_or_pos X with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  exact div_nonneg (mul_nonneg hX0 (Real.sqrt_nonneg _)) (pow_nonneg hL0 3)

/-- The shortfall is the reciprocal of the excess. -/
theorem signLayerShortfall_eq_inv_excess (X : ℕ) :
    signLayerShortfall X = (signLayerExcess X)⁻¹ := by
  unfold signLayerShortfall signLayerExcess
  rw [one_div]

/-- **Exact identity:** `X² log X = √X·log⁴X · (X√X/log³X)`, i.e. the
large-sieve scale is the excess factor times the target scale. -/
theorem signLayerSieveScale_eq_excess_mul_target (X : ℕ) :
    signLayerSieveScale X = signLayerExcess X * signLayerTargetScale X := by
  have hX : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX
  by_cases hL : Real.log (X : ℝ) = 0
  · simp [signLayerSieveScale, signLayerExcess, signLayerTargetScale, hL]
  · have hL4 : (Real.log (X : ℝ)) ^ 4 / (Real.log (X : ℝ)) ^ 3 = Real.log (X : ℝ) := by
      have hL3 : (Real.log (X : ℝ)) ^ 3 ≠ 0 := pow_ne_zero 3 hL
      rw [show (Real.log (X : ℝ)) ^ 4 =
        Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 3 by ring]
      exact mul_div_cancel_right₀ _ hL3
    have h : signLayerExcess X * signLayerTargetScale X = signLayerSieveScale X := by
      unfold signLayerExcess signLayerTargetScale signLayerSieveScale
      calc Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 4
            * ((X : ℝ) * Real.sqrt (X : ℝ) / Real.log (X : ℝ) ^ 3)
          = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) * (X : ℝ)
              * (Real.log (X : ℝ) ^ 4 / Real.log (X : ℝ) ^ 3) := by ring
        _ = (X : ℝ) * (X : ℝ)
              * (Real.log (X : ℝ) ^ 4 / Real.log (X : ℝ) ^ 3) := by rw [hsq]
        _ = (X : ℝ) * (X : ℝ) * Real.log (X : ℝ) := by rw [hL4]
        _ = (X : ℝ) ^ 2 * Real.log (X : ℝ) := by ring
    exact h.symm

/-- **The excess is unbounded:** `√X·log⁴X → ∞` as `X → ∞`. -/
theorem tendsto_signLayerExcess_atTop :
    Filter.Tendsto signLayerExcess Filter.atTop Filter.atTop := by
  have hsqrt : Filter.Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog4 : Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ 4) Filter.atTop Filter.atTop :=
    hlog.atTop_pow₀ (by norm_num)
  exact hsqrt.atTop_mul_atTop₀ hlog4

/-- The excess is eventually `≥ 1` (used to compare the two scales). -/
theorem eventually_one_le_signLayerExcess :
    ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ signLayerExcess X :=
  tendsto_signLayerExcess_atTop.eventually (Filter.eventually_ge_atTop 1)

/-- Unboundedness in elementary form: the excess exceeds every constant. -/
theorem exists_gt_signLayerExcess (C : ℝ) : ∃ X : ℕ, C < signLayerExcess X := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (tendsto_signLayerExcess_atTop.eventually (Filter.eventually_gt_atTop C))
  exact ⟨X₀, hX₀ X₀ le_rfl⟩

/-- **No constant multiple of the target dominates the large-sieve scale**:
for every `C`, `X² log X ≤ C·X√X/log³X` fails eventually (the ratio is the
unbounded excess `√X log⁴X`). -/
theorem not_eventually_const_target_ge_sieve (C : ℝ) :
    ¬ ∀ᶠ X : ℕ in Filter.atTop,
      signLayerSieveScale X ≤ C * signLayerTargetScale X := by
  intro h
  have hC : ∀ᶠ X : ℕ in Filter.atTop, signLayerExcess X ≤ C := by
    filter_upwards [h, Filter.eventually_ge_atTop 2] with X hXC hX
    have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    have hL : 0 < Real.log (X : ℝ) := Real.log_pos hX1
    have ht : 0 < signLayerTargetScale X := by
      unfold signLayerTargetScale
      exact div_pos (mul_pos hX0 (Real.sqrt_pos.mpr hX0)) (pow_pos hL 3)
    rw [signLayerSieveScale_eq_excess_mul_target] at hXC
    exact le_of_mul_le_mul_right hXC ht
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (hC.and (tendsto_signLayerExcess_atTop.eventually (Filter.eventually_gt_atTop C)))
  exact (not_lt.mpr (hX₀ X₀ le_rfl).1) (hX₀ X₀ le_rfl).2

/-- **The target is the shortfall times the large-sieve scale** (`X ≥ 2`):
`X√X/log³X = 1/(√X log⁴X) · X² log X`. -/
theorem signLayerTargetScale_eq_shortfall_mul_sieve (X : ℕ) (hX : 2 ≤ X) :
    signLayerTargetScale X = signLayerShortfall X * signLayerSieveScale X := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos hX1
  have he : signLayerExcess X ≠ 0 := by
    unfold signLayerExcess
    exact mul_ne_zero (Real.sqrt_pos.mpr hX0).ne' (pow_ne_zero 4 hL.ne')
  rw [signLayerShortfall_eq_inv_excess, signLayerSieveScale_eq_excess_mul_target,
    inv_mul_cancel_left₀ he]

/-- The ratio of the two scales is exactly the excess factor (`X ≥ 2`). -/
theorem signLayerSieveScale_div_targetScale (X : ℕ) (hX : 2 ≤ X) :
    signLayerSieveScale X / signLayerTargetScale X = signLayerExcess X := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos hX1
  have ht : signLayerTargetScale X ≠ 0 := by
    unfold signLayerTargetScale
    exact div_ne_zero (mul_ne_zero hX0.ne' (Real.sqrt_pos.mpr hX0).ne')
      (pow_ne_zero 3 hL.ne')
  rw [signLayerSieveScale_eq_excess_mul_target]
  exact mul_div_cancel_right₀ _ ht

/-- **Named large-sieve sign-layer estimate** for a sign main term
`S : ℕ → ℝ` (memo §5.2, `S X = ∑_ℓ D_ℓ²/(2ℓ)`): `|S X| ≲ X² log X`. -/
def SignLayerLargeSieveBound237 (S : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop, |S X| ≤ C * signLayerSieveScale X

/-- **Named Kummer sign-layer target** for `S`: `|S X| ≲ X√X/log³X`. -/
def SignLayerTargetBound237 (S : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop, |S X| ≤ C * signLayerTargetScale X

/-- **The target bound implies the large-sieve bound** (the large-sieve
estimate is the weaker one): eventually `target ≤ excess·target = sieve`,
because the excess is eventually `≥ 1`. -/
theorem signLayerTargetBound_implies_largeSieve {S : ℕ → ℝ}
    (h : SignLayerTargetBound237 S) : SignLayerLargeSieveBound237 S := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_one_le_signLayerExcess] with X hX he
  calc |S X| ≤ C * signLayerTargetScale X := hX
    _ ≤ C * signLayerSieveScale X := by
        rw [signLayerSieveScale_eq_excess_mul_target]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (signLayerTargetScale_nonneg X) he) hC.le

end ProofGen.Erdos479

