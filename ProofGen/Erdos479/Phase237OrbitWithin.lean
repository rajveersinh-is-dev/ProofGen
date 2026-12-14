module

public import ProofGen.Erdos479.Phase235OrbitKummer
public import ProofGen.Erdos479.Phase230WeakFour
public import ProofGen.Erdos479.Phase229WeakKummer
public import ProofGen.Erdos479.Phase226FourPart

/-!
# Erdős Problem 479: Phase 237 — orbit/within decomposition and an orbit-only terminal package

## What this file does

The Phase 235 orbit machinery partitions `μ_{2ℓ}` into the order classes of
`orderOf` (the orbits under the unit group `(ℤ/2ℓ)^×`) and proves that the
orbit counts `O_d` and the orbit Pearson aggregate are unit-twist invariant
(`orbitCount235`, `orbitPearson235`, `sum_orbitCount235`).  This file turns
that partition into an **exact splitting of the Pearson statistic**

```
χ²  =  withinOrbit + orbitWeighted
```

where

* `withinOrbit237` is the sum, over order classes `d`, of the centred squares
  *inside* the class: `∑_{orderOf v = d} (N_v − O_d/φ(d))²`;
* `orbitWeighted237` is the Pearson aggregate of the class counts against the
  uniform expectation `φ(d)·N/(2ℓ)`, weighted by `1/φ(d)`:
  `∑_d (1/φ(d))·(O_d − φ(d)·N/(2ℓ))²`.

The identity is proved from `∑_v (f v − N/m)² = ∑_d ∑_{v ∈ class d} (f v − N/m)²`
(`Finset.sum_fiberwise_of_maps_to`) and the per-fibre identity
`∑_{v∈class} (f v − N/m)² = ∑_{v∈class}(f v − O/φ(d))² + (1/φ(d))(O − φ(d)N/m)²`,
which uses `#(class d) = φ(d)` (`card_filter_orderOf237`, via
`primitiveRoots`) and the Cauchy-defect identity `sum_sq_sub_mean228`.

The same decomposition is proved for the support-aware `a = 4` statistic
`chiRepFour225` over `μ_ℓ` (`orbitWeightedFour237`, `withinOrbitFour237`,
`orbitCountFour237`).  At `ℓ = 3` the two parts read out exactly as

* `orbitWeightedFour_three237 : orbitWeightedFour237 X 3 k =
  (3/2)·(N₁ − N/3)²`,
* `withinOrbitFour_three237 : withinOrbitFour237 X 3 k = (1/2)·D²`
  (`D = cubeDiff225 X k = N_ω − N_{ω²}`),

consistent with Phase 226's `chiRepFour225_three_eq_adev_diff226`.

Finally the **orbit-only terminal package** weakens the `a = 4`/`a = k`
terminal inputs to bounds on the orbit parts alone:

* `OrbitKLogFive237 k`, `OrbitFourLogFive237 k`: the summed orbit aggregates
  are `O(X√X/(log X)^5)`;
* `kummerSignedRemainder220_of_orbit`: `OrbitKLogFive237 k ∧
  OrbitFourLogFive237 k → KummerSignedRemainder220 k` for `k ≠ 0`.

The key input is that the `d = 1` summand of the orbit aggregate is exactly
`(N₁ − N/m)²`, and `N₁` is the collapsed signed piece
(`kSignedPiece221SC_eq_abs`, `fourSignedPiece221SC_eq_abs`); Cauchy–Schwarz in
the level index then closes the argument at the `(log X)^5` scale
(`orbit_arith237`), which is the exact threshold of `dyadic_arith221` without
its final log-power weakening.

## Honesty notes

`OrbitKLogFive237`, `OrbitFourLogFive237` are **open, named** hypotheses (like
`FourChiSqLogFive230`, `WeakK229`); only the implications are proved here.
`KummerSignedRemainder220` is itself an open named remainder.  Erdős 479
remains **OPEN**: no infinitude of any `A(k)` is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Order fibres of `μ_m` -/

/-- `3.divisors = {1, 3}` (used for the exact `ℓ = 3` readout). -/
theorem divisors_three237 : (3 : ℕ).divisors = {1, 3} := by
  ext d
  rw [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hdvd, -⟩
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨one_dvd 3, by norm_num⟩
    · exact ⟨dvd_rfl, by norm_num⟩

/-- The order-`d` fibre of `μ_m` is the set of primitive `d`-th roots. -/
theorem filter_orderOf_eq_primitiveRoots237 {m d : ℕ} (hm : m ≠ 0) (hd : d ∣ m) :
    (rootsOfUnityFinset221 m).filter (fun v => orderOf v = d) = primitiveRoots d ℂ := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm)
  ext v
  rw [Finset.mem_filter, mem_primitiveRoots hdpos, IsPrimitiveRoot.iff_orderOf]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨mem_rootsOfUnityFinset221 hm ?_, h⟩
    calc v ^ m = v ^ (d * (m / d)) := by rw [Nat.mul_div_cancel' hd]
      _ = (v ^ d) ^ (m / d) := pow_mul v d (m / d)
      _ = 1 := by rw [← h, pow_orderOf_eq_one, one_pow]

/-- **The order-`d` fibre of `μ_m` has `φ(d)` elements.** -/
theorem card_filter_orderOf237 {m : ℕ} (hm : m ≠ 0) {d : ℕ} (hd : d ∈ m.divisors) :
    ((rootsOfUnityFinset221 m).filter (fun v => orderOf v = d)).card = Nat.totient d := by
  have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
  have hd0 : d ≠ 0 :=
    (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm)).ne'
  rw [filter_orderOf_eq_primitiveRoots237 hm hdvd,
    (primRoot221_isPrimitive hd0).card_primitiveRoots]

/-- The order-`1` fibre of `μ_m` is `{1}`. -/
theorem filter_orderOf_one237 {m : ℕ} (hm : m ≠ 0) :
    (rootsOfUnityFinset221 m).filter (fun v => orderOf v = 1) = {1} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  constructor
  · exact Finset.mem_filter.mpr ⟨mem_rootsOfUnityFinset221 hm (one_pow m), orderOf_one⟩
  · intro v hv
    exact orderOf_eq_one_iff.mp (Finset.mem_filter.mp hv).2

/-! ## 2. The within-orbit / orbit decomposition of `χ²` -/

/-- **Within-orbit part of `χ²` (Phase 237):** the sum of the centred squares
inside each unit orbit (order class) of `μ_{2ℓ}`. -/
noncomputable def withinOrbit237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  ∑ d ∈ (2 * ℓ).divisors,
    ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
      (residueCount221 z X ℓ a E v - orbitCount235 z X ℓ a E d / (Nat.totient d : ℝ)) ^ 2

/-- **Orbit part of `χ²` (Phase 237):** the Pearson aggregate of the orbit
counts against the uniform expectation `φ(d)·N/(2ℓ)`, weighted by `1/φ(d)`. -/
noncomputable def orbitWeighted237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  ∑ d ∈ (2 * ℓ).divisors,
    (1 / (Nat.totient d : ℝ)) *
      (orbitCount235 z X ℓ a E d -
        (Nat.totient d : ℝ) * ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2

theorem withinOrbit237_nonneg (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) :
    0 ≤ withinOrbit237 z X ℓ a E :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem orbitWeighted237_nonneg (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) :
    0 ≤ orbitWeighted237 z X ℓ a E :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)

/-- The `d = 1` orbit count is the class count of `1`. -/
theorem orbitCount235_one237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ)
    (hℓ : 0 < ℓ) : orbitCount235 z X ℓ a E 1 = residueCount221 z X ℓ a E 1 := by
  unfold orbitCount235
  rw [filter_orderOf_one237 (by omega : 2 * ℓ ≠ 0)]
  simp

/-- **The `d = 1` summand of the orbit aggregate is `(N₁ − N/(2ℓ))²`:** so that
square is at most `orbitWeighted237`. -/
theorem sq_sub_mean_le_orbitWeighted237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (hℓ : 0 < ℓ) :
    (residueCount221 z X ℓ a E 1 -
        ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 ≤
      orbitWeighted237 z X ℓ a E := by
  have hm : 2 * ℓ ≠ 0 := by omega
  have hmem : 1 ∈ (2 * ℓ).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hm⟩
  have hsingle := Finset.single_le_sum
    (f := fun d => (1 / (Nat.totient d : ℝ)) *
      (orbitCount235 z X ℓ a E d -
        (Nat.totient d : ℝ) * ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)
    (fun d _ => mul_nonneg (by positivity) (sq_nonneg _)) hmem
  rw [orbitCount235_one237 z X ℓ a E hℓ, Nat.totient_one] at hsingle
  simpa only [orbitWeighted237, Nat.cast_one, one_div, inv_one, one_mul] using hsingle

/-- **Per-fibre centred-square decomposition:** on a fibre `s` with `#s = φ(d)`
and fibre sum `O`, the centred square around `N/m` splits into the within-fibre
centred square plus the orbit term `(1/φ(d))·(O − φ(d)·N/m)²`. -/
theorem fiber_centered_decomp237 {s : Finset ℂ} {f : ℂ → ℝ} {m N O : ℝ} {d : ℕ}
    (hm : m ≠ 0) (hφ : (Nat.totient d : ℝ) ≠ 0)
    (hcard : (s.card : ℝ) = (Nat.totient d : ℝ))
    (hsum : (∑ v ∈ s, f v) = O) :
    (∑ v ∈ s, (f v - N / m) ^ 2) =
      (∑ v ∈ s, (f v - O / (Nat.totient d : ℝ)) ^ 2) +
        (1 / (Nat.totient d : ℝ)) * (O - (Nat.totient d : ℝ) * N / m) ^ 2 := by
  have h1' : (∑ v ∈ s, (f v - N / m) ^ 2) =
      (∑ v ∈ s, (f v) ^ 2) - 2 * (N / m) * O + (s.card : ℝ) * (N / m) ^ 2 := by
    have hexp : ∀ v ∈ s, (f v - N / m) ^ 2 =
        (f v) ^ 2 - 2 * (N / m) * (f v) + (N / m) ^ 2 := fun v _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul]
  have h1 : (∑ v ∈ s, (f v - N / m) ^ 2) =
      (∑ v ∈ s, (f v) ^ 2) - 2 * (N / m) * O + (Nat.totient d : ℝ) * (N / m) ^ 2 := by
    rw [h1', hcard]
  have h2 : (∑ v ∈ s, (f v - O / (Nat.totient d : ℝ)) ^ 2) =
      (∑ v ∈ s, (f v) ^ 2) - O ^ 2 / (Nat.totient d : ℝ) :=
    sum_sq_sub_mean228 s f hφ hcard hsum
  have h3 : (1 / (Nat.totient d : ℝ)) * (O - (Nat.totient d : ℝ) * N / m) ^ 2 =
      O ^ 2 / (Nat.totient d : ℝ) - 2 * (N / m) * O +
        (Nat.totient d : ℝ) * (N / m) ^ 2 := by
    field_simp
    ring
  rw [h1, h2, h3]
  ring

/-- **General orbit/within decomposition of a centred square sum**
over a finset `s` of roots of unity of order dividing `m`. -/
theorem sum_centered_eq_within_add_orbit237 {m : ℕ} (hm : m ≠ 0) {s : Finset ℂ}
    {f : ℂ → ℝ} {N : ℝ} (hroot : ∀ v ∈ s, v ^ m = 1)
    (hfib : ∀ d ∈ m.divisors,
      ((s.filter (fun v => orderOf v = d)).card : ℝ) = (Nat.totient d : ℝ)) :
    (∑ v ∈ s, (f v - N / (m : ℝ)) ^ 2) =
      (∑ d ∈ m.divisors, ∑ v ∈ (s.filter (fun v => orderOf v = d)),
          (f v - (∑ v ∈ (s.filter (fun v => orderOf v = d)), f v) /
            (Nat.totient d : ℝ)) ^ 2) +
      (∑ d ∈ m.divisors, (1 / (Nat.totient d : ℝ)) *
          ((∑ v ∈ (s.filter (fun v => orderOf v = d)), f v) -
            (Nat.totient d : ℝ) * N / (m : ℝ)) ^ 2) := by
  have hmaps : ∀ v ∈ s, orderOf v ∈ m.divisors := fun v hv =>
    Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (hroot v hv), hm⟩
  have hφ : ∀ d ∈ m.divisors, (Nat.totient d : ℝ) ≠ 0 := by
    intro d hd
    have hdpos : 0 < d :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm)
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hdpos).ne'
  calc (∑ v ∈ s, (f v - N / (m : ℝ)) ^ 2)
      = ∑ d ∈ m.divisors,
          ∑ v ∈ s.filter (fun v => orderOf v = d), (f v - N / (m : ℝ)) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ d ∈ m.divisors,
          ((∑ v ∈ s.filter (fun v => orderOf v = d),
              (f v - (∑ v ∈ s.filter (fun v => orderOf v = d), f v) /
                (Nat.totient d : ℝ)) ^ 2) +
            (1 / (Nat.totient d : ℝ)) *
              ((∑ v ∈ s.filter (fun v => orderOf v = d), f v) -
                (Nat.totient d : ℝ) * N / (m : ℝ)) ^ 2) :=
        Finset.sum_congr rfl (fun d hd =>
          fiber_centered_decomp237 (by exact_mod_cast hm : ((m : ℕ) : ℝ) ≠ 0)
            (hφ d hd) (hfib d hd) rfl)
    _ = _ := Finset.sum_add_distrib

/-- **Exact decomposition of `χ²` into within-orbit and orbit parts.** -/
theorem chiSq221_eq_withinOrbit_add_orbitWeighted237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (_hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    chiSq221 z X ℓ a E = withinOrbit237 z X ℓ a E + orbitWeighted237 z X ℓ a E := by
  have hm : 2 * ℓ ≠ 0 := by omega
  have h := sum_centered_eq_within_add_orbit237 (m := 2 * ℓ) hm
    (s := rootsOfUnityFinset221 (2 * ℓ))
    (f := fun v => residueCount221 z X ℓ a E v)
    (N := ((apFinset169 X ℓ E).card : ℝ))
    (fun v hv => pow_eq_one_of_mem_rootsOfUnityFinset221 hv)
    (fun d hd => by
      rw [card_filter_orderOf237 hm hd])
  rw [show ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) by push_cast; ring] at h
  simpa only [chiSq221, withinOrbit237, orbitWeighted237, orbitCount235] using h

/-! ## 3. The support-aware `a = 4` version over `μ_ℓ` -/

/-- Orbit count of the `a = 4` class counts over `μ_ℓ`. -/
noncomputable def orbitCountFour237 (X ℓ : ℕ) (k : ℤ) (d : ℕ) : ℝ :=
  ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
    residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v

/-- **Within-orbit part of the repaired `a = 4` statistic over `μ_ℓ`.** -/
noncomputable def withinOrbitFour237 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ d ∈ ℓ.divisors,
    ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v -
        orbitCountFour237 X ℓ k d / (Nat.totient d : ℝ)) ^ 2

/-- **Orbit part of the repaired `a = 4` statistic over `μ_ℓ`.** -/
noncomputable def orbitWeightedFour237 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ d ∈ ℓ.divisors,
    (1 / (Nat.totient d : ℝ)) *
      (orbitCountFour237 X ℓ k d -
        (Nat.totient d : ℝ) * ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2

theorem withinOrbitFour237_nonneg (X ℓ : ℕ) (k : ℤ) : 0 ≤ withinOrbitFour237 X ℓ k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem orbitWeightedFour237_nonneg (X ℓ : ℕ) (k : ℤ) : 0 ≤ orbitWeightedFour237 X ℓ k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)

/-- The orbit counts over `μ_ℓ` partition the AP count. -/
theorem sum_orbitCountFour237 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) (X : ℕ) :
    ∑ d ∈ ℓ.divisors, orbitCountFour237 X ℓ k d =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) := by
  unfold orbitCountFour237
  rw [Finset.sum_fiberwise_of_maps_to (fun v hv => Nat.mem_divisors.mpr
    ⟨orderOf_dvd_of_pow_eq_one (pow_eq_one_of_mem_rootsOfUnityFinset221 hv),
      hℓp.pos.ne'⟩)]
  exact sum_residueCount_four228 hℓp k X

/-- The `d = 1` orbit count over `μ_ℓ` is the class count of `1`. -/
theorem orbitCountFour_one237 {ℓ : ℕ} (hℓ : ℓ ≠ 0) (X : ℕ) (k : ℤ) :
    orbitCountFour237 X ℓ k 1 =
      residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 := by
  unfold orbitCountFour237
  rw [filter_orderOf_one237 hℓ]
  simp

/-- **Exact decomposition of the repaired `a = 4` statistic into within-orbit
and orbit parts over `μ_ℓ`.** -/
theorem chiRepFour225_eq_withinOrbitFour_add_orbitWeightedFour237 {ℓ : ℕ}
    (hℓp : ℓ.Prime) (k : ℤ) (X : ℕ) :
    chiRepFour225 X ℓ k = withinOrbitFour237 X ℓ k + orbitWeightedFour237 X ℓ k := by
  have hm : ℓ ≠ 0 := hℓp.pos.ne'
  have h := sum_centered_eq_within_add_orbit237 (m := ℓ) hm
    (s := rootsOfUnityFinset221 ℓ)
    (f := fun v => residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v)
    (N := ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ))
    (fun v hv => pow_eq_one_of_mem_rootsOfUnityFinset221 hv)
    (fun d hd => by
      rw [card_filter_orderOf237 hm hd])
  have hsum := sum_sq_sub_mean228 (rootsOfUnityFinset221 ℓ)
    (fun v => residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v)
    (by exact_mod_cast hm : ((ℓ : ℕ) : ℝ) ≠ 0)
    (by rw [card_rootsOfUnityFinset221 hm])
    (sum_residueCount_four228 hℓp k X)
  have h' : (∑ v ∈ rootsOfUnityFinset221 ℓ,
        (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2) =
      withinOrbitFour237 X ℓ k + orbitWeightedFour237 X ℓ k := by
    simpa only [withinOrbitFour237, orbitWeightedFour237, orbitCountFour237] using h
  rw [chiRepFour225_eq_sum_sq_sub228 hℓp k X, ← hsum]
  exact h'

/-! ## 4. The exact `ℓ = 3` readout -/

/-- At `ℓ = 3` the orbit part is `(3/2)·(N₁ − N/3)²`. -/
theorem orbitWeightedFour_three237 (X : ℕ) (k : ℤ) :
    orbitWeightedFour237 X 3 k =
      (3 / 2) * ((cubeCount225 X k 1 : ℝ) -
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 := by
  have hO1 : orbitCountFour237 X 3 k 1 = (cubeCount225 X k 1 : ℝ) := by
    rw [orbitCountFour_one237 (by norm_num) X k]
    exact residueCount221_three_eq_cubeCount226 1
  have hsum := sum_orbitCountFour237 (by norm_num : Nat.Prime 3) k X
  rw [divisors_three237, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3), hO1] at hsum
  have hO3 : orbitCountFour237 X 3 k 3 =
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) - (cubeCount225 X k 1 : ℝ) := by
    linarith
  unfold orbitWeightedFour237
  rw [divisors_three237, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3), hO1, hO3,
    Nat.totient_one, Nat.totient_prime (by norm_num : Nat.Prime 3)]
  norm_num
  field_simp
  ring

/-- At `ℓ = 3` the within-orbit part is `D²/2`, `D = N_ω − N_{ω²}`. -/
theorem withinOrbitFour_three237 (X : ℕ) (k : ℤ) :
    withinOrbitFour237 X 3 k = (1 / 2) * (cubeDiff225 X k) ^ 2 := by
  have hdecomp := chiRepFour225_eq_withinOrbitFour_add_orbitWeightedFour237
    (by norm_num : Nat.Prime 3) k X
  have h226 := chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)
  have horb := orbitWeightedFour_three237 X k
  linarith

/-! ## 5. The orbit-only terminal package -/

/-- **The `d = 1` class count** (general `a`, Phase 237): on the AP finset the
count of `v = 1` is the count of primes satisfying the split condition
`a^((p−1)/(2ℓ)) = 1`, by the `powResidueVal169` spec clause 2.1. -/
theorem residueCount221_powResidueVal169_one237 {ℓ : ℕ} (hℓ : ℓ.Prime) {a : ℤ}
    {E : Finset ℕ} (X : ℕ) (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    residueCount221 powResidueVal169 X ℓ a E 1 =
      (((apFinset169 X ℓ E).filter
        (fun p => (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card : ℝ) := by
  have hf : (apFinset169 X ℓ E).filter (fun p => powResidueVal169 p ℓ a = 1) =
      (apFinset169 X ℓ E).filter
        (fun p => (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) := by
    apply Finset.filter_congr
    intro p hp
    obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
    exact (powResidueVal169_spec p ℓ a hℓ.pos hpprime hdvd (haE p hp)).2.1
  unfold residueCount221
  rw [hf]

/-- The `a = 4` readout: the `d = 1` class count is `N₁`, the nonexceptional
split count of `M4 ℓ k`. -/
theorem residueCount221_powResidueVal169_one_four237 {ℓ : ℕ} (hℓ : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 =
      ((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) := by
  rw [residueCount221_powResidueVal169_one237 hℓ X (fun p hp =>
      four_intCast_ne_zero_of_not_mem_E4' hℓ k
        (mem_apFinset169.mp hp).2.2.1 (mem_apFinset169.mp hp).2.2.2.1),
    ← splitPrimesLe_M4_sdiff_eq169 hℓ hk X]

/-- The `a = k` readout: the `d = 1` class count is `N_k`, the
nonexceptional split count of `Mk ℓ k`. -/
theorem residueCount221_powResidueVal169_one_k237 {ℓ : ℕ} (hℓ : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) 1 =
      ((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ) := by
  rw [residueCount221_powResidueVal169_one237 hℓ X (fun p hp =>
      k_intCast_ne_zero_of_not_mem_Ek' hℓ hk
        (mem_apFinset169.mp hp).2.2.1 (mem_apFinset169.mp hp).2.2.2.1),
    ← splitPrimesLe_Mk_sdiff_eq169 hℓ hk X]

/-- **The `d = 1` summand of the `a = 4` orbit aggregate is `(N₁ − N/ℓ)²`**,
hence at most `orbitWeightedFour237` (`Finset.single_le_sum` at `d = 1`). -/
theorem sq_sub_mean_le_orbitWeightedFour237 {ℓ : ℕ} (hℓ : 0 < ℓ) (X : ℕ) (k : ℤ) :
    (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2 ≤
      orbitWeightedFour237 X ℓ k := by
  have hmem : 1 ∈ ℓ.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hℓ.ne'⟩
  have hsingle := Finset.single_le_sum
    (f := fun d => (1 / (Nat.totient d : ℝ)) *
      (orbitCountFour237 X ℓ k d -
        (Nat.totient d : ℝ) * ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2)
    (fun d _ => mul_nonneg (by positivity) (sq_nonneg _)) hmem
  rw [orbitCountFour_one237 hℓ.ne' X k, Nat.totient_one] at hsingle
  simpa only [orbitWeightedFour237, Nat.cast_one, one_div, inv_one, one_mul] using hsingle

/-- **The `a = 4` collapsed piece is at most the square root of the orbit
aggregate:** `|N₁ − N/ℓ| ≤ √(orbitWeightedFour237)` (`Real.abs_le_sqrt` of the
`d = 1` summand bound). -/
theorem fourSignedPiece_le_sqrt_orbitWeightedFour237 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    fourSignedPiece221SC X ℓ k ≤ Real.sqrt (orbitWeightedFour237 X ℓ k) := by
  rw [fourSignedPiece221SC_eq_abs hℓp h3 hk X,
    ← residueCount221_powResidueVal169_one_four237 hℓp hk X]
  exact Real.abs_le_sqrt (sq_sub_mean_le_orbitWeightedFour237 hℓp.pos X k)

/-- **The `a = k` collapsed piece is at most the square root of the orbit
aggregate:** `|N_k − N/(2ℓ)| ≤ √(orbitWeighted237)`. -/
theorem kSignedPiece_le_sqrt_orbitWeighted237 {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kSignedPiece221SC X ℓ k ≤
      Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) := by
  rw [kSignedPiece221SC_eq_abs hℓp h3 hk X,
    ← residueCount221_powResidueVal169_one_k237 hℓp hk X]
  exact Real.abs_le_sqrt (sq_sub_mean_le_orbitWeighted237
    (z := powResidueVal169) (a := k) (E := Ek' ℓ k) hℓp.pos)

/-- **Orbit-only arithmetic (Phase 237):** the `(log X)^5` variant of
`dyadic_arith221` (without its final log-power weakening): with
`cardR ≤ 2√X·logX` and `sumO ≤ C·X√X/(log X)^5`,
`√(cardR·sumO) ≤ √(2C)·X/(log X)²`, since
`(2√X·logX)·(C·X√X/(logX)^5) = 2C·X²/(logX)^4`. -/
theorem orbit_arith237 {X C cardR sumO : ℝ}
    (hX : 0 ≤ X) (hC : 0 ≤ C) (hlog1 : 1 ≤ Real.log X)
    (hcard : cardR ≤ 2 * (Real.sqrt X * Real.log X))
    (hsumnn : 0 ≤ sumO)
    (hsum : sumO ≤ C * X * Real.sqrt X / (Real.log X) ^ 5) :
    Real.sqrt (cardR * sumO) ≤ Real.sqrt (2 * C) * X / (Real.log X) ^ 2 := by
  have hLpos : (0 : ℝ) < Real.log X := by linarith
  have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX
  have hboundnn : (0 : ℝ) ≤ 2 * (Real.sqrt X * Real.log X) := by positivity
  have hprod : cardR * sumO ≤
      (2 * (Real.sqrt X * Real.log X)) * (C * X * Real.sqrt X / (Real.log X) ^ 5) :=
    mul_le_mul hcard hsum hsumnn hboundnn
  have heq1 : (2 * (Real.sqrt X * Real.log X)) *
        (C * X * Real.sqrt X / (Real.log X) ^ 5) =
      2 * C * X ^ 2 / (Real.log X) ^ 4 := by
    calc (2 * (Real.sqrt X * Real.log X)) *
          (C * X * Real.sqrt X / (Real.log X) ^ 5)
        = 2 * C * X * (Real.sqrt X * Real.sqrt X) * Real.log X /
            (Real.log X) ^ 5 := by ring
      _ = 2 * C * X * X * Real.log X / (Real.log X) ^ 5 := by rw [hsX]
      _ = 2 * C * X ^ 2 / (Real.log X) ^ 4 := by
          rw [show (Real.log X) ^ 5 = (Real.log X) ^ 4 * Real.log X by ring,
            show 2 * C * X * X * Real.log X = (2 * C * X ^ 2) * Real.log X by ring]
          exact mul_div_mul_right _ _ hLpos.ne'
  have hsqrt_eq : Real.sqrt (2 * C * X ^ 2 / (Real.log X) ^ 4) =
      Real.sqrt (2 * C) * X / (Real.log X) ^ 2 := by
    have hlog4 : (Real.log X) ^ 4 = ((Real.log X) ^ 2) ^ 2 := by ring
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hX, hlog4, Real.sqrt_sq (by positivity)]
  calc Real.sqrt (cardR * sumO)
      ≤ Real.sqrt ((2 * (Real.sqrt X * Real.log X)) *
          (C * X * Real.sqrt X / (Real.log X) ^ 5)) := Real.sqrt_le_sqrt hprod
    _ = Real.sqrt (2 * C * X ^ 2 / (Real.log X) ^ 4) := by rw [heq1]
    _ = Real.sqrt (2 * C) * X / (Real.log X) ^ 2 := hsqrt_eq

/-- **Orbit-only `a = k` aggregate at the `(log X)^5` scale (Phase 237;
open/named):** the summed orbit part of the `a = k` Pearson statistic over the
level range is `O(X√X/(log X)^5)`. -/
def OrbitKLogFive237 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **Orbit-only `a = 4` aggregate at the `(log X)^5` scale (Phase 237;
open/named).** -/
def OrbitFourLogFive237 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **`OrbitKLogFive237 k` implies the `a = k` piece remainder (Phase 237):**
per level `kSignedPiece ≤ √(orbitWeighted)`; Cauchy–Schwarz in the level
index (`sum_sqrt_le_sqrt_card_mul221`, `card_levelRange169_le`) and
`orbit_arith237` give the `X/(log X)²` scale. -/
theorem KSignedRemainder221SC_of_orbitK237 {k : ℤ} (hk : k ≠ 0)
    (h : OrbitKLogFive237 k) : KSignedRemainder221SC k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  have h2C : (0 : ℝ) < 2 * C := by linarith
  refine ⟨Real.sqrt (2 * C), Real.sqrt_pos.mpr h2C, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := card_levelRange169_le X hX16
  have hsumO : (∑ ℓ ∈ levelRange169 X,
        orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := hb X hX₀
  have hsumOnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
      orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    Finset.sum_nonneg fun ℓ _ => orbitWeighted237_nonneg _ _ _ _ _
  calc (∑ ℓ ∈ levelRange169 X, kSignedPiece221SC X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X,
          Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact kSignedPiece_le_sqrt_orbitWeighted237 hℓp h3 hk X
    _ ≤ Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X,
            orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) :=
        sum_sqrt_le_sqrt_card_mul221
          (fun ℓ _ => orbitWeighted237_nonneg _ _ _ _ _)
    _ ≤ Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        orbit_arith237 (Nat.cast_nonneg X) hC.le hlog1 hcard hsumOnn hsumO

/-- **`OrbitFourLogFive237 k` implies the `a = 4` piece remainder
(Phase 237):** the same Cauchy–Schwarz/orbit-arithmetic chain with the
`μ_ℓ` orbit aggregate. -/
theorem FourSignedRemainder221SC_of_orbitFour237 {k : ℤ} (hk : k ≠ 0)
    (h : OrbitFourLogFive237 k) : FourSignedRemainder221SC k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  have h2C : (0 : ℝ) < 2 * C := by linarith
  refine ⟨Real.sqrt (2 * C), Real.sqrt_pos.mpr h2C, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := card_levelRange169_le X hX16
  have hsumO : (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := hb X hX₀
  have hsumOnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k :=
    Finset.sum_nonneg fun ℓ _ => orbitWeightedFour237_nonneg X ℓ k
  calc (∑ ℓ ∈ levelRange169 X, fourSignedPiece221SC X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X, Real.sqrt (orbitWeightedFour237 X ℓ k) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact fourSignedPiece_le_sqrt_orbitWeightedFour237 hℓp h3 hk X
    _ ≤ Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) :=
        sum_sqrt_le_sqrt_card_mul221
          (fun ℓ _ => orbitWeightedFour237_nonneg X ℓ k)
    _ ≤ Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        orbit_arith237 (Nat.cast_nonneg X) hC.le hlog1 hcard hsumOnn hsumO

/-- **Terminal orbit package (Phase 237):** the two orbit-only aggregates at
the `(log X)^5` scale imply the canonical signed remainder
`KummerSignedRemainder220 k` (`k ≠ 0`): both piece remainders hold, and
`KummerSignedRemainder221SC_iff_split`/`_iff220` recombine them. -/
theorem kummerSignedRemainder220_of_orbit {k : ℤ} (hk : k ≠ 0)
    (h : OrbitKLogFive237 k ∧ OrbitFourLogFive237 k) :
    KummerSignedRemainder220 k :=
  (KummerSignedRemainder221SC_iff220 hk).mp
    (KummerSignedRemainder221SC_iff_split.mpr
      ⟨FourSignedRemainder221SC_of_orbitFour237 hk h.2,
        KSignedRemainder221SC_of_orbitK237 hk h.1⟩)

end ProofGen.Erdos479
