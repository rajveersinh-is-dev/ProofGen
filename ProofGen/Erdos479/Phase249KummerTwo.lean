module

public import ProofGen.Erdos479.Phase240TerminalTwo
public import ProofGen.Erdos479.Phase240SignedEquidTwo
public import ProofGen.Erdos479.Phase237OrbitWithin
public import ProofGen.Erdos479.Phase220Canonical

/-!
# Erdős Problem 479: Phase 249 — the base-2 Kummer layer over `μ_ℓ × μ_ℓ`

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

## Scope

The base-4 Kummer machinery (`Phase220Canonical.lean`, `Phase237OrbitWithin.lean`)
lives on the cyclic group `μ_{2ℓ}`: one character coordinate per integer `a`.  The
base-2 tower `K2MN ℓ ℓ k = ℚ(ζ_ℓ, 2^{1/ℓ}, k^{1/ℓ})` instead has the **2-dimensional**
character group `μ_ℓ × μ_ℓ` (the pair of values `(2^{(p−1)/ℓ}, k^{(p−1)/ℓ})` at a
prime `p`).  This file builds the 2-D replacement of the parts of Phases 220/237
that the memo `research/wave7/WALL_BASE2.md` §3.1 (rows 1–8) records as portable:

1. **The character group and its order fibres** (§1): `rootsOfUnity2D ℓ = μ_ℓ × μ_ℓ`,
   the fibre of an order pair `(d₁, d₂)` is `primitiveRoots d₁ × primitiveRoots d₂`,
   of cardinality `φ(d₁)·φ(d₂)` (2-D analogue of `card_filter_orderOf237`).
2. **The 2-D orbit decomposition** (§2): the exact splitting
   `χ² = withinOrbit + orbitWeighted` of a centred square sum over a product of
   root sets, the 2-D analogue of `sum_centered_eq_within_add_orbit237`
   (`Phase237OrbitWithin.lean:208`).  The per-fibre ingredient is
   `fiber_centered_decomp_card`, a version of `fiber_centered_decomp237` for an
   **arbitrary** fibre cardinality `c` (the 2-D fibre has `φ(d₁)φ(d₂)` elements,
   which is not `φ(d)` for a single `d`).
3. **The concrete base-2 statistics** (§3): the base-2 AP finset `apFinsetTwo`,
   the class counts `residueCount2D` of a pair of Kummer families over it, the
   orbit/within/Pearson aggregates `orbitCount2D`, `withinOrbit2D`,
   `orbitWeighted2D`, `chiSq2D`, the exact decomposition
   `chiSq2D = withinOrbit2D + orbitWeighted2D`, and the `(1,1)`-class bound
   `sq_classDev2D_le_orbitWeighted2D`.
4. **The link to the base-2 wall** (§4): for an admissible pair of families the
   `(1,1)` class count is `levelCountTwo k X ℓ ℓ`; hence the per-level deviation
   `(levelCountTwo − N/ℓ²)²` is bounded by the orbit aggregate
   (`sq_levelDevTwo_le_orbitWeighted2D_240` is the concrete form with the
   character pair `powResidueValTwo`), the per-level Kummer deviation
   `kummerSignedDevTwo` differs from the `K2MN ℓ ℓ k` split-prime deviation
   `splitDevTwo` by a level-dependent constant
   (`exists_kummerSignedDevTwo_le_splitDev249`, port of R1), a uniform PIT
   remainder plus a uniform exception budget give `KummerSignedRemainderTwo`
   (`KummerSignedRemainderTwo_of_uniformSplit249`, port of R2), and at
   `k = 2^a` the diagonal level count is that of `k = 2`
   (`levelCountTwo_two_pow_eq`, port of R5).

## What remains (named `Prop`s, not axioms)

* `UniformSplitRemainderTwo k hk` (§4): the uniform PIT remainder
  `∑_ℓ |#split(K2MN ℓ ℓ k) − π(X)/[K2MN ℓ ℓ k:ℚ]| = O(X/(log X)²)`; this is the
  quantitative Chebotarev wall of the memo (R2, difficulty 5).  The tree's
  `PrimeIdealTheoremHyp` is only `ψ_K(x) ~ x` and gives nothing at this scale.
  The reduction from it (`KummerSignedRemainderTwo_of_uniformSplit249`) is proved.
* `UniformExcBoundTwo C` (§4): the level-uniform exception budget, the `hE`
  input of R2.  `exists_kummerSignedDevTwo_le_splitDev249` supplies only a bare
  `C : ℕ → ℕ`; bounding its level sum is open.
* The `(log X)^5` orbit-pair aggregates of the memo's row 10 (`OrbitPairTwo`).
  The base-4 `OrbitKLogFive237`/`OrbitFourLogFive237` pair splits at base 2 into
  two diagonal `(ℓ,ℓ)` aggregates (handled here) and the axis levels
  `(ℓ,1)`, `(1,ℓ)` that `KummerSignedRemainderTwo` does not control
  (`WALL_BASE2.md` §4, proof-structure NO-GO).
* The exact 2-D expansion `levelDevTwo_eq_sum_kummerCharTwo240` (R3).  The
  definitions it needs (`kummerCharSumTwo` over an admissible pair) are present;
  the identity itself needs a chosen base-2 Kummer character `powResidueValTwo`
  (a `2ℓ`-free port of `exists_powResidueVal169`) and is not proved here.

Erdős 479 remains **OPEN**: no infinitude is claimed, and every statement below
is either unconditional combinatorics or conditional on the named open inputs.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. The character group `μ_ℓ × μ_ℓ` and its order fibres -/

/-- **The base-2 character group** `μ_ℓ × μ_ℓ`: pairs of `ℓ`-th roots of unity,
the values taken by `(2^{(p−1)/ℓ}, k^{(p−1)/ℓ})` at a prime `p` with `ℓ ∣ p − 1`. -/
noncomputable def rootsOfUnity2D (ℓ : ℕ) : Finset (ℂ × ℂ) :=
  rootsOfUnityFinset221 ℓ ×ˢ rootsOfUnityFinset221 ℓ

/-- Membership in `μ_ℓ × μ_ℓ` is membership in `μ_ℓ` in both coordinates. -/
theorem mem_rootsOfUnity2D {ℓ : ℕ} {v : ℂ × ℂ} :
    v ∈ rootsOfUnity2D ℓ ↔
      v.1 ∈ rootsOfUnityFinset221 ℓ ∧ v.2 ∈ rootsOfUnityFinset221 ℓ :=
  Finset.mem_product

/-- Both coordinates of `μ_ℓ × μ_ℓ` are `ℓ`-th roots of unity. -/
theorem pow_eq_one_of_mem_rootsOfUnity2D {ℓ : ℕ} {v : ℂ × ℂ}
    (hv : v ∈ rootsOfUnity2D ℓ) : v.1 ^ ℓ = 1 ∧ v.2 ^ ℓ = 1 :=
  ⟨pow_eq_one_of_mem_rootsOfUnityFinset221 (mem_rootsOfUnity2D.mp hv).1,
    pow_eq_one_of_mem_rootsOfUnityFinset221 (mem_rootsOfUnity2D.mp hv).2⟩

/-- The character group has `ℓ²` elements. -/
theorem card_rootsOfUnity2D {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (rootsOfUnity2D ℓ).card = ℓ ^ 2 := by
  rw [rootsOfUnity2D, Finset.card_product, card_rootsOfUnityFinset221 hℓ, sq]

/-- **The order-pair fibre is a product of primitive root sets** (2-D analogue
of `filter_orderOf_eq_primitiveRoots237`). -/
theorem filter_orderOf2D {m d₁ d₂ : ℕ} (hm : m ≠ 0) (h₁ : d₁ ∣ m) (h₂ : d₂ ∣ m) :
    (rootsOfUnity2D m).filter (fun v => orderOf v.1 = d₁ ∧ orderOf v.2 = d₂) =
      primitiveRoots d₁ ℂ ×ˢ primitiveRoots d₂ ℂ := by
  have hd₁ : 0 < d₁ := Nat.pos_of_dvd_of_pos h₁ (Nat.pos_of_ne_zero hm)
  have hd₂ : 0 < d₂ := Nat.pos_of_dvd_of_pos h₂ (Nat.pos_of_ne_zero hm)
  have hmem : ∀ (d : ℕ) {x : ℂ}, d ∣ m → orderOf x = d →
      x ∈ rootsOfUnityFinset221 m := by
    intro d x hd hx
    apply mem_rootsOfUnityFinset221 hm
    calc x ^ m = x ^ (d * (m / d)) := by rw [Nat.mul_div_cancel' hd]
      _ = (x ^ d) ^ (m / d) := pow_mul x d (m / d)
      _ = 1 := by rw [← hx, pow_orderOf_eq_one, one_pow]
  ext ⟨x, y⟩
  rw [Finset.mem_filter, Finset.mem_product, mem_rootsOfUnity2D,
    mem_primitiveRoots hd₁, mem_primitiveRoots hd₂,
    IsPrimitiveRoot.iff_orderOf, IsPrimitiveRoot.iff_orderOf]
  constructor
  · rintro ⟨⟨hx, hy⟩, hox, hoy⟩
    exact ⟨hox, hoy⟩
  · rintro ⟨hox, hoy⟩
    exact ⟨⟨hmem d₁ h₁ hox, hmem d₂ h₂ hoy⟩, hox, hoy⟩

/-- **The order-pair fibre of `μ_ℓ × μ_ℓ` has `φ(d₁)·φ(d₂)` elements** (2-D
analogue of `card_filter_orderOf237`). -/
theorem card_filter_orderOf2D {m : ℕ} (hm : m ≠ 0) {d₁ d₂ : ℕ}
    (h₁ : d₁ ∈ m.divisors) (h₂ : d₂ ∈ m.divisors) :
    ((rootsOfUnity2D m).filter
      (fun v => orderOf v.1 = d₁ ∧ orderOf v.2 = d₂)).card =
      Nat.totient d₁ * Nat.totient d₂ := by
  have hd₁ : d₁ ∣ m := (Nat.mem_divisors.mp h₁).1
  have hd₂ : d₂ ∣ m := (Nat.mem_divisors.mp h₂).1
  have hd₁0 : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ (Nat.pos_of_ne_zero hm)
  have hd₂0 : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ (Nat.pos_of_ne_zero hm)
  rw [filter_orderOf2D hm hd₁ hd₂, Finset.card_product,
    (primRoot221_isPrimitive hd₁0.ne').card_primitiveRoots,
    (primRoot221_isPrimitive hd₂0.ne').card_primitiveRoots]

/-- The order-`(1,1)` fibre of `μ_ℓ × μ_ℓ` is `{(1,1)}`. -/
theorem filter_orderOf2D_one_one {m : ℕ} (hm : m ≠ 0) :
    (rootsOfUnity2D m).filter (fun v => orderOf v.1 = 1 ∧ orderOf v.2 = 1) =
      {(1, 1)} := by
  rw [filter_orderOf2D hm (one_dvd m) (one_dvd m)]
  have h : primitiveRoots 1 ℂ = {1} := by
    rw [← filter_orderOf_eq_primitiveRoots237 hm (one_dvd m), filter_orderOf_one237 hm]
  rw [h, Finset.singleton_product_singleton]

/-! ## 2. The 2-D orbit decomposition of a centred square sum -/

/-- **Per-fibre centred-square decomposition at an arbitrary fibre cardinality**
(a strict generalisation of `fiber_centered_decomp237`: the 2-D order-pair fibre
has `φ(d₁)·φ(d₂)` elements, which is in general not `φ(d)` for a single `d`).
On a fibre `s` with `#s = c` and fibre sum `O`,
`∑_{v∈s}(f v − N/m)² = ∑_{v∈s}(f v − O/c)² + (1/c)(O − c·N/m)²`. -/
theorem fiber_centered_decomp_card {α : Type*} {s : Finset α} {f : α → ℝ} {m N O c : ℝ}
    (hc : c ≠ 0) (hcard : (s.card : ℝ) = c) (hsum : (∑ v ∈ s, f v) = O) :
    (∑ v ∈ s, (f v - N / m) ^ 2) =
      (∑ v ∈ s, (f v - O / c) ^ 2) + (1 / c) * (O - c * N / m) ^ 2 := by
  have h1 : (∑ v ∈ s, (f v - N / m) ^ 2) =
      (∑ v ∈ s, (f v) ^ 2) - 2 * (N / m) * O + c * (N / m) ^ 2 := by
    have hexp : ∀ v ∈ s, (f v - N / m) ^ 2 =
        (f v) ^ 2 - 2 * (N / m) * (f v) + (N / m) ^ 2 := fun v _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul, hcard]
  have h2 : (∑ v ∈ s, (f v - O / c) ^ 2) = (∑ v ∈ s, (f v) ^ 2) - O ^ 2 / c :=
    sum_sq_sub_mean228 s f hc hcard hsum
  have h3 : (1 / c) * (O - c * N / m) ^ 2 =
      O ^ 2 / c - 2 * (N / m) * O + c * (N / m) ^ 2 := by
    field_simp
    ring
  rw [h1, h2, h3]
  ring

/-- **General 2-D orbit/within decomposition of a centred square sum** over a
product `s₁ × s₂` of root sets of order dividing `m` (the 2-D analogue of
`sum_centered_eq_within_add_orbit237`, `Phase237OrbitWithin.lean:208`).  The
orbits are the order pairs `(orderOf v.1, orderOf v.2)`, of size
`φ(d₁)·φ(d₂)`, and the uniform mean is `N/m²` (the character group has `m²`
elements). -/
theorem sum_centered_eq_within_add_orbit2D {m : ℕ} (hm : m ≠ 0) {s₁ s₂ : Finset ℂ}
    {f : ℂ × ℂ → ℝ} {N : ℝ}
    (hroot₁ : ∀ v ∈ s₁, v ^ m = 1) (hroot₂ : ∀ v ∈ s₂, v ^ m = 1)
    (hfib₁ : ∀ d ∈ m.divisors,
      ((s₁.filter (fun v => orderOf v = d)).card : ℝ) = (Nat.totient d : ℝ))
    (hfib₂ : ∀ d ∈ m.divisors,
      ((s₂.filter (fun v => orderOf v = d)).card : ℝ) = (Nat.totient d : ℝ)) :
    (∑ v ∈ s₁ ×ˢ s₂, (f v - N / (m : ℝ) ^ 2) ^ 2) =
      (∑ d₁ ∈ m.divisors, ∑ d₂ ∈ m.divisors,
        ∑ v ∈ (s₁.filter (fun v => orderOf v = d₁)) ×ˢ
            (s₂.filter (fun v => orderOf v = d₂)),
          (f v - (∑ v ∈ (s₁.filter (fun v => orderOf v = d₁)) ×ˢ
              (s₂.filter (fun v => orderOf v = d₂)), f v) /
            ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) ^ 2) +
      (∑ d₁ ∈ m.divisors, ∑ d₂ ∈ m.divisors,
        (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
          ((∑ v ∈ (s₁.filter (fun v => orderOf v = d₁)) ×ˢ
              (s₂.filter (fun v => orderOf v = d₂)), f v) -
            ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) * N / (m : ℝ) ^ 2) ^ 2) := by
  have hmaps : ∀ v ∈ s₁ ×ˢ s₂,
      (orderOf v.1, orderOf v.2) ∈ m.divisors ×ˢ m.divisors := by
    intro v hv
    rw [Finset.mem_product] at hv ⊢
    exact ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (hroot₁ v.1 hv.1), hm⟩,
      Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (hroot₂ v.2 hv.2), hm⟩⟩
  have hφ : ∀ d ∈ m.divisors, (Nat.totient d : ℝ) ≠ 0 := by
    intro d hd
    have hdpos : 0 < d :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm)
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hdpos).ne'
  have hφ2 : ∀ d₁ ∈ m.divisors, ∀ d₂ ∈ m.divisors,
      ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) ≠ 0 := by
    intro d₁ h₁ d₂ h₂
    rw [Nat.cast_mul]
    exact mul_ne_zero (hφ d₁ h₁) (hφ d₂ h₂)
  calc (∑ v ∈ s₁ ×ˢ s₂, (f v - N / (m : ℝ) ^ 2) ^ 2)
      = ∑ dd ∈ m.divisors ×ˢ m.divisors,
          ∑ v ∈ (s₁ ×ˢ s₂).filter (fun v => (orderOf v.1, orderOf v.2) = dd),
            (f v - N / (m : ℝ) ^ 2) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ dd ∈ m.divisors ×ˢ m.divisors,
          ((∑ v ∈ (s₁.filter (fun v => orderOf v = dd.1)) ×ˢ
              (s₂.filter (fun v => orderOf v = dd.2)),
              (f v - (∑ v ∈ (s₁.filter (fun v => orderOf v = dd.1)) ×ˢ
                  (s₂.filter (fun v => orderOf v = dd.2)), f v) /
                ((Nat.totient dd.1 * Nat.totient dd.2 : ℕ) : ℝ)) ^ 2) +
            (1 / ((Nat.totient dd.1 * Nat.totient dd.2 : ℕ) : ℝ)) *
              ((∑ v ∈ (s₁.filter (fun v => orderOf v = dd.1)) ×ˢ
                  (s₂.filter (fun v => orderOf v = dd.2)), f v) -
                ((Nat.totient dd.1 * Nat.totient dd.2 : ℕ) : ℝ) * N /
                  (m : ℝ) ^ 2) ^ 2) := by
        apply Finset.sum_congr rfl
        intro dd hdd
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hdd
        have hfilter : (s₁ ×ˢ s₂).filter (fun v => (orderOf v.1, orderOf v.2) = dd) =
            (s₁.filter (fun v => orderOf v = dd.1)) ×ˢ
              (s₂.filter (fun v => orderOf v = dd.2)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
          tauto
        rw [hfilter]
        refine fiber_centered_decomp_card (α := ℂ × ℂ) (f := f) (m := (m : ℝ) ^ 2)
          (N := N) (O := ∑ v ∈ (s₁.filter (fun v => orderOf v = dd.1)) ×ˢ
              (s₂.filter (fun v => orderOf v = dd.2)), f v)
          (hc := hφ2 dd.1 h1 dd.2 h2) ?_ rfl
        rw [Finset.card_product]
        push_cast
        rw [hfib₁ dd.1 h1, hfib₂ dd.2 h2]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]

/-! ## 3. The base-2 character values, AP finset and residue counts -/

/-- **Existence of the base-2 Kummer character value.**  For a prime `p`,
`0 < ℓ` with `ℓ ∣ p - 1`, and an integer `a` not divisible by `p`, there is a
complex number `z` (the value at `a` of a character of `(ZMod p)ˣ` of order
`ℓ`, built from a generator of the cyclic unit group) such that `z ^ ℓ = 1`
and `z = 1` iff `a ^ ((p - 1) / ℓ) = 1` in `ZMod p`.  This is the `2ℓ → ℓ`
port of `exists_powResidueVal169` (no `a = 4` clause: `4` has no special role
in the base-2 tower).  Outside those hypotheses the implication is vacuous
and `z = 1` is returned. -/
theorem exists_powResidueValTwo (p ℓ : ℕ) (a : ℤ) :
    ∃ z : ℂ, (0 < ℓ → p.Prime → ℓ ∣ p - 1 → (a : ZMod p) ≠ 0 →
      z ^ ℓ = 1 ∧ (z = 1 ↔ (a : ZMod p) ^ ((p - 1) / ℓ) = 1)) := by
  classical
  by_cases hcond : 0 < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧ (a : ZMod p) ≠ 0
  · obtain ⟨hℓpos, hp, hdvd, ha⟩ := hcond
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.pos.ne'⟩
    have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
      (inferInstance : IsCyclic (ZMod p)ˣ)
    have hordg : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient p, Nat.totient_prime hp]
    obtain ⟨u, hu⟩ := (isUnit_iff_ne_zero.mpr ha)
    have humem : u ∈ Subgroup.zpowers g := by rw [hg]; exact Subgroup.mem_top u
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp
      ((mem_zpowers_iff_mem_range_orderOf).mp humem)
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℕ)) with hζdef
    have hζ : IsPrimitiveRoot ζ ℓ := Complex.isPrimitiveRoot_exp _ hℓpos.ne'
    refine ⟨ζ ^ t, fun _ _ _ _ => ⟨?_, ?_⟩⟩
    · rw [← pow_mul, mul_comm t ℓ, pow_mul, hζ.pow_eq_one, one_pow]
    · set mm : ℕ := (p - 1) / ℓ with hmdef
      have hpm : ℓ * mm = p - 1 := Nat.mul_div_cancel' hdvd
      have hmpos : 0 < mm := by
        rw [hmdef]
        exact Nat.div_pos (Nat.le_of_dvd (by have := hp.two_le; omega) hdvd) hℓpos
      have hiff1 : (ζ ^ t = 1) ↔ ℓ ∣ t := hζ.pow_eq_one_iff_dvd t
      have hiff2 : ((a : ZMod p) ^ mm = 1) ↔ ℓ ∣ t := by
        have hpow_eq : (a : ZMod p) ^ mm = ((g ^ (t * mm) : (ZMod p)ˣ) : ZMod p) := by
          rw [← hu, ← ht]
          simp [Units.val_pow_eq_pow_val, pow_mul]
        rw [hpow_eq]
        constructor
        · intro h1
          have hgu : g ^ (t * mm) = 1 := by
            apply Units.ext
            rw [Units.val_pow_eq_pow_val] at h1 ⊢
            exact h1
          have hdvd1 : orderOf g ∣ t * mm :=
            (orderOf_dvd_iff_pow_eq_one).mpr hgu
          rw [hordg, ← hpm] at hdvd1
          exact (Nat.mul_dvd_mul_iff_right hmpos).mp hdvd1
        · intro h2t
          have hdvd1 : orderOf g ∣ t * mm := by
            rw [hordg, ← hpm]
            obtain ⟨c, hc⟩ := h2t
            exact ⟨c, by rw [hc]; ring⟩
          have hgu : g ^ (t * mm) = 1 :=
            (orderOf_dvd_iff_pow_eq_one).mp hdvd1
          have := congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hgu
          simpa [Units.val_pow_eq_pow_val] using this
      exact hiff1.trans hiff2.symm
  · exact ⟨1, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hcond⟩

/-- The chosen base-2 Kummer character value `powResidueValTwo p ℓ a ∈ ℂ`
(see `exists_powResidueValTwo`). -/
noncomputable def powResidueValTwo (p ℓ : ℕ) (a : ℤ) : ℂ :=
  Classical.choose (exists_powResidueValTwo p ℓ a)

/-- Spec of `powResidueValTwo`: an `ℓ`-th root of unity, equal to `1` exactly at
the split primes `a ^ ((p - 1) / ℓ) = 1`. -/
theorem powResidueValTwo_spec (p ℓ : ℕ) (a : ℤ) (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : ℓ ∣ p - 1) (ha : (a : ZMod p) ≠ 0) :
    (powResidueValTwo p ℓ a) ^ ℓ = 1 ∧
      (powResidueValTwo p ℓ a = 1 ↔ (a : ZMod p) ^ ((p - 1) / ℓ) = 1) :=
  Classical.choose_spec (exists_powResidueValTwo p ℓ a) hℓ hp hdvd ha

/-- **The base-2 AP finset**: primes `3 ≤ p ≤ X`, `p ∤ 2k`, `ℓ ∣ p - 1`
(the memo `WALL_BASE2.md` §3.3 R3 design, with the `p ≥ 3` cut matching
`levelCountTwo`). -/
def apFinsetTwo (X ℓ : ℕ) (k : ℤ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧ ¬ (p : ℤ) ∣ 2 * k ∧ ℓ ∣ p - 1)

/-- Membership in the base-2 AP finset, unfolded. -/
theorem mem_apFinsetTwo {X ℓ : ℕ} {k : ℤ} {p : ℕ} :
    p ∈ apFinsetTwo X ℓ k ↔
      3 ≤ p ∧ p ≤ X ∧ p.Prime ∧ ¬ (p : ℤ) ∣ 2 * k ∧ ℓ ∣ p - 1 := by
  simp only [apFinsetTwo, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- **Admissible pair of base-2 Kummer families** (the 2-D analogue of
`Admissible220`): each family is an `ℓ`-th root of unity on the AP finset, with
`z = 1` exactly at split primes.  `powResidueValTwo` realizes both families
(`admissibleTwo_powResidueValTwo`). -/
def AdmissibleTwo (z₁ z₂ : ℕ → ℕ → ℤ → ℂ) : Prop :=
  ∀ p ℓ (a₁ a₂ : ℤ), ℓ.Prime → 3 ≤ ℓ → p.Prime → ℓ ∣ p - 1 →
    (a₁ : ZMod p) ≠ 0 → (a₂ : ZMod p) ≠ 0 →
      z₁ p ℓ a₁ ^ ℓ = 1 ∧
        (z₁ p ℓ a₁ = 1 ↔ (a₁ : ZMod p) ^ ((p - 1) / ℓ) = 1) ∧
      z₂ p ℓ a₂ ^ ℓ = 1 ∧
        (z₂ p ℓ a₂ = 1 ↔ (a₂ : ZMod p) ^ ((p - 1) / ℓ) = 1)

/-- `powResidueValTwo` is an admissible pair (both coordinates). -/
theorem admissibleTwo_powResidueValTwo :
    AdmissibleTwo powResidueValTwo powResidueValTwo := by
  intro p ℓ a₁ a₂ hℓp hℓ3 hp hdvd ha₁ ha₂
  obtain ⟨h1, h2⟩ := powResidueValTwo_spec p ℓ a₁ hℓp.pos hp hdvd ha₁
  obtain ⟨h3, h4⟩ := powResidueValTwo_spec p ℓ a₂ hℓp.pos hp hdvd ha₂
  exact ⟨h1, h2, h3, h4⟩

/-- The 2-D Kummer character sum at base 2:
`S_{j₁,j₂} = ∑_{p ∈ AP} z₁(p)^{j₁} · z₂(p)^{j₂}`. -/
noncomputable def kummerCharSumTwo (z₁ z₂ : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ)
    (j₁ j₂ : ℕ) : ℂ :=
  ∑ p ∈ apFinsetTwo X ℓ k, (z₁ p ℓ 2) ^ j₁ * (z₂ p ℓ k) ^ j₂

/-- **Class count in the residue `v ∈ μ_ℓ × μ_ℓ`** for a pair of Kummer
families: the number of AP primes whose character pair equals `v` (the 2-D
analogue of `residueCount221`). -/
noncomputable def residueCount2D (z₁ z₂ : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ)
    (v : ℂ × ℂ) : ℝ :=
  (((apFinsetTwo X ℓ k).filter (fun p => (z₁ p ℓ 2, z₂ p ℓ k) = v)).card : ℝ)

/-- The class counts over `μ_ℓ × μ_ℓ` sum to the AP count. -/
theorem sum_residueCount2D {z₁ z₂ : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinsetTwo X ℓ k, z₁ p ℓ 2 ^ ℓ = 1 ∧ z₂ p ℓ k ^ ℓ = 1) :
    (∑ v ∈ rootsOfUnity2D ℓ, residueCount2D z₁ z₂ X ℓ k v) =
      ((apFinsetTwo X ℓ k).card : ℝ) := by
  have hm : ℓ ≠ 0 := hℓ.ne'
  have hmaps : (apFinsetTwo X ℓ k : Set ℕ).MapsTo
      (fun p => (z₁ p ℓ 2, z₂ p ℓ k)) (rootsOfUnity2D ℓ : Set (ℂ × ℂ)) := by
    intro p hp
    exact Finset.mem_coe.mpr (mem_rootsOfUnity2D.mpr
      ⟨mem_rootsOfUnityFinset221 hm (hz p (Finset.mem_coe.mp hp)).1,
        mem_rootsOfUnityFinset221 hm (hz p (Finset.mem_coe.mp hp)).2⟩)
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hR : ((apFinsetTwo X ℓ k).card : ℝ) =
      ∑ v ∈ rootsOfUnity2D ℓ, residueCount2D z₁ z₂ X ℓ k v := by
    unfold residueCount2D
    rw [← Nat.cast_sum, ← hcard]
  exact hR.symm

/-- Orbit count of the order class `(d₁, d₂)` of `μ_ℓ × μ_ℓ` (the class
written as the product of the two coordinate order fibres). -/
noncomputable def orbitCount2D (z₁ z₂ : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ)
    (d₁ d₂ : ℕ) : ℝ :=
  ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d₁) ×ˢ
      (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d₂),
    residueCount2D z₁ z₂ X ℓ k v

/-- Within-orbit part of the 2-D `χ²`: centred squares inside each order class
(written with the order-class fibre as a product of the two coordinate fibres,
matching `sum_centered_eq_within_add_orbit2D`). -/
noncomputable def withinOrbit2D (z₁ z₂ : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ ℓ.divisors,
    ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d₁) ×ˢ
        (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d₂),
      (residueCount2D z₁ z₂ X ℓ k v -
        orbitCount2D z₁ z₂ X ℓ k d₁ d₂ /
          ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) ^ 2

/-- Orbit (Pearson) part of the 2-D `χ²`: class counts against the uniform
expectation `φ(d₁)φ(d₂)·N/ℓ²`, weighted by `1/(φ(d₁)φ(d₂))`. -/
noncomputable def orbitWeighted2D (z₁ z₂ : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ ℓ.divisors,
    (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
      (orbitCount2D z₁ z₂ X ℓ k d₁ d₂ -
        ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) *
          ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2

/-- The 2-D `χ²` statistic `∑_{v ∈ μ_ℓ×μ_ℓ} (N_v − N/ℓ²)²`. -/
noncomputable def chiSq2D (z₁ z₂ : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ v ∈ rootsOfUnity2D ℓ,
    (residueCount2D z₁ z₂ X ℓ k v - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2

/-- **Exact 2-D χ² decomposition at base 2**:
`χ² = withinOrbit + orbitWeighted` for the class counts over `μ_ℓ × μ_ℓ`. -/
theorem chiSq2D_eq_withinOrbit_add_orbitWeighted2D {z₁ z₂ : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ) :
    chiSq2D z₁ z₂ X ℓ k = withinOrbit2D z₁ z₂ X ℓ k + orbitWeighted2D z₁ z₂ X ℓ k := by
  have h := sum_centered_eq_within_add_orbit2D (m := ℓ) hℓ.ne'
    (s₁ := rootsOfUnityFinset221 ℓ) (s₂ := rootsOfUnityFinset221 ℓ)
    (f := fun v => residueCount2D z₁ z₂ X ℓ k v)
    (N := ((apFinsetTwo X ℓ k).card : ℝ))
    (fun v hv => pow_eq_one_of_mem_rootsOfUnityFinset221 hv)
    (fun v hv => pow_eq_one_of_mem_rootsOfUnityFinset221 hv)
    (fun d hd => by rw [card_filter_orderOf237 hℓ.ne' hd])
    (fun d hd => by rw [card_filter_orderOf237 hℓ.ne' hd])
  simpa only [chiSq2D, withinOrbit2D, orbitWeighted2D, orbitCount2D, rootsOfUnity2D] using h

/-- The `(1,1)` orbit count is the class count of `(1,1)`. -/
theorem orbitCount2D_one_one {z₁ z₂ : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ) :
    orbitCount2D z₁ z₂ X ℓ k 1 1 = residueCount2D z₁ z₂ X ℓ k (1, 1) := by
  unfold orbitCount2D
  rw [filter_orderOf_one237 hℓ.ne', Finset.singleton_product_singleton]
  simp

/-- **The `(1,1)` class deviation is bounded by the 2-D orbit aggregate** (the
memo's R4 second half): the `(1,1)` summand of `orbitWeighted2D` is exactly
`(N_{1,1} − N/ℓ²)²`. -/
theorem sq_classDev2D_le_orbitWeighted2D {z₁ z₂ : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {k : ℤ}
    (hℓ : 0 < ℓ) :
    (residueCount2D z₁ z₂ X ℓ k (1, 1) -
        ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2 ≤
      orbitWeighted2D z₁ z₂ X ℓ k := by
  have hmem : 1 ∈ ℓ.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hℓ.ne'⟩
  have hterm : ∀ d₁ d₂ : ℕ,
      (0 : ℝ) ≤ (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
        (orbitCount2D z₁ z₂ X ℓ k d₁ d₂ -
          ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) *
            ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2 :=
    fun d₁ d₂ => mul_nonneg (by positivity) (sq_nonneg _)
  have hinner : ∀ d₁ ∈ ℓ.divisors,
      (1 / ((Nat.totient d₁ * Nat.totient 1 : ℕ) : ℝ)) *
        (orbitCount2D z₁ z₂ X ℓ k d₁ 1 -
          ((Nat.totient d₁ * Nat.totient 1 : ℕ) : ℝ) *
            ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2 ≤
      ∑ d₂ ∈ ℓ.divisors,
        (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
          (orbitCount2D z₁ z₂ X ℓ k d₁ d₂ -
            ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) *
              ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2 :=
    fun d₁ _ => Finset.single_le_sum (f := fun d₂ =>
        (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
          (orbitCount2D z₁ z₂ X ℓ k d₁ d₂ -
            ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) *
              ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2)
      (fun d₂ _ => hterm d₁ d₂) hmem
  have houter : (∑ d₂ ∈ ℓ.divisors,
        (1 / ((Nat.totient 1 * Nat.totient d₂ : ℕ) : ℝ)) *
          (orbitCount2D z₁ z₂ X ℓ k 1 d₂ -
            ((Nat.totient 1 * Nat.totient d₂ : ℕ) : ℝ) *
              ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2) ≤
      orbitWeighted2D z₁ z₂ X ℓ k :=
    Finset.single_le_sum (f := fun d₁ => ∑ d₂ ∈ ℓ.divisors,
        (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
          (orbitCount2D z₁ z₂ X ℓ k d₁ d₂ -
            ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) *
              ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2)
      (fun d₁ _ => Finset.sum_nonneg (fun d₂ _ => hterm d₁ d₂)) hmem
  have h11 := le_trans (hinner 1 hmem) houter
  simpa only [Nat.totient_one, mul_one, one_mul, orbitCount2D_one_one hℓ, inv_one,
    Nat.cast_one, div_one] using h11

/-! ### 3.1 The `(1,1)` class count is the base-2 level count -/

/-- **The `(1,1)` class count of an admissible pair is `levelCountTwo k X ℓ ℓ`**:
at the diagonal `(ℓ,ℓ)` the split condition is exactly "both coordinates are
`1`", and the AP finset's coprimality condition `p ∤ 2k` is automatic on
primes where both power conditions hold. -/
theorem levelCountTwo_eq_residueCount2D_one_one {z₁ z₂ : ℕ → ℕ → ℤ → ℂ}
    (hz : AdmissibleTwo z₁ z₂) {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    (levelCountTwo k X ℓ ℓ : ℝ) = residueCount2D z₁ z₂ X ℓ k (1, 1) := by
  have hℓ0 : 0 < ℓ := hℓp.pos
  have h2ne : ∀ {p : ℕ}, 3 ≤ p → ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro p hp3
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    simpa using h
  have hfilter : ((Finset.Icc 3 X).filter (fun p => p.Prime ∧ ℓ ∣ p - 1 ∧ ℓ ∣ p - 1 ∧
      (2 : ZMod p) ^ ((p - 1) / ℓ) = 1 ∧ (k : ZMod p) ^ ((p - 1) / ℓ) = 1)) =
      (apFinsetTwo X ℓ k).filter (fun p => (z₁ p ℓ 2, z₂ p ℓ k) = (1, 1)) := by
    rw [apFinsetTwo, Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    rw [Finset.mem_Icc] at hp
    obtain ⟨hp3, -⟩ := hp
    have hp2 : ((2 : ℤ) : ZMod p) ≠ 0 := h2ne hp3
    have hp2' : (2 : ZMod p) ≠ 0 := by simpa using hp2
    constructor
    · rintro ⟨hpp, hdvd, -, h2, hk'⟩
      have : Fact p.Prime := ⟨hpp⟩
      have hkne : (k : ZMod p) ≠ 0 := by
        intro h0
        have hmpos : 0 < (p - 1) / ℓ :=
          Nat.div_pos (Nat.le_of_dvd (by have := hpp.two_le; omega) hdvd) hℓ0
        rw [h0] at hk'
        rw [zero_pow hmpos.ne'] at hk'
        exact zero_ne_one hk'
      have hp2k : ¬ (p : ℤ) ∣ 2 * k := by
        intro hd
        have h0 : ((2 * k : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * k) p).mpr hd
        push_cast at h0
        exact mul_ne_zero hp2' hkne h0
      refine ⟨⟨hpp, hp2k, hdvd⟩, ?_⟩
      rw [Prod.mk.injEq]
      have h2' : ((2 : ℤ) : ZMod p) ^ ((p - 1) / ℓ) = 1 := by simpa using h2
      exact ⟨(hz p ℓ 2 k hℓp h3 hpp hdvd hp2 hkne).2.1.2 h2',
        (hz p ℓ 2 k hℓp h3 hpp hdvd hp2 hkne).2.2.2.2 hk'⟩
    · rintro ⟨⟨hpp, hp2k, hdvd⟩, hpair⟩
      have : Fact p.Prime := ⟨hpp⟩
      rw [Prod.mk.injEq] at hpair
      obtain ⟨hz1, hz2⟩ := hpair
      have hkne : (k : ZMod p) ≠ 0 := by
        intro h0
        exact hp2k (dvd_mul_of_dvd_right
          ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0) 2)
      have hspec := hz p ℓ 2 k hℓp h3 hpp hdvd hp2 hkne
      have h2'' : (2 : ZMod p) ^ ((p - 1) / ℓ) = 1 := by
        simpa using hspec.2.1.1 hz1
      exact ⟨hpp, hdvd, hdvd, h2'', hspec.2.2.2.1 hz2⟩
  unfold levelCountTwo residueCount2D
  rw [hfilter]

/-- **The per-level orbit bound on the base-2 level deviation**:
`(levelCountTwo − N/ℓ²)² ≤ orbitWeighted2D`. -/
theorem sq_levelDevTwo_le_orbitWeighted2D {z₁ z₂ : ℕ → ℕ → ℤ → ℂ}
    (hz : AdmissibleTwo z₁ z₂) {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    ((levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2 ≤
      orbitWeighted2D z₁ z₂ X ℓ k := by
  rw [levelCountTwo_eq_residueCount2D_one_one hz hℓp h3]
  exact sq_classDev2D_le_orbitWeighted2D hℓp.pos

/-- **Concrete form of the per-level orbit bound** (the memo's R4 with the
actual base-2 Kummer character pair `powResidueValTwo`, no admissibility
hypothesis): `(levelCountTwo − N/ℓ²)² ≤ orbitWeighted2D` at a prime level. -/
theorem sq_levelDevTwo_le_orbitWeighted2D_240 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} :
    ((levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) ^ 2 ≤
      orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k :=
  sq_levelDevTwo_le_orbitWeighted2D admissibleTwo_powResidueValTwo hℓp h3

/-! ## 4. The base-2 Kummer deviation as a `K2MN` split deviation -/

/-- Membership in the prime level range `levelRangeTwo X`. -/
theorem mem_levelRangeTwo {X ℓ : ℕ} :
    ℓ ∈ levelRangeTwo X ↔ 3 ≤ ℓ ∧ ℓ ≤ X ∧ ℓ.Prime ∧
      (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  simp only [levelRangeTwo, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- **Split-prime deviation of `K2MN ℓ ℓ k` at level `ℓ`**: the discrepancy
between the count of completely split primes `≤ X` and the Chebotarev mean
`π(X)/[K2MN ℓ ℓ k : ℚ]`.  At the junk level `ℓ = 0` it is set to `0`. -/
noncomputable def splitDevTwo (k : ℤ) (hk : k ≠ 0) (X ℓ : ℕ) : ℝ :=
  if hℓ : ℓ ≠ 0 then
    letI : NumberField (K2MN ℓ ℓ k) := numberField_K2MN hℓ hℓ hk
    |((splitPrimesLe (K2MN ℓ ℓ k) X).card : ℝ) -
      (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)|
  else 0

-- The `NumberField` instances below are needed only to elaborate the
-- `splitPrimesLe` applications; the style linter's `have`/`let` suggestion does
-- not register local instances, so `letI` is kept.
set_option linter.style.haveILetI false in
/-- **R1**: per level, the base-2 Kummer deviation `kummerSignedDevTwo` is at
most the `K2MN ℓ ℓ k` split deviation `splitDevTwo` plus a level-dependent
constant `C ℓ` (the exception count of the splitting characterisation,
`exists_abs_levelCountTwo_sub_split_card_le` at `m = n = ℓ`). -/
theorem exists_kummerSignedDevTwo_le_splitDev249 {k : ℤ} (hk : k ≠ 0) :
    ∃ C : ℕ → ℕ, ∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      kummerSignedDevTwo k X ℓ ≤ splitDevTwo k hk X ℓ + (C ℓ : ℝ) := by
  have hex : ∀ ℓ : ℕ, ℓ ≠ 0 → ∃ C : ℕ, ∀ X : ℕ,
      |(levelCountTwo k X ℓ ℓ : ℤ) -
        ((splitPrimesLe (K2MN ℓ ℓ k) X).card : ℤ)| ≤ (C : ℤ) := by
    intro ℓ hℓ
    letI : NumberField (K2MN ℓ ℓ k) := numberField_K2MN hℓ hℓ hk
    letI : NumberField (Falpha2 ℓ ℓ k) := numberField_falpha2 hℓ hℓ hk
    letI : NumberField (Fcyc2 ℓ ℓ k) := numberField_fcyc2 hℓ hℓ k
    exact exists_abs_levelCountTwo_sub_split_card_le hℓ hℓ hk
  choose C hC using hex
  refine ⟨fun ℓ => if h : ℓ ≠ 0 then C ℓ h else 0, fun X ℓ hℓp _ => ?_⟩
  have hℓ : ℓ ≠ 0 := hℓp.ne_zero
  have hCℓ : |(levelCountTwo k X ℓ ℓ : ℝ) -
      ((splitPrimesLe (K2MN ℓ ℓ k) X).card : ℝ)| ≤
      ((fun ℓ => if h : ℓ ≠ 0 then C ℓ h else 0) ℓ : ℝ) := by
    have hval : (fun ℓ => if h : ℓ ≠ 0 then C ℓ h else 0) ℓ = C ℓ hℓ := by
      simp only [dite_eq_left hℓ]
    rw [hval]
    have h := hC ℓ hℓ X
    exact_mod_cast h
  have htri : kummerSignedDevTwo k X ℓ ≤
      |(levelCountTwo k X ℓ ℓ : ℝ) -
          ((splitPrimesLe (K2MN ℓ ℓ k) X).card : ℝ)| + splitDevTwo k hk X ℓ := by
    letI : NumberField (K2MN ℓ ℓ k) := numberField_K2MN hℓ hℓ hk
    rw [splitDevTwo, dite_eq_left hℓ]
    unfold kummerSignedDevTwo
    have hdecomp : (levelCountTwo k X ℓ ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ) =
        ((levelCountTwo k X ℓ ℓ : ℝ) - ((splitPrimesLe (K2MN ℓ ℓ k) X).card : ℝ)) +
        (((splitPrimesLe (K2MN ℓ ℓ k) X).card : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)) := by
      ring
    rw [hdecomp]
    exact abs_add_le _ _
  linarith

/-- **Uniform PIT remainder for the diagonal `K2MN ℓ ℓ k` family** (named,
open): the summed split-prime deviation over the prime levels is
`O(X/(log X)²)`. -/
def UniformSplitRemainderTwo (k : ℤ) (hk : k ≠ 0) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X, splitDevTwo k hk X ℓ) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Level-uniform exception budget** (named, open): the level sum of the
exception constants `C ℓ` of R1 is `O(X/(log X)²)`. -/
def UniformExcBoundTwo (C : ℕ → ℕ) : Prop :=
  ∃ C' : ℝ, 0 < C' ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X, (C ℓ : ℝ)) ≤
      C' * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **R5**: at `k = 2^a` the diagonal level count is the level count at `k = 2`
(the base-2 reason why the base-4 square-`k` refutation does not port): with
`m = (p−1)/ℓ` one has `((2^a)^m) = (2^m)^a`, so the `k`-condition is implied by
the `2`-condition. -/
theorem levelCountTwo_two_pow_eq (a X ℓ : ℕ) :
    levelCountTwo ((2 : ℤ) ^ a) X ℓ ℓ = levelCountTwo 2 X ℓ ℓ := by
  unfold levelCountTwo
  congr 1
  apply Finset.filter_congr
  intro p _
  constructor
  · rintro ⟨hpp, h1, h2, h3, h4⟩
    exact ⟨hpp, h1, h2, h3, by simpa using h3⟩
  · rintro ⟨hpp, h1, h2, h3, h4⟩
    refine ⟨hpp, h1, h2, h3, ?_⟩
    have hcast : (((2 : ℤ) ^ a : ℤ) : ZMod p) = (2 : ZMod p) ^ a := by
      push_cast
      norm_num
    rw [hcast]
    calc ((2 : ZMod p) ^ a) ^ ((p - 1) / ℓ)
        = (2 : ZMod p) ^ (a * ((p - 1) / ℓ)) := (pow_mul _ _ _).symm
      _ = (2 : ZMod p) ^ (((p - 1) / ℓ) * a) := by rw [mul_comm]
      _ = ((2 : ZMod p) ^ ((p - 1) / ℓ)) ^ a := pow_mul _ _ _
      _ = 1 := by rw [h3, one_pow]

/-- **R2**: a uniform PIT remainder for the diagonal `K2MN` family together
with a level-uniform exception budget gives `KummerSignedRemainderTwo`
(sum-splitting `∑ (splitDev + C) = ∑ splitDev + ∑ C`). -/
theorem KummerSignedRemainderTwo_of_uniformSplit249 {k : ℤ} (hk : k ≠ 0) {C : ℕ → ℕ}
    (hR1 : ∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      kummerSignedDevTwo k X ℓ ≤ splitDevTwo k hk X ℓ + (C ℓ : ℝ))
    (hS : UniformSplitRemainderTwo k hk) (hE : UniformExcBoundTwo C) :
    KummerSignedRemainderTwo k := by
  obtain ⟨CS, hCS, XS, hSb⟩ := hS
  obtain ⟨CE, hCE, XE, hEb⟩ := hE
  refine ⟨CS + CE, by linarith, max XS XE, fun X hX => ?_⟩
  have hXS : XS ≤ X := le_trans (le_max_left _ _) hX
  have hXE : XE ≤ X := le_trans (le_max_right _ _) hX
  calc (∑ ℓ ∈ levelRangeTwo X, kummerSignedDevTwo k X ℓ)
      ≤ ∑ ℓ ∈ levelRangeTwo X, (splitDevTwo k hk X ℓ + (C ℓ : ℝ)) :=
        Finset.sum_le_sum fun ℓ hℓ => by
          obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
          exact hR1 X ℓ hℓp h3
    _ = (∑ ℓ ∈ levelRangeTwo X, splitDevTwo k hk X ℓ) +
        ∑ ℓ ∈ levelRangeTwo X, (C ℓ : ℝ) := Finset.sum_add_distrib
    _ ≤ CS * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + CE * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (hSb X hXS) (hEb X hXE)
    _ = (CS + CE) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

end ProofGen.Erdos479

