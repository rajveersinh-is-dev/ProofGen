module

public import ProofGen.Erdos479.Phase98SplitUniform
public import ProofGen.Erdos479.Phase95SubfieldBridge

/-!
# Erdős Problem 479: Phase 99 — Prime-Ideal Bound ⟹ Split-Prime Bound

The Phase 95 hypothesis `UniformPrimeIdealUpperHypFour` bounds the
prime-ideal counts `π_K(X) = #(primeIdealsLe K X)` for the subfields
`M4 ℓ k` and `Mk ℓ k` by `C·X/log X`, uniformly over prime levels
`3 ≤ ℓ ≤ √X·log X`.  The Phase 98 hypothesis
`UniformSplitPrimeUpperHypFour` instead bounds the split-prime
counts `#(splitPrimesLe K X)` by `C·X/(ℓ²·log X)`.

This file proves the implication
`uniformSplit_of_uniformPrimeIdealUpper`: the Phase 95 bound implies
the Phase 98 bound (for `k ∉ {0, 1, -1}`).  The argument is the
degree-weighted counting of Phase 95
(`card_splitPrimesLe_mul_finrank_le`: `#split · [K:ℚ] ≤ #π_K`),
combined with the degree lower bounds `ℓ(ℓ-1) ≤ [K:ℚ]`
(`le_finrank_M4`, always available; `le_finrank_Mk` under
`∀ t : ℚ, t^ℓ ≠ k`, supplied for `ℓ > |k|` by the contrapositive of
Phase 95 `le_natAbs_of_pow_eq`: `t^ℓ = k` in `ℚ` forces `ℓ ≤ |k|`).
At the finitely many bad levels `ℓ ≤ |k|` (only `Mk` needs this),
the split primes are bounded crudely by `π(X) ≤ 2X/log X`
(Phase 39 `primeCounting_bounds_eventually`, from PNT) and absorbed
into the constant, since `ℓ² ≤ max(|k|,3)²` there.  The constant is
`C' = max (2C) (2·max(|k|,3)²)`.

A corollary restates the Phase 98 `k = 6` capstone from the
prime-ideal form.  No infinitude is claimed; the input hypothesis
`UniformPrimeIdealUpperHypFour` remains named and open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- Split primes `≤ X` are among the primes `≤ X`: the split count
is at most `π(X)` (Phase 39 pattern). -/
theorem card_splitPrimesLe_le_primeCounting {K : Type*} [Field K] [NumberField K]
    (X : ℕ) :
    (splitPrimesLe K X).card ≤ Nat.primeCounting X := by
  have h1 : Nat.primeCounting X =
      ((Finset.range (X + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.count_eq_card_filter_range Nat.Prime (X + 1)
  rw [h1]
  apply Finset.card_le_card
  intro p hp
  rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨-, hpX⟩, hpprime, -⟩ := hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpX), hpprime⟩

/-- **Good-level split bound:** if `ℓ(ℓ-1) ≤ [K:ℚ]` and
`#π_K(X) ≤ C·X/log X`, then `#split_K(X) ≤ (2C)·X/(ℓ²·log X)`
(using `ℓ(ℓ-1) ≥ ℓ²/2`).  Generic in `K`. -/
theorem card_splitPrimesLe_le_of_primeIdealsLe {K : Type*} [Field K]
    [NumberField K] {ℓ X : ℕ} {C : ℝ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    (hdeg : ℓ * (ℓ - 1) ≤ Module.finrank ℚ K)
    (hπ : ((primeIdealsLe K X).card : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ))
    (hC : 0 ≤ C) (hlogX : 0 < Real.log (X : ℝ)) :
    ((splitPrimesLe K X).card : ℝ) ≤
      (2 * C) * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hd : ((ℓ : ℝ) ^ 2) / 2 ≤ (Module.finrank ℚ K : ℝ) := by
    have hcast : (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ (Module.finrank ℚ K : ℝ) := by
      have h1 : ((ℓ * (ℓ - 1) : ℕ) : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast hdeg
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h1
      exact h1
    have hℓR2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
    nlinarith [hcast, mul_nonneg hℓR.le (by linarith : (0 : ℝ) ≤ (ℓ : ℝ) - 2)]
  have hAnn : (0 : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (mul_nonneg hC (by exact_mod_cast Nat.zero_le X)) hlogX.le
  have hcnt : ((splitPrimesLe K X).card : ℝ) * (Module.finrank ℚ K : ℝ) ≤
      C * (X : ℝ) / Real.log (X : ℝ) := by
    have h1 := card_splitPrimesLe_mul_finrank_le (K := K) X
    have h1R : ((splitPrimesLe K X).card : ℝ) * (Module.finrank ℚ K : ℝ) ≤
        ((primeIdealsLe K X).card : ℝ) := by
      exact_mod_cast h1
    exact le_trans h1R hπ
  have hdpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 2) hd
  have hepos : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 2 := by positivity
  calc ((splitPrimesLe K X).card : ℝ)
      ≤ (C * (X : ℝ) / Real.log (X : ℝ)) / (Module.finrank ℚ K : ℝ) :=
        (le_div_iff₀ hdpos).mpr hcnt
    _ ≤ (C * (X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2 / 2) := by
        rw [div_le_div_iff₀ hdpos hepos]
        exact mul_le_mul_of_nonneg_left hd hAnn
    _ = (2 * C) * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
        have hℓ2 : ((ℓ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hℓR.ne'
        field_simp [hℓ2, hlogX.ne']

/-- **Bad-level split bound:** if `ℓ ≤ M` and `π(X) ≤ 2X/log X`,
and `2M² ≤ C'`, then `#split_K(X) ≤ C'·X/(ℓ²·log X)`, absorbing
`#split ≤ π(X)` into the constant.  Generic in `K`. -/
theorem card_splitPrimesLe_le_of_le_primeCounting {K : Type*} [Field K]
    [NumberField K] {ℓ X M : ℕ} {C' : ℝ} (hℓ : ℓ.Prime) (hℓM : ℓ ≤ M)
    (hπX : (Nat.primeCounting X : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ))
    (hlogX : 0 < Real.log (X : ℝ)) (hC' : 2 * (M : ℝ) ^ 2 ≤ C') :
    ((splitPrimesLe K X).card : ℝ) ≤
      C' * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hsplitπ : ((splitPrimesLe K X).card : ℝ) ≤
      2 * (X : ℝ) / Real.log (X : ℝ) := by
    have h1 : ((splitPrimesLe K X).card : ℝ) ≤ (Nat.primeCounting X : ℝ) := by
      exact_mod_cast card_splitPrimesLe_le_primeCounting (K := K) X
    exact le_trans h1 hπX
  have hℓsq : (ℓ : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have h1 : ℓ ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hℓM 2
    exact_mod_cast h1
  have h2le : (2 : ℝ) ≤ C' / (ℓ : ℝ) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hℓR 2)]
    have h1 : (2 : ℝ) * (ℓ : ℝ) ^ 2 ≤ 2 * (M : ℝ) ^ 2 := by linarith [hℓsq]
    linarith [h1, hC']
  have hXlognn : (0 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (by exact_mod_cast Nat.zero_le X) hlogX.le
  calc ((splitPrimesLe K X).card : ℝ)
      ≤ 2 * (X : ℝ) / Real.log (X : ℝ) := hsplitπ
    _ = 2 * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    _ ≤ (C' / (ℓ : ℝ) ^ 2) * ((X : ℝ) / Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right h2le hXlognn
    _ = C' * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
        have hℓ2 : ((ℓ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hℓR.ne'
        field_simp [hℓ2, hlogX.ne']

/-- **Implication:** the uniform prime-ideal upper bound
(`UniformPrimeIdealUpperHypFour`, Phase 95) implies the uniform
split-prime upper bound (`UniformSplitPrimeUpperHypFour`, Phase 98),
for `k ∉ {0, 1, -1}`.

Good levels: `M4` at every level (`le_finrank_M4` needs no power
hypothesis) and `Mk` at levels `ℓ > |k|` (`hkpow` by the
contrapositive of `le_natAbs_of_pow_eq`).  Bad levels `ℓ ≤ |k|`
for `Mk` are absorbed by `#split ≤ π(X) ≤ 2X/log X` with
`ℓ² ≤ max(|k|,3)²`.  Constant: `C' = max (2C) (2·max(|k|,3)²)`. -/
theorem uniformSplit_of_uniformPrimeIdealUpper {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hU : UniformPrimeIdealUpperHypFour k) :
    UniformSplitPrimeUpperHypFour k := by
  obtain ⟨C, hC, X₀u, hU⟩ := hU
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  set M : ℕ := max k.natAbs 3 with hMdef
  set C' : ℝ := max (2 * C) (2 * (M : ℝ) ^ 2) with hC'def
  have hC'pos : (0 : ℝ) < C' :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C', hC'pos, max X₀u (max Xπ 3), fun X hX ℓ hℓprime hℓ3 hℓsqrt => ?_⟩
  have hXu : X₀u ≤ X := le_trans (le_max_left _ _) hX
  have hXπle : Xπ ≤ X := le_trans (le_max_left Xπ 3)
    (le_trans (le_max_right X₀u _) hX)
  have hX3 : 3 ≤ X := le_trans (le_max_right Xπ 3)
    (le_trans (le_max_right X₀u _) hX)
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  obtain ⟨hπ4, hπk⟩ := hU X hXu ℓ hℓprime hℓ3 hℓsqrt
  obtain ⟨-, hπXub⟩ := hπ X hXπle
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.zero_le X
  have hdenpos : (0 : ℝ) < (ℓ : ℝ) ^ 2 * Real.log (X : ℝ) :=
    mul_pos (pow_pos (by exact_mod_cast hℓprime.pos) 2) hlogX
  constructor
  · -- `M4`: good at every level.
    have hdeg4 := le_finrank_M4 hℓprime hℓ3 hk0
    have h := card_splitPrimesLe_le_of_primeIdealsLe (K := M4 ℓ k)
      hℓprime hℓ3 hdeg4 hπ4 hC.le hlogX
    refine le_trans h ?_
    rw [div_le_div_iff₀ hdenpos hdenpos]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hXnn) hdenpos.le
  · -- `Mk`: good for `ℓ > |k|`, absorbed for `ℓ ≤ |k|`.
    by_cases hgood : k.natAbs < ℓ
    · have hkpowℓ : ∀ t : ℚ, t ^ ℓ ≠ (k : ℚ) := by
        intro t ht
        have hle := le_natAbs_of_pow_eq hk0 hk1 hkm1 ht
        omega
      have hdegk := le_finrank_Mk hℓprime hℓ3 hk0 hkpowℓ
      have h := card_splitPrimesLe_le_of_primeIdealsLe (K := Mk ℓ k)
        hℓprime hℓ3 hdegk hπk hC.le hlogX
      refine le_trans h ?_
      rw [div_le_div_iff₀ hdenpos hdenpos]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hXnn) hdenpos.le
    · have hℓM : ℓ ≤ M := by
        have hle : ℓ ≤ k.natAbs := by omega
        exact le_trans hle (le_max_left _ _)
      exact card_splitPrimesLe_le_of_le_primeCounting (K := Mk ℓ k)
        hℓprime hℓM hπXub hlogX (le_max_right _ _)

/-- **Conditional capstone at `k = 6` with the prime-ideal uniform
hypothesis:** `(A 6).Infinite` from `UniformPrimeIdealUpperHypFour 6`,
`AbcConjecture`, and `HTADFour 6` only.  Composition of Phase 98
`A_six_infinite_of_uniformSplit_abc_HTAD` with
`uniformSplit_of_uniformPrimeIdealUpper`.  (Phase 97 has the same
content through its own assembly as
`A_six_infinite_of_uniform_abc_HTAD'`.) -/
theorem A_six_infinite_of_uniform_abc_HTAD
    (hU : UniformPrimeIdealUpperHypFour (6 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_six_infinite_of_uniformSplit_abc_HTAD
    (uniformSplit_of_uniformPrimeIdealUpper
      (by norm_num) (by norm_num) (by norm_num) hU) habc hhtad

end ProofGen.Erdos479
