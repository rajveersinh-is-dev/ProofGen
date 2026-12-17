module

public import ProofGen.Erdos479.Phase97ExplicitConductor
public import ProofGen.Erdos479.Phase95SubfieldBridge

/-!
# Erdős Problem 479: Phase 98 — Uniform Split-Prime Upper Bound

Phase 95/97 reduced the averaged upper bound `UBAveragedHypFour` to
`UniformPrimeIdealUpperHypFour`, a uniform bound on the prime-ideal
counts `π_K(X) = #(primeIdealsLe K X)` for the subfields `M4 ℓ k` and
`Mk ℓ k`.  Downstream, only the *split-prime* counts
`#(splitPrimesLe K X)` enter (the Phase 97 bridges
`card_bad4SetFour'_le`/`card_badkSetFour'_le` bound the bad sets by
split primes plus the explicit exceptional finsets `E4'`/`Ek'`).

This file replaces the prime-ideal-count hypothesis with the
split-prime form shaped to what the bridges consume:

- `UniformSplitPrimeUpperHypFour k` (named, open): uniformly in
  prime levels `3 ≤ ℓ ≤ √X · log X`,
  `#(splitPrimesLe (M4 ℓ k) X), #(splitPrimesLe (Mk ℓ k) X) ≤
  C · X / (ℓ² · log X)`;
- `UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour`: this
  hypothesis implies `UBAveragedHypFour`, assembling exactly as in
  Phase 97 (bridges + Phase 97 exception cards `|E4'| ≤ 2`,
  `|Ek'| ≤ 2 + ω(k)`, `Σ 1/ℓ² ≤ 1/y₀`, `π(X) ≥ X/(2 log X)`), with
  the degree/`hkpow` steps dropped since the split bound is now
  assumed directly;
- capstones at `k = 6, 10`: `(A k).Infinite` from
  `UniformSplitPrimeUpperHypFour k`, `AbcConjecture`, and
  `HTADFour k` only.

The prime-ideal-count form of Phase 95 is not used.  All residual
hypotheses are named and open; no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Uniform split-prime upper-bound hypothesis** (named, open;
effective-Chebotarev-strength): the numbers of completely split
rational primes `≤ X` in the two subfield families `M4 ℓ k` and
`Mk ℓ k` are `O(X / (ℓ² · log X))` uniformly over prime levels
`3 ≤ ℓ ≤ √X · log X`.  This is the split-prime form consumed by the
Phase 97 bridges; the prime-ideal-count form of Phase 95 is not
used. -/
def UniformSplitPrimeUpperHypFour (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) →
    ((splitPrimesLe (M4 ℓ k) X).card : ℝ) ≤
      C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) ∧
    ((splitPrimesLe (Mk ℓ k) X).card : ℝ) ≤
      C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Sufficiency reduction:** the uniform split-prime upper bound
`UniformSplitPrimeUpperHypFour` implies the averaged upper-bound
hypothesis `UBAveragedHypFour` (Phase 80).  Mirrors the Phase 97
assembly of `UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour'`
with the Phase 97 `E′` bridges and exception cards substituted:
per level `ℓ`, `badFour k X ℓ ≤ (#split_{M4} + |E4'|) +
(#split_{Mk} + |Ek'|)`; the split terms are bounded directly by the
hypothesis, the exceptional terms by the constant `4 + ω(k)`
(`card_E4'_add_card_Ek'_le`, unconditional for `k ≠ 0`).  Summing
with `Σ_{ℓ>y₀} 1/ℓ² ≤ 1/y₀` (Phase 41 `sum_inv_sq_le`) and
`π(X) ≥ X/(2 log X)` (Phase 95 `exists_forall_primeCounting_ge`)
gives `≤ ε·π(X)` for `y₀` large and `X` large (the
`√X·log X`-range exception term is `o(π(X))` via Phase 95
`eventually_log_cube_le`).  No degree bound and no `hkpow`
hypothesis is needed, since the split bound is assumed directly.
Choosing `y₀ ≥ 3` gives `ℓ ≥ 3` throughout the sum. -/
theorem UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour {k : ℤ}
    (hk : k ≠ 0) (_hk1 : k ≠ 1) (_hkm1 : k ≠ -1)
    (hU : UniformSplitPrimeUpperHypFour k) :
    UBAveragedHypFour k := by
  classical
  obtain ⟨C, hC, X₀u, hU⟩ := hU
  intro ε hε
  set CE : ℝ := ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) with hCEdef
  have hCEpos : (0 : ℝ) < CE := by
    rw [hCEdef]
    exact_mod_cast (by omega : 0 < 4 + k.natAbs.primeFactors.card)
  set y₀ : ℕ := max 3 (⌈8 * C / ε⌉₊ + 1) with hy₀def
  have hy₀3 : 3 ≤ y₀ := le_max_left _ _
  have hy₀1 : 1 ≤ y₀ := by omega
  have hy₀pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have hCε : C / (y₀ : ℝ) ≤ ε / 8 := by
    have hgt : (8 * C / ε) < (y₀ : ℝ) := by
      have h1 : (8 * C / ε) ≤ (⌈8 * C / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈8 * C / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) := by
        rw [hy₀def]
        exact_mod_cast le_max_right _ _
      have h3 : (8 * C / ε) < ((⌈8 * C / ε⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1]
      linarith [h2, h3]
    have hlt : C / (y₀ : ℝ) < ε / 8 := by
      rw [div_lt_iff₀ hy₀pos]
      have h4 : 8 * C < (y₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
      nlinarith [h4]
    exact hlt.le
  obtain ⟨X₁, hX₁⟩ := exists_forall_primeCounting_ge
  obtain ⟨X₂, hX₂⟩ := eventually_log_cube_le
    (show (0 : ℝ) < ε / (8 * CE) from div_pos hε (mul_pos (by norm_num) hCEpos))
  refine ⟨y₀, max X₀u (max X₁ X₂), hy₀1, fun X hX => ?_⟩
  have hXu : X₀u ≤ X := le_trans (le_max_left _ _) hX
  have hX1' : X₁ ≤ X := le_trans (le_max_left X₁ X₂)
    (le_trans (le_max_right X₀u _) hX)
  have hX2' : X₂ ≤ X := le_trans (le_max_right X₁ X₂)
    (le_trans (le_max_right X₀u _) hX)
  obtain ⟨hX16, hπX⟩ := hX₁ X hX1'
  obtain ⟨hlog1, hlogcube⟩ := hX₂ X hX2'
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsqrtlog2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    sqrt_mul_log_ge_two hX16
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hXlog_le : (X : ℝ) / Real.log (X : ℝ) ≤ 2 * (Nat.primeCounting X : ℝ) := by
    have heq : (X : ℝ) / (2 * Real.log (X : ℝ)) =
        (1 / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp
    rw [heq] at hπX
    linarith
  set S := (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)) with hSdef
  have hA_nonneg : (0 : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (mul_nonneg hC.le (by exact_mod_cast Nat.zero_le X)) hlogX.le
  have hper : ∀ ℓ ∈ S, (badFour k X ℓ : ℝ) ≤
      (2 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) + CE := by
    intro ℓ hℓS
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓS
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓS
    have hℓ3 : 3 ≤ ℓ := by omega
    obtain ⟨hsplit4, hsplitk⟩ := hU X hXu ℓ hℓprime hℓ3 hℓZ
    have heqsplit : C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
        (C * (X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) := by
      have hℓ2 : ((ℓ : ℝ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (by exact_mod_cast hℓprime.pos.ne')
      field_simp [hℓ2, hlogX.ne']
    rw [heqsplit] at hsplit4 hsplitk
    have e1 : ((bad4SetFour k X ℓ).card : ℝ) ≤
        (C * (X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) +
          ((E4' ℓ k).card : ℝ) := by
      have h1R : ((bad4SetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (M4 ℓ k) X).card : ℝ) + ((E4' ℓ k).card : ℝ) := by
        exact_mod_cast card_bad4SetFour'_le hℓprime hk X
      linarith [hsplit4, h1R]
    have e2 : ((badkSetFour k X ℓ).card : ℝ) ≤
        (C * (X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) +
          ((Ek' ℓ k).card : ℝ) := by
      have h1R : ((badkSetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (Mk ℓ k) X).card : ℝ) + ((Ek' ℓ k).card : ℝ) := by
        exact_mod_cast card_badkSetFour'_le hℓprime hk X
      linarith [hsplitk, h1R]
    have e3 : ((E4' ℓ k).card : ℝ) + ((Ek' ℓ k).card : ℝ) ≤ CE := by
      rw [hCEdef]
      exact_mod_cast card_E4'_add_card_Ek'_le hℓprime hk
    rw [badFour]
    push_cast
    have h2A : (C * (X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) +
          (C * (X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) =
        (2 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) := by ring
    linarith [e1, e2, e3, h2A]
  have hsum1 : (∑ ℓ ∈ S, (badFour k X ℓ : ℝ)) ≤
      (2 * (C * (X : ℝ) / Real.log (X : ℝ))) * (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) +
        ∑ _ℓ ∈ S, CE := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hper
  have hinv : (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤ 1 / (y₀ : ℝ) := by
    rw [hSdef]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ℓ _ _ => by positivity)) ?_
    exact sum_inv_sq_le hy₀1
  have hfirst : (2 * (C * (X : ℝ) / Real.log (X : ℝ))) *
        (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤
      (ε / 2) * (Nat.primeCounting X : ℝ) := by
    have hle : (2 * (C * (X : ℝ) / Real.log (X : ℝ))) *
          (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤
        (2 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (y₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    refine le_trans hle ?_
    calc (2 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (y₀ : ℝ))
        = 2 * (C / (y₀ : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ 2 * (C / (y₀ : ℝ)) * (2 * (Nat.primeCounting X : ℝ)) :=
          mul_le_mul_of_nonneg_left hXlog_le (by positivity)
      _ = 4 * (C / (y₀ : ℝ)) * (Nat.primeCounting X : ℝ) := by ring
      _ ≤ 4 * (ε / 8) * (Nat.primeCounting X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCε (by norm_num)) hπnn
      _ = (ε / 2) * (Nat.primeCounting X : ℝ) := by ring
  have hScard : (S.card : ℝ) ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have hsub : S ⊆ Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1) := by
      intro ℓ hℓ
      rw [hSdef, Finset.mem_filter] at hℓ
      obtain ⟨-, -, hℓZ⟩ := hℓ
      rw [Finset.mem_range]
      have hle : ℓ ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ := by
        have h1 : (ℓ : ℝ) ≤ (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℝ) :=
          le_trans hℓZ (Nat.le_ceil _)
        exact_mod_cast h1
      omega
    have hcard1 : S.card ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := by
      calc S.card ≤ (Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1)).card :=
            Finset.card_le_card hsub
        _ = ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := Finset.card_range _
    have hceil : ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℕ) : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 1 := by
      have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) from
        mul_nonneg (Real.sqrt_nonneg _) hlogX.le)
      linarith [h.le]
    have hcard1R : (S.card : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 2 := by
      have h1 : (S.card : ℝ) ≤
          ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard1
      push_cast at h1
      linarith [h1, hceil]
    linarith [hcard1R, hsqrtlog2]
  have hexc_final : (∑ _ℓ ∈ S, CE) ≤ (ε / 2) * (Nat.primeCounting X : ℝ) := by
    have hconst : (∑ _ℓ ∈ S, CE) = (S.card : ℝ) * CE := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hstep1 : (S.card : ℝ) * CE ≤
        (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE :=
      mul_le_mul_of_nonneg_right hScard hCEpos.le
    refine le_trans hstep1 ?_
    have hkey : (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE ≤
        (ε / 2) * ((X : ℝ) / (2 * Real.log (X : ℝ))) := by
      have heq2 : (ε / 2) * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
          ((ε / 2) * (X : ℝ)) / (2 * Real.log (X : ℝ)) := by ring
      rw [heq2, le_div_iff₀ (by linarith [hlogX] : (0 : ℝ) < 2 * Real.log (X : ℝ))]
      have hlog23 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by
        calc (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ 2 * 1 := by ring
          _ ≤ (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_left hlog1 (pow_nonneg hlogX.le 2)
          _ = (Real.log (X : ℝ)) ^ 3 := by ring
      have hsnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
      have hs2 : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) :=
        Real.sq_sqrt (by exact_mod_cast Nat.zero_le X)
      have hcoef : 4 * CE * (ε / (8 * CE)) = ε / 2 := by
        field_simp
        ring
      calc (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE *
              (2 * Real.log (X : ℝ))
          = 4 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) := by ring
        _ ≤ 4 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by
            have h1 : 4 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) ≤
                4 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hsnn
              exact mul_le_mul_of_nonneg_left hlog23 (by positivity)
            exact h1
        _ ≤ 4 * CE * ((ε / (8 * CE)) * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogcube (by positivity)) hsnn
        _ = (ε / 2) * (X : ℝ) := by
            have heq3 : 4 * CE * ((ε / (8 * CE)) * Real.sqrt (X : ℝ)) *
                  Real.sqrt (X : ℝ) =
                (4 * CE * (ε / (8 * CE))) * (Real.sqrt (X : ℝ)) ^ 2 := by ring
            rw [heq3, hcoef, hs2]
    exact le_trans hkey (mul_le_mul_of_nonneg_left hπX (by linarith [hε.le]))
  calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
      ≤ (2 * (C * (X : ℝ) / Real.log (X : ℝ))) * (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) +
          ∑ _ℓ ∈ S, CE := hsum1
    _ ≤ (ε / 2) * (Nat.primeCounting X : ℝ) +
          (ε / 2) * (Nat.primeCounting X : ℝ) := add_le_add hfirst hexc_final
    _ = ε * (Nat.primeCounting X : ℝ) := by ring

/-- **Conditional capstone at `k = 6` with the split-prime uniform
hypothesis:** `(A 6).Infinite` from `UniformSplitPrimeUpperHypFour 6`,
`AbcConjecture`, and `HTADFour 6` only.  Composition of the Phase 92
capstone `A_six_infinite_of_UBAvg_abc_HTAD` (ideal counting proved
in Phase 90) with
`UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour`. -/
theorem A_six_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (6 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_six_infinite_of_UBAvg_abc_HTAD
    (UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour
      (by norm_num) (by norm_num) (by norm_num) hU) habc hhtad

/-- **Conditional capstone at `k = 10` with the split-prime uniform
hypothesis:** `(A 10).Infinite` from `UniformSplitPrimeUpperHypFour 10`,
`AbcConjecture`, and `HTADFour 10` only.  Mirror of the `k = 6`
capstone via `A_ten_infinite_of_UBAvg_abc_HTAD`. -/
theorem A_ten_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (10 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  A_ten_infinite_of_UBAvg_abc_HTAD
    (UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour
      (by norm_num) (by norm_num) (by norm_num) hU) habc hhtad

end ProofGen.Erdos479
