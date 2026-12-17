module

public import ProofGen.Erdos479.Phase124WeakMaster
public import ProofGen.Erdos479.Phase129TailCount
public import ProofGen.Erdos479.Phase98SplitUniform

/-!
# Erdős Problem 479: Phase 134 — Averaged Chebotarev Hypothesis

This phase names a clean averaged-Chebotarev (Hooley-form) hypothesis
and proves its implication to the averaged upper-bound hypothesis
`UBAveragedHypFour` (Phase 80), replacing `UniformSplitPlusOneHypFour`
upstream in the Phase 124 weak master.

Deliverables:

- `AveragedChebotarevHypFour k` (named, OPEN): with main term
  `main_ℓ(X) = X / (ℓ² · log X)` at each prime level
  `3 ≤ ℓ ≤ √X · log X`, the summed absolute errors of the split-prime
  counts of `M4 ℓ k` and `Mk ℓ k` against `main_ℓ(X)` are
  `O(X / (log X)²)`.  This is a GRH-strength averaged input (a
  Hooley-type averaged Chebotarev error bound, uniform over the
  levels in the range); it is **not proved** here or elsewhere in
  this development, and no infinitude is claimed from it
  unconditionally.
- `UBAveragedHypFour_of_averagedChebotarev`: the averaged hypothesis
  implies `UBAveragedHypFour`.  Adaptation of the Phase 98 assembly:
  per level, `badFour k X ℓ ≤ splitM4 + splitMk + CE` (Phase 97
  bridges, `CE = 4 + ω(k)`); each split count is at most
  `main_ℓ + |split − main_ℓ|`; the main terms sum to `≤ (ε/4)·π(X)`
  for the cutoff `y₀` large (`Σ_{ℓ>y₀} 1/ℓ² ≤ 1/y₀`, Phase 41
  `sum_inv_sq_le`, and `π(X) ≥ X/(2 log X)`); the summed errors are
  `≤ C·X/(log X)² ≤ (ε/4)·π(X)` eventually (`log X → ∞`); the
  exception term is `≤ (ε/2)·π(X)` eventually (Phase 98 log-cube
  argument).  The sum in `UBAveragedHypFour` runs only over
  `y₀ < ℓ ≤ √X · log X`, so the Phase 129 tail discharge for levels
  `ℓ > √X · log X` is not needed inside this implication and is not
  claimed here.
- `A_infinite_of_averagedChebotarev_abcPow10_signed`: the Phase 124
  weak master with `AveragedChebotarevHypFour` in place of
  `UniformSplitPlusOneHypFour`.
- Weak-form corollaries at `k = 6, 10`.

All named hypotheses (`AveragedChebotarevHypFour`, `AbcPow10`,
`SignedEquidHypFour`, `HrAll`, `DeltaBasePosFour` where assumed)
remain open.  Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Averaged Chebotarev hypothesis (Hooley form)** (named, open;
GRH-strength averaged input, **not proved**): there is a constant
`C > 0` such that eventually the summed absolute deviations of the
split-prime counts of `M4 ℓ k` and `Mk ℓ k` from the main term
`X / (ℓ² · log X)`, summed over all prime levels
`3 ≤ ℓ ≤ √X · log X` (the same filtered-`Icc` shape as
`UBAveragedHypFour`, but with the fixed lower cutoff `3`, so the
hypothesis is independent of any `y₀`), are at most
`C · X / (log X)²`.  This is the averaged Chebotarev error bound
that the Phase 98/124 per-level uniform bounds were used to supply;
here it is assumed directly in summed form. -/
def AveragedChebotarevHypFour (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (Finset.Icc 3 X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)),
      (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
       |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|)) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- `log X` is eventually at least any prescribed bound `B`
(`Real.tendsto_log_atTop` composed with the cast `ℕ → ℝ`). -/
theorem exists_forall_log_ge (B : ℝ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, B ≤ Real.log (X : ℝ) := by
  have hlogtop : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hlogtop.eventually_ge_atTop B)
  exact ⟨X₀, hX₀⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Averaged Chebotarev ⟹ averaged UB:** `AveragedChebotarevHypFour`
implies `UBAveragedHypFour` (Phase 80).  Adaptation of the Phase 98
assembly `UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour`: per
level `ℓ`, the Phase 97 bridges give
`badFour k X ℓ ≤ (#split_{M4} + |E4'|) + (#split_{Mk} + |Ek'|)` with
`|E4'| + |Ek'| ≤ CE = 4 + ω(k)` (`card_E4'_add_card_Ek'_le`), and each
split count is at most `main_ℓ + |split − main_ℓ|`.  Summing over
`S = {y₀ < ℓ ≤ √X·log X : ℓ prime}`: the main terms contribute
`≤ (ε/4)·π(X)` for `y₀` large (via `sum_inv_sq_le` and
`π(X) ≥ X/(2 log X)`), the summed errors contribute
`≤ C·X/(log X)² ≤ (ε/4)·π(X)` eventually (the error sum over `S` is
bounded by the error sum over all levels `≥ 3` in range, i.e. the
hypothesis, and `C/log X ≤ ε/8` eventually since `log X → ∞`), and
the exceptional constant contributes `≤ (ε/2)·π(X)` eventually
(Phase 98 `hScard` + log-cube argument, verbatim).  The hypothesis
`AveragedChebotarevHypFour k` itself remains open and unproved
(GRH-strength averaged input).  The `UBAveragedHypFour` sum stops at
`ℓ ≤ √X · log X`, so no tail term occurs here; the Phase 129 tail
results are not used in this implication. -/
theorem UBAveragedHypFour_of_averagedChebotarev {k : ℤ}
    (hk : k ≠ 0) (_hk1 : k ≠ 1) (_hkm1 : k ≠ -1)
    (hH : AveragedChebotarevHypFour k) :
    UBAveragedHypFour k := by
  classical
  obtain ⟨C, hC, X₀u, hH⟩ := hH
  intro ε hε
  set CE : ℝ := ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) with hCEdef
  have hCEpos : (0 : ℝ) < CE := by
    rw [hCEdef]
    exact_mod_cast (by omega : 0 < 4 + k.natAbs.primeFactors.card)
  set y₀ : ℕ := max 3 (⌈16 / ε⌉₊ + 1) with hy₀def
  have hy₀3 : 3 ≤ y₀ := le_max_left _ _
  have hy₀1 : 1 ≤ y₀ := by omega
  have hy₀pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have hInvy₀ : (1 : ℝ) / (y₀ : ℝ) ≤ ε / 16 := by
    have hgt : (16 : ℝ) / ε < (y₀ : ℝ) := by
      have h1 : (16 : ℝ) / ε ≤ (⌈16 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈16 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) := by
        rw [hy₀def]
        exact_mod_cast le_max_right _ _
      have h3 : (16 : ℝ) / ε < ((⌈16 / ε⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1]
      linarith [h2, h3]
    have h4 : (16 : ℝ) < (y₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    have hlt : (1 : ℝ) / (y₀ : ℝ) < ε / 16 := by
      rw [div_lt_iff₀ hy₀pos]
      nlinarith [h4]
    exact hlt.le
  obtain ⟨X₁, hX₁⟩ := exists_forall_primeCounting_ge
  obtain ⟨X₂, hX₂⟩ := eventually_log_cube_le
    (show (0 : ℝ) < ε / (8 * CE) from div_pos hε (mul_pos (by norm_num) hCEpos))
  obtain ⟨X₃, hX₃⟩ := exists_forall_log_ge (8 * C / ε)
  refine ⟨y₀, max X₀u (max X₁ (max X₂ X₃)), hy₀1, fun X hX => ?_⟩
  have hXu : X₀u ≤ X := le_trans (le_max_left _ _) hX
  have hX1' : X₁ ≤ X := le_trans (le_max_left X₁ _)
    (le_trans (le_max_right X₀u _) hX)
  have hX2' : X₂ ≤ X := le_trans (le_max_left X₂ X₃)
    (le_trans (le_max_right X₁ _)
      (le_trans (le_max_right X₀u _) hX))
  have hX3' : X₃ ≤ X := le_trans (le_max_right X₂ X₃)
    (le_trans (le_max_right X₁ _)
      (le_trans (le_max_right X₀u _) hX))
  obtain ⟨hX16, hπX⟩ := hX₁ X hX1'
  obtain ⟨hlog1, hlogcube⟩ := hX₂ X hX2'
  have hlogB : 8 * C / ε ≤ Real.log (X : ℝ) := hX₃ X hX3'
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
  have hXlognn : (0 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (by exact_mod_cast Nat.zero_le X) hlogX.le
  have hsubset : S ⊆ (Finset.Icc 3 X).filter (fun ℓ : ℕ => ℓ.Prime ∧
      (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    intro ℓ hℓ
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓ
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hℓX⟩, hℓprime, hℓZ⟩
  have hper : ∀ ℓ ∈ S, (badFour k X ℓ : ℝ) ≤
      (2 * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) +
        (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
         |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|) + CE := by
    intro ℓ hℓS
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓS
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓS
    have heqmain : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
        ((X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) := by
      have hℓ2 : ((ℓ : ℝ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (by exact_mod_cast hℓprime.pos.ne')
      field_simp [hℓ2, hlogX.ne']
    have hsplit4le : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) ≤
        (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) +
          |((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| := by
      have h := le_abs_self (((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
        (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)))
      linarith
    have hsplitkle : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) ≤
        (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) +
          |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| := by
      have h := le_abs_self (((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
        (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)))
      linarith
    have e1 : ((bad4SetFour k X ℓ).card : ℝ) ≤
        (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) +
          |((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
          ((E4' ℓ k).card : ℝ) := by
      have h1R : ((bad4SetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (M4 ℓ k) X).card : ℝ) + ((E4' ℓ k).card : ℝ) := by
        exact_mod_cast card_bad4SetFour'_le hℓprime hk X
      linarith [hsplit4le, h1R]
    have e2 : ((badkSetFour k X ℓ).card : ℝ) ≤
        (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) +
          |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
          ((Ek' ℓ k).card : ℝ) := by
      have h1R : ((badkSetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (Mk ℓ k) X).card : ℝ) + ((Ek' ℓ k).card : ℝ) := by
        exact_mod_cast card_badkSetFour'_le hℓprime hk X
      linarith [hsplitkle, h1R]
    have e3 : ((E4' ℓ k).card : ℝ) + ((Ek' ℓ k).card : ℝ) ≤ CE := by
      rw [hCEdef]
      exact_mod_cast card_E4'_add_card_Ek'_le hℓprime hk
    rw [badFour]
    push_cast
    have h2A : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) +
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
        (2 * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) := by
      rw [heqmain]
      ring
    linarith [e1, e2, e3, h2A]
  have hsum1 : (∑ ℓ ∈ S, (badFour k X ℓ : ℝ)) ≤
      (∑ ℓ ∈ S, (2 * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
        (∑ ℓ ∈ S,
          (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
              (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
           |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
              (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|)) +
        ∑ _ℓ ∈ S, CE := by
    calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
        ≤ ∑ ℓ ∈ S, ((2 * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) +
            (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
             |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|) + CE) :=
          Finset.sum_le_sum hper
      _ = (∑ ℓ ∈ S, (2 * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
            (∑ ℓ ∈ S,
              (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                  (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
               |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                  (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|)) +
            ∑ _ℓ ∈ S, CE := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hinv : (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤ 1 / (y₀ : ℝ) := by
    rw [hSdef]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ℓ _ _ => by positivity)) ?_
    exact sum_inv_sq_le hy₀1
  have hfirst : (∑ ℓ ∈ S, (2 * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) ≤
      (ε / 4) * (Nat.primeCounting X : ℝ) := by
    have hcoefnn : (0 : ℝ) ≤ 2 * ((X : ℝ) / Real.log (X : ℝ)) :=
      mul_nonneg (by norm_num) hXlognn
    calc (∑ ℓ ∈ S, (2 * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2))
        = (2 * ((X : ℝ) / Real.log (X : ℝ))) * (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ (2 * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (y₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv hcoefnn
      _ = 2 * (1 / (y₀ : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ 2 * (1 / (y₀ : ℝ)) * (2 * (Nat.primeCounting X : ℝ)) :=
          mul_le_mul_of_nonneg_left hXlog_le
            (mul_nonneg (by norm_num) (by positivity))
      _ = 4 * (1 / (y₀ : ℝ)) * (Nat.primeCounting X : ℝ) := by ring
      _ ≤ 4 * (ε / 16) * (Nat.primeCounting X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInvy₀ (by norm_num)) hπnn
      _ = (ε / 4) * (Nat.primeCounting X : ℝ) := by ring
  have herr_bound : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
      (ε / 4) * (Nat.primeCounting X : ℝ) := by
    have hCdiv : C / Real.log (X : ℝ) ≤ ε / 8 := by
      rw [div_le_iff₀ hlogX]
      have hmul := mul_le_mul_of_nonneg_left hlogB
        (show (0 : ℝ) ≤ ε / 8 by linarith [hε.le])
      have heq : (ε / 8) * (8 * C / ε) = C := by
        field_simp
      rw [heq] at hmul
      exact hmul
    have heqL : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        (C / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hlogX.ne']
    have heqR : (ε / 4) * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
        (ε / 8) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hlogX.ne']
      ring
    calc C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        = (C / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := heqL
      _ ≤ (ε / 8) * ((X : ℝ) / Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hCdiv hXlognn
      _ = (ε / 4) * ((X : ℝ) / (2 * Real.log (X : ℝ))) := heqR.symm
      _ ≤ (ε / 4) * (Nat.primeCounting X : ℝ) :=
          mul_le_mul_of_nonneg_left hπX (by linarith [hε.le])
  have herr_final :
      (∑ ℓ ∈ S,
        (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
         |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|)) ≤
        (ε / 4) * (Nat.primeCounting X : ℝ) := by
    refine le_trans ?_ herr_bound
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun ℓ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) ?_
    exact hH X hXu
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
      ≤ (∑ ℓ ∈ S, (2 * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
          (∑ ℓ ∈ S,
            (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
             |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|)) +
          ∑ _ℓ ∈ S, CE := hsum1
    _ ≤ (ε / 4) * (Nat.primeCounting X : ℝ) +
          (ε / 4) * (Nat.primeCounting X : ℝ) +
          (ε / 2) * (Nat.primeCounting X : ℝ) :=
        add_le_add (add_le_add hfirst herr_final) hexc_final
    _ = ε * (Nat.primeCounting X : ℝ) := by ring

/-- **Master variant (averaged Chebotarev form):** `(A k).Infinite`
from exactly the named hypotheses `HrAll k`, `DeltaBasePosFour k`,
`AveragedChebotarevHypFour k` (Phase 134, open GRH-strength averaged
input), `AbcPow10` (Phase 19 `ε = 1/10` form, open), and
`SignedEquidHypFour k` (Phase 22, open), together with the elementary
side conditions `k ≠ 0`, `k ≠ 1`, `k ≠ -1`, `Even k`.  Copy of the
Phase 124 master proof with the `UniformSplitPlusOneHypFour` step
replaced by `UBAveragedHypFour_of_averagedChebotarev`.  Conditional
only; Erdős 479 remains open. -/
theorem A_infinite_of_averagedChebotarev_abcPow10_signed {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hH : AveragedChebotarevHypFour k) (habc : AbcPow10)
    (hsigned : SignedEquidHypFour k) :
    (A k).Infinite := by
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hUBAvg : UBAveragedHypFour k :=
    UBAveragedHypFour_of_averagedChebotarev hk0 hk1 hkm1 hH
  exact A_infinite_of_UBAvg_abcPow10_signed_of_sectorSplit hk1 hkm1 hk0 hkeven
    hsplit hUBAvg habc hsigned

/-- **Averaged-Chebotarev corollary at `k = 6`:** `(A 6).Infinite`
from the named hypotheses `AveragedChebotarevHypFour 6` (open,
GRH-strength averaged input), `AbcPow10`, and `SignedEquidHypFour 6`,
all open and unproved, with the finite checks discharged by
`HrAll_of_HrOne hrOne_six` (Phases 75/76) and
`deltaBasePosFour_six` (Phase 76).  Direct application of the
averaged-Chebotarev master theorem.  Conditional only. -/
theorem A_six_infinite_of_averagedChebotarev_abcPow10_signed
    (hH : AveragedChebotarevHypFour (6 : ℤ))
    (habc : AbcPow10)
    (hsigned : SignedEquidHypFour (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_averagedChebotarev_abcPow10_signed (by norm_num) (by norm_num)
    (by norm_num) ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six)
    deltaBasePosFour_six hH habc hsigned

/-- **Averaged-Chebotarev corollary at `k = 10`:** `(A 10).Infinite`
from the named hypotheses `AveragedChebotarevHypFour 10` (open,
GRH-strength averaged input), `AbcPow10`, and `SignedEquidHypFour 10`,
all open and unproved, with the finite checks discharged by
`HrAll_of_HrOne hrOne_ten` (Phases 75/76) and
`deltaBasePosFour_ten` (Phase 76).  Direct application of the
averaged-Chebotarev master theorem.  Conditional only. -/
theorem A_ten_infinite_of_averagedChebotarev_abcPow10_signed
    (hH : AveragedChebotarevHypFour (10 : ℤ))
    (habc : AbcPow10)
    (hsigned : SignedEquidHypFour (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_averagedChebotarev_abcPow10_signed (by norm_num) (by norm_num)
    (by norm_num) ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten)
    deltaBasePosFour_ten hH habc hsigned

end ProofGen.Erdos479

