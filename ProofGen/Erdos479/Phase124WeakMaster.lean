module

public import ProofGen.Erdos479.Phase100MasterReduction
public import ProofGen.Erdos479.Phase98SplitUniform
public import ProofGen.Erdos479.Phase22SignedEquid
public import ProofGen.Erdos479.Phase20AbcBridge
public import ProofGen.Erdos479.Phase23HTAD

/-!
# Erdős Problem 479: Phase 124 — Weak Master Reduction

This phase only weakens the hypotheses consumed by the Phase 100
master proof; it proves none of them.  All three weak hypotheses
remain OPEN and unproved:

- `UniformSplitPlusOneHypFour k` (Phase 98 bound with an
  integrality-safe `+ 1` slack on each side): still open.  The
  original `UniformSplitPrimeUpperHypFour k` (Phase 98) implies it
  (`uniformSplitPlusOne_of_uniformSplit`), and it still implies
  `UBAveragedHypFour k`
  (`UBAveragedHypFour_of_uniformSplitPlusOneHypFour`), because the
  two extra `+1`s per level are absorbed into the exception constant
  (now `CE = 6 + ω(k)` instead of `4 + ω(k)`), exactly as in Phase 98.
- `AbcPow10` (Phase 19, abc at `ε = 1/10`): still open.  Only this
  form is consumed downstream, via
  `omegaFour_pos_eventually_of_abcPow10` (Phase 19); the full
  `AbcConjecture` implies it (`abcConjecture_imp_abcPow10`, Phase 20).
- `SignedEquidHypFour k` (Phase 22:
  `∃ X₀, ∀ X ≥ X₀, (1/2) * mainFour k X ≤ nuSumFour k X`): still
  open.  Only this one-sided eventual lower bound is consumed
  downstream, not the two-sided `o(·)` of `HTADFour k`; `HTADFour k`
  implies it (`signedEquidHypFour_of_HTAD`, Phase 23).

Deliverables: the `+1` hypothesis and its implication from the
strong form; the averaged upper bound from the `+1` form (Phase 98
assembly adapted); main-term divergence from `AbcPow10` (Phase 20
assembly adapted); the generic sector-split helper consuming
`AbcPow10` + `SignedEquidHypFour` instead of `AbcConjecture` +
`HTADFour` (Phase 93 helper adapted); the weakened master theorem
`A_infinite_of_uniformSplitPlusOne_abcPow10_signed` (Phase 100 proof
adapted); the strong-hypotheses corollary
`A_infinite_of_strong_of_weak_master` recovering the Phase 100
conclusion from the original strong hypotheses; and weak-form
corollaries at `k = 6, 10`.

This phase only weakens the reduction.  No infinitude is claimed
unconditionally; Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Uniform split-prime upper-bound hypothesis, `+1` form**
(named, open; effective-Chebotarev-strength): exactly as
`UniformSplitPrimeUpperHypFour` (Phase 98), but each bound carries an
integrality-safe `+ 1` slack.  This weakened form is still open and
unproved; only the reduction is weakened in this phase. -/
def UniformSplitPlusOneHypFour (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) →
    ((splitPrimesLe (M4 ℓ k) X).card : ℝ) ≤
      C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) + 1 ∧
    ((splitPrimesLe (Mk ℓ k) X).card : ℝ) ≤
      C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) + 1

/-- The strong uniform split bound implies the `+1` form (same
constant `C` and threshold `X₀`; each bound only gains slack `+1`). -/
theorem uniformSplitPlusOne_of_uniformSplit {k : ℤ}
    (hU : UniformSplitPrimeUpperHypFour k) :
    UniformSplitPlusOneHypFour k := by
  obtain ⟨C, hC, X₀, hU⟩ := hU
  refine ⟨C, hC, X₀, fun X hX ℓ hℓprime hℓ3 hℓZ => ?_⟩
  obtain ⟨h4, hk'⟩ := hU X hX ℓ hℓprime hℓ3 hℓZ
  exact ⟨by linarith, by linarith⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Sufficiency reduction (`+1` form):** the `+1` uniform
split-prime upper bound `UniformSplitPlusOneHypFour` implies the
averaged upper-bound hypothesis `UBAveragedHypFour` (Phase 80).
Adaptation of the Phase 98 assembly
`UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour`: the exception
constant is now `CE = 6 + ω(k)` (was `4 + ω(k)`); each per-level
split bound gains `+1`, and the exceptional-card bound
`card_E4'_add_card_Ek'_le` (`≤ 4 + ω(k)`, Phase 97) leaves room for
the two extra `+1`s (`E`-card sum `+ 2 ≤ CE`).  Everything else —
the `y₀` choice, `sum_inv_sq_le`, `primeCounting_ge`, the log-cube
step, `hScard`, and the final exception estimate — is unchanged.
The hypothesis `UniformSplitPlusOneHypFour k` itself remains open
and unproved. -/
theorem UBAveragedHypFour_of_uniformSplitPlusOneHypFour {k : ℤ}
    (hk : k ≠ 0) (_hk1 : k ≠ 1) (_hkm1 : k ≠ -1)
    (hU : UniformSplitPlusOneHypFour k) :
    UBAveragedHypFour k := by
  classical
  obtain ⟨C, hC, X₀u, hU⟩ := hU
  intro ε hε
  set CE : ℝ := ((6 + k.natAbs.primeFactors.card : ℕ) : ℝ) with hCEdef
  have hCEpos : (0 : ℝ) < CE := by
    rw [hCEdef]
    exact_mod_cast (by omega : 0 < 6 + k.natAbs.primeFactors.card)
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
        (C * (X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) + 1 +
          ((E4' ℓ k).card : ℝ) := by
      have h1R : ((bad4SetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (M4 ℓ k) X).card : ℝ) + ((E4' ℓ k).card : ℝ) := by
        exact_mod_cast card_bad4SetFour'_le hℓprime hk X
      linarith [hsplit4, h1R]
    have e2 : ((badkSetFour k X ℓ).card : ℝ) ≤
        (C * (X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) + 1 +
          ((Ek' ℓ k).card : ℝ) := by
      have h1R : ((badkSetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (Mk ℓ k) X).card : ℝ) + ((Ek' ℓ k).card : ℝ) := by
        exact_mod_cast card_badkSetFour'_le hℓprime hk X
      linarith [hsplitk, h1R]
    have e3 : ((E4' ℓ k).card : ℝ) + ((Ek' ℓ k).card : ℝ) + 2 ≤ CE := by
      rw [hCEdef]
      have hnat := card_E4'_add_card_Ek'_le hℓprime hk
      have hR : (((E4' ℓ k).card + (Ek' ℓ k).card : ℕ) : ℝ) ≤
          ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hR ⊢
      linarith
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

/-- **Combined conditional chain (base 4, `AbcPow10` form).**
`AbcPow10` plus divergence of `Σ_{p∈P_k} 1/p` implies divergence of
the main term `mainFour k`.  Adaptation of the Phase 20 theorem
`tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`,
replacing the full abc conjecture by `AbcPow10` (Phase 19) via
`omegaFour_pos_eventually_of_abcPow10`.  `AbcPow10` itself remains
open and unproved. -/
theorem tendsto_mainFour_of_abcPow10_of_tendsto_sumInvPrimeFour {k : ℤ}
    (hk : k ≠ 0) (habc : AbcPow10)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop := by
  obtain ⟨P₀, hP₀⟩ := omegaFour_pos_eventually_of_abcPow10 hk habc
  exact tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient
    (B₀ := P₀) (fun p hp hpAdm => hP₀ p hp.le hpAdm)
    (tendsto_sumInvTotientFour_of_tendsto_sumInvPrimeFour hS)

/-- **Generic weak-signed-route assembly (Phase 93 helper, weakened).**
From `SectorSplitHypFour k`, `UBAveragedHypFour k`, the **open**
`AbcPow10` (Phase 19, `ε = 1/10` form), and the **open**
`SignedEquidHypFour k` (Phase 22: eventually
`(1/2) * mainFour k X ≤ nuSumFour k X`), together with `k ≠ 1`,
`k ≠ -1` (sector density, Phase 80), `k ≠ 0` and `Even k`
(`solutionSet_infinite_of_tendsto_nuSumFour`, Phase 21), conclude
`(A k).Infinite` via sector density (Phase 80), reciprocal
divergence (Phase 40), the `AbcPow10` main-term bridge
(`tendsto_mainFour_of_abcPow10_of_tendsto_sumInvPrimeFour` above),
the signed bridge (`tendsto_nuSumFour_of_tendsto_mainFour_of_signed`,
Phase 22), and `solutionSet_eq_A`.  All named hypotheses are open
where so labelled; this only weakens the Phase 93 helper. -/
theorem A_infinite_of_UBAvg_abcPow10_signed_of_sectorSplit {k : ℤ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
    (hsplit : SectorSplitHypFour k)
    (hUBAvg : UBAveragedHypFour k)
    (habc : AbcPow10)
    (hsigned : SignedEquidHypFour k) :
    (A k).Infinite := by
  have hden : SectorDensityHypFour k :=
    SectorDensityHypFour_of_SectorChebAvgHypFour hk1 hkm1 ⟨hsplit, hUBAvg⟩
  have htend : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hmain : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop :=
    tendsto_mainFour_of_abcPow10_of_tendsto_sumInvPrimeFour hk0 habc htend
  have hnu : Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop :=
    tendsto_nuSumFour_of_tendsto_mainFour_of_signed hmain hsigned
  have hsol : (solutionSet k).Infinite :=
    solutionSet_infinite_of_tendsto_nuSumFour hkeven hk0 hnu
  rw [← solutionSet_eq_A hk1]
  exact hsol

/-- **Weakened master reduction (general even `k`, Phase 124):**
`(A k).Infinite` from exactly the named weak hypotheses
`HrAll k`, `DeltaBasePosFour k`, `UniformSplitPlusOneHypFour k`
(`+1` form, Phase 124), `AbcPow10` (Phase 19 `ε = 1/10` form), and
`SignedEquidHypFour k` (Phase 22), together with the elementary side
conditions `k ≠ 0`, `k ≠ 1`, `k ≠ -1`, `Even k`.

All three weak hypotheses remain OPEN and unproved; this phase only
weakens the Phase 100 reduction.  Discharged proved inputs (not
hypotheses): ideal counting for all `KMN m n k` (Phase 90
`idealCountingHyp_KMN`), whence `∀`-PIT (Phase 80 bridge), the
degree formula used inside the Phase 74–75 sector-split derivation,
and the Phase 80 sector-density derivation.  Composition: Phase 75
`sectorSplitHypFour_of_deltaBasePosFour` ⟹ `SectorSplitHypFour k`;
`UBAveragedHypFour_of_uniformSplitPlusOneHypFour` (above) ⟹
`UBAveragedHypFour k`; Phase 124 generic helper
`A_infinite_of_UBAvg_abcPow10_signed_of_sectorSplit` ⟹
`(A k).Infinite`.  Conditional only; Erdős 479 remains open. -/
theorem A_infinite_of_uniformSplitPlusOne_abcPow10_signed {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hU : UniformSplitPlusOneHypFour k) (habc : AbcPow10)
    (hsigned : SignedEquidHypFour k) :
    (A k).Infinite := by
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hUBAvg : UBAveragedHypFour k :=
    UBAveragedHypFour_of_uniformSplitPlusOneHypFour hk0 hk1 hkm1 hU
  exact A_infinite_of_UBAvg_abcPow10_signed_of_sectorSplit hk1 hkm1 hk0 hkeven
    hsplit hUBAvg habc hsigned

/-- **Strong hypotheses recover the weak master (implication
assembly):** `(A k).Infinite` from the original strong named
hypotheses `UniformSplitPrimeUpperHypFour k` (Phase 98),
`AbcConjecture`, and `HTADFour k` (Phase 23), together with
`HrAll k`, `DeltaBasePosFour k`, and the elementary side conditions
`k ≠ 0`, `k ≠ 1`, `k ≠ -1`, `Even k`.  This is the Phase 100 master
conclusion, obtained by applying the weakened master
`A_infinite_of_uniformSplitPlusOne_abcPow10_signed` (above) with
`uniformSplitPlusOne_of_uniformSplit`, `abcConjecture_imp_abcPow10`
(Phase 20), and `signedEquidHypFour_of_HTAD` (Phase 23).  The strong
hypotheses themselves remain open and unproved. -/
theorem A_infinite_of_strong_of_weak_master {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hU : UniformSplitPrimeUpperHypFour k) (habc : AbcConjecture)
    (hhtad : HTADFour k) :
    (A k).Infinite :=
  A_infinite_of_uniformSplitPlusOne_abcPow10_signed hk0 hk1 hkm1 hkeven hHr hDelta
    (uniformSplitPlusOne_of_uniformSplit hU) (abcConjecture_imp_abcPow10 habc)
    (signedEquidHypFour_of_HTAD hhtad)

/-- **Weak-form corollary at `k = 6`:** `(A 6).Infinite` from the weak
hypotheses `UniformSplitPlusOneHypFour 6`, `AbcPow10`, and
`SignedEquidHypFour 6`, all three OPEN and unproved, with the finite
checks discharged by `HrAll_of_HrOne hrOne_six` (Phases 75/76) and
`deltaBasePosFour_six` (Phase 76).  Direct application of the
weakened master theorem.  Conditional only. -/
theorem A_six_infinite_of_uniformSplitPlusOne_abcPow10_signed
    (hU : UniformSplitPlusOneHypFour (6 : ℤ))
    (habc : AbcPow10)
    (hsigned : SignedEquidHypFour (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_uniformSplitPlusOne_abcPow10_signed (by norm_num) (by norm_num)
    (by norm_num) ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six)
    deltaBasePosFour_six hU habc hsigned

/-- **Weak-form corollary at `k = 10`:** `(A 10).Infinite` from the
weak hypotheses `UniformSplitPlusOneHypFour 10`, `AbcPow10`, and
`SignedEquidHypFour 10`, all three OPEN and unproved, with the finite
checks discharged by `HrAll_of_HrOne hrOne_ten` (Phases 75/76) and
`deltaBasePosFour_ten` (Phase 76).  Direct application of the
weakened master theorem.  Conditional only. -/
theorem A_ten_infinite_of_uniformSplitPlusOne_abcPow10_signed
    (hU : UniformSplitPlusOneHypFour (10 : ℤ))
    (habc : AbcPow10)
    (hsigned : SignedEquidHypFour (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_uniformSplitPlusOne_abcPow10_signed (by norm_num) (by norm_num)
    (by norm_num) ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten)
    deltaBasePosFour_ten hU habc hsigned

end ProofGen.Erdos479
