module

public import ProofGen.Erdos479.Phase20AbcBridge

/-!
# Erdős Problem 479: Phase 21 — Error Clause Barrier and Complete Conditional Chain

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

1. **Per-prime barrier.** `errFour_le_totient_mul_mainTermFour`: per prime,
   `err ≤ (φ(d_p) − 1) · main` is the best bound from `|T_χ| ≤ ω` alone, and it
   is essentially sharp (ω = 1 concentrated in one class gives ratio φ−1).
   Hence the `err ≤ main/2` clause of `HDPrimeHalf` is genuinely *averaged*
   over `p ≤ X`; no per-prime argument can supply it.

2. **Complete conditional chains.** For even `k ≠ 0`: abc
   (`AbcConjecture`) + divergence of `Σ_{p∈P_k} 1/p` + `err = o(main)`
   ⟹ `(solutionSet k).Infinite`. Base-2 analogue with the eventual
   `ω₂ ≥ 1` input kept explicit (abc cannot supply it there, Phase 20).

All three analytic inputs (abc, reciprocal-prime divergence, error
little-o/equidistribution) remain **open hypotheses**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open UniqueFactorizationMonoid

/-- **Per-prime error barrier (base 4).** `errFour k p ≤ (φ(d_p) − 1) · mainTermFour k p`:
the trivial character bound `|T_χ| ≤ ω(p)` summed over the `φ(d_p) − 1`
nontrivial characters. The ratio `φ − 1` is attained at ω = 1 concentrated
in a single residue class, so no per-prime half bound exists. -/
theorem errFour_le_totient_mul_mainTermFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    errFour k p ≤ ((Nat.totient (ordFour p) : ℝ) - 1) * mainTermFour k p := by
  classical
  have hordpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have : NeZero (ordFour p) := ⟨hordpos.ne'⟩
  have hφpos_nat : 0 < Nat.totient (ordFour p) :=
    Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hp)
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by exact_mod_cast hφpos_nat
  have hcard : Fintype.card (DirichletCharacter ℂ (ordFour p)) =
      Nat.totient (ordFour p) := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _
  have hT_le : ∀ χ : DirichletCharacter ℂ (ordFour p),
      ‖charSumFour k p χ‖ ≤ (omegaFour k p : ℝ) := by
    intro χ
    unfold charSumFour omegaFour
    calc ‖∑ q ∈ bigPrimeDivsFour k p, χ (q : ZMod (ordFour p))‖
        ≤ ∑ q ∈ bigPrimeDivsFour k p, ‖χ (q : ZMod (ordFour p))‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ bigPrimeDivsFour k p, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro q _
          exact DirichletCharacter.norm_le_one χ _
      _ = ((bigPrimeDivsFour k p).card : ℝ) := by simp
  have hsum_le : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        ‖charSumFour k p χ‖) ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) * (omegaFour k p : ℝ) := by
    calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          ‖charSumFour k p χ‖)
        ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (omegaFour k p : ℝ) := Finset.sum_le_sum (fun χ _ => hT_le χ)
      _ = ((Nat.totient (ordFour p) : ℝ) - 1) * (omegaFour k p : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hcard]
          simp [Nat.cast_sub hφpos_nat]
  unfold errFour mainTermFour
  have h1 : (Nat.totient (ordFour p) : ℝ)⁻¹ *
        (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          ‖charSumFour k p χ‖) ≤
      (Nat.totient (ordFour p) : ℝ)⁻¹ *
        (((Nat.totient (ordFour p) : ℝ) - 1) * (omegaFour k p : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  refine le_trans h1 ?_
  have heq : (Nat.totient (ordFour p) : ℝ)⁻¹ *
        (((Nat.totient (ordFour p) : ℝ) - 1) * (omegaFour k p : ℝ)) =
      ((Nat.totient (ordFour p) : ℝ) - 1) *
        ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) := by
    rw [div_eq_mul_inv]; ring
  exact le_of_eq heq

/-- **Complete conditional chain (base 4, even k).** abc + divergence of
`Σ_{p∈P_k} 1/p` + error little-o (`errSumFour = o(mainFour)`) ⟹
`(solutionSet k).Infinite`. All three inputs are open hypotheses. -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour k) (mainFour k)) :
    (solutionSet k).Infinite := by
  have hmain : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop :=
    tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour hk habc hS
  have herrhalf := eventually_errSumFour_le_half_of_isLittleO herr
  exact hdPrimeHalf_solutionSet_infinite hk_even hk ⟨hmain, herrhalf⟩

/-- **Complete conditional chain (base 2).** Eventual `ω₂ ≥ 1` (not supplied
by abc at base 2, Phase 20) + divergence of `Σ_{p∈P_k} 1/p` + error little-o
⟹ `(solutionSet k).Infinite` for `k ≠ 1`. All inputs open. -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_isLittleO_errTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumTwo k) (mainTwo k)) :
    (solutionSet k).Infinite := by
  have hmain : Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop :=
    tendsto_mainTwo_of_eventually_omegaTwo_pos_of_tendsto_sumInvTotient hω
      (tendsto_sumInvTotientTwo_of_tendsto_sumInvPrimeTwo hS)
  have herrhalf := eventually_errSumTwo_le_half_of_isLittleO herr
  exact hdPrimeHalfTwo_solutionSet_infinite hk1 ⟨hmain, herrhalf⟩

/-- **Signed unbounded hits (base 4).** If the hit sum `νSumFour` diverges,
hits are unbounded — with no error-term hypothesis at all. This bypasses the
`err ≤ main/2` clause, which is heuristically false as stated (Phase 21
S1/S3: Parseval gives `err_p ≥ √(main_p − main_p²)`). -/
theorem nuSumFour_tendsto_unbounded {k : ℤ}
    (h : Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuFour k p := by
  intro B
  by_contra hcon
  push Not at hcon
  have hzero : ∀ p > B, p ∈ admissibleFourPrimes k → nuFour k p = 0 := by
    intro p hpB hpAdm
    have hle : nuFour k p ≤ 0 := hcon p hpB hpAdm
    omega
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (h.eventually_gt_atTop (nuSumFour k B))
  have hconst := nuSumFour_eq_of_forall_zero_gt hzero (max X B) (le_max_right X B)
  have hgt := hX (max X B) (le_max_left X B)
  rw [hconst] at hgt
  exact lt_irrefl _ hgt

/-- **Signed supply bridge (base 4).** Divergence of the hit sum alone implies
the master reciprocal supply. -/
theorem reciprocalFourPrimeSupply_of_tendsto_nuSumFour {k : ℤ}
    (h : Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop) :
    ReciprocalFourPrimeSupply k := by
  intro B
  obtain ⟨p, hBp, hpAdm, hnu⟩ := nuSumFour_tendsto_unbounded h B
  obtain ⟨q, hqprime, hpq, hqdvd, hqmod⟩ := exists_prime_of_zero_lt_nuFour hpAdm hnu
  obtain ⟨ha_lt, ha_eq⟩ := discLogFour_spec hpAdm
  obtain ⟨hp, hp2, -, -⟩ := hpAdm
  exact ⟨p, q, discLogFour k p, hBp, hpq, hp, hqprime, hp2, ha_lt, ha_eq, hqdvd, hqmod⟩

/-- **Signed complete chain (base 4, even k).** Divergence of the hit sum
`νSumFour` alone implies `(solutionSet k).Infinite` — no abc, no
error clause. The remaining open input is exactly equidistribution in
signed form (`νSum → ∞`, heuristically ~ main). -/
theorem solutionSet_infinite_of_tendsto_nuSumFour {k : ℤ} (hk_even : Even k) (hk0 : k ≠ 0)
    (h : Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop) :
    (solutionSet k).Infinite :=
  reciprocalFourPrimeSupply_implies_infinite hk_even hk0
    (reciprocalFourPrimeSupply_of_tendsto_nuSumFour h)

/-- **Parseval lower bound for the error term (base 4).** When `ω(p) ≤ φ(d_p)`,
`errFour k p ≥ √(main − main²)`. Proof: Parseval
`Σ_χ ‖T_χ‖² = φ · #{(q,q') : q ≡ q' (mod d_p)} ≥ φ·ω` (diagonal pairs),
subtract the trivial character contribution `ω²`, and use
`(Σ_{χ≠1}‖T_χ‖)² ≥ Σ_{χ≠1}‖T_χ‖²`.
Consequence: `err ≤ main/2` forces `main_p` bounded below (indeed
`ω ≥ (4/5)φ` per prime in the worst case), while typically
`main_p = ω/φ ≪ 1` and `err ≥ √main ≫ main/2` — the literal
`HDPrimeHalf` error clause is heuristically false (Phase 21 S1/S3). -/
theorem sqrt_mainTermFour_sub_sq_le_errFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k)
    (_hωφ : omegaFour k p ≤ Nat.totient (ordFour p)) :
    Real.sqrt (mainTermFour k p * (1 - mainTermFour k p)) ≤ errFour k p := by
  classical
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have : NeZero (ordFour p) := ⟨hdpos.ne'⟩
  have hφpos_nat : 0 < Nat.totient (ordFour p) := Nat.totient_pos.mpr hdpos
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by exact_mod_cast hφpos_nat
  have hφneC : (Nat.totient (ordFour p) : ℂ) ≠ 0 := by exact_mod_cast hφpos_nat.ne'
  -- conj of a character value at a unit is the character of the inverse
  have hconj : ∀ (χ : DirichletCharacter ℂ (ordFour p)) (a : ZMod (ordFour p)),
      IsUnit a → (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
    intro χ a ha
    have ha' := ha
    obtain ⟨u, hu⟩ := ha
    have hnorm1 : ‖χ a‖ = 1 := by
      have h := DirichletCharacter.unit_norm_eq_one (χ := χ) u
      rw [← hu]; exact h
    have hmul1 : χ a * (starRingEnd ℂ) (χ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
      simp
    have hinv1 : χ a⁻¹ * χ a = 1 := by
      rw [← map_mul, ZMod.inv_mul_of_unit a ha', map_one]
    have h1 : (starRingEnd ℂ) (χ a) = (χ a)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul1)
    have h2 : χ a⁻¹ = (χ a)⁻¹ := eq_inv_of_mul_eq_one_left hinv1
    rw [h1, ← h2]
  -- pair orthogonality
  have hpair : ∀ q ∈ bigPrimeDivsFour k p, ∀ q' ∈ bigPrimeDivsFour k p,
      (∑ χ : DirichletCharacter ℂ (ordFour p),
        χ (q : ZMod (ordFour p)) * χ ((q' : ZMod (ordFour p))⁻¹)) =
      if (q : ZMod (ordFour p)) = (q' : ZMod (ordFour p))
      then (Nat.totient (ordFour p) : ℂ) else 0 := by
    intro q hq q' hq'
    have hu' := isUnit_cast_of_mem_bigPrimeDivsFour hq'
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu' (q : ZMod (ordFour p))
    calc (∑ χ : DirichletCharacter ℂ (ordFour p),
          χ (q : ZMod (ordFour p)) * χ ((q' : ZMod (ordFour p))⁻¹))
        = ∑ χ : DirichletCharacter ℂ (ordFour p),
          χ ((q' : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p)) :=
        Finset.sum_congr rfl (fun χ _ => mul_comm _ _)
      _ = if (q' : ZMod (ordFour p)) = (q : ZMod (ordFour p))
          then (Nat.totient (ordFour p) : ℂ) else 0 := h
      _ = if (q : ZMod (ordFour p)) = (q' : ZMod (ordFour p))
          then (Nat.totient (ordFour p) : ℂ) else 0 := by
          by_cases heq : (q : ZMod (ordFour p)) = (q' : ZMod (ordFour p)) <;>
            simp [heq, eq_comm]
  -- Parseval over ℂ
  set big := bigPrimeDivsFour k p with hbigdef
  have hParsevalC : ((∑ χ : DirichletCharacter ℂ (ordFour p),
        ‖charSumFour k p χ‖ ^ 2 : ℝ) : ℂ) =
      (Nat.totient (ordFour p) : ℂ) *
        ((((big ×ˢ big).filter (fun qq =>
          (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card : ℂ) := by
    have hterm : ∀ χ : DirichletCharacter ℂ (ordFour p),
        ((‖charSumFour k p χ‖ ^ 2 : ℝ) : ℂ) =
        ∑ q ∈ big, ∑ q' ∈ big,
          χ (q : ZMod (ordFour p)) * χ ((q' : ZMod (ordFour p))⁻¹) := by
      intro χ
      have hns : ((‖charSumFour k p χ‖ ^ 2 : ℝ) : ℂ) =
          charSumFour k p χ * (starRingEnd ℂ) (charSumFour k p χ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hns]
      unfold charSumFour
      rw [map_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q' hq'
      rw [hconj χ _ (isUnit_cast_of_mem_bigPrimeDivsFour hq')]
    calc ((∑ χ : DirichletCharacter ℂ (ordFour p), ‖charSumFour k p χ‖ ^ 2 : ℝ) : ℂ)
        = ∑ χ : DirichletCharacter ℂ (ordFour p),
            ∑ q ∈ big, ∑ q' ∈ big,
              χ (q : ZMod (ordFour p)) * χ ((q' : ZMod (ordFour p))⁻¹) := by
          push_cast
          apply Finset.sum_congr rfl
          intro χ _
          rw [← Complex.ofReal_pow]
          exact hterm χ
      _ = ∑ q ∈ big, ∑ q' ∈ big,
            ∑ χ : DirichletCharacter ℂ (ordFour p),
              χ (q : ZMod (ordFour p)) * χ ((q' : ZMod (ordFour p))⁻¹) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          exact Finset.sum_comm
      _ = ∑ q ∈ big, ∑ q' ∈ big,
            if (q : ZMod (ordFour p)) = (q' : ZMod (ordFour p))
            then (Nat.totient (ordFour p) : ℂ) else 0 :=
          Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun q' hq' => hpair q hq q' hq'))
      _ = (Nat.totient (ordFour p) : ℂ) *
            ((((big ×ˢ big).filter (fun qq =>
              (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card : ℂ) := by
          rw [← Finset.sum_product']
          rw [← Finset.sum_filter]
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- diagonal pairs
  have hdiag : omegaFour k p ≤
      (((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter (fun qq =>
        (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card := by
    unfold omegaFour
    apply Finset.card_le_card_of_injOn (fun q => (q, q))
    · intro q hq
      rw [Finset.mem_coe] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hq⟩, rfl⟩
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
  -- real Parseval lower bound minus trivial character
  have hS2 : (Nat.totient (ordFour p) : ℝ) * (omegaFour k p : ℝ) -
        (omegaFour k p : ℝ) ^ 2 ≤
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        ‖charSumFour k p χ‖ ^ 2 := by
    have hmain_eq : (∑ χ : DirichletCharacter ℂ (ordFour p),
          ‖charSumFour k p χ‖ ^ 2) =
        (Nat.totient (ordFour p) : ℝ) *
          (((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter (fun qq =>
            (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card := by
      have h := hParsevalC
      simp only [big] at h
      have hcast : (((∑ χ : DirichletCharacter ℂ (ordFour p),
            ‖charSumFour k p χ‖ ^ 2) : ℝ) : ℂ) =
          (((Nat.totient (ordFour p) : ℝ) *
            (((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter (fun qq =>
              (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card : ℝ) : ℂ) := by
        push_cast at h
        push_cast
        exact h
      exact_mod_cast hcast
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ (ordFour p) => ‖charSumFour k p χ‖ ^ 2)
      (Finset.mem_univ (1 : DirichletCharacter ℂ (ordFour p)))
    have hone : ‖charSumFour k p (1 : DirichletCharacter ℂ (ordFour p))‖ ^ 2 =
        (omegaFour k p : ℝ) ^ 2 := by
      rw [charSumFour_one]
      simp
    have herase : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          ‖charSumFour k p χ‖ ^ 2) =
        (∑ χ : DirichletCharacter ℂ (ordFour p), ‖charSumFour k p χ‖ ^ 2) -
          (omegaFour k p : ℝ) ^ 2 := by
      rw [← hsplit, hone]; ring
    rw [herase, hmain_eq]
    have hdiagR : (omegaFour k p : ℝ) ≤
        ((((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter (fun qq =>
          (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card : ℝ) := by
      exact_mod_cast hdiag
    have hmul : (Nat.totient (ordFour p) : ℝ) * (omegaFour k p : ℝ) -
          (omegaFour k p : ℝ) ^ 2 ≤
        (Nat.totient (ordFour p) : ℝ) *
          ((((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter (fun qq =>
            (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card : ℝ) -
          (omegaFour k p : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hdiagR (le_of_lt hφposR)
      linarith
    exact hmul
  -- conclude via sqrt
  rw [Real.sqrt_le_left errFour_nonneg]
  have herrsq : (Nat.totient (ordFour p) : ℝ) * (omegaFour k p : ℝ) -
        (omegaFour k p : ℝ) ^ 2 ≤
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        ‖charSumFour k p χ‖) ^ 2 :=
    le_trans hS2 (Finset.sum_sq_le_sq_sum_of_nonneg (fun χ _ => norm_nonneg _))
  have heq : mainTermFour k p * (1 - mainTermFour k p) =
      ((Nat.totient (ordFour p) : ℝ) * (omegaFour k p : ℝ) -
        (omegaFour k p : ℝ) ^ 2) / (Nat.totient (ordFour p) : ℝ) ^ 2 := by
    unfold mainTermFour
    field_simp
  rw [heq, div_le_iff₀ (pow_pos hφposR 2)]
  have heq2 : errFour k p ^ 2 * (Nat.totient (ordFour p) : ℝ) ^ 2 =
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        ‖charSumFour k p χ‖) ^ 2 := by
    unfold errFour
    rw [mul_pow, inv_pow]
    field_simp
  rw [heq2]
  exact herrsq

end ProofGen.Erdos479
