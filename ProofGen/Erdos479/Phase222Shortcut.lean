module

public import ProofGen.Erdos479.Phase221MediumL
public import ProofGen.Erdos479.Phase221DyadicCS
public import ProofGen.Erdos479.Phase220SmallL

/-!
# Erdős Problem 479: Phase 222 — the medium-ℓ shortcut audit (Kummer round 4)

## Setting

Phase 221 (`Phase221MediumL`) proved the Parseval identity
`∑_{j<2ℓ} ‖S_j‖² = 2ℓ · #{(p,p') : z_p = z_{p'}}` (`parseval221`), the
`χ²` identity `chiSq221ML = #{equal pairs} − N²/(2ℓ)` (`chiSq_eq221`),
the bound `bdhTerm221_ℓ ≤ 2ℓ·(EP_ℓ^{(4)} + EP_ℓ^{(k)})`
(`bdhTerm_le221`), and its diagonal/off-diagonal split
(`bdhTerm_split221`).  Phase 221 (`Phase221DyadicCS`) proved the signed
Parseval form `∑_{j≠0} ‖S_j‖² = 2ℓ·∑_v (N_v − N/(2ℓ))²`
(`parseval_signed221`).

This file pursues the proposed shortcut: interchange the `(p,p')` and
`j` sums in `∑_{j≠0} ‖S_j‖²`, apply the orthogonality
`∑_{j<2ℓ} z_p^j conj(z_{p'}^j) = 2ℓ·[z_p = z_{p'}]`, remove the
`j = 0` term (value `1`), and read off the exact decomposition of the
`χ²` piece into an off-diagonal equal-pair count, a *subtracted*
harmonic term `N(N−1)/(2ℓ)`, and a diagonal term.

## What is proved here

* `sum_ne_zero_normSq_eq222`: the exact pair double sum
  `∑_{j≠0} ‖S_j‖² = ∑_{p,p'} (2ℓ·[z_p = z_{p'}] − 1)`.
* `chiSq221ML_eq222`: the exact decomposition, per level and per `a`,
  `χ²`-piece `= OffEq − Harm + DiagContrib`, where
  `OffEq = #{p ≠ p' : z_p = z_{p'}}`, `Harm = N(N−1)/(2ℓ)`,
  `DiagContrib = N(2ℓ−1)/(2ℓ)`.
* `bdhTerm221_le_chiSq222`: `bdhTerm221_ℓ ≤ 2ℓ·(χ²-piece_4 + χ²-piece_k)`
  (Cauchy–Schwarz in `j` + signed Parseval), hence the exact
  `bdhTerm221 ≤ 2ℓ·OffEqSum − 2ℓ·HarmSum + 2ℓ·DiagContribSum`
  (`bdhTerm221_le_off222`).
* `harmSum_medium_eventually_le222`: the harmonic term summed over the
  medium range is eventually `≤ 4X²/(log X)² · (1 + (log log X)/2)`,
  using `#AP ≤ π(X) ≤ 2X/log X` eventually
  (`apFinset169_card_le_primeCounting220`, `primeCounting_bounds_eventually`)
  and the harmonic bound `sum_inv_mediumRange221_le`.
* `diagBound_medium_le_scale_eventually222`: the diagonal bound of
  Phase 221 (`sum_diag221_le`) is eventually `≤ X²/(log X)^{A+1}`.
* `KummerBDHHyp221_of_EqualValuePairHyp222`: the reduction.  The named
  hypothesis `EqualValuePairHyp222 A k` bounds the weighted
  off-diagonal equal-pair sum over the medium range; it implies
  `KummerBDHHyp221 C' A k` for some `C'`.

## Audit of the shortcut claim (what is wrong / what survives)

The heuristic `N_ℓ ~ X/(ℓ log X)` is **not** available in-tree: the
proved AP bounds are the trivial `#AP ≤ X/(2ℓ) + 1`
(`apFinset169_card_le172`) and `#AP ≤ π(X) ≤ 2X/log X` eventually
(Phase 220 SmallL).  A uniform `N_ℓ ≪ X/(ℓ log X)` is
Siegel–Walfisz-strength prime number theory in arithmetic
progressions, not proved here.  With the available `π(X)` bound the
harmonic term is `O(X²·loglog X/(log X)²)` (the `loglog` loss is the
harmonic sum `∑_{med} 1/ℓ`), not the claimed clean
`O(X²/(log X)²)`.

Crucially, the harmonic term enters the `χ²` decomposition with a
**minus** sign.  For the upper bound that `KummerBDHHyp221` needs, it
can simply be dropped (`bdhTerm221_le_off222`): the reduction to the
equal-pair hypothesis does **not** depend on bounding the harmonic
term at all.  The harmonic bound above is recorded for magnitude
bookkeeping only.  Note also that `bdhTerm221` is
`(2ℓ)⁻¹‖∑_{j≠0} S_j‖²`, not the `χ²` piece `(2ℓ)⁻¹∑_{j≠0}‖S_j‖²`;
the passage between them costs the Cauchy–Schwarz factor `2ℓ`
(`bdhTerm221_le_chiSq222`), which is why the equal-pair hypothesis is
stated with the weight `2ℓ`.

`EqualValuePairHyp222`, `KummerBDHHyp221` and Erdős 479 remain open;
nothing here proves infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology ComplexConjugate

/-! ## Harmonic and diagonal terms -/

/-- `0 ≤ (n:ℝ)·((n:ℝ) − 1)` for `n : ℕ` (the cases `n = 0` and `n ≥ 1`). -/
theorem natCast_mul_sub_one_nonneg222 (n : ℕ) :
    0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_nonneg (Nat.cast_nonneg n) (by linarith)

/-- **Harmonic term (Phase 222):** `N(N−1)/(2ℓ)` at level `ℓ`, for the
AP finset of `a` on `E`.  This is `(2ℓ)⁻¹` times the number of ordered
off-diagonal pairs `p ≠ p'`, and it enters the `χ²` decomposition
(`chiSq221ML_eq222`) with a minus sign. -/
noncomputable def harm222 (X ℓ : ℕ) (_a : ℤ) (E : Finset ℕ) : ℝ :=
  ((apFinset169 X ℓ E).card : ℝ) * (((apFinset169 X ℓ E).card : ℝ) - 1) /
    (2 * (ℓ : ℝ))

/-- **Diagonal contribution (Phase 222):** `N(2ℓ−1)/(2ℓ)`, the `p = p'`
contribution to the `χ²` piece: each diagonal pair contributes
`(2ℓ·1 − 1)/(2ℓ)`. -/
noncomputable def diagContrib222 (X ℓ : ℕ) (_a : ℤ) (E : Finset ℕ) : ℝ :=
  ((apFinset169 X ℓ E).card : ℝ) * (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))

theorem harm222_nonneg222 (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) :
    0 ≤ harm222 X ℓ a E := by
  unfold harm222
  exact div_nonneg (natCast_mul_sub_one_nonneg222 _) (by positivity)

/-- Combined off-diagonal equal-pair count (both `a = 4` and `a = k`),
as a real. -/
noncomputable def offDiagSum222 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (offDiagPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) +
    (offDiagPairs221 X ℓ k (Ek' ℓ k) : ℝ)

/-- Combined harmonic term (both `a`). -/
noncomputable def harmSum222 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  harm222 X ℓ (4 : ℤ) (E4' ℓ k) + harm222 X ℓ k (Ek' ℓ k)

/-- Combined diagonal contribution (both `a`). -/
noncomputable def diagContribSum222 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  diagContrib222 X ℓ (4 : ℤ) (E4' ℓ k) + diagContrib222 X ℓ k (Ek' ℓ k)

/-! ## The exact pair double sum (orthogonality with `j = 0` removed) -/

/-- **Exact pair double sum (proved):**
`∑_{j≠0} ‖S_j‖² = ∑_{p,p'} (2ℓ·[z_p = z_{p'}] − 1)`.
This is `parseval221` with the `j = 0` term `‖S_0‖² = N²` removed and
the equal-pair count expanded as a double indicator sum; the
`−1` per pair is the removed `j = 0` orthogonality term. -/
theorem sum_ne_zero_normSq_eq222 {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E,
      ‖powResidueVal169 p ℓ a‖ = 1 ∧
        (powResidueVal169 p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2) =
      ∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
        ((2 * (ℓ : ℝ)) *
            (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
              then (1 : ℝ) else 0) - 1) := by
  have hP := parseval221 hℓ hz
  have hsplit : (∑ j ∈ Finset.range (2 * ℓ),
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2) =
      ‖kummerCharSum169 X ℓ a E 0‖ ^ 2 +
        ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ a E j‖ ^ 2 :=
    (Finset.add_sum_erase _ _
      (Finset.mem_range.mpr (by omega))).symm
  have h0 : ‖kummerCharSum169 X ℓ a E 0‖ ^ 2 =
      ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
    simp [kummerCharSum169_zero]
  have herase : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * (equalPairs221 X ℓ a E : ℝ) -
        ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
    linarith [hsplit, hP, h0]
  have hInd : (∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
        (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
          then (1 : ℝ) else 0)) =
      (equalPairs221 X ℓ a E : ℝ) := by
    unfold equalPairs221
    rw [← Finset.sum_product', ← Finset.sum_filter]
    simp
  have hExpand : (∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
        ((2 * (ℓ : ℝ)) *
            (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
              then (1 : ℝ) else 0) - 1)) =
      (2 * (ℓ : ℝ)) * (equalPairs221 X ℓ a E : ℝ) -
        ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
    have hstep : ∀ p ∈ apFinset169 X ℓ E,
        (∑ p' ∈ apFinset169 X ℓ E,
          ((2 * (ℓ : ℝ)) *
              (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
                then (1 : ℝ) else 0) - 1)) =
          (∑ p' ∈ apFinset169 X ℓ E,
            (2 * (ℓ : ℝ)) *
              (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
                then (1 : ℝ) else 0)) -
            ∑ _p' ∈ apFinset169 X ℓ E, (1 : ℝ) :=
      fun p _ => Finset.sum_sub_distrib _ _
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← hInd]
    have hmul1 : (∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
          (2 * (ℓ : ℝ)) *
            (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
              then (1 : ℝ) else 0)) =
        (2 * (ℓ : ℝ)) * ∑ p ∈ apFinset169 X ℓ E,
          ∑ p' ∈ apFinset169 X ℓ E,
            (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
              then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
    have hones : (∑ _p ∈ apFinset169 X ℓ E,
          ∑ _p' ∈ apFinset169 X ℓ E, (1 : ℝ)) =
        ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, pow_two]
    rw [hmul1, hones]
  rw [herase, hExpand]

/-! ## The exact `χ²` decomposition -/

/-- **Exact `χ²` decomposition (proved):**
`χ²`-piece `= OffEq − Harm + DiagContrib`, i.e.
`(2ℓ)⁻¹∑_{j≠0}‖S_j‖² = #{p≠p' : z_p = z_{p'}} − N(N−1)/(2ℓ) + N(2ℓ−1)/(2ℓ)`.
From `chiSq_eq221` (`= EP − N²/(2ℓ)`) and `equalPairs221_eq`
(`EP = N + OffEq`); the harm/diag split is the `p = p'` vs `p ≠ p'`
split of `∑_{p,p'} (2ℓ·[z_p = z_{p'}] − 1)/(2ℓ)`. -/
theorem chiSq221ML_eq222 {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E,
      ‖powResidueVal169 p ℓ a‖ = 1 ∧
        (powResidueVal169 p ℓ a) ^ (2 * ℓ) = 1) :
    chiSq221ML X ℓ a E = (offDiagPairs221 X ℓ a E : ℝ) -
      harm222 X ℓ a E + diagContrib222 X ℓ a E := by
  have hEP : (equalPairs221 X ℓ a E : ℝ) =
      ((apFinset169 X ℓ E).card : ℝ) +
        (offDiagPairs221 X ℓ a E : ℝ) := by
    exact_mod_cast equalPairs221_eq (X := X) (ℓ := ℓ) (a := a) (E := E)
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne')
  rw [chiSq_eq221 hℓ hz, hEP]
  unfold harm222 diagContrib222
  field_simp
  ring

/-! ## BDH term versus the `χ²` pieces -/

/-- `powResidueVal169` values for `a = 4` on the `E4'` AP finset have
norm `1` and are `(2ℓ)`-th roots of unity (Phase 221 spec). -/
theorem hzFour222 {ℓ : ℕ} (hℓp : ℓ.Prime) {kk : ℤ} {X p : ℕ}
    (hp : p ∈ apFinset169 X ℓ (E4' ℓ kk)) :
    ‖powResidueVal169 p ℓ (4 : ℤ)‖ = 1 ∧
      (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 := by
  obtain ⟨-, -, hp', hpE, hdvd⟩ := mem_apFinset169.mp hp
  exact powResidue_norm221 hℓp.pos hp' hdvd
    (four_intCast_ne_zero_of_not_mem_E4' hℓp kk hp' hpE)

/-- `powResidueVal169` values for `a = k` on the `Ek'` AP finset have
norm `1` and are `(2ℓ)`-th roots of unity (Phase 221 spec). -/
theorem hzMk222 {ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {X p : ℕ} (hp : p ∈ apFinset169 X ℓ (Ek' ℓ k)) :
    ‖powResidueVal169 p ℓ k‖ = 1 ∧
      (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 := by
  obtain ⟨-, -, hp', hpE, hdvd⟩ := mem_apFinset169.mp hp
  exact powResidue_norm221 hℓp.pos hp' hdvd
    (k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hp' hpE)

/-- **One signed piece versus its `χ²` piece (proved):** for
`rest ⊆ {j ≠ 0}`,
`(2ℓ)⁻¹‖∑_{j∈rest} S_j‖² ≤ 2ℓ · chiSq221ML`, by Cauchy–Schwarz in
`j` (`normSumSq_le221`: `#rest ≤ 2ℓ`, `∑_{rest} ≤ ∑_{j≠0}`) and the
definition of `chiSq221ML`. -/
theorem piece_le_chiSq222 {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ} {E : Finset ℕ}
    {rest : Finset ℕ} (hrest : rest ⊆ (Finset.range (2 * ℓ)).erase 0) :
    (2 * (ℓ : ℝ))⁻¹ *
        ‖∑ j ∈ rest, kummerCharSum169 X ℓ a E j‖ ^ 2 ≤
      (2 * (ℓ : ℝ)) * chiSq221ML X ℓ a E := by
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne')
  have hcard : (rest.card : ℝ) ≤ 2 * (ℓ : ℝ) := by
    have h1 : rest.card ≤ 2 * ℓ := by
      calc rest.card ≤ ((Finset.range (2 * ℓ)).erase 0).card :=
            Finset.card_le_card hrest
        _ ≤ (Finset.range (2 * ℓ)).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ = 2 * ℓ := Finset.card_range _
    have h2 : ((rest.card : ℕ) : ℝ) ≤ (((2 * ℓ : ℕ)) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2
  have hsumle : (∑ j ∈ rest, ‖kummerCharSum169 X ℓ a E j‖ ^ 2) ≤
      ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hrest (fun j _ _ => by positivity)
  have hchi : (2 * (ℓ : ℝ)) * chiSq221ML X ℓ a E =
      ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2 := by
    unfold chiSq221ML
    rw [← mul_assoc, mul_inv_cancel₀ h2ℓne, one_mul]
  have hmul : ‖∑ j ∈ rest, kummerCharSum169 X ℓ a E j‖ ^ 2 ≤
      (2 * (ℓ : ℝ)) * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2 := by
    refine le_trans (normSumSq_le221 rest _) ?_
    exact mul_le_mul hcard hsumle
      (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
  calc (2 * (ℓ : ℝ))⁻¹ *
          ‖∑ j ∈ rest, kummerCharSum169 X ℓ a E j‖ ^ 2
      ≤ (2 * (ℓ : ℝ))⁻¹ * ((2 * (ℓ : ℝ)) *
          ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            ‖kummerCharSum169 X ℓ a E j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ a E j‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ h2ℓne, one_mul]
    _ = (2 * (ℓ : ℝ)) * chiSq221ML X ℓ a E := hchi.symm

/-- **BDH term ≤ `2ℓ` times the `χ²` pieces (proved):**
`bdhTerm221_ℓ ≤ 2ℓ·(χ²_ℓ^{(4)} + χ²_ℓ^{(k)})`, by
`piece_le_chiSq222` on both signed index sets (`{j≠0,ℓ} ⊆ {j≠0}` for
`a = 4`, `{j≠0}` for `a = k`).  Sharper than `bdhTerm_le221` by the
`N²` per piece that `chiSq_eq221` subtracts. -/
theorem bdhTerm221_le_chiSq222 {X ℓ : ℕ} {k : ℤ} (hℓp : ℓ.Prime)
    (_hℓ3 : 3 ≤ ℓ) (_hk : k ≠ 0) :
    bdhTerm221 X ℓ k ≤ (2 * (ℓ : ℝ)) *
      (chiSq221ML X ℓ (4 : ℤ) (E4' ℓ k) + chiSq221ML X ℓ k (Ek' ℓ k)) := by
  have h4 := piece_le_chiSq222 (X := X) (a := (4 : ℤ)) (E := E4' ℓ k)
    hℓp.pos
    (rest := ((Finset.range (2 * ℓ)).erase 0).erase ℓ)
    (Finset.erase_subset _ _)
  have hk2 := piece_le_chiSq222 (X := X) (a := k) (E := Ek' ℓ k)
    hℓp.pos
    (rest := (Finset.range (2 * ℓ)).erase 0) (Finset.Subset.refl _)
  calc bdhTerm221 X ℓ k
      = (2 * (ℓ : ℝ))⁻¹ * ‖signedSumFour221 X ℓ k‖ ^ 2 +
          (2 * (ℓ : ℝ))⁻¹ * ‖signedSumMk221 X ℓ k‖ ^ 2 := by
        unfold bdhTerm221
        ring
    _ ≤ (2 * (ℓ : ℝ)) * chiSq221ML X ℓ (4 : ℤ) (E4' ℓ k) +
          (2 * (ℓ : ℝ)) * chiSq221ML X ℓ k (Ek' ℓ k) :=
        add_le_add h4 hk2
    _ = (2 * (ℓ : ℝ)) *
          (chiSq221ML X ℓ (4 : ℤ) (E4' ℓ k) +
            chiSq221ML X ℓ k (Ek' ℓ k)) := by ring

/-- **Exact BDH decomposition bound (proved):**
`bdhTerm221_ℓ ≤ 2ℓ·OffEqSum − 2ℓ·HarmSum + 2ℓ·DiagContribSum`.
This is `bdhTerm221_le_chiSq222` with the exact decomposition
`chiSq221ML_eq222` substituted.  The harmonic term is subtracted, so
dropping it (`−2ℓ·HarmSum ≤ 0`) gives an upper bound in terms of the
off-diagonal equal pairs and the diagonal alone. -/
theorem bdhTerm221_le_off222 {X ℓ : ℕ} {k : ℤ} (hℓp : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) (hk : k ≠ 0) :
    bdhTerm221 X ℓ k ≤ (2 * (ℓ : ℝ)) * offDiagSum222 X ℓ k -
      (2 * (ℓ : ℝ)) * harmSum222 X ℓ k +
      (2 * (ℓ : ℝ)) * diagContribSum222 X ℓ k := by
  have hle := bdhTerm221_le_chiSq222 (X := X) hℓp hℓ3 hk
  have e4 := chiSq221ML_eq222 (X := X) (ℓ := ℓ) (a := (4 : ℤ))
    (E := E4' ℓ k) hℓp.pos (fun p hp => hzFour222 hℓp hp)
  have ek := chiSq221ML_eq222 (X := X) (ℓ := ℓ) (a := k)
    (E := Ek' ℓ k) hℓp.pos (fun p hp => hzMk222 hℓp hk hp)
  rw [e4, ek] at hle
  have heq : (2 * (ℓ : ℝ)) *
        (((offDiagPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) -
            harm222 X ℓ (4 : ℤ) (E4' ℓ k) +
            diagContrib222 X ℓ (4 : ℤ) (E4' ℓ k)) +
          ((offDiagPairs221 X ℓ k (Ek' ℓ k) : ℝ) -
            harm222 X ℓ k (Ek' ℓ k) +
            diagContrib222 X ℓ k (Ek' ℓ k))) =
      (2 * (ℓ : ℝ)) * offDiagSum222 X ℓ k -
        (2 * (ℓ : ℝ)) * harmSum222 X ℓ k +
        (2 * (ℓ : ℝ)) * diagContribSum222 X ℓ k := by
    unfold offDiagSum222 harmSum222 diagContribSum222
    ring
  linarith [hle, heq]

/-- **Summed `χ²` decomposition over the medium range (proved):** the
sum of the two `χ²` pieces over `mediumRange221 X` equals the summed
`OffEq − Harm + DiagContrib`. -/
theorem sum_chiSq_medium_eq222 {X : ℕ} {k : ℤ} (hk : k ≠ 0) :
    (∑ ℓ ∈ mediumRange221 X,
        (chiSq221ML X ℓ (4 : ℤ) (E4' ℓ k) +
          chiSq221ML X ℓ k (Ek' ℓ k))) =
      ∑ ℓ ∈ mediumRange221 X,
        (offDiagSum222 X ℓ k - harmSum222 X ℓ k +
          diagContribSum222 X ℓ k) := by
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  obtain ⟨h3, -, hℓp, -⟩ :=
    mem_levelRange169.mp (mediumRange221_subset_levelRange169 X hℓ)
  rw [chiSq221ML_eq222 hℓp.pos (fun p hp => hzFour222 hℓp hp),
    chiSq221ML_eq222 hℓp.pos (fun p hp => hzMk222 hℓp hk hp)]
  unfold offDiagSum222 harmSum222 diagContribSum222
  ring

/-! ## The harmonic term summed over the medium range (eventual bound) -/

/-- **Harmonic term over the medium range (proved, eventual):**
`∑_{med} HarmSum_ℓ ≤ 4X²/(log X)² · (1 + (log log X)/2)` eventually.
Per level, `#AP ≤ π(X) ≤ 2X/log X` eventually
(`apFinset169_card_le_primeCounting220` + `primeCounting_bounds_eventually`),
so `Harm_ℓ = N(N−1)/(2ℓ) ≤ (2X/log X)²/(2ℓ)`; summing the factor
`1/ℓ` uses `sum_inv_mediumRange221_le`.
Audit note: this has a `loglog X` loss against the heuristic
`O(X²/(log X)²)`, because the available `π(X)` bound carries no
`1/ℓ` factor (see the file header).  The loss is immaterial for the
BDH reduction, where the harmonic term is dropped, not bounded. -/
theorem harmSum_medium_eventually_le222 (k : ℤ) :
    ∃ X0 : ℕ, ∀ X ≥ X0,
      (∑ ℓ ∈ mediumRange221 X, harmSum222 X ℓ k) ≤
        4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 *
          (1 + Real.log (Real.log (X : ℝ)) / 2) := by
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  refine ⟨max Xπ 16, fun X hX => ?_⟩
  have hXπ : Xπ ≤ X := le_trans (le_max_left Xπ 16) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right Xπ 16) hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hπ2 : (Nat.primeCounting X : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ) :=
    (hπ X hXπ).2
  have hharm : ∀ (a : ℤ) (E : Finset ℕ) (ℓ : ℕ), 0 < ℓ →
      ((apFinset169 X ℓ E).card : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ) →
      harm222 X ℓ a E ≤
        (2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * (ℓ : ℝ)⁻¹ := by
    intro a E ℓ hℓpos hN
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
    have hNnn : (0 : ℝ) ≤ ((apFinset169 X ℓ E).card : ℝ) :=
      Nat.cast_nonneg _
    have hNnn2 : (0 : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ) :=
      div_nonneg (by positivity) hlogpos.le
    have hle1 : ((apFinset169 X ℓ E).card : ℝ) *
          (((apFinset169 X ℓ E).card : ℝ) - 1) ≤
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 := by
      have heq : ((apFinset169 X ℓ E).card : ℝ) *
            (((apFinset169 X ℓ E).card : ℝ) - 1) =
          (((apFinset169 X ℓ E).card : ℝ)) ^ 2 -
            ((apFinset169 X ℓ E).card : ℝ) := by ring
      rw [heq]
      linarith [hNnn]
    have hle2 : (((apFinset169 X ℓ E).card : ℝ)) ^ 2 ≤
        (2 * (X : ℝ) / Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hNnn hN 2
    have h2ℓpos : (0 : ℝ) < 2 * (ℓ : ℝ) := by linarith
    unfold harm222
    calc ((apFinset169 X ℓ E).card : ℝ) *
            (((apFinset169 X ℓ E).card : ℝ) - 1) / (2 * (ℓ : ℝ))
        ≤ (2 * (X : ℝ) / Real.log (X : ℝ)) ^ 2 / (2 * (ℓ : ℝ)) :=
          div_le_div_of_nonneg_right (hle1.trans hle2) h2ℓpos.le
      _ = (2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * (ℓ : ℝ)⁻¹ := by
          field_simp
  have hterm : ∀ ℓ ∈ mediumRange221 X,
      harmSum222 X ℓ k ≤
        (4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * (ℓ : ℝ)⁻¹ := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ :=
      (mem_levelRange169.mp (mediumRange221_subset_levelRange169 X hℓ)).1
    have hℓpos : 0 < ℓ := by omega
    have hN4 : ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ≤
        2 * (X : ℝ) / Real.log (X : ℝ) :=
      (apFinset169_card_le_primeCounting220 X ℓ (E4' ℓ k)).trans hπ2
    have hNk : ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ≤
        2 * (X : ℝ) / Real.log (X : ℝ) :=
      (apFinset169_card_le_primeCounting220 X ℓ (Ek' ℓ k)).trans hπ2
    have h4 := hharm (4 : ℤ) (E4' ℓ k) ℓ hℓpos hN4
    have hk2 := hharm k (Ek' ℓ k) ℓ hℓpos hNk
    unfold harmSum222
    have heq : (2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * (ℓ : ℝ)⁻¹ +
          (2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * (ℓ : ℝ)⁻¹ =
        (4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * (ℓ : ℝ)⁻¹ := by ring
    linarith [h4, hk2, heq]
  calc (∑ ℓ ∈ mediumRange221 X, harmSum222 X ℓ k)
      ≤ ∑ ℓ ∈ mediumRange221 X,
          (4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * (ℓ : ℝ)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) *
          ∑ ℓ ∈ mediumRange221 X, (ℓ : ℝ)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) *
          (1 + Real.log (Real.log (X : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_mediumRange221_le hlog1)
          (div_nonneg (by positivity) (by positivity))

/-! ## Diagonal absorption at the BDH scale (eventual) -/

/-- **Diagonal bound at the BDH scale (proved, eventual):** the Phase 221
diagonal bound `#med·(2X + 4(log X)^{1/2})` is eventually
`≤ X²/(log X)^{A+1}`.  Indeed `#med ≤ 2 log X` and
`2X + 4(log X)^{1/2} ≤ 6X` for `log X ≥ 1`, so the bound is
`≤ 12X·log X`, and `12·(log X)^{A+2} ≤ √X ≤ X` eventually
(`eventually_log_pow_le_sqrt172` at `ε' = 1/12`). -/
theorem diagBound_medium_le_scale_eventually222 (A : ℕ) :
    ∃ X0 : ℕ, ∀ X ≥ X0,
      ((mediumRange221 X).card : ℝ) *
          (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) ≤
        (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
  obtain ⟨X2, hX2⟩ := eventually_log_pow_le_sqrt172 (n := A + 2) (by omega)
    (show (0 : ℝ) < 1 / 12 by norm_num)
  refine ⟨max X2 3, fun X hX => ?_⟩
  have hX2X : X2 ≤ X := le_trans (le_max_left X2 3) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right X2 3) hX
  obtain ⟨hlog1, hpow⟩ := hX2 X hX2X
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hpow' : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) ≤
      (1 / 12) * Real.sqrt (X : ℝ) := by
    rwa [pow_succ'] at hpow
  have hcard2 : ((mediumRange221 X).card : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hcard := mediumRange221_card_le hlog1
    have hsle : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (X : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hlog1
        (show ((1 : ℝ) / 2) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at h
    linarith
  have hsnn : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg hlogpos.le _
  have hsle2 : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (X : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hlog1
      (show ((1 : ℝ) / 2) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hlogleX : Real.log (X : ℝ) ≤ (X : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hXpos
    linarith
  have hT : 2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) ≤
      6 * (X : ℝ) := by linarith [hsle2, hlogleX, hXpos]
  have hTnn : (0 : ℝ) ≤
      2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by
    linarith [hsnn, hXpos.le]
  have hprod : ((mediumRange221 X).card : ℝ) *
        (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) ≤
      (2 * Real.log (X : ℝ)) * (6 * (X : ℝ)) :=
    mul_le_mul hcard2 hT hTnn (by linarith [hlogpos.le])
  have hsqrtle : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (X : ℝ) ≤ (X : ℝ) ^ 2 by nlinarith [hX1, hXpos])
    rwa [Real.sqrt_sq hXpos.le] at h
  have hfinal : (2 * Real.log (X : ℝ)) * (6 * (X : ℝ)) ≤
      (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
    rw [le_div_iff₀ (pow_pos hlogpos (A + 1))]
    have h12 : 12 * (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1)) ≤
        Real.sqrt (X : ℝ) := by linarith [hpow']
    calc (2 * Real.log (X : ℝ)) * (6 * (X : ℝ)) *
            (Real.log (X : ℝ)) ^ (A + 1)
        = (X : ℝ) * (12 * (Real.log (X : ℝ) *
            (Real.log (X : ℝ)) ^ (A + 1))) := by ring
      _ ≤ (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left h12 hXpos.le
      _ ≤ (X : ℝ) * (X : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrtle hXpos.le
      _ = (X : ℝ) ^ 2 := by ring
  exact le_trans hprod hfinal

/-! ## The equal-value pair hypothesis and the reduction -/

/-- **Equal-value pair hypothesis (Phase 222; open/named):** the
weighted off-diagonal equal-pair sum over the medium range is
eventually `≤ C·X²/(log X)^{A+1}`:
`∑_{med} 2ℓ·(#{p≠p' : z_p^{(4)} = z_{p'}^{(4)}} + #{p≠p' : z_p^{(k)} = z_{p'}^{(k)}})
≤ C·X²/(log X)^{A+1}`.
This is exactly the content remaining after the diagonal (Phase 221,
`sum_diag221_le`) and the subtracted harmonic term
(`bdhTerm221_le_off222`) are removed.  The weight `2ℓ` is the
Cauchy–Schwarz-in-`j` factor of `bdhTerm221_le_chiSq222`. -/
def EqualValuePairHyp222 (A : ℕ) (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X ≥ X0,
    (∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ)) * offDiagSum222 X ℓ k) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)

/-- **Finite adjustment (proved, generic):** an eventual bound
`f X ≤ C·g X` for `X ≥ X0`, with `f ≥ 0` and `g X > 0` for `X ≥ 2`,
upgrades to a bound for all `X ≥ 2` with a larger constant (the
finitely many `2 ≤ X < X0` are absorbed by a finite sum of ratios).
This converts eventual BDH-type bounds into the `∀ X ≥ 2` form of
`KummerBDHHyp221`. -/
theorem exists_forall_ge_two_le_of_eventual222 {f g : ℕ → ℝ}
    (hf : ∀ X, 0 ≤ f X) (hg : ∀ X, 2 ≤ X → 0 < g X)
    {C : ℝ} (hC : 0 ≤ C) {X0 : ℕ} (h : ∀ X ≥ X0, f X ≤ C * g X) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ X, 2 ≤ X → f X ≤ C' * g X := by
  classical
  set S : Finset ℕ := Finset.Icc 2 X0 with hSdef
  set C1 : ℝ := ∑ Y ∈ S, f Y / g Y with hC1def
  have hC1term : ∀ Y ∈ S, f Y / g Y ≤ C1 := by
    intro Y hY
    have hle := Finset.single_le_sum (s := S) (f := fun Y : ℕ => f Y / g Y)
      (fun Z hZ => div_nonneg (hf Z)
        (hg Z (Finset.mem_Icc.mp hZ).1).le) hY
    rw [hC1def]
    exact hle
  refine ⟨max C C1, le_trans hC (le_max_left C C1), fun X hX2 => ?_⟩
  by_cases hX0 : X0 ≤ X
  · exact le_trans (h X hX0)
      (mul_le_mul_of_nonneg_right (le_max_left C C1) (hg X hX2).le)
  · have hXS : X ∈ S := Finset.mem_Icc.mpr ⟨hX2, by omega⟩
    have hfX : f X ≤ C1 * g X :=
      (div_le_iff₀ (hg X hX2)).mp (hC1term X hXS)
    exact le_trans hfX
      (mul_le_mul_of_nonneg_right (le_max_right C C1) (hg X hX2).le)

/-- **Eventual BDH from the equal-value pair hypothesis (proved):**
under `EqualValuePairHyp222 A k` (and `k ≠ 0`), the summed BDH terms
over the medium range are eventually `≤ (C+1)·X²/(log X)^{A+1}`.
Per level: `bdhTerm221 ≤ 2ℓ·OffEqSum − 2ℓ·HarmSum + 2ℓ·DiagContribSum`
(`bdhTerm221_le_off222`), the harmonic term is nonnegative hence
dropped, `2ℓ·DiagContribSum ≤ 2ℓ·diagCount221`, and the diagonal sum
is absorbed eventually (`diagBound_medium_le_scale_eventually222`
via `sum_diag221_le`). -/
theorem sum_bdh_medium_eventually_le222 {A : ℕ} {k : ℤ} (hk : k ≠ 0)
    (hEq : EqualValuePairHyp222 A k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X ≥ X0,
      (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k) ≤
        C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
  obtain ⟨C, hC, X0eq, hEqb⟩ := hEq
  obtain ⟨Xdiag, hDiag⟩ := diagBound_medium_le_scale_eventually222 A
  refine ⟨C + 1, by linarith, max X0eq Xdiag, fun X hX => ?_⟩
  have hXeq : X0eq ≤ X := le_trans (le_max_left X0eq Xdiag) hX
  have hXdiag : Xdiag ≤ X := le_trans (le_max_right X0eq Xdiag) hX
  have hper : ∀ ℓ ∈ mediumRange221 X,
      bdhTerm221 X ℓ k ≤ (2 * (ℓ : ℝ)) * offDiagSum222 X ℓ k +
        (2 * (ℓ : ℝ)) * diagCount221 X ℓ k := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ :=
      mem_levelRange169.mp (mediumRange221_subset_levelRange169 X hℓ)
    have hℓpos : 0 < ℓ := by omega
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
    have h1 := bdhTerm221_le_off222 (X := X) hℓp h3 hk
    have hharmnn : (0 : ℝ) ≤ (2 * (ℓ : ℝ)) * harmSum222 X ℓ k := by
      unfold harmSum222
      exact mul_nonneg (by positivity)
        (add_nonneg (harm222_nonneg222 X ℓ _ _) (harm222_nonneg222 X ℓ _ _))
    have hdiagw : (2 * (ℓ : ℝ)) * diagContribSum222 X ℓ k ≤
        (2 * (ℓ : ℝ)) *
          (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) +
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) := by
      have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 := by positivity
      have hterm : ∀ N : ℝ, 0 ≤ N →
          (2 * (ℓ : ℝ)) * (N * (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) ≤
            (2 * (ℓ : ℝ)) * N := by
        intro N hN
        have heq : (2 * (ℓ : ℝ)) *
              (N * (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) =
            N * (2 * (ℓ : ℝ) - 1) := by
          field_simp
        rw [heq]
        calc N * (2 * (ℓ : ℝ) - 1) ≤ N * (2 * (ℓ : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith [hℓR]) hN
          _ = (2 * (ℓ : ℝ)) * N := by ring
      unfold diagContribSum222
      calc (2 * (ℓ : ℝ)) *
              (diagContrib222 X ℓ (4 : ℤ) (E4' ℓ k) +
                diagContrib222 X ℓ k (Ek' ℓ k))
          = (2 * (ℓ : ℝ)) * diagContrib222 X ℓ (4 : ℤ) (E4' ℓ k) +
              (2 * (ℓ : ℝ)) * diagContrib222 X ℓ k (Ek' ℓ k) := by ring
        _ ≤ (2 * (ℓ : ℝ)) * ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) +
              (2 * (ℓ : ℝ)) * ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) := by
            unfold diagContrib222
            exact add_le_add
              (hterm _ (Nat.cast_nonneg _)) (hterm _ (Nat.cast_nonneg _))
        _ = (2 * (ℓ : ℝ)) *
              (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) +
                ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) := by ring
    unfold diagCount221 at *
    linarith [h1, hharmnn, hdiagw]
  calc (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k)
      ≤ ∑ ℓ ∈ mediumRange221 X,
          ((2 * (ℓ : ℝ)) * offDiagSum222 X ℓ k +
            (2 * (ℓ : ℝ)) * diagCount221 X ℓ k) :=
        Finset.sum_le_sum hper
    _ = (∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ)) * offDiagSum222 X ℓ k) +
          ∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ)) * diagCount221 X ℓ k :=
        Finset.sum_add_distrib
    _ ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) +
          (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) :=
        add_le_add (hEqb X hXeq)
          ((sum_diag221_le (X := X) k).trans (hDiag X hXdiag))
    _ = (C + 1) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by ring

/-- **Reduction (proved):** `EqualValuePairHyp222 A k` (with `k ≠ 0`)
implies `KummerBDHHyp221 C' A k` for some `C' ≥ 0` (in Phase 221's
`∀ X ≥ 2` form, via the eventual bound
`sum_bdh_medium_eventually_le222` and finite adjustment).  This is
the exact content of the medium-ℓ BDH hypothesis beyond the proved
diagonal: no orthogonality in `ℓ` is used, and the harmonic term is
dropped (it is subtracted in `bdhTerm221_le_off222`). -/
theorem KummerBDHHyp221_of_EqualValuePairHyp222 {A : ℕ} {k : ℤ} (hk : k ≠ 0)
    (hEq : EqualValuePairHyp222 A k) :
    ∃ C' : ℝ, 0 ≤ C' ∧ KummerBDHHyp221 C' A k := by
  obtain ⟨C, hC, X0, hEv⟩ := sum_bdh_medium_eventually_le222 hk hEq
  have hf : ∀ X : ℕ, 0 ≤ ∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k := by
    intro X
    apply Finset.sum_nonneg
    intro ℓ _
    unfold bdhTerm221
    positivity
  have hg : ∀ X : ℕ, 2 ≤ X →
      0 < (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
    intro X hX2
    have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    exact div_pos (by positivity) (pow_pos (Real.log_pos hX1) _)
  have hEv' : ∀ X ≥ X0,
      (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k) ≤
        C * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)) := by
    intro X hX
    have h := hEv X hX
    rwa [mul_div_assoc] at h
  obtain ⟨C', hC'nn, hC'⟩ := exists_forall_ge_two_le_of_eventual222
    (f := fun X => ∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k)
    (g := fun X => (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1))
    hf hg hC.le hEv'
  refine ⟨C', hC'nn, fun X hX2 => ?_⟩
  have h := hC' X hX2
  rwa [mul_div_assoc]

/-- **Signed remainder from the equal-value pair hypothesis
(proved, conditional):** `EqualValuePairHyp222 A k` with `4 ≤ A`,
`k ≠ 0`, plus the two Phase 221 companion tranches
(`SmallTranche221 k`, `LargeTranche221 k`), imply
`KummerSignedRemainder220 k`, via
`KummerBDHHyp221_of_EqualValuePairHyp222` and Phase 221's
`KummerSignedRemainder220_of_BDH221`.  The companions and
`EqualValuePairHyp222` remain open. -/
theorem KummerSignedRemainder220_of_EqualValuePairHyp222 {A : ℕ} {k : ℤ}
    (hA : 4 ≤ A) (hk : k ≠ 0) (hEq : EqualValuePairHyp222 A k)
    (hsmall : SmallTranche221 k) (hlarge : LargeTranche221 k) :
    KummerSignedRemainder220 k := by
  obtain ⟨C', hC'nn, hBDH⟩ := KummerBDHHyp221_of_EqualValuePairHyp222 hk hEq
  have hC'pos : 0 < C' + 1 := by linarith
  have hBDH' : KummerBDHHyp221 (C' + 1) A k := by
    intro X hX2
    have h := hBDH X hX2
    have hgpos : (0 : ℝ) ≤ (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
      have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
      exact (div_pos (by positivity)
        (pow_pos (Real.log_pos hX1) _)).le
    have hmul : C' * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) ≤
        (C' + 1) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
      have heq : (C' + 1) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) =
          C' * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) +
            (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by ring
      rw [heq]
      linarith [hgpos]
    exact le_trans h hmul
  exact KummerSignedRemainder220_of_BDH221 hC'pos hA hk hBDH' hsmall hlarge

end ProofGen.Erdos479
