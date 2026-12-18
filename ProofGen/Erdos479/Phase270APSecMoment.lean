module

public import ProofGen.Erdos479.Phase255WeightedPrimMass
public import ProofGen.Erdos479.Phase250TypeIIL2Collapse
public import ProofGen.Erdos479.Phase131Parseval
public import ProofGen.Erdos479.Phase249RectangleShift

/-!
# Erdős Problem 479: Phase 270 — the AP second moment: exact Parseval split

## Target (M1 of `research/wave20/RESIDUAL_LEDGER.md`)

The AP second moment `APSecMomentHyp C` (`Phase250TypeIIL2Collapse.lean:628`)
from the primitive ψ-mass inputs (`PrimMassWeightedHyp166`,
`Phase255WeightedPrimMass.lean:66`, and its sharp source `PsiMeanSqHyp166 K 2`,
`Phase237BVLevelSum.lean:86`) together with a ψ-rate.

## What is proved here

1. `psiChi_eq_sum_psiAP_general270` / `psiChi_one_eq_sum_psiAP_general270` /
   `sum_psiChi_norm_sq_eq_general270`: the three prime-level identities of
   Phase 250 (`psiChi_eq_sum_psiAP249`, `psiChi_one_eq_sum_psiAP249`,
   `sum_psiChi_norm_sq_eq249`) at an **arbitrary** level `q ≥ 2` (the proofs
   only ever used `ZMod.isUnit_iff_coprime`, `card_unitsIcc` and the general
   Parseval `parseval_general`, so the primality restriction was spurious).
2. `apSecMoment_level_split270`: the **exact** per-level Parseval split
   `∑_a (ψ(X;q,a) − X/φ(q))² = (1/φ(q))·∑_{χ≠1}‖ψ(X,χ)‖² + (S_q − X)²/φ(q)`,
   with `S_q = ∑_{a ∈ units} ψ(X;q,a)`.
3. `apSecMoment_eq_primMass_add_principal270`: the summed exact identity over
   `q ∈ [2, levelCut172 X]`.

## Correction of the memo (N3 of `NEXT_BV2`)

The memo writes the diagonal term as `(ψ(X) − X)²/φ(q)` with the **plain**
`ψ(X) = ∑_{n≤X} Λ(n)`. That is not the exact split: the principal character
sum is `S_q = ∑_{a} ψ(X;q,a) = ψ(X) − ∑_{p∣q} log p·⌊log_p X⌋`, i.e. `ψ(X)`
minus the prime-power terms of the primes dividing `q`. The exact diagonal is
`(S_q − X)²/φ(q)`; the memo's form is only correct at levels `q` with `q > X`.
The corrected identity is proved here.

## Remaining open

Erdős 479 remains OPEN. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Character expansions at an arbitrary level -/

/-- **`ψ(X, χ)` as a sum over AP classes, at an arbitrary level `q ≥ 2`:**
`ψ(X, χ) = ∑_{a ∈ unitsIcc q} χ(a)·ψ(X; q, a)`.
Same proof as the prime-level `psiChi_eq_sum_psiAP249`: for each `n` exactly one
class `a` matches `n ≡ a (mod q)` when `(n, q) = 1`, and none otherwise (while
`χ(n) = 0`). -/
theorem psiChi_eq_sum_psiAP_general270 {q X : ℕ} (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) :
    psiChi X χ = ∑ a ∈ unitsIcc q,
      χ (a : ZMod q) * (psiAP X q a : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  have hper : ∀ n : ℕ,
      (∑ a ∈ unitsIcc q,
        if n ≡ a [MOD q] then χ (a : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        else 0)
      = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) := by
    intro n
    by_cases hn : n.Coprime q
    · have hunit : IsUnit ((n : ZMod q)) := (ZMod.isUnit_iff_coprime n q).mpr hn
      have hmem : ((n : ZMod q)).val ∈ unitsIcc q := by
        rw [mem_unitsIcc]
        have hvalcop : ((n : ZMod q)).val.Coprime q :=
          (ZMod.isUnit_iff_coprime ((n : ZMod q)).val q).mp (by rwa [ZMod.natCast_zmod_val])
        have hvalne : ((n : ZMod q)).val ≠ 0 := by
          intro h0
          have hne0 : (n : ZMod q) ≠ 0 := by
            intro hzero
            have hmod : n ≡ 0 [MOD q] :=
              (ZMod.natCast_eq_natCast_iff n 0 q).mp (by simpa using hzero)
            have hdvd : q ∣ n := Nat.modEq_zero_iff_dvd.mp hmod
            have hg : q ∣ Nat.gcd n q := Nat.dvd_gcd hdvd (dvd_refl q)
            rw [hn.gcd_eq_one] at hg
            exact absurd (Nat.le_of_dvd (by omega) hg) (by omega)
          apply hne0
          rw [← ZMod.natCast_zmod_val (n : ZMod q), h0, Nat.cast_zero]
        exact ⟨by omega, (ZMod.val_lt _).le, hvalcop⟩
      have hcong : n ≡ ((n : ZMod q)).val [MOD q] :=
        (ZMod.natCast_eq_natCast_iff n _ q).mp (ZMod.natCast_zmod_val _).symm
      rw [Finset.sum_eq_single ((n : ZMod q)).val]
      · rw [ite_eq_left hcong, ZMod.natCast_zmod_val]
        ring
      · intro b hb hne
        rw [ite_eq_right]
        intro hcongb
        apply hne
        have hblt : b < q := lt_of_mem_unitsIcc hq hb
        have hbval : (b : ZMod q).val = b := ZMod.val_natCast_of_lt hblt
        have heq : (b : ZMod q) = (n : ZMod q) :=
          (ZMod.natCast_eq_natCast_iff b n q).mpr hcongb.symm
        rw [← hbval, heq]
      · intro hnot
        exact absurd hmem hnot
    · have hzero : ∀ b ∈ unitsIcc q, ¬ n ≡ b [MOD q] := by
        intro b hb hcong
        have hbunit : IsUnit ((b : ZMod q)) :=
          (ZMod.isUnit_iff_coprime b q).mpr (mem_unitsIcc.mp hb).2.2
        have hnunit : IsUnit ((n : ZMod q)) := by
          have heq : (n : ZMod q) = (b : ZMod q) :=
            (ZMod.natCast_eq_natCast_iff n b q).mpr hcong
          rw [heq]
          exact hbunit
        exact hn ((ZMod.isUnit_iff_coprime n q).mp hnunit)
      rw [Finset.sum_eq_zero (fun b hb => ite_eq_right (hzero b hb))]
      have hnu : ¬ IsUnit (n : ZMod q) := fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h)
      rw [MulChar.map_nonunit χ hnu, mul_zero]
  calc psiChi X χ
      = ∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) := rfl
    _ = ∑ n ∈ Finset.Icc 1 X, ∑ a ∈ unitsIcc q,
          if n ≡ a [MOD q] then χ (a : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        exact (hper n).symm
    _ = ∑ a ∈ unitsIcc q, ∑ n ∈ Finset.Icc 1 X,
          if n ≡ a [MOD q] then χ (a : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          else 0 := Finset.sum_comm
    _ = ∑ a ∈ unitsIcc q, χ (a : ZMod q) * (psiAP X q a : ℂ) := by
        apply Finset.sum_congr rfl
        intro a _
        calc ∑ n ∈ Finset.Icc 1 X,
              (if n ≡ a [MOD q] then χ (a : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
              else 0)
            = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q]),
                χ (a : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
                rw [Finset.sum_filter]
          _ = χ (a : ZMod q)
                * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q]),
                    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
                rw [Finset.mul_sum]
          _ = χ (a : ZMod q) * (psiAP X q a : ℂ) := by
                rw [psiAP, Complex.ofReal_sum]

/-- **The principal character sum is the AP sum, at an arbitrary level `q ≥ 2`:**
`∑_{a ∈ unitsIcc q} ψ(X; q, a) = ψ(X, 1)` (as a real, cast to `ℂ`). -/
theorem psiChi_one_eq_sum_psiAP_general270 {q X : ℕ} (hq : 2 ≤ q) :
    ((∑ a ∈ unitsIcc q, psiAP X q a : ℝ) : ℂ)
      = psiChi X (1 : DirichletCharacter ℂ q) := by
  have : NeZero q := ⟨by omega⟩
  rw [psiChi_eq_sum_psiAP_general270 hq (1 : DirichletCharacter ℂ q), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr (mem_unitsIcc.mp ha).2.2
  rw [MulChar.one_apply hunit, one_mul]

/-- **Parseval at an arbitrary level `q ≥ 2`:**
`∑_χ ‖ψ(X, χ)‖² = φ(q)·∑_{a ∈ unitsIcc q} ψ(X; q, a)²`, from Phase 131's
`parseval_general` and the reindexing of unit classes (`sum_unitsIcc_eq_sum_zmod`). -/
theorem sum_psiChi_norm_sq_eq_general270 {q X : ℕ} (hq : 2 ≤ q) :
    (∑ χ : DirichletCharacter ℂ q, ‖psiChi X χ‖ ^ 2)
      = (q.totient : ℝ) * ∑ a ∈ unitsIcc q, (psiAP X q a) ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  have hLHS : (∑ χ : DirichletCharacter ℂ q, ‖psiChi X χ‖ ^ 2)
      = ∑ χ : DirichletCharacter ℂ q,
        ‖∑ n ∈ Finset.Icc 1 X,
          (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) n * χ (n : ZMod q)‖ ^ 2 :=
    rfl
  rw [hLHS, parseval_general]
  congr 1
  rw [← Finset.sum_filter]
  rw [← sum_unitsIcc_eq_sum_zmod (g := fun r : ZMod q =>
    ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = r),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ^ 2) hq]
  apply Finset.sum_congr rfl
  intro a ha
  have hfilter : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = (a : ZMod q))
      = (Finset.Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]) := by
    apply Finset.filter_congr
    intro n _
    exact ZMod.natCast_eq_natCast_iff n a q
  rw [hfilter]
  have hcast : ((psiAP X q a : ℝ) : ℂ)
      = ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    rw [psiAP, Complex.ofReal_sum]
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ## 2. The exact per-level split -/

/-- **Exact per-level Parseval split (Phase 270).** For `q ≥ 2` and `X : ℕ`,
with `S_q = ∑_{a ∈ unitsIcc q} ψ(X; q, a)`,
`∑_a (ψ(X;q,a) − X/φ(q))² = (1/φ(q))·∑_{χ ≠ 1}‖ψ(X,χ)‖² + (S_q − X)²/φ(q)`.

Proof: expand the square, use `∑_a ψAP² = (1/φ)·∑_χ ‖ψχ‖²`
(`sum_psiChi_norm_sq_eq_general270`) and `∑_a ψAP = ψ(X,1)` with
`‖ψ(X,1)‖ = |S_q|` (`psiChi_one_eq_sum_psiAP_general270`), then complete the
square. -/
theorem apSecMoment_level_split270 {q X : ℕ} (hq : 2 ≤ q) :
    (∑ a ∈ unitsIcc q, (psiAP X q a - (X : ℝ) / (q.totient : ℝ)) ^ 2)
      = (1 / (q.totient : ℝ)) *
          (∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ ≠ 1), ‖psiChi X χ‖ ^ 2)
        + ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2 / (q.totient : ℝ) := by
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  set S : ℝ := ∑ a ∈ unitsIcc q, psiAP X q a with hSdef
  set Sq : ℝ := ∑ a ∈ unitsIcc q, (psiAP X q a) ^ 2 with hSqdef
  set T : ℝ := ∑ χ : DirichletCharacter ℂ q, ‖psiChi X χ‖ ^ 2 with hTdef
  have hT : T = (q.totient : ℝ) * Sq := sum_psiChi_norm_sq_eq_general270 hq
  have h1 : ‖psiChi X (1 : DirichletCharacter ℂ q)‖ ^ 2 = S ^ 2 := by
    rw [← psiChi_one_eq_sum_psiAP_general270 hq, hSdef, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hone : T - (∑ χ ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ ≠ 1), ‖psiChi X χ‖ ^ 2) = S ^ 2 := by
    have hfilter : Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)
        = Finset.univ.erase 1 := by
      ext χ
      rw [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hfilter, hTdef, ← h1]
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset (DirichletCharacter ℂ q))
      (fun χ => ‖psiChi X χ‖ ^ 2) (Finset.mem_univ 1)
    linarith
  have hcard : ((unitsIcc q).card : ℝ) = (q.totient : ℝ) := by
    rw [card_unitsIcc hq]
  have hLHSexp : (∑ a ∈ unitsIcc q, (psiAP X q a - (X : ℝ) / (q.totient : ℝ)) ^ 2)
      = Sq - 2 * ((X : ℝ) / (q.totient : ℝ)) * S
        + (q.totient : ℝ) * ((X : ℝ) / (q.totient : ℝ)) ^ 2 := by
    have hterm : ∀ a ∈ unitsIcc q,
        (psiAP X q a - (X : ℝ) / (q.totient : ℝ)) ^ 2
          = (psiAP X q a) ^ 2 - 2 * ((X : ℝ) / (q.totient : ℝ)) * psiAP X q a
            + ((X : ℝ) / (q.totient : ℝ)) ^ 2 := by
      intro a _
      ring
    calc ∑ a ∈ unitsIcc q, (psiAP X q a - (X : ℝ) / (q.totient : ℝ)) ^ 2
        = ∑ a ∈ unitsIcc q, ((psiAP X q a) ^ 2 - 2 * ((X : ℝ) / (q.totient : ℝ)) * psiAP X q a
            + ((X : ℝ) / (q.totient : ℝ)) ^ 2) := Finset.sum_congr rfl hterm
      _ = (∑ a ∈ unitsIcc q, (psiAP X q a) ^ 2)
            - 2 * ((X : ℝ) / (q.totient : ℝ)) * (∑ a ∈ unitsIcc q, psiAP X q a)
            + ((unitsIcc q).card : ℝ) * ((X : ℝ) / (q.totient : ℝ)) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      _ = Sq - 2 * ((X : ℝ) / (q.totient : ℝ)) * S
            + (q.totient : ℝ) * ((X : ℝ) / (q.totient : ℝ)) ^ 2 := by
          rw [← hSqdef, ← hSdef, hcard]
  have hX : (q.totient : ℝ) * ((X : ℝ) / (q.totient : ℝ)) ^ 2
      = (X : ℝ) ^ 2 / (q.totient : ℝ) := by
    field_simp
  rw [hLHSexp, hX]
  have hsumEq : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
      ‖psiChi X χ‖ ^ 2) = (q.totient : ℝ) * Sq - S ^ 2 := by
    have h1 := hone
    rw [hT] at h1
    linarith
  have halg : ∀ R : ℝ, R = (q.totient : ℝ) * Sq - S ^ 2 →
      Sq - 2 * ((X : ℝ) / (q.totient : ℝ)) * S + (X : ℝ) ^ 2 / (q.totient : ℝ)
        = (1 / (q.totient : ℝ)) * R + (S - (X : ℝ)) ^ 2 / (q.totient : ℝ) := by
    intro R hR
    rw [hR]
    field_simp
    ring
  exact halg _ hsumEq

/-- **The summed exact identity (Phase 270; the corrected memo N3):** over the
whole AP range `q ∈ [2, levelCut172 X]`, the AP second moment is exactly the
weighted non-principal character mass plus the diagonal
`∑_q (S_q − X)²/φ(q)`. -/
theorem apSecMoment_eq_primMass_add_principal270 (X : ℕ) :
    (∑ q ∈ Finset.Icc 2 (levelCut172 X),
      ∑ a ∈ unitsIcc q, (psiAP X q a - (X : ℝ) / (q.totient : ℝ)) ^ 2)
      = (∑ q ∈ Finset.Icc 2 (levelCut172 X), (1 / (q.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ ≠ 1), ‖psiChi X χ‖ ^ 2)
        + ∑ q ∈ Finset.Icc 2 (levelCut172 X),
            ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2 / (q.totient : ℝ) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q hq =>
    apSecMoment_level_split270 (Finset.mem_Icc.mp hq).1

end ProofGen.Erdos479
