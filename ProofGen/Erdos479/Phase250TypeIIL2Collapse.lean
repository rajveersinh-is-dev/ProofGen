module

public import ProofGen.Erdos479.Phase249TypeIIL2
public import ProofGen.Erdos479.Phase237BVLevelSum
public import ProofGen.Erdos479.Phase219APDevSmall
public import ProofGen.Erdos479.Phase131Parseval

/-!
# Erdős Problem 479: Phase 250 — the Type-II `ℓ²` collapse and the BDH/BV reductions

## What this file does

This file implements the recommendations of `research/wave9/WALL_BV.md`:

1. **The collapse at the consumed parameters.**  At `u = v = 1` the Type-II
   Vaughan piece is `Λ − log` (`vaughanTypeII_one_one249`), and at `u = v = 0`
   it is literally `Λ` (`vaughanTypeII_zero_zero249`).  Consequently the
   `u = v = 1` instance of the Type-II mean-square target `TypeIIPieceL2Hyp238`
   (`TypeIIPieceL2AtOneHyp249`) is *exactly* the ψ mean square
   `PsiMeanSqHyp166 K 2` up to the already proved logarithmic Type-I piece
   (`typeIPieceL2AtOne239`): both directions are proved
   (`typeIIAtOne_of_psiMeanSq249`, `psiMeanSq_of_typeIIAtOne249`).  The
   `(0,0)` instance is literally the ψ mean square
   (`typeIIPieceL2AtZeroHyp249_iff_psiMeanSq`).
2. **The AP second moment reduces `BVLevelSum183` (BDH route).**
   `APSecMomentHyp C` (the Barban–Davenport–Halberstam second moment over
   prime levels at the Perron-balance range `Q = levelCut172 X`) implies
   `BVLevelSum183 (2√C) primT219` (`bvLevelSum183_of_apSecMoment`), by
   Parseval (`parseval_general`, Phase 131), Cauchy–Schwarz per level and
   over levels, and `∑ 1/ℓ² ≤ 1`.
3. **The BV max form already suffices.**  `BVMaxMajorantHyp C` (a pointwise
   majorant of `|ψ(X; q, a) − X/φ(q)|` with `ℓ¹` sum `C·X/log²X`) implies
   `BVLevelSum183 C primT219` (`bvLevelSum183_of_bvMaxMajorant`), by the
   triangle inequality alone.

## Statement integrity

`APSecMomentHyp` and `BVMaxMajorantHyp` are the classical Bombieri–Vinogradov /
Barban–Davenport–Halberstam inputs, stated as named `Prop`s and **never as
axioms**.  Nothing is weakened; no `sorry`/`admit`/`axiom`/`native_decide` is
used.  Erdős 479 remains OPEN: no Bombieri–Vinogradov estimate is proved here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The Vaughan axes and the `(0,0)`/`(1,1)` collapse -/

/-- `truncAF 0 f = 0`: truncating at `0` leaves only the value at `0`,
which is `0` for an arithmetic function. -/
theorem truncAF_zero249 (f : ArithmeticFunction ℝ) : truncAF 0 f = 0 := by
  ext n
  match n with
  | 0 =>
      rw [truncAF_apply, ite_eq_left le_rfl]
      exact ZeroHom.map_zero' f
  | m + 1 =>
      rw [truncAF_apply, ite_eq_right (by omega)]
      simp

/-- **The Type-II piece at `(0,0)` is `Λ`:** `II(0,0) = μ * Λ * ζ = μ * log = Λ`. -/
theorem vaughanTypeII_zero_zero249 :
    vaughanTypeII 0 0 = ArithmeticFunction.vonMangoldt := by
  have hlog : ArithmeticFunction.log = ArithmeticFunction.vonMangoldt * zetaR :=
    ArithmeticFunction.vonMangoldt_mul_zeta.symm
  have hμlog : moebiusR * ArithmeticFunction.log = ArithmeticFunction.vonMangoldt :=
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  unfold vaughanTypeII
  rw [truncAF_zero249, truncAF_zero249, sub_zero, sub_zero]
  calc moebiusR * ArithmeticFunction.vonMangoldt * zetaR
      = moebiusR * (ArithmeticFunction.vonMangoldt * zetaR) := by rw [mul_assoc]
    _ = moebiusR * ArithmeticFunction.log := by rw [← hlog]
    _ = ArithmeticFunction.vonMangoldt := hμlog

/-- **The Type-II piece at `(1,1)` is `Λ − log`:** the Type-I pieces at
`u = v = 1` are `log` and `0` (`vaughanTypeI1_one239`, `vaughanTypeI2_one239`),
so `vaughan_identity_apply` gives `Λ = log + 0 + II(1,1)`. -/
theorem vaughanTypeII_one_one249 (n : ℕ) :
    vaughanTypeII 1 1 n = ArithmeticFunction.vonMangoldt n - ArithmeticFunction.log n := by
  have h := vaughan_identity_apply 1 1 n
  rw [vaughanTypeI1_one239, vaughanTypeI2_one239, zero_apply n] at h
  linarith

/-- **The Type-II piece at `(1,0)`:** `II(u,0) = Λ − I₁(u)` (the `u`-axis). -/
theorem vaughanTypeII_one_zero249 (u n : ℕ) :
    vaughanTypeII u 0 n = ArithmeticFunction.vonMangoldt n - vaughanTypeI1 u n := by
  have h := vaughan_identity_apply u 0 n
  have h0 : vaughanTypeI2 u 0 n = 0 := by
    have hf : vaughanTypeI2 u 0 = 0 := by
      unfold vaughanTypeI2
      rw [truncAF_zero249]
      ring
    rw [hf]
    rfl
  rw [h0] at h
  linarith

/-- `K * vaughanScale238 X Q A = K * X²/Q/(log X)^{2A}`: the two shapes of the
mean-square scale used in the tree are interchangeable. -/
theorem mul_vaughanScale238_eq249 (K : ℝ) (X Q A : ℕ) :
    K * vaughanScale238 X Q A
      = K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A) := by
  rw [vaughanScale238]
  ring

/-- **The Type-II piece at `(0,0)` at target scale** (the `u = v = 0`
specialization of `TypeIIPieceL2Hyp238`). -/
def TypeIIPieceL2AtZeroHyp249 (K : ℝ) (A : ℕ) : Prop :=
  ∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
    (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
    primMeanSq166 Q X (fun n => vaughanTypeII 0 0 n) ≤ K * vaughanScale238 X Q A

/-- **The Type-II piece at `(1,1)` at target scale** (the `u = v = 1`
specialization of `TypeIIPieceL2Hyp238`, the only parameters consumed by the
master). -/
def TypeIIPieceL2AtOneHyp249 (K : ℝ) (A : ℕ) : Prop :=
  ∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
    (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
    primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n) ≤ K * vaughanScale238 X Q A

/-- The full Type-II target implies its `(0,0)` instance. -/
theorem typeIIPieceL2AtZero_of_hyp238 {K : ℝ} {A : ℕ}
    (h : TypeIIPieceL2Hyp238 K A) : TypeIIPieceL2AtZeroHyp249 K A :=
  fun X Q hQ hX hrange => h X Q 0 0 hQ hX hrange

/-- The full Type-II target implies its `(1,1)` instance. -/
theorem typeIIPieceL2AtOne_of_hyp238 {K : ℝ} {A : ℕ}
    (h : TypeIIPieceL2Hyp238 K A) : TypeIIPieceL2AtOneHyp249 K A :=
  fun X Q hQ hX hrange => h X Q 1 1 hQ hX hrange

/-- **The `(0,0)` instance is literally the ψ mean square:**
`TypeIIPieceL2AtZeroHyp249 K A ↔ PsiMeanSqHyp166 K A`, since
`vaughanTypeII 0 0 = Λ`. -/
theorem typeIIPieceL2AtZeroHyp249_iff_psiMeanSq {K : ℝ} {A : ℕ} :
    TypeIIPieceL2AtZeroHyp249 K A ↔ PsiMeanSqHyp166 K A := by
  constructor
  · intro h X Q hQ hX hrange
    have h' := h X Q hQ hX hrange
    rw [mul_vaughanScale238_eq249] at h'
    rwa [vaughanTypeII_zero_zero249] at h'
  · intro h X Q hQ hX hrange
    have h' := h X Q hQ hX hrange
    rw [mul_vaughanScale238_eq249]
    rwa [vaughanTypeII_zero_zero249]

/-- **Two-piece mean-square split:** for real coefficient sequences `a, b`,
`primMeanSq166 Q X (a−b) ≤ 2(primMeanSq a + primMeanSq b)`, from
`‖x−y‖² ≤ 2(x²+y²)` and the additivity of `psiChiOf` (`psiChiOf_sub249`). -/
theorem primMeanSq166_sub_two_le249 (Q X : ℕ) (a b : ℕ → ℝ) :
    primMeanSq166 Q X (fun n => a n - b n)
      ≤ 2 * (primMeanSq166 Q X a + primMeanSq166 Q X b) := by
  have hterm : ∀ q ∈ Finset.Icc 2 Q,
      ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖psiChiOf (fun n => a n - b n) X χ‖ ^ 2 / (q.totient : ℝ)
        ≤ 2 * (‖psiChiOf a X χ‖ ^ 2 / (q.totient : ℝ)
            + ‖psiChiOf b X χ‖ ^ 2 / (q.totient : ℝ)) := by
    intro q hq χ _
    have hq0 : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
    have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq0
    have hnorm : ‖psiChiOf (fun n => a n - b n) X χ‖ ^ 2
        ≤ 2 * (‖psiChiOf a X χ‖ ^ 2 + ‖psiChiOf b X χ‖ ^ 2) := by
      have hdecomp : psiChiOf (fun n => a n - b n) X χ
          = psiChiOf a X χ - psiChiOf b X χ := by
        rw [psiChiOf_sub249]
      rw [hdecomp]
      have hnum : (‖psiChiOf a X χ‖ + ‖psiChiOf b X χ‖) ^ 2
          ≤ 2 * (‖psiChiOf a X χ‖ ^ 2 + ‖psiChiOf b X χ‖ ^ 2) := by
        nlinarith [sq_nonneg (‖psiChiOf a X χ‖ - ‖psiChiOf b X χ‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans hnum
    calc ‖psiChiOf (fun n => a n - b n) X χ‖ ^ 2 / (q.totient : ℝ)
        ≤ 2 * (‖psiChiOf a X χ‖ ^ 2 + ‖psiChiOf b X χ‖ ^ 2) / (q.totient : ℝ) :=
          div_le_div_of_nonneg_right hnorm hφpos.le
      _ = 2 * (‖psiChiOf a X χ‖ ^ 2 / (q.totient : ℝ)
            + ‖psiChiOf b X χ‖ ^ 2 / (q.totient : ℝ)) := by ring
  calc primMeanSq166 Q X (fun n => a n - b n)
      = ∑ q ∈ Finset.Icc 2 Q,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖psiChiOf (fun n => a n - b n) X χ‖ ^ 2 / (q.totient : ℝ) := rfl
    _ ≤ ∑ q ∈ Finset.Icc 2 Q,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            2 * (‖psiChiOf a X χ‖ ^ 2 / (q.totient : ℝ)
              + ‖psiChiOf b X χ‖ ^ 2 / (q.totient : ℝ)) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun χ hχ => hterm q hq χ hχ
    _ = 2 * (primMeanSq166 Q X a + primMeanSq166 Q X b) := by
        simp only [primMeanSq166, ← Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **`PsiMeanSqHyp166` bounds the `(1,1)` Type-II piece** up to the log
Type-I piece: `PsiMeanSqHyp166 K 2 → TypeIIPieceL2AtOneHyp249 (2(K+1024)) 2`,
from `II(1,1) = Λ − log`, the two-piece split and `typeIPieceL2AtOne239`. -/
theorem typeIIAtOne_of_psiMeanSq249 {K : ℝ} (h : PsiMeanSqHyp166 K 2) :
    TypeIIPieceL2AtOneHyp249 (2 * (K + 1024)) 2 := by
  intro X Q hQ hX hrange
  have hpsi := h X Q hQ hX hrange
  have hlog := typeIPieceL2AtOne239.1 X Q hQ hX hrange
  have hI1 : primMeanSq166 Q X (fun n => ArithmeticFunction.log n)
      ≤ 1024 * vaughanScale238 X Q 2 := by
    rwa [vaughanTypeI1_one239] at hlog
  have hII : (fun n => vaughanTypeII 1 1 n)
      = fun n => ArithmeticFunction.vonMangoldt n - ArithmeticFunction.log n := by
    funext n
    exact vaughanTypeII_one_one249 n
  calc primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
      = primMeanSq166 Q X (fun n =>
          ArithmeticFunction.vonMangoldt n - ArithmeticFunction.log n) := by rw [hII]
    _ ≤ 2 * (primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
          + primMeanSq166 Q X (fun n => ArithmeticFunction.log n)) :=
        primMeanSq166_sub_two_le249 Q X _ _
    _ ≤ 2 * (K * vaughanScale238 X Q 2 + 1024 * vaughanScale238 X Q 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hI1) (by norm_num)
        rwa [mul_vaughanScale238_eq249]
    _ = 2 * (K + 1024) * vaughanScale238 X Q 2 := by ring

/-- **The ψ mean square follows from the `(1,1)` Type-II piece:**
`TypeIIPieceL2AtOneHyp249 K 2 → ∃ K', PsiMeanSqHyp166 K' 2`, the
`(1,1)`-pinned analogue of `psiMeanSqHyp166_of_typeIAtOne_typeII239`
(same three-piece assembly, with `II(1,1)` in place of the full
`TypeIIPieceL2Hyp238`). -/
theorem psiMeanSq_of_typeIIAtOne249 {K : ℝ} (h : TypeIIPieceL2AtOneHyp249 K 2) :
    ∃ K' : ℝ, PsiMeanSqHyp166 K' 2 := by
  refine ⟨3 * (2 * 1024 + K), ?_⟩
  intro X Q hQ hX hrange
  have hpsi := primMeanSq166_psi_le_three166 Q 1 1 X
  have hI1 := typeIPieceL2AtOne239.1 X Q hQ hX hrange
  have hI2 := typeIPieceL2AtOne239.2 X Q hQ hX hrange
  have hII := h X Q hQ hX hrange
  have h3 : primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
      ≤ 1024 * vaughanScale238 X Q 2 + 1024 * vaughanScale238 X Q 2
        + K * vaughanScale238 X Q 2 :=
    add_le_add (add_le_add hI1 hI2) hII
  have h4 : 3 * (primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n))
      ≤ 3 * (1024 * vaughanScale238 X Q 2 + 1024 * vaughanScale238 X Q 2
        + K * vaughanScale238 X Q 2) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have h5 : primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ 3 * (1024 * vaughanScale238 X Q 2 + 1024 * vaughanScale238 X Q 2
        + K * vaughanScale238 X Q 2) := hpsi.trans h4
  refine h5.trans ?_
  rw [show 3 * (1024 * vaughanScale238 X Q 2 + 1024 * vaughanScale238 X Q 2
        + K * vaughanScale238 X Q 2)
      = 3 * (2 * 1024 + K) * vaughanScale238 X Q 2 from by ring,
    mul_vaughanScale238_eq249]

/-- **Existential collapse at `(1,1)`:**
`(∃ K, TypeIIPieceL2AtOneHyp249 K 2) ↔ (∃ K, PsiMeanSqHyp166 K 2)`. -/
theorem typeIIPieceL2AtOne249_iff_psiMeanSq :
    (∃ K : ℝ, TypeIIPieceL2AtOneHyp249 K 2) ↔ (∃ K : ℝ, PsiMeanSqHyp166 K 2) := by
  constructor
  · rintro ⟨K, hK⟩
    exact psiMeanSq_of_typeIIAtOne249 hK
  · rintro ⟨K, hK⟩
    exact ⟨2 * (K + 1024), typeIIAtOne_of_psiMeanSq249 hK⟩

/-- **The remaining Type-II target collapses to the ψ mean square at the
consumed parameters:** `TypeIIPieceL2Remaining249` implies the existential
`(1,1)` form, hence `∃ K, PsiMeanSqHyp166 K 2`. -/
theorem exists_atOne_of_typeIIPieceL2Remaining249 (h : TypeIIPieceL2Remaining249) :
    ∃ K : ℝ, TypeIIPieceL2AtOneHyp249 K 2 := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, typeIIPieceL2AtOne_of_hyp238 hK⟩

/-- **`TypeIIPieceL2Remaining249` in ψ-mean-square form (one direction):**
the remaining Type-II target implies `∃ K, PsiMeanSqHyp166 K 2` (already
recorded as `bvLevelSum_of_typeIIPieceL2Remaining249`; this is the precise
`(1,1)`-collapse form of it). -/
theorem psiMeanSq_of_typeIIPieceL2Remaining249 (h : TypeIIPieceL2Remaining249) :
    ∃ K : ℝ, PsiMeanSqHyp166 K 2 := by
  obtain ⟨K, hK⟩ := exists_atOne_of_typeIIPieceL2Remaining249 h
  exact psiMeanSq_of_typeIIAtOne249 hK

/-! ## 2. Units of `ZMod q` as naturals, and `ψ(X, χ)` as an AP sum -/

/-- The units of `ZMod q`, represented by naturals in `[1, q]`. -/
def unitsIcc (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 q).filter (fun a => a.Coprime q)

theorem mem_unitsIcc {q a : ℕ} :
    a ∈ unitsIcc q ↔ 1 ≤ a ∧ a ≤ q ∧ a.Coprime q := by
  constructor
  · intro h
    obtain ⟨hI, hc⟩ := Finset.mem_filter.mp h
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
    exact ⟨h1, h2, hc⟩
  · intro ⟨h1, h2, hc⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hc⟩

theorem lt_of_mem_unitsIcc {q a : ℕ} (hq : 2 ≤ q) (ha : a ∈ unitsIcc q) : a < q := by
  obtain ⟨h1, h2, hc⟩ := mem_unitsIcc.mp ha
  rcases lt_or_eq_of_le h2 with h | h
  · exact h
  · subst h
    exact absurd hc (by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self]
      omega)

/-- `#unitsIcc q = φ(q)` for `q ≥ 2`: `unitsIcc q` is `range q` filtered by
coprimality (the endpoints `0` and `q` are not coprime for `q ≥ 2`). -/
theorem card_unitsIcc {q : ℕ} (hq : 2 ≤ q) : (unitsIcc q).card = q.totient := by
  have heq : unitsIcc q = (Finset.range q).filter (fun a => q.Coprime a) := by
    ext a
    rw [mem_unitsIcc, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, hc⟩
      exact ⟨lt_of_mem_unitsIcc hq (mem_unitsIcc.mpr ⟨h1, h2, hc⟩),
        Nat.coprime_comm.mp hc⟩
    · rintro ⟨ha, hc⟩
      have h0 : a ≠ 0 := by
        rintro rfl
        rw [Nat.coprime_zero_right] at hc
        omega
      exact ⟨by omega, by omega, Nat.coprime_comm.mpr hc⟩
  rw [heq, ← Nat.totient_eq_card_coprime]

/-- **Reindexing `unitsIcc q` as the unit residues of `ZMod q`:**
`∑_{a ∈ unitsIcc q} g a = ∑_{r unit} g r`.  The bijection is `a ↦ (a : ZMod q)`,
with inverse `r ↦ r.val`. -/
theorem sum_unitsIcc_eq_sum_zmod {q : ℕ} [NeZero q] {A : Type*} [AddCommMonoid A]
    (g : ZMod q → A) (hq : 2 ≤ q) :
    ∑ a ∈ unitsIcc q, g (a : ZMod q)
      = ∑ r ∈ Finset.univ.filter (fun r : ZMod q => IsUnit r), g r := by
  refine Finset.sum_bij (fun a _ => (a : ZMod q)) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (ZMod.isUnit_iff_coprime a q).mpr (mem_unitsIcc.mp ha).2.2⟩
  · intro a ha b hb hab
    have halt : a < q := lt_of_mem_unitsIcc hq ha
    have hblt : b < q := lt_of_mem_unitsIcc hq hb
    have h := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt halt, ZMod.val_natCast_of_lt hblt] at h
  · intro r hr
    rw [Finset.mem_filter] at hr
    have hcop : r.val.Coprime q :=
      (ZMod.isUnit_iff_coprime r.val q).mp (by rw [ZMod.natCast_zmod_val]; exact hr.2)
    have hlt : r.val < q := ZMod.val_lt r
    have hne : r.val ≠ 0 := by
      rintro h0
      rw [h0, Nat.coprime_zero_left] at hcop
      omega
    refine ⟨r.val, mem_unitsIcc.mpr ⟨by omega, hlt.le, hcop⟩, ?_⟩
    exact ZMod.natCast_zmod_val r
  · intro a ha
    rfl

/-- **`ψ(X, χ)` as a sum over AP classes, at a prime level:**
`ψ(X, χ) = ∑_{a ∈ unitsIcc ℓ} χ(a)·ψ(X; ℓ, a)`.
Proof: expand `ψ(X; ℓ, a)` and exchange the two finite sums; for each `n`
exactly one `a` matches `n ≡ a (mod ℓ)` when `(n, ℓ) = 1`, and none otherwise
(while `χ(n) = 0`). -/
theorem psiChi_eq_sum_psiAP249 {ℓ X : ℕ} (hℓ : ℓ.Prime) (ψ : DirichletCharacter ℂ ℓ) :
    psiChi X ψ = ∑ a ∈ unitsIcc ℓ,
      ψ (a : ZMod ℓ) * (psiAP X ℓ a : ℂ) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact (1 < ℓ) := ⟨hℓ.one_lt⟩
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  have hper : ∀ n : ℕ,
      (∑ a ∈ unitsIcc ℓ,
        if n ≡ a [MOD ℓ] then ψ (a : ZMod ℓ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        else 0)
      = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod ℓ) := by
    intro n
    by_cases hn : n.Coprime ℓ
    · have hunit : IsUnit ((n : ZMod ℓ)) := (ZMod.isUnit_iff_coprime n ℓ).mpr hn
      have hmem : ((n : ZMod ℓ)).val ∈ unitsIcc ℓ := by
        rw [mem_unitsIcc]
        have hvalcop : ((n : ZMod ℓ)).val.Coprime ℓ :=
          (ZMod.isUnit_iff_coprime ((n : ZMod ℓ)).val ℓ).mp (by rwa [ZMod.natCast_zmod_val])
        have hvalne : ((n : ZMod ℓ)).val ≠ 0 := by
          intro h0
          apply hunit.ne_zero
          calc (n : ZMod ℓ) = (((n : ZMod ℓ)).val : ZMod ℓ) :=
                (ZMod.natCast_zmod_val _).symm
            _ = (0 : ZMod ℓ) := by rw [h0]; simp
        exact ⟨by omega, (ZMod.val_lt _).le, hvalcop⟩
      have hcong : n ≡ ((n : ZMod ℓ)).val [MOD ℓ] :=
        (ZMod.natCast_eq_natCast_iff n _ ℓ).mp (ZMod.natCast_zmod_val _).symm
      rw [Finset.sum_eq_single ((n : ZMod ℓ)).val]
      · rw [ite_eq_left hcong, ZMod.natCast_zmod_val]
        ring
      · intro b hb hne
        rw [ite_eq_right]
        intro hcongb
        apply hne
        have hblt : b < ℓ := lt_of_mem_unitsIcc hℓ2 hb
        have hbval : (b : ZMod ℓ).val = b := ZMod.val_natCast_of_lt hblt
        have heq : (b : ZMod ℓ) = (n : ZMod ℓ) :=
          (ZMod.natCast_eq_natCast_iff b n ℓ).mpr hcongb.symm
        rw [← hbval, heq]
      · intro hnot
        exact absurd hmem hnot
    · have hzero : ∀ b ∈ unitsIcc ℓ, ¬ n ≡ b [MOD ℓ] := by
        intro b hb hcong
        have hbunit : IsUnit ((b : ZMod ℓ)) :=
          (ZMod.isUnit_iff_coprime b ℓ).mpr (mem_unitsIcc.mp hb).2.2
        have hnunit : IsUnit ((n : ZMod ℓ)) := by
          have heq : (n : ZMod ℓ) = (b : ZMod ℓ) :=
            (ZMod.natCast_eq_natCast_iff n b ℓ).mpr hcong
          rw [heq]
          exact hbunit
        exact hn ((ZMod.isUnit_iff_coprime n ℓ).mp hnunit)
      rw [Finset.sum_eq_zero (fun b hb => ite_eq_right (hzero b hb))]
      have hnu : ¬ IsUnit (n : ZMod ℓ) := fun h => hn ((ZMod.isUnit_iff_coprime n ℓ).mp h)
      rw [MulChar.map_nonunit ψ hnu, mul_zero]
  calc psiChi X ψ
      = ∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod ℓ) := rfl
    _ = ∑ n ∈ Finset.Icc 1 X, ∑ a ∈ unitsIcc ℓ,
          if n ≡ a [MOD ℓ] then ψ (a : ZMod ℓ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        exact (hper n).symm
    _ = ∑ a ∈ unitsIcc ℓ, ∑ n ∈ Finset.Icc 1 X,
          if n ≡ a [MOD ℓ] then ψ (a : ZMod ℓ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          else 0 := Finset.sum_comm
    _ = ∑ a ∈ unitsIcc ℓ, ψ (a : ZMod ℓ) * (psiAP X ℓ a : ℂ) := by
        apply Finset.sum_congr rfl
        intro a _
        calc ∑ n ∈ Finset.Icc 1 X,
              (if n ≡ a [MOD ℓ] then ψ (a : ZMod ℓ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
              else 0)
            = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ≡ a [MOD ℓ]),
                ψ (a : ZMod ℓ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
                rw [Finset.sum_filter]
          _ = ψ (a : ZMod ℓ)
                * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ≡ a [MOD ℓ]),
                    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
                rw [Finset.mul_sum]
          _ = ψ (a : ZMod ℓ) * (psiAP X ℓ a : ℂ) := by
                rw [psiAP, Complex.ofReal_sum]

/-! ## 3. The BV max form suffices (wall memo B3) -/

/-- **The BV max-form input (named, open).**  There is a pointwise majorant
`M` of the AP deviation `|ψ(X; q, a) − X/φ(q)|` over coprime `a` on the
Perron-balance range `q ≤ levelCut172 X`, whose `ℓ¹` sum over levels is
`C·X/log²X`.  This is the classical Bombieri–Vinogradov theorem in max form
(weaker in the range bookkeeping, same strength in the sup norm); it is a
named `Prop`, never an axiom. -/
def BVMaxMajorantHyp (C : ℝ) : Prop :=
  ∃ M : ℕ → ℕ → ℝ,
    (∀ X q a, 2 ≤ X → q ∈ Finset.Icc 2 (levelCut172 X) → a.Coprime q →
      |psiAP X q a - (X : ℝ) / (q.totient : ℝ)| ≤ M X q) ∧
    (∀ X, 2 ≤ X →
      (∑ q ∈ Finset.Icc 2 (levelCut172 X), M X q) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)

/-- At a prime level `ℓ`, the principal character is not primitive. -/
theorem ne_one_of_primitive_prime249 {ℓ : ℕ} [NeZero ℓ] {ψ : DirichletCharacter ℂ ℓ}
    (hℓ : ℓ.Prime) (hψ : ψ.IsPrimitive) : ψ ≠ 1 := by
  intro h1
  rw [h1, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hψ
  have := hℓ.two_le
  omega

/-- **Per-character bound from the max form:** for a non-principal character
`ψ` mod a prime `ℓ`, `‖ψ(X, ψ)‖ ≤ φ(ℓ)·M`, from
`ψ(X, ψ) = ∑_a ψ(a)ψ(X; ℓ, a)`, `∑_a ψ(a) = 0` and `|ψ(X; ℓ, a) − X/φ| ≤ M`. -/
theorem norm_psiChi_le_of_max249 {ℓ X : ℕ} (hℓ : ℓ.Prime) {M : ℝ}
    (hM : ∀ a : ℕ, a.Coprime ℓ → |psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)| ≤ M)
    {ψ : DirichletCharacter ℂ ℓ} (hψ : ψ ≠ 1) :
    ‖psiChi X ψ‖ ≤ (ℓ.totient : ℝ) * M := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact (1 < ℓ) := ⟨hℓ.one_lt⟩
  have hsum0 : (∑ a ∈ unitsIcc ℓ, ψ (a : ZMod ℓ)) = 0 := by
    rw [sum_unitsIcc_eq_sum_zmod (fun r : ZMod ℓ => ψ r) hℓ.two_le]
    have h2 : (∑ r ∈ Finset.univ.filter (fun r : ZMod ℓ => IsUnit r), ψ r)
        = ∑ r : ZMod ℓ, ψ r := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : IsUnit r
      · rw [ite_eq_left hr]
      · rw [ite_eq_right hr, MulChar.map_nonunit ψ hr]
    rw [h2]
    exact MulChar.sum_eq_zero_of_ne_one hψ
  have hmain : psiChi X ψ = ∑ a ∈ unitsIcc ℓ,
      ψ (a : ZMod ℓ) * ((psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ) : ℝ) : ℂ) := by
    rw [psiChi_eq_sum_psiAP249 hℓ ψ]
    have hX0 : ∀ a : ℕ, ψ (a : ZMod ℓ) * ((psiAP X ℓ a : ℝ) : ℂ)
        = ψ (a : ZMod ℓ) * ((psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ) : ℝ) : ℂ)
          + ψ (a : ZMod ℓ) * ((X : ℝ) / (ℓ.totient : ℝ) : ℂ) := by
      intro a
      have hsplit : ((psiAP X ℓ a : ℝ) : ℂ)
          = ((psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ) : ℝ) : ℂ)
            + ((X : ℝ) / (ℓ.totient : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hsplit, mul_add]
    calc ∑ a ∈ unitsIcc ℓ, ψ (a : ZMod ℓ) * (psiAP X ℓ a : ℂ)
        = ∑ a ∈ unitsIcc ℓ, (ψ (a : ZMod ℓ)
              * ((psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ) : ℝ) : ℂ)
            + ψ (a : ZMod ℓ) * ((X : ℝ) / (ℓ.totient : ℝ) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro a _
          exact hX0 a
      _ = ∑ a ∈ unitsIcc ℓ,
            ψ (a : ZMod ℓ) * ((psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ) : ℝ) : ℂ)
            + ((X : ℝ) / (ℓ.totient : ℝ) : ℂ) * ∑ a ∈ unitsIcc ℓ, ψ (a : ZMod ℓ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ = ∑ a ∈ unitsIcc ℓ,
            ψ (a : ZMod ℓ) * ((psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ) : ℝ) : ℂ) := by
          rw [hsum0, mul_zero, add_zero]
  rw [hmain]
  calc ‖∑ a ∈ unitsIcc ℓ,
        ψ (a : ZMod ℓ) * ((psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ a ∈ unitsIcc ℓ,
          ‖ψ (a : ZMod ℓ) * ((psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a ∈ unitsIcc ℓ, M := by
        apply Finset.sum_le_sum
        intro a ha
        have hcop : a.Coprime ℓ := (mem_unitsIcc.mp ha).2.2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖ψ (a : ZMod ℓ)‖ ≤ 1 := ψ.norm_le_one _
        calc ‖ψ (a : ZMod ℓ)‖ * |psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)|
            ≤ 1 * M := mul_le_mul h1 (hM a hcop) (abs_nonneg _) (by norm_num)
          _ = M := one_mul M
    _ = (ℓ.totient : ℝ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul, card_unitsIcc hℓ.two_le]

/-- **The BV max form implies the BV level sum (wall memo B3):**
`BVMaxMajorantHyp C → BVLevelSum183 C primT219`.

Per prime level `ℓ` and primitive `ψ`: `‖ψ(X, ψ)‖ ≤ φ(ℓ)M(ℓ)`; summing over the
`≤ φ(ℓ)` primitive characters gives `primCharSum ≤ φ²M`, hence
`ℓ⁻¹·primT219 ≤ M`; sum over `apLevels183 X ⊆ Icc 2 (levelCut172 X)`. -/
theorem bvLevelSum183_of_bvMaxMajorant {C : ℝ} (h : BVMaxMajorantHyp C) :
    BVLevelSum183 C primT219 := by
  obtain ⟨M, hM, hMsum⟩ := h
  intro X
  by_cases hX2 : 2 ≤ X
  · have hper : ∀ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ ≤ M X ℓ := by
      intro ℓ hℓ
      have hℓp : ℓ.Prime := prime_of_mem_apLevels183 hℓ
      have hℓ3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓ
      have hℓcut : ℓ ≤ levelCut172 X :=
        (Finset.mem_Icc.mp (apLevels183_subset_Icc183 X hℓ)).2
      have hℓmem : ℓ ∈ Finset.Icc 2 (levelCut172 X) :=
        Finset.mem_Icc.mpr ⟨by omega, hℓcut⟩
      have : NeZero ℓ := ⟨hℓp.ne_zero⟩
      have hφeq : (ℓ.totient : ℝ) = (ℓ : ℝ) - 1 := by
        rw [Nat.totient_prime hℓp, Nat.cast_sub hℓp.one_le]
        norm_num
      have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
      have hℓ1pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
      have hMnn : 0 ≤ M X ℓ :=
        (abs_nonneg _).trans (hM X ℓ 1 hX2 hℓmem (Nat.coprime_one_left ℓ))
      have hchar : primCharSum219 X ℓ ≤ (ℓ.totient : ℝ) * ((ℓ.totient : ℝ) * M X ℓ) := by
        unfold primCharSum219
        calc ∑ ψ ∈ Finset.univ.filter
              (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive), ‖psiChi X ψ‖
            ≤ ∑ ψ ∈ Finset.univ.filter
                (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
                (ℓ.totient : ℝ) * M X ℓ := by
              apply Finset.sum_le_sum
              intro ψ hψ
              exact norm_psiChi_le_of_max249 hℓp (fun a ha => hM X ℓ a hX2 hℓmem ha)
                (ne_one_of_primitive_prime249 hℓp (Finset.mem_filter.mp hψ).2)
          _ = ((Finset.univ.filter
                (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ)
                * ((ℓ.totient : ℝ) * M X ℓ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (ℓ.totient : ℝ) * ((ℓ.totient : ℝ) * M X ℓ) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              calc ((Finset.univ.filter
                    (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ)
                  ≤ (Fintype.card (DirichletCharacter ℂ ℓ) : ℝ) := by
                    exact_mod_cast Finset.card_filter_le
                      (Finset.univ) (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)
                _ = (ℓ.totient : ℝ) := by
                    rw [Fintype.card_eq_nat_card,
                      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      have hle : (ℓ.totient : ℝ) * ((ℓ.totient : ℝ) * M X ℓ)
          ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) * M X ℓ := by
        rw [hφeq]
        nlinarith [hMnn, hℓ1pos]
      have hT : primT219 X ℓ = primCharSum219 X ℓ / ((ℓ : ℝ) - 1) := rfl
      calc (ℓ : ℝ)⁻¹ * primT219 X ℓ
          = primCharSum219 X ℓ / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
              rw [hT]
              field_simp
          _ ≤ ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * M X ℓ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) :=
              div_le_div_of_nonneg_right (hchar.trans hle) (by positivity)
          _ = M X ℓ := by
              rw [div_eq_iff (by positivity)]
              ring
    calc ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ
        ≤ ∑ ℓ ∈ apLevels183 X, M X ℓ := Finset.sum_le_sum hper
      _ ≤ ∑ q ∈ Finset.Icc 2 (levelCut172 X), M X q := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro ℓ hℓ
            exact Finset.mem_Icc.mpr
              ⟨by have := three_le_of_mem_apLevels183 hℓ; omega,
                (Finset.mem_Icc.mp (apLevels183_subset_Icc183 X hℓ)).2⟩
          · intro q hq _
            exact (abs_nonneg _).trans (hM X q 1 hX2 hq (Nat.coprime_one_left q))
      _ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hMsum X hX2
  · have hempty : apLevels183 X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      have h3 := three_le_of_mem_apLevels183 hℓ
      have hX := (mem_apLevels183.mp hℓ).2.1
      omega
    rw [hempty, Finset.sum_empty]
    have hXle : X ≤ 1 := by omega
    interval_cases X
    · simp
    · simp

/-! ## 4. The AP second moment reduces the BV level sum (wall memo B2) -/

/-- **AP second moment at the Perron-balance range (BDH strength)**, named and
open: the second moment of the deviation `ψ(X; q, a) − X/φ(q)` over the reduced
residues of all `q ≤ levelCut172 X` is at most `C·X²/log⁴X`.  This is the
Barban–Davenport–Halberstam theorem in the range `Q ≤ √X/(log X)³`; it is a
named `Prop`, never an axiom. -/
def APSecMomentHyp (C : ℝ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    (∑ q ∈ Finset.Icc 2 (levelCut172 X),
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => a.Coprime q),
        (psiAP X q a - (X : ℝ) / (q.totient : ℝ)) ^ 2)
      ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4

/-- **Parseval at a prime level:** `∑_χ ‖ψ(X, χ)‖² = φ(ℓ)·∑_{a ∈ unitsIcc ℓ} ψ(X; ℓ, a)²`,
from Phase 131's `parseval_general` and the reindexing of unit classes
(`sum_unitsIcc_eq_sum_zmod`). -/
theorem sum_psiChi_norm_sq_eq249 {ℓ X : ℕ} (hℓ : ℓ.Prime) :
    (∑ χ : DirichletCharacter ℂ ℓ, ‖psiChi X χ‖ ^ 2)
      = (ℓ.totient : ℝ) *
        ∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a) ^ 2 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hLHS : (∑ χ : DirichletCharacter ℂ ℓ, ‖psiChi X χ‖ ^ 2)
      = ∑ χ : DirichletCharacter ℂ ℓ,
        ‖∑ n ∈ Finset.Icc 1 X,
          (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) n * χ (n : ZMod ℓ)‖ ^ 2 :=
    rfl
  rw [hLHS, parseval_general]
  congr 1
  rw [← Finset.sum_filter]
  rw [← sum_unitsIcc_eq_sum_zmod (g := fun r : ZMod ℓ =>
    ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod ℓ) = r),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ^ 2) hℓ.two_le]
  apply Finset.sum_congr rfl
  intro a ha
  have hfilter : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod ℓ) = (a : ZMod ℓ))
      = (Finset.Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD ℓ]) := by
    apply Finset.filter_congr
    intro n _
    exact ZMod.natCast_eq_natCast_iff n a ℓ
  rw [hfilter]
  have hcast : ((psiAP X ℓ a : ℝ) : ℂ)
      = ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD ℓ]),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    rw [psiAP, Complex.ofReal_sum]
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The principal character sum is the AP sum:**
`∑_{a ∈ unitsIcc ℓ} ψ(X; ℓ, a) = ψ(X, 1)` (as a real, cast to `ℂ`), from
`psiChi_eq_sum_psiAP249` at `χ = 1` and `1(a) = 1` on units. -/
theorem psiChi_one_eq_sum_psiAP249 {ℓ X : ℕ} (hℓ : ℓ.Prime) :
    ((∑ a ∈ unitsIcc ℓ, psiAP X ℓ a : ℝ) : ℂ)
      = psiChi X (1 : DirichletCharacter ℂ ℓ) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rw [psiChi_eq_sum_psiAP249 hℓ (1 : DirichletCharacter ℂ ℓ), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hunit : IsUnit (a : ZMod ℓ) := (ZMod.isUnit_iff_coprime a ℓ).mpr (mem_unitsIcc.mp ha).2.2
  rw [MulChar.one_apply hunit, one_mul]

/-- **Per-level bound: `primT219 ≤ √(AP second moment)`.**  With
`E = ∑_{a ∈ unitsIcc ℓ} (ψ(X; ℓ, a) − X/φ)²`:
Cauchy–Schwarz over the primitive characters, `∑_χ ‖ψ(X, χ)‖² = φ·∑ ψ(X; ℓ, a)²`
(`sum_psiChi_norm_sq_eq249`), the exact principal-character split
`∑_{χ≠1} ‖ψ(X, χ)‖² = φ·E − (S − X)² ≤ φ·E` with `S = ∑_a ψ(X; ℓ, a)`
(`psiChi_one_eq_sum_psiAP249`), and `#prim ≤ φ`. -/
theorem primT219_le_sqrt_apDevSq249 {ℓ X : ℕ} (hℓ : ℓ.Prime) :
    primT219 X ℓ ≤ Real.sqrt (∑ a ∈ unitsIcc ℓ,
      (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hφpos : (0 : ℝ) < (ℓ.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hℓ.pos
  have hφeq : (ℓ.totient : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.totient_prime hℓ, Nat.cast_sub hℓ.one_le]
    norm_num
  set S : ℝ := ∑ a ∈ unitsIcc ℓ, psiAP X ℓ a with hSdef
  set Sq : ℝ := ∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a) ^ 2 with hSqdef
  set E : ℝ := ∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2 with hEdef
  have hEnn : 0 ≤ E := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hcard : ((unitsIcc ℓ).card : ℝ) = (ℓ.totient : ℝ) := by
    rw [card_unitsIcc hℓ.two_le]
  -- the exact expansion of `φ·E`
  have hEexp : (ℓ.totient : ℝ) * E
      = (ℓ.totient : ℝ) * Sq - 2 * (X : ℝ) * S + (X : ℝ) ^ 2 := by
    have hterm : ∀ a ∈ unitsIcc ℓ,
        (ℓ.totient : ℝ) * (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2
          = (ℓ.totient : ℝ) * (psiAP X ℓ a) ^ 2 - 2 * (X : ℝ) * psiAP X ℓ a
            + (X : ℝ) ^ 2 / (ℓ.totient : ℝ) := by
      intro a _
      field_simp
      ring
    calc (ℓ.totient : ℝ) * E
        = ∑ a ∈ unitsIcc ℓ,
            (ℓ.totient : ℝ) * (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2 := by
          rw [hEdef, Finset.mul_sum]
      _ = ∑ a ∈ unitsIcc ℓ, ((ℓ.totient : ℝ) * (psiAP X ℓ a) ^ 2
            - 2 * (X : ℝ) * psiAP X ℓ a + (X : ℝ) ^ 2 / (ℓ.totient : ℝ)) :=
          Finset.sum_congr rfl hterm
      _ = (ℓ.totient : ℝ) * Sq - 2 * (X : ℝ) * S
            + ((unitsIcc ℓ).card : ℝ) * ((X : ℝ) ^ 2 / (ℓ.totient : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hSqdef, hSdef, Finset.sum_const, nsmul_eq_mul]
      _ = (ℓ.totient : ℝ) * Sq - 2 * (X : ℝ) * S + (X : ℝ) ^ 2 := by
          have hdiv : (ℓ.totient : ℝ) * ((X : ℝ) ^ 2 / (ℓ.totient : ℝ)) = (X : ℝ) ^ 2 := by
            rw [mul_comm (ℓ.totient : ℝ) ((X : ℝ) ^ 2 / (ℓ.totient : ℝ)),
              div_mul_cancel₀ _ hφpos.ne']
          rw [hcard, hdiv]
  -- the second moment over non-principal characters is `φ·E − (S−X)² ≤ φ·E`
  have hχ : (∑ χ : DirichletCharacter ℂ ℓ, ‖psiChi X χ‖ ^ 2)
      = (ℓ.totient : ℝ) * Sq := by
    rw [hSqdef]
    exact sum_psiChi_norm_sq_eq249 hℓ
  have hone : ‖psiChi X (1 : DirichletCharacter ℂ ℓ)‖ ^ 2 = S ^ 2 := by
    rw [← psiChi_one_eq_sum_psiAP249 hℓ, hSdef, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have hErase : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ ℓ),
      ‖psiChi X χ‖ ^ 2) ≤ (ℓ.totient : ℝ) * E := by
    have hsplit : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ ℓ),
        ‖psiChi X χ‖ ^ 2)
        = (∑ χ : DirichletCharacter ℂ ℓ, ‖psiChi X χ‖ ^ 2)
          - ‖psiChi X (1 : DirichletCharacter ℂ ℓ)‖ ^ 2 := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (DirichletCharacter ℂ ℓ))
        (fun χ => ‖psiChi X χ‖ ^ 2) (Finset.mem_univ 1)
      linarith
    rw [hsplit, hχ, hone]
    have hrw : (ℓ.totient : ℝ) * Sq - S ^ 2 = (ℓ.totient : ℝ) * E - (S - (X : ℝ)) ^ 2 := by
      rw [hEexp]
      ring
    rw [hrw]
    nlinarith [sq_nonneg (S - (X : ℝ))]
  -- Cauchy–Schwarz over the primitive characters
  have h1prim : ¬ (1 : DirichletCharacter ℂ ℓ).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
    have := hℓ.two_le
    omega
  have hprim : (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
      ‖psiChi X ψ‖ ^ 2) ≤ (ℓ.totient : ℝ) * E := by
    have heq : (∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ ℓ),
        (if ψ.IsPrimitive then ‖psiChi X ψ‖ ^ 2 else 0))
        = ∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ ℓ), ‖psiChi X ψ‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro ψ hψ
      rw [Finset.mem_erase] at hψ
      rw [ite_eq_left (isPrimitive_of_ne_one_prime hℓ hψ.1)]
    rw [Finset.sum_filter,
      ← Finset.sum_erase_add (Finset.univ : Finset (DirichletCharacter ℂ ℓ))
        (fun ψ => if ψ.IsPrimitive then ‖psiChi X ψ‖ ^ 2 else 0) (Finset.mem_univ 1),
      ite_eq_right h1prim, add_zero, heq]
    exact hErase
  have hCS : (primCharSum219 X ℓ) ^ 2
      ≤ ((ℓ.totient : ℝ) * E) * (ℓ.totient : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive))
      (fun ψ => ‖psiChi X ψ‖) (fun _ => (1 : ℝ))
    have h1 : (∑ ψ ∈ Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive), ‖psiChi X ψ‖ * 1) ^ 2
        ≤ ((ℓ.totient : ℝ) * E) * (ℓ.totient : ℝ) := by
      refine hcs.trans ?_
      have hcardprim : ((Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) ≤ (ℓ.totient : ℝ) := by
        calc ((Finset.univ.filter
              (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ)
            ≤ (Fintype.card (DirichletCharacter ℂ ℓ) : ℝ) := by
              exact_mod_cast Finset.card_filter_le
                (Finset.univ) (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)
          _ = (ℓ.totient : ℝ) := by
              rw [Fintype.card_eq_nat_card,
                DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      calc (∑ ψ ∈ Finset.univ.filter
              (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive), ‖psiChi X ψ‖ ^ 2)
            * (∑ _ψ ∈ Finset.univ.filter
              (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive), (1 : ℝ) ^ 2)
          = (∑ ψ ∈ Finset.univ.filter
              (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive), ‖psiChi X ψ‖ ^ 2)
            * ((Finset.univ.filter
              (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) := by
              simp
        _ ≤ ((ℓ.totient : ℝ) * E) * (ℓ.totient : ℝ) :=
              mul_le_mul hprim hcardprim (by positivity) (by positivity)
    simpa [primCharSum219] using h1
  -- conclude
  have hsqrt : primCharSum219 X ℓ
      ≤ Real.sqrt ((ℓ.totient : ℝ) * E) * Real.sqrt (ℓ.totient : ℝ) := by
    have h0 : (0 : ℝ) ≤ primCharSum219 X ℓ := primCharSum219_nonneg X ℓ
    have h := Real.sqrt_le_sqrt hCS
    rwa [Real.sqrt_sq h0, Real.sqrt_mul (by positivity)] at h
  rw [primT219]
  calc primCharSum219 X ℓ / ((ℓ : ℝ) - 1)
      ≤ (Real.sqrt ((ℓ.totient : ℝ) * E) * Real.sqrt (ℓ.totient : ℝ)) / ((ℓ : ℝ) - 1) :=
        div_le_div_of_nonneg_right hsqrt (by rw [← hφeq]; exact hφpos.le)
    _ = Real.sqrt E := by
        rw [← hφeq]
        have h : Real.sqrt ((ℓ.totient : ℝ) * E) * Real.sqrt (ℓ.totient : ℝ)
            = Real.sqrt E * (ℓ.totient : ℝ) := by
          rw [Real.sqrt_mul hφpos.le]
          calc Real.sqrt (ℓ.totient : ℝ) * Real.sqrt E * Real.sqrt (ℓ.totient : ℝ)
              = Real.sqrt E * (Real.sqrt (ℓ.totient : ℝ) * Real.sqrt (ℓ.totient : ℝ)) := by
                ring
            _ = Real.sqrt E * (ℓ.totient : ℝ) := by rw [Real.mul_self_sqrt hφpos.le]
        rw [h, mul_div_cancel_right₀ _ hφpos.ne']

/-- **The AP second moment implies the BV level sum (wall memo B2):**
`APSecMomentHyp C` (`C ≥ 0`) implies `BVLevelSum183 (2√C) primT219`.

Per level `primT219 ≤ √E_ℓ` (`primT219_le_sqrt_apDevSq249`); Cauchy–Schwarz over
`apLevels183 X` with `∑ 1/ℓ² ≤ 1` and the second moment `∑ E_ℓ ≤ C·X²/log⁴X`
gives `∑ ℓ⁻¹·primT219 ≤ √C·X/log²X ≤ 2√C·X/log²X`. -/
theorem bvLevelSum183_of_apSecMoment {C : ℝ} (hC : 0 ≤ C) (h : APSecMomentHyp C) :
    BVLevelSum183 (2 * Real.sqrt C) primT219 := by
  intro X
  by_cases hX2 : 2 ≤ X
  · have hlogpos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    -- the second moment over the ap-levels
    have hEsum : (∑ ℓ ∈ apLevels183 X,
        ∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2)
        ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (h X hX2)
      · intro ℓ hℓ
        exact Finset.mem_Icc.mpr
          ⟨by have := three_le_of_mem_apLevels183 hℓ; omega,
            (Finset.mem_Icc.mp (apLevels183_subset_Icc183 X hℓ)).2⟩
      · intro q _ _
        exact Finset.sum_nonneg fun a _ => sq_nonneg _
    -- Cauchy–Schwarz over levels, with `∑ 1/ℓ² ≤ 1`
    have hsum_inv_sq : (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ)⁻¹) ^ 2) ≤ 1 := by
      have h1 : (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ)⁻¹) ^ 2)
          ≤ ∑ ℓ ∈ Finset.Icc 3 (levelCut172 X), ((ℓ : ℝ)⁻¹) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (apLevels183_subset_Icc183 X)
          (fun ℓ _ _ => by positivity)
      have h2 : (∑ ℓ ∈ Finset.Icc 3 (levelCut172 X), ((ℓ : ℝ)⁻¹) ^ 2) ≤ 1 := by
        have h3 := sum_inv_sq_le (y₀ := 2) (M := levelCut172 X) (by norm_num)
        have heq : (∑ ℓ ∈ Finset.Icc 3 (levelCut172 X), ((ℓ : ℝ)⁻¹) ^ 2)
            = ∑ ℓ ∈ Finset.Icc (2 + 1) (levelCut172 X), (1 : ℝ) / (ℓ : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro ℓ _
          rw [inv_pow, one_div]
        rw [heq]
        linarith
      exact h1.trans h2
    have hCSsum : (∑ ℓ ∈ apLevels183 X,
          (ℓ : ℝ)⁻¹ * Real.sqrt (∑ a ∈ unitsIcc ℓ,
            (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2)) ^ 2
        ≤ (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (apLevels183 X)
        (fun ℓ => (ℓ : ℝ)⁻¹)
        (fun ℓ => Real.sqrt (∑ a ∈ unitsIcc ℓ,
          (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2))
      have hsqrtsq : (∑ ℓ ∈ apLevels183 X,
            (Real.sqrt (∑ a ∈ unitsIcc ℓ,
              (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2)) ^ 2)
          = ∑ ℓ ∈ apLevels183 X,
              ∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2 := by
        rw [Finset.sum_congr rfl (fun ℓ _ => Real.sq_sqrt
          (Finset.sum_nonneg fun a _ => sq_nonneg _))]
      rw [hsqrtsq] at hcs
      refine hcs.trans ?_
      have hE : (0 : ℝ) ≤ ∑ ℓ ∈ apLevels183 X,
          ∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun a _ => sq_nonneg _
      calc (∑ i ∈ apLevels183 X, ((i : ℝ)⁻¹) ^ 2)
            * ∑ ℓ ∈ apLevels183 X,
              ∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2
          ≤ 1 * ∑ ℓ ∈ apLevels183 X,
              ∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hsum_inv_sq hE
        _ = ∑ ℓ ∈ apLevels183 X,
              ∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2 := one_mul _
        _ ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := hEsum
    have hsqrt_le : (∑ ℓ ∈ apLevels183 X,
          (ℓ : ℝ)⁻¹ * Real.sqrt (∑ a ∈ unitsIcc ℓ,
            (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2))
        ≤ Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have hsq : (Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2
          = C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hC, ← pow_mul]
      have h0 : (0 : ℝ) ≤ Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        div_nonneg (mul_nonneg (Real.sqrt_nonneg C) hXnn) (by positivity)
      calc (∑ ℓ ∈ apLevels183 X,
            (ℓ : ℝ)⁻¹ * Real.sqrt (∑ a ∈ unitsIcc ℓ,
              (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2))
          = Real.sqrt ((∑ ℓ ∈ apLevels183 X,
              (ℓ : ℝ)⁻¹ * Real.sqrt (∑ a ∈ unitsIcc ℓ,
                (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2)) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun ℓ _ => by positivity)).symm
        _ ≤ Real.sqrt (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) := Real.sqrt_le_sqrt hCSsum
        _ = Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by rw [← hsq, Real.sqrt_sq h0]
    -- per-level comparison with `primT219`
    have hper : (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ)
        ≤ ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * Real.sqrt (∑ a ∈ unitsIcc ℓ,
            (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2) :=
      Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_mul_of_nonneg_left (primT219_le_sqrt_apDevSq249 (prime_of_mem_apLevels183 hℓ))
          (by positivity)
    -- the final constant
    have hconst : Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        ≤ 2 * Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have h0 : (0 : ℝ) ≤ Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        div_nonneg (mul_nonneg (Real.sqrt_nonneg C) hXnn) (by positivity)
      have h1 : Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          ≤ 2 * (Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
        nlinarith
      calc Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          ≤ 2 * (Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := h1
        _ = 2 * Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
    exact hper.trans (hsqrt_le.trans hconst)
  · have hempty : apLevels183 X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      have h3 := three_le_of_mem_apLevels183 hℓ
      have hX := (mem_apLevels183.mp hℓ).2.1
      omega
    rw [hempty, Finset.sum_empty]
    have hXle : X ≤ 1 := by omega
    interval_cases X
    · simp
    · simp

/-- **Existential corollary:** if some `C ≥ 0` satisfies the AP second moment,
then `∃ C', BVLevelSum183 C' primT219`. -/
theorem exists_bvLevelSum183_of_apSecMoment (h : ∃ C : ℝ, 0 ≤ C ∧ APSecMomentHyp C) :
    ∃ C' : ℝ, BVLevelSum183 C' primT219 := by
  obtain ⟨C, hC, hAC⟩ := h
  exact ⟨2 * Real.sqrt C, bvLevelSum183_of_apSecMoment hC hAC⟩

end ProofGen.Erdos479
