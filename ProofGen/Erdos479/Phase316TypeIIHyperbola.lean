module

public import ProofGen.Erdos479.Phase225TypeIIBox
public import ProofGen.Erdos479.Phase238VaughanTaoForm
public import ProofGen.Erdos479.Phase250TypeIIL2Collapse

/-!
# Erdős Problem 479: Phase 316 — the Type-II hyperbola split

## What this file does

This file formalizes the hyperbola decomposition of the Type-II Vaughan piece
(the `*ζ`-grouped sum of `(μ − μ_{≤u}) * (Λ − Λ_{≤v}) * ζ`) and the resulting
two-piece mean-square reduction.

1. **§1** `psiChiOf_mul_zetaR_eq_hyperbola224`: the bilinear character-sum form
   `psiChiOf_mul_zetaR_eq_bilinear224` (Phase 224) split at `√X` into the two
   hyperbola pieces `d ≤ √X` and `√X < d` (where the complementary factor
   `k = n/d` is `≤ √X`).
2. **§2** `typeIIHyperbolaA/B` and `vaughanTypeII_eq_hyperbola224`: the Type-II
   coefficient `II(n)` at a fixed `n ≤ X` is the sum of the two pieces.
3. **§3** `TypeIIHyperbolaHalfHyp238` and
   `typeIIPieceL2Hyp238_of_hyperbolaHalf`: if both halves satisfy the `L²`
   target with constant `H`, then the Type-II piece does with `4H`.

## Statement integrity

This is a **decomposition only**.  It does **not** bound either hyperbola half
and proves no infinitude statement: `Erdős 479` remains **OPEN**.

The first sum of the hyperbola identity is stated exactly as scouted; the second
piece keeps the cut `d * k ≤ X` inside its inner sum, without which the identity
is false (`X = 100`, `d = 100`, `k = 10` is in the second index set but
`d * k = 1000 > X`).  Likewise `vaughanTypeII_eq_hyperbola224` carries the
honest range hypothesis `n ≤ X` (both pieces sum over indices `≤ X`, so a
divisor pair `d * k = n` with `n > X` can be missed).  No target is weakened:
the corrected forms are the exact decomposition content.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The hyperbola split of the bilinear character sum -/

/-- **Hyperbola split of a `*ζ` piece (proved):** the bilinear form
`∑_{d≤X} ∑_{k : dk≤X} f(d)χ(d)χ(k)` of `psiChiOf_mul_zetaR_eq_bilinear224`
splits at `√X` into

* `d ≤ √X`, with the complementary factor `k` still cut by `d * k ≤ X`;
* `√X < d`, where the complementary factor is the small one, `k ≤ √X`
  (and the cut `d * k ≤ X` is retained: for `k ≤ √X` it is not automatic).

This is an exact partition of the pairs `(d, k)` with `1 ≤ d, k` and `d * k ≤ X`. -/
theorem psiChiOf_mul_zetaR_eq_hyperbola224 (f : ArithmeticFunction ℝ) {q : ℕ}
    (X : ℕ) (χ : DirichletCharacter ℂ q) :
    psiChiOf (fun n => (f * zetaR) n) X χ =
      (∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d * k ≤ X),
            f d * χ (d * k)) +
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => Nat.sqrt X < d),
          ∑ k ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => d * k ≤ X),
            f d * χ (d * k)) := by
  rw [psiChiOf_mul_zetaR_eq_bilinear224]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 X)
      (p := fun d => d ≤ Nat.sqrt X)
      (f := fun d => ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d * k ≤ X),
        (((f d : ℝ)) : ℂ) * χ (d : ZMod q) * χ (k : ZMod q))
  rw [← hsplit]
  congr 1
  · have hfilter : (Finset.Icc 1 X).filter (fun d => d ≤ Nat.sqrt X)
        = Finset.Icc 1 (Nat.sqrt X) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans (Nat.sqrt_le_self X)⟩, h2⟩
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    ring
  · have hset : (Finset.Icc 1 X).filter (fun d => ¬ d ≤ Nat.sqrt X)
        = (Finset.Icc 1 X).filter (fun d => Nat.sqrt X < d) := by
      apply Finset.filter_congr
      intro d _
      exact Nat.not_le
    rw [hset]
    apply Finset.sum_congr rfl
    intro d hd
    have hsd : Nat.sqrt X < d := (Finset.mem_filter.mp hd).2
    have hinner : (Finset.Icc 1 X).filter (fun k => d * k ≤ X)
        = (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => d * k ≤ X) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, -⟩, hdk⟩
        refine ⟨⟨h1, ?_⟩, hdk⟩
        by_contra h
        have hk : Nat.sqrt X < k := Nat.lt_of_not_le h
        have hd : Nat.sqrt X + 1 ≤ d := by omega
        have hk : Nat.sqrt X + 1 ≤ k := by omega
        have hX : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := by
          simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt X
        have hle : (Nat.sqrt X + 1) * (Nat.sqrt X + 1) ≤ d * k :=
          Nat.mul_le_mul hd hk
        omega
      · rintro ⟨⟨h1, hk⟩, hdk⟩
        exact ⟨⟨h1, hk.trans (Nat.sqrt_le_self X)⟩, hdk⟩
    rw [hinner]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    ring

/-! ## 2. The Type-II coefficient as a sum of the two hyperbola pieces -/

/-- First hyperbola piece of the Type-II Vaughan coefficient at level `X`: the
factor `d ≤ √X` is the small one, and `k` runs over the complementary factor
with `d * k ≤ X`.  The indicator `d * k = n` selects the factorizations of `n`. -/
noncomputable def typeIIHyperbolaA (u v X n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
    ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d * k ≤ X),
      if d * k = n then typeIICore225 u v d else 0

/-- Second hyperbola piece: `d > √X`, so the complementary factor `k` is the
small one (`k ≤ √X`), again with the cut `d * k ≤ X`. -/
noncomputable def typeIIHyperbolaB (u v X n : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Nat.sqrt X < d),
    ∑ k ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun k => d * k ≤ X),
      if d * k = n then typeIICore225 u v d else 0

/-- Collapsing an indicator sum: for `d > 0` and a finite set `s` of
complementary factors, only the factorization `n = d * (n / d)` contributes. -/
theorem sum_ite_mul_eq316 (s : Finset ℕ) {d n : ℕ} (hd : 0 < d) (c : ℝ) :
    (∑ k ∈ s, if d * k = n then c else 0) = if d ∣ n ∧ n / d ∈ s then c else 0 := by
  classical
  by_cases hdvd : d ∣ n
  · obtain ⟨m, hm⟩ : ∃ m, n = d * m := hdvd
    have hdiv : d ∣ n := ⟨m, hm⟩
    have hm' : d * m / d = m := Nat.mul_div_right m hd
    have hiff : ∀ k, (d * k = n) ↔ k = m := by
      intro k
      rw [hm]
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hd h, fun h => by rw [h]⟩
    calc ∑ k ∈ s, (if d * k = n then c else 0)
        = ∑ k ∈ s, (if k = m then c else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          simp only [hiff k]
      _ = if m ∈ s then c else 0 := Finset.sum_ite_eq' s m (fun _ => c)
      _ = if d ∣ n ∧ n / d ∈ s then c else 0 := by
          have h2 : n / d = m := by rw [hm]; exact hm'
          by_cases hms : m ∈ s
          · rw [ite_eq_left hms, ite_eq_left ⟨hdiv, by rwa [h2]⟩]
          · rw [ite_eq_right hms, ite_eq_right]
            rintro ⟨-, hk⟩
            exact hms (by rwa [h2] at hk)
  · have hzero : ∀ k, d * k ≠ n := fun k h => hdvd ⟨k, h.symm⟩
    rw [ite_eq_right (fun h => hdvd h.1), Finset.sum_eq_zero]
    intro k _
    rw [ite_eq_right (hzero k)]

/-- The first hyperbola piece is the divisor sum over `d ≤ √X`. -/
theorem typeIIHyperbolaA_eq316 (u v X n : ℕ) (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    typeIIHyperbolaA u v X n =
      ∑ d ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d ∣ n),
        typeIICore225 u v d := by
  unfold typeIIHyperbolaA
  have hR : (∑ d ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d ∣ n),
        typeIICore225 u v d)
      = ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          (if d ∣ n then typeIICore225 u v d else 0) := by
    rw [Finset.sum_filter]
  rw [hR]
  apply Finset.sum_congr rfl
  intro d hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd0 : 0 < d := hd1
  rw [sum_ite_mul_eq316 _ hd0]
  by_cases hdn : d ∣ n
  · have hm1 : 1 ≤ n / d := Nat.one_le_div_iff hd0 |>.mpr (Nat.le_of_dvd hn1 hdn)
    have hmX : n / d ≤ X := (Nat.div_le_self n d).trans hnX
    have hmul : d * (n / d) ≤ X := by
      rw [Nat.mul_div_cancel' hdn]
      exact hnX
    rw [ite_eq_left hdn, ite_eq_left ⟨hdn, by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm1, hmX⟩, hmul⟩⟩]
  · rw [ite_eq_right hdn, ite_eq_right (fun h => hdn h.1)]

/-- The second hyperbola piece is the divisor sum over `√X < d ≤ X`. -/
theorem typeIIHyperbolaB_eq316 (u v X n : ℕ) (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    typeIIHyperbolaB u v X n =
      ∑ d ∈ ((Finset.Icc 1 X).filter (fun d => Nat.sqrt X < d)).filter
          (fun d => d ∣ n), typeIICore225 u v d := by
  unfold typeIIHyperbolaB
  have hR : (∑ d ∈ ((Finset.Icc 1 X).filter (fun d => Nat.sqrt X < d)).filter
        (fun d => d ∣ n), typeIICore225 u v d)
      = ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Nat.sqrt X < d),
          (if d ∣ n then typeIICore225 u v d else 0) := by
    rw [Finset.sum_filter]
  rw [hR]
  apply Finset.sum_congr rfl
  intro d hd
  have hdIcc := Finset.mem_filter.mp hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc.1).1
  have hsd : Nat.sqrt X < d := hdIcc.2
  have hd0 : 0 < d := hd1
  rw [sum_ite_mul_eq316 _ hd0]
  by_cases hdn : d ∣ n
  · have hm1 : 1 ≤ n / d := Nat.one_le_div_iff hd0 |>.mpr (Nat.le_of_dvd hn1 hdn)
    have hmS : n / d ≤ Nat.sqrt X := by
      by_contra h
      have hk : Nat.sqrt X < n / d := Nat.lt_of_not_le h
      have hd' : Nat.sqrt X + 1 ≤ d := by omega
      have hk' : Nat.sqrt X + 1 ≤ n / d := by omega
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hXlt : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := by
        simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt X
      have hle : (Nat.sqrt X + 1) * (Nat.sqrt X + 1) ≤ d * (n / d) :=
        Nat.mul_le_mul hd' hk'
      omega
    have hmul : d * (n / d) ≤ X := by
      rw [Nat.mul_div_cancel' hdn]
      exact hnX
    rw [ite_eq_left hdn, ite_eq_left ⟨hdn, by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm1, hmS⟩, hmul⟩⟩]
  · rw [ite_eq_right hdn, ite_eq_right (fun h => hdn h.1)]

/-- **Hyperbola split of the Type-II Vaughan coefficient (proved):** for
`n ≤ X`, the coefficient `II(n) = ∑_{d|n} core(d)` is the sum of the two
hyperbola pieces `typeIIHyperbolaA/B`, i.e. the factorizations `n = d * k`
with `d ≤ √X` and with `√X < d` (hence `k ≤ √X`).

The hypothesis `n ≤ X` is needed: both pieces sum over indices `≤ X`, so for
`n > X` a divisor pair can be missed (e.g. `n = 12`, `X = 5`, pair `(2, 6)`). -/
theorem vaughanTypeII_eq_hyperbola224 (u v X n : ℕ) (hnX : n ≤ X) :
    vaughanTypeII u v n = typeIIHyperbolaA u v X n + typeIIHyperbolaB u v X n := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0
    have hA : typeIIHyperbolaA u v X 0 = 0 := by
      unfold typeIIHyperbolaA
      apply Finset.sum_eq_zero
      intro d hd
      apply Finset.sum_eq_zero
      intro k hk
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hne : d * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      simp [hne]
    have hB : typeIIHyperbolaB u v X 0 = 0 := by
      unfold typeIIHyperbolaB
      apply Finset.sum_eq_zero
      intro d hd
      apply Finset.sum_eq_zero
      intro k hk
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hne : d * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      simp [hne]
    have hII : vaughanTypeII u v 0 = 0 := ArithmeticFunction.map_zero
    rw [hA, hB, hII]
    ring
  · rw [typeIIHyperbolaA_eq316 u v X n hn1 hnX,
      typeIIHyperbolaB_eq316 u v X n hn1 hnX,
      vaughanTypeII_apply_eq_sum_divisors224]
    change (∑ d ∈ n.divisors, typeIICore225 u v d) = _
    rw [sum_divisors_eq_sum_filter_dvd224 (typeIICore225 u v) hn1 hnX]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.Icc 1 X).filter (fun d => d ∣ n))
      (p := fun d => d ≤ Nat.sqrt X) (f := fun d => typeIICore225 u v d)
    rw [← hsplit]
    congr 1
    · have hfe : ((Finset.Icc 1 X).filter (fun d => d ∣ n)).filter
            (fun d => d ≤ Nat.sqrt X)
          = (Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d ∣ n) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨h1, -⟩, hdvd⟩, hs⟩
          exact ⟨⟨h1, hs⟩, hdvd⟩
        · rintro ⟨⟨h1, hs⟩, hdvd⟩
          exact ⟨⟨⟨h1, hs.trans (Nat.sqrt_le_self X)⟩, hdvd⟩, hs⟩
      rw [hfe]
    · have hfe : ((Finset.Icc 1 X).filter (fun d => d ∣ n)).filter
            (fun d => ¬ d ≤ Nat.sqrt X)
          = ((Finset.Icc 1 X).filter (fun d => Nat.sqrt X < d)).filter
              (fun d => d ∣ n) := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hI, hdvd⟩, hle⟩
          exact ⟨⟨hI, by omega⟩, hdvd⟩
        · rintro ⟨⟨hI, hlt⟩, hdvd⟩
          exact ⟨⟨hI, hdvd⟩, by omega⟩
      rw [hfe]

/-! ## 3. The two-piece mean-square reduction -/

/-- Both hyperbola halves of the Type-II piece satisfy the `L²` target with
the same constant `H` on the Bombieri–Vinogradov range. -/
def TypeIIHyperbolaHalfHyp238 (H : ℝ) (A : ℕ) : Prop :=
  (∀ X Q u v : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
      primMeanSq166 Q X (fun n => typeIIHyperbolaA u v X n) ≤ H * vaughanScale238 X Q A)
  ∧ (∀ X Q u v : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
      primMeanSq166 Q X (fun n => typeIIHyperbolaB u v X n) ≤ H * vaughanScale238 X Q A)

/-- `psiChiOf` only depends on the coefficients on `[1, X]`. -/
theorem psiChiOf_congr_on_Icc316 {q X : ℕ} {a b : ℕ → ℝ} (χ : DirichletCharacter ℂ q)
    (h : ∀ n ∈ Finset.Icc 1 X, a n = b n) : psiChiOf a X χ = psiChiOf b X χ := by
  unfold psiChiOf
  apply Finset.sum_congr rfl
  intro n hn
  rw [h n hn]

/-- `primMeanSq166` only depends on the coefficients on `[1, X]`. -/
theorem primMeanSq166_congr_on_Icc316 {Q X : ℕ} {a b : ℕ → ℝ}
    (h : ∀ n ∈ Finset.Icc 1 X, a n = b n) :
    primMeanSq166 Q X a = primMeanSq166 Q X b := by
  unfold primMeanSq166
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro χ _
  rw [psiChiOf_congr_on_Icc316 χ h]

/-- `primMeanSq166` is invariant under pointwise negation. -/
theorem primMeanSq166_neg316 (Q X : ℕ) (a : ℕ → ℝ) :
    primMeanSq166 Q X (fun n => - a n) = primMeanSq166 Q X a := by
  unfold primMeanSq166
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro χ _
  have h : psiChiOf (fun n => - a n) X χ = - psiChiOf a X χ := by
    unfold psiChiOf
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [h, norm_neg]

/-- **Two-piece hyperbola reduction:** if both hyperbola halves satisfy the
Type-II `L²` target with constant `H`, then the Type-II piece does with `4H`.

Indeed `II = A + B` on `[1, X]` (`vaughanTypeII_eq_hyperbola224`), `psiChiOf`
is additive (`psiChiOf_add249`), and `‖x + y‖² ≤ 2(‖x‖² + ‖y‖²)` (the two-piece
mean-square split `primMeanSq166_sub_two_le249` plus negation invariance). -/
theorem typeIIPieceL2Hyp238_of_hyperbolaHalf {H : ℝ} {A : ℕ}
    (h : TypeIIHyperbolaHalfHyp238 H A) : TypeIIPieceL2Hyp238 (4 * H) A := by
  intro X Q u v hQ hX hrange
  have hA := h.1 X Q u v hQ hX hrange
  have hB := h.2 X Q u v hQ hX hrange
  have hAB : ∀ n ∈ Finset.Icc 1 X,
      vaughanTypeII u v n = typeIIHyperbolaA u v X n + typeIIHyperbolaB u v X n :=
    fun n hn => vaughanTypeII_eq_hyperbola224 u v X n (Finset.mem_Icc.mp hn).2
  have hstep : primMeanSq166 Q X
        (fun n => typeIIHyperbolaA u v X n + typeIIHyperbolaB u v X n)
      ≤ 2 * (primMeanSq166 Q X (fun n => typeIIHyperbolaA u v X n)
          + primMeanSq166 Q X (fun n => typeIIHyperbolaB u v X n)) := by
    have hsub := primMeanSq166_sub_two_le249 Q X
      (fun n => typeIIHyperbolaA u v X n) (fun n => - typeIIHyperbolaB u v X n)
    rw [primMeanSq166_neg316] at hsub
    have hcongr : primMeanSq166 Q X (fun n => typeIIHyperbolaA u v X n
          - - typeIIHyperbolaB u v X n)
        = primMeanSq166 Q X
            (fun n => typeIIHyperbolaA u v X n + typeIIHyperbolaB u v X n) :=
      primMeanSq166_congr_on_Icc316 (fun n _ => by ring)
    rwa [hcongr] at hsub
  calc primMeanSq166 Q X (fun n => vaughanTypeII u v n)
      = primMeanSq166 Q X
          (fun n => typeIIHyperbolaA u v X n + typeIIHyperbolaB u v X n) :=
        primMeanSq166_congr_on_Icc316 hAB
    _ ≤ 2 * (primMeanSq166 Q X (fun n => typeIIHyperbolaA u v X n)
          + primMeanSq166 Q X (fun n => typeIIHyperbolaB u v X n)) := hstep
    _ ≤ 2 * (H * vaughanScale238 X Q A + H * vaughanScale238 X Q A) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add hA hB
    _ = 4 * H * vaughanScale238 X Q A := by ring

end ProofGen.Erdos479
