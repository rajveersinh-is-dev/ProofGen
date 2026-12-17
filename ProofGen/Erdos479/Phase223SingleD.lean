module

public import ProofGen.Erdos479.Phase222BDH
public import ProofGen.Erdos479.Phase149Mertens

/-!
# Erdős Problem 479: Phase 223 — Attack on `SingleDSumHyp222` via Vaughan pieces

## The target (tree form, verbatim)

`SingleDSumHyp222 C B` (`Phase222BDH.lean:450`) is, for `1 ≤ log X`,
`∑_{2≤d≤qMed222 X} ((1 + (log log X)/2)/d) · primPsiSq222 X d ≤ C·X²/(log X)^B`,
where `qMed222 X = 2⌊(log X)^{1/2}⌋₊` (`:426`) and `primPsiSq222 X d` is the sum
of `‖ψ(X,ψ)‖²` over primitive Dirichlet characters mod `d` (`:116`). This file
uses the equivalent packaged forms `wMed223` (medium, the tree target) and
`wFull223` (full range `d ≤ qFull222 X = ⌊2√X·log X⌋₊`, `:430`, weight
`(1+log X)/d` — the prompt's display, via `fullInnerWeight222_le`, `:383`).

## Why the raw large sieve cannot close it (quantified, proved below)

Per character `‖ψ(X,ψ)‖ ≤ 12X` (`norm_psiChi_le_twelve222`, Phase 222 `:587`),
so the trivial bound is off by a power of `X`. The sharp large sieve
(`largeSieve_prim_sharp`, Phase 133 `:3006`, constant `8`, no logarithm) applied
to `a_n = Λ(n)` costs `∑Λ(n)² ≤ 12X·log X` (Phase 135 `:116`), giving the
Phase 222 bound `weightedSingleD_le_largeSieve222` (`:633`):
`≤ F·96·(X+Q²)·X·log X`. At the full prompt cutoff `Q = qFull222 X` this file
proves (`wFull223_le_logPow223`) the weighted sum is `≤ 960·X²·(log X)⁴`,
which exceeds a target `C·X²/(log X)^{A+1}` by the factor `(log X)^{A+5}`.
The saving must come from estimating the Vaughan pieces separately
(Bombieri–Vinogradov mechanism), not from the raw sieve.

## What is proved here

* **(C) Expansion (§2, Tier A).** `psiChi_vaughan` (Phase 135 `:264`) gives
  `ψ(X,ψ) = I₁ + I₂ + II` per character; summed with
  `‖x+y+z‖² ≤ 3(‖x‖²+‖y‖²+‖z‖²)` (`norm_add_add_sq_le223`) this yields
  `primPsiSq222 X d ≤ 3·(I₁²+I₂²+II²)_d` (`primPsiSq222_le_three_pieces223`)
  and its weighted form (`wSingleD_vonMangoldt_le_three223`,
  `wMed223_le_three_pieces223`).
* **(A) Type I₁ piece proved, weighted (§3–§4, Tier A, weak explicit bound).**
  The Phase 135 pointwise bound `|I₁ coeff| ≤ u·log X`
  (`vaughanTypeI1_abs_le`, `:702`) and mean bound
  `sum_prim_vaughanTypeI1_le` (`:799`) are converted to the `1/d`-weighted
  single-`d` form (`wSingleD_vaughanTypeI1_le223`):
  `W(I₁) ≤ F·8·(X+Q²)·X·(u·log X)²` for any `F ≥ 0`.
  **Honesty:** even at `u = 1` this proved upper bound is `≍ F·X²·log²X`
  (when `Q² ≲ X`), i.e. on the wrong scale by `(log X)^{B+2}`-type factors
  against the target. It does not disprove a saving-strength I₁ estimate;
  it records that the tree's Type-I₁ input is the weak one. A
  saving-strength I₁ bound is exactly the named `TypeI1Hyp223`.
* **(B) Exact reduction (§5, Tier B).** Under the three named piece inputs
  `TypeI1Hyp223`, `TypeI2Hyp223`, `TypeIIHyp223` (weighted piece sums at
  target scale `C·X²/(log X)^B`, parameters `U X, V X`), the expansion gives
  `SingleDSumHyp222 (3(C₁+C₂+C₃)) B`
  (`singleDSumHyp222_of_pieceHyps223`). No piece hypothesis at target scale
  for I₂ or for the full `*ζ` Type-II piece exists in tree.
* **Type-II dyadic boxes proved, weighted (§6, Tier A for `ζ`-free boxes).**
  Phase 136 `typeII_box_mean_le` (`:99`, sup×sieve) and Phase 149
  `typeII_central_bound_epsilon_merged` (`:1050`, coprime support, Mertens
  `o(x)` ε-form from Phase 149) are converted to the `1/d`-weighted form
  (`wDyadic223_le_box223`, `wDyadic223_le_central_epsilon223`).
  **Honesty:** both are for independent `ζ`-free dyadic boxes with no
  `mn ≤ X` hyperbola cut (Phase 136 header `:38`); the full Vaughan piece
  `vaughanTypeII u v = (μ−μ_{≤u})·(Λ−Λ_{≤v})·ζ` (Phase 135 `:223`) is a
  triple convolution with the cut, and no tree lemma identifies it with
  those boxes. Route (148/149) additionally needs coprime support
  (`hScop`/`hTcop`), which Vaughan coefficients do not satisfy.
* **ZFR side (§7).** `exists_sharpWidth173_riemann222` (Phase 222 `:746`,
  from Phase 219 `exists_sharpWidth173_unconditional219`) concerns
  `riemannZeta` only; there is no `L(s,ψ_d)` analogue, and
  `DedekindSharpWidth222` (Phase 222 `:755`) is named open. The
  `GroupedSqHyp222` identification (Phase 222 `:439`) is also untouched.

Nothing here proves `SingleDSumHyp222`, `KummerBDHHyp221`, or any piece of
Erdős 479; no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 0. Piece masses, weights, and packaged single-`d` sums -/

/-- Sum of `‖ψ_a(X,ψ)‖²` over primitive Dirichlet characters mod `d`, for a
real coefficient sequence `a` (the piece analogue of `primPsiSq222`). -/
noncomputable def primPieceSq223 (a : ℕ → ℝ) (X d : ℕ) : ℝ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
    ‖psiChiOf a X ψ‖ ^ 2

theorem primPieceSq223_nonneg (a : ℕ → ℝ) (X d : ℕ) :
    0 ≤ primPieceSq223 a X d :=
  Finset.sum_nonneg fun _ψ _ => pow_nonneg (norm_nonneg _) 2

/-- For `a = Λ` the piece mass is `primPsiSq222` (definitionally). -/
theorem primPieceSq223_vonMangoldt (X d : ℕ) :
    primPieceSq223 (fun n => ArithmeticFunction.vonMangoldt n) X d =
      primPsiSq222 X d :=
  rfl

/-- The medium weight numerator `1 + (log log X)/2` of `SingleDSumHyp222`. -/
noncomputable def medF223 (X : ℕ) : ℝ :=
  1 + Real.log (Real.log (X : ℝ)) / 2

/-- `1/d`-weighted single-`d` sum with numerator `F`, over `2 ≤ d ≤ Q`, for
a real coefficient sequence `a`. -/
noncomputable def wSingleD223 (F : ℝ) (a : ℕ → ℝ) (X Q : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) * primPieceSq223 a X d

/-- The medium single-`d` sum: exactly the left side of `SingleDSumHyp222`. -/
noncomputable def wMed223 (X : ℕ) : ℝ :=
  wSingleD223 (medF223 X) (fun n => ArithmeticFunction.vonMangoldt n) X
    (qMed222 X)

/-- The full-range single-`d` sum (prompt display): weight `(1+log X)/d`,
`2 ≤ d ≤ qFull222 X`. -/
noncomputable def wFull223 (X : ℕ) : ℝ :=
  wSingleD223 (1 + Real.log (X : ℝ))
    (fun n => ArithmeticFunction.vonMangoldt n) X (qFull222 X)

theorem wMed223_eq222 (X : ℕ) :
    wMed223 X =
      ∑ d ∈ Finset.Icc 2 (qMed222 X),
        ((1 + Real.log (Real.log (X : ℝ)) / 2) / (d : ℝ)) *
          primPsiSq222 X d :=
  rfl

theorem wFull223_eq223 (X : ℕ) :
    wFull223 X =
      ∑ d ∈ Finset.Icc 2 (qFull222 X),
        ((1 + Real.log (X : ℝ)) / (d : ℝ)) * primPsiSq222 X d :=
  rfl

theorem medF223_nonneg_of_one_le_log {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    0 ≤ medF223 X := by
  unfold medF223
  have h := Real.log_nonneg hlog
  linarith

/-- Abstract weighted-to-unweighted bound: for `F ≥ 0` and `g ≥ 0`,
`∑_{2≤d≤Q} (F/d)·g d ≤ F·∑_{1≤d≤Q} g d` (since `F/d ≤ F`). -/
theorem weighted_Icc_two_le223 {F : ℝ} (hF : 0 ≤ F) {g : ℕ → ℝ}
    (hg : ∀ d : ℕ, 0 ≤ g d) (Q : ℕ) :
    (∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) * g d) ≤
      F * ∑ d ∈ Finset.Icc 1 Q, g d := by
  calc (∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) * g d)
      ≤ ∑ d ∈ Finset.Icc 2 Q, F * g d := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
          have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
          exact_mod_cast (by omega : 1 ≤ d)
        have hFd : F / (d : ℝ) ≤ F := by
          calc F / (d : ℝ) ≤ F / 1 :=
                div_le_div_of_nonneg_left hF one_pos hd1
            _ = F := div_one F
        exact mul_le_mul_of_nonneg_right hFd (hg d)
    _ = F * (∑ d ∈ Finset.Icc 2 Q, g d) := by rw [Finset.mul_sum]
    _ ≤ F * (∑ d ∈ Finset.Icc 1 Q, g d) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_left (by norm_num)) (fun d _ _ => hg d)) hF

theorem wSingleD223_le_sum_one223 {F : ℝ} (hF : 0 ≤ F) (a : ℕ → ℝ)
    (X Q : ℕ) :
    wSingleD223 F a X Q ≤ F * ∑ d ∈ Finset.Icc 1 Q, primPieceSq223 a X d := by
  unfold wSingleD223
  exact weighted_Icc_two_le223 hF (fun d => primPieceSq223_nonneg a X d) Q

/-! ## 1. (C) Expansion: Vaughan split at the level of squared masses -/

/-- `‖x+y+z‖² ≤ 3(‖x‖²+‖y‖²+‖z‖²)` for complex numbers. -/
theorem norm_add_add_sq_le223 (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have htri : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le (x + y) z).trans (add_le_add_left (norm_add_le x y) _)
  calc ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖),
          sq_nonneg (‖x‖ - ‖z‖)]

/-- **Expansion (proved):** `primPsiSq222 X d ≤ 3·(I₁²+I₂²+II²)_d`, from
`psiChi_vaughan` (Phase 135) and `norm_add_add_sq_le223`, summed over the
primitive characters mod `d`. -/
theorem primPsiSq222_le_three_pieces223 (u v X d : ℕ) :
    primPsiSq222 X d ≤
      3 * (primPieceSq223 (fun n => vaughanTypeI1 u n) X d +
        primPieceSq223 (fun n => vaughanTypeI2 u v n) X d +
        primPieceSq223 (fun n => vaughanTypeII u v n) X d) := by
  unfold primPsiSq222 primPieceSq223
  calc (∑ ψ ∈ Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
        ‖psiChi X ψ‖ ^ 2)
      ≤ ∑ ψ ∈ Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
        3 * (‖psiChiOf (fun n => vaughanTypeI1 u n) X ψ‖ ^ 2 +
          ‖psiChiOf (fun n => vaughanTypeI2 u v n) X ψ‖ ^ 2 +
          ‖psiChiOf (fun n => vaughanTypeII u v n) X ψ‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro ψ _
        rw [psiChi_vaughan u v X ψ]
        exact norm_add_add_sq_le223 _ _ _
    _ = 3 * ((∑ ψ ∈ Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ‖psiChiOf (fun n => vaughanTypeI1 u n) X ψ‖ ^ 2) +
          (∑ ψ ∈ Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ‖psiChiOf (fun n => vaughanTypeI2 u v n) X ψ‖ ^ 2) +
          (∑ ψ ∈ Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ‖psiChiOf (fun n => vaughanTypeII u v n) X ψ‖ ^ 2)) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib, mul_add]

/-- **Weighted expansion (proved):** for `F ≥ 0`, the weighted `Λ` sum is at
most `3` times the sum of the three weighted Vaughan piece sums. -/
theorem wSingleD_vonMangoldt_le_three223 {F : ℝ} (hF : 0 ≤ F)
    (u v X Q : ℕ) :
    wSingleD223 F (fun n => ArithmeticFunction.vonMangoldt n) X Q ≤
      3 * (wSingleD223 F (fun n => vaughanTypeI1 u n) X Q +
        wSingleD223 F (fun n => vaughanTypeI2 u v n) X Q +
        wSingleD223 F (fun n => vaughanTypeII u v n) X Q) := by
  unfold wSingleD223
  calc (∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) *
          primPieceSq223 (fun n => ArithmeticFunction.vonMangoldt n) X d)
      = ∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) * primPsiSq222 X d := by
        apply Finset.sum_congr rfl
        intro d _
        rw [primPieceSq223_vonMangoldt]
    _ ≤ ∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) *
          (3 * (primPieceSq223 (fun n => vaughanTypeI1 u n) X d +
            primPieceSq223 (fun n => vaughanTypeI2 u v n) X d +
            primPieceSq223 (fun n => vaughanTypeII u v n) X d)) := by
        apply Finset.sum_le_sum
        intro d _
        exact mul_le_mul_of_nonneg_left
          (primPsiSq222_le_three_pieces223 u v X d)
          (div_nonneg hF (Nat.cast_nonneg d))
    _ = 3 * ((∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) *
            primPieceSq223 (fun n => vaughanTypeI1 u n) X d) +
          (∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) *
            primPieceSq223 (fun n => vaughanTypeI2 u v n) X d) +
          (∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) *
            primPieceSq223 (fun n => vaughanTypeII u v n) X d)) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
        congr 1
        · congr 1
          · exact Finset.sum_congr rfl fun d _ => by ring
          · exact Finset.sum_congr rfl fun d _ => by ring
        · exact Finset.sum_congr rfl fun d _ => by ring

/-- Weighted expansion at the medium cutoff (the `SingleDSumHyp222` weight). -/
theorem wMed223_le_three_pieces223 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ))
    (u v : ℕ) :
    wMed223 X ≤
      3 * (wSingleD223 (medF223 X) (fun n => vaughanTypeI1 u n) X
            (qMed222 X) +
          wSingleD223 (medF223 X) (fun n => vaughanTypeI2 u v n) X
            (qMed222 X) +
          wSingleD223 (medF223 X) (fun n => vaughanTypeII u v n) X
            (qMed222 X)) :=
  wSingleD_vonMangoldt_le_three223 (medF223_nonneg_of_one_le_log hlog)
    u v X (qMed222 X)

/-! ## 2. Generic coefficient sieve bound, weighted -/

/-- The `primPieceSq223` sum over `Icc 1 Q` in Phase 133 large-sieve form. -/
theorem sum_primPieceSq223_eq223 (a : ℕ → ℝ) (X Q : ℕ) :
    (∑ d ∈ Finset.Icc 1 Q, primPieceSq223 a X d) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖psiChiOf a X χ‖ ^ 2 else 0 := by
  apply Finset.sum_congr rfl
  intro d _
  unfold primPieceSq223
  exact Finset.sum_filter _ _

/-- **Generic weighted sieve bound (proved):** for any real coefficient
sequence `a`, `W_Q(F,a) ≤ F·8·(X+Q²)·∑_{n≤X} a_n²`, from
`largeSieve_prim_sharp` (Phase 133, constant `8`). -/
theorem sum_prim_psiChiOf_sq_le223 (a : ℕ → ℝ) (Q X : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then ‖psiChiOf a X χ‖ ^ 2 else 0)
      ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 X, (a n) ^ 2 := by
  have hsharp := largeSieve_prim_sharp Q X (fun n => ((a n : ℝ) : ℂ))
  have hnorm : ∀ n : ℕ, ‖((a n : ℝ) : ℂ)‖ ^ 2 = (a n) ^ 2 := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖psiChiOf a X χ‖ ^ 2 else 0)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ n ∈ Finset.Icc 1 X, ((a n : ℝ) : ℂ) * χ (n : ZMod q)‖ ^ 2
          else 0 := rfl
    _ ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 X, ‖((a n : ℝ) : ℂ)‖ ^ 2 := hsharp
    _ = 8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 X, (a n) ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun n _ => hnorm n

theorem wSingleD223_le_sieve223 {F : ℝ} (hF : 0 ≤ F) (a : ℕ → ℝ)
    (Q X : ℕ) :
    wSingleD223 F a X Q ≤
      F * (8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 X, (a n) ^ 2) := by
  calc wSingleD223 F a X Q
      ≤ F * ∑ d ∈ Finset.Icc 1 Q, primPieceSq223 a X d :=
        wSingleD223_le_sum_one223 hF a X Q
    _ = F * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖psiChiOf a X χ‖ ^ 2 else 0) := by
        rw [sum_primPieceSq223_eq223]
    _ ≤ F * (8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 X, (a n) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_prim_psiChiOf_sq_le223 a Q X) hF

/-- **Weighted `Λ` sum via the direct sieve (proved, wrong scale):**
`W_Q(F,Λ) ≤ F·96·(X+Q²)·X·log X` (Phase 135 `sum_prim_psiChi_norm_sq_le`). -/
theorem wSingleD_vonMangoldt_le_largeSieve223 {F : ℝ} (hF : 0 ≤ F)
    (Q X : ℕ) (hX : 1 ≤ X) :
    wSingleD223 F (fun n => ArithmeticFunction.vonMangoldt n) X Q ≤
      F * (96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) *
        Real.log (X : ℝ)) := by
  calc wSingleD223 F (fun n => ArithmeticFunction.vonMangoldt n) X Q
      ≤ F * ∑ d ∈ Finset.Icc 1 Q,
          primPieceSq223 (fun n => ArithmeticFunction.vonMangoldt n) X d :=
        wSingleD223_le_sum_one223 hF _ X Q
    _ = F * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2
          else 0) := by
        rw [sum_primPieceSq223_eq223]
    _ ≤ F * (96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) *
          Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_prim_psiChi_norm_sq_le Q X hX) hF

/-! ## 3. (A) Type-I₁ piece proved in weighted form (weak explicit bound) -/

/-- **Type-I₁ weighted bound (proved, weak):** for `F ≥ 0`,
`W_Q(F, I₁(u)) ≤ F·8·(X+Q²)·X·(u·log X)²`, from Phase 135
`sum_prim_vaughanTypeI1_le`. This is the tree's explicit Type-I₁ bound; it
is **not** at target scale (see header): even `u = 1` gives
`≍ F·X²·log²X` when `Q² ≲ X`. -/
theorem wSingleD_vaughanTypeI1_le223 {F : ℝ} (hF : 0 ≤ F)
    (Q u X : ℕ) (hX : 1 ≤ X) :
    wSingleD223 F (fun n => vaughanTypeI1 u n) X Q ≤
      F * (8 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) *
        ((u : ℝ) * Real.log (X : ℝ)) ^ 2) := by
  calc wSingleD223 F (fun n => vaughanTypeI1 u n) X Q
      ≤ F * ∑ d ∈ Finset.Icc 1 Q,
          primPieceSq223 (fun n => vaughanTypeI1 u n) X d :=
        wSingleD223_le_sum_one223 hF _ X Q
    _ = F * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2 else 0) := by
        rw [sum_primPieceSq223_eq223]
    _ ≤ F * (8 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) *
          ((u : ℝ) * Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sum_prim_vaughanTypeI1_le Q u X hX) hF

/-- Type-I₁ weighted bound at the medium weight/cutoff of `SingleDSumHyp222`. -/
theorem wSingleD_vaughanTypeI1_med_le223 {X u : ℕ}
    (hX : 1 ≤ X) (hlog : 1 ≤ Real.log (X : ℝ)) :
    wSingleD223 (medF223 X) (fun n => vaughanTypeI1 u n) X (qMed222 X) ≤
      medF223 X * (8 * ((X : ℝ) + ((qMed222 X : ℝ)) ^ 2) * (X : ℝ) *
        ((u : ℝ) * Real.log (X : ℝ)) ^ 2) :=
  wSingleD_vaughanTypeI1_le223 (medF223_nonneg_of_one_le_log hlog)
    (qMed222 X) u X hX

/-! ## 4. (B) Named piece inputs and the exact reduction (Tier B) -/

/-- **Named Type-I₁ input (OPEN, Tier B):** the weighted I₁ piece sum at
the medium cutoff is `O(X²/(log X)^B)`. The proved bound
`wSingleD_vaughanTypeI1_med_le223` is on the wrong scale; a
saving-strength estimate exploiting cancellation in the `d`-sum would have
to supply this. Not proved in tree. -/
def TypeI1Hyp223 (C : ℝ) (B : ℕ) (U : ℕ → ℕ) : Prop :=
  ∀ X : ℕ, 1 ≤ Real.log (X : ℝ) →
    wSingleD223 (medF223 X) (fun n => vaughanTypeI1 (U X) n) X
        (qMed222 X) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B

/-- **Named Type-I₂ input (OPEN, Tier B):** the weighted I₂ piece sum at
target scale. No mean-value bound for the `(μ−μ_{≤u})·Λ_{≤v}·ζ` piece at
this scale exists in tree (Phase 135 header `:48`). -/
def TypeI2Hyp223 (C : ℝ) (B : ℕ) (U V : ℕ → ℕ) : Prop :=
  ∀ X : ℕ, 1 ≤ Real.log (X : ℝ) →
    wSingleD223 (medF223 X) (fun n => vaughanTypeI2 (U X) (V X) n) X
        (qMed222 X) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B

/-- **Named full Type-II input (OPEN, Tier B):** the weighted full Vaughan
Type-II piece sum at target scale. The proved dyadic-box bounds of §5 are
`ζ`-free and cut-free, so they do not supply this. -/
def TypeIIHyp223 (C : ℝ) (B : ℕ) (U V : ℕ → ℕ) : Prop :=
  ∀ X : ℕ, 1 ≤ Real.log (X : ℝ) →
    wSingleD223 (medF223 X) (fun n => vaughanTypeII (U X) (V X) n) X
        (qMed222 X) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B

/-- **(B) Exact reduction (Tier B):** the three named piece inputs imply
`SingleDSumHyp222` with constant `3(C₁+C₂+C₃)`, by the weighted expansion
`wMed223_le_three_pieces223`. This is an implication between named inputs;
none of the three piece inputs is proved here at target scale. -/
theorem singleDSumHyp222_of_pieceHyps223 {C₁ C₂ C₃ : ℝ} {B : ℕ}
    {U V : ℕ → ℕ} (h₁ : TypeI1Hyp223 C₁ B U) (h₂ : TypeI2Hyp223 C₂ B U V)
    (h₃ : TypeIIHyp223 C₃ B U V) :
    SingleDSumHyp222 (3 * (C₁ + C₂ + C₃)) B := by
  intro X hlog
  have hred := wSingleD_vonMangoldt_le_three223
    (medF223_nonneg_of_one_le_log hlog) (U X) (V X) X (qMed222 X)
  have hsum : wSingleD223 (medF223 X) (fun n => vaughanTypeI1 (U X) n) X
        (qMed222 X) +
      wSingleD223 (medF223 X) (fun n => vaughanTypeI2 (U X) (V X) n) X
        (qMed222 X) +
      wSingleD223 (medF223 X) (fun n => vaughanTypeII (U X) (V X) n) X
        (qMed222 X)
      ≤ (C₁ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B +
          C₂ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B) +
        C₃ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B :=
    add_le_add (add_le_add (h₁ X hlog) (h₂ X hlog)) (h₃ X hlog)
  calc (∑ d ∈ Finset.Icc 2 (qMed222 X),
        ((1 + Real.log (Real.log (X : ℝ)) / 2) / (d : ℝ)) *
          primPsiSq222 X d)
      = wSingleD223 (medF223 X)
          (fun n => ArithmeticFunction.vonMangoldt n) X (qMed222 X) := rfl
    _ ≤ 3 * (wSingleD223 (medF223 X) (fun n => vaughanTypeI1 (U X) n) X
            (qMed222 X) +
          wSingleD223 (medF223 X) (fun n => vaughanTypeI2 (U X) (V X) n) X
            (qMed222 X) +
          wSingleD223 (medF223 X) (fun n => vaughanTypeII (U X) (V X) n) X
            (qMed222 X)) := hred
    _ ≤ 3 * ((C₁ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B +
          C₂ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B) +
        C₃ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (3 * (C₁ + C₂ + C₃)) * (X : ℝ) ^ 2 /
          (Real.log (X : ℝ)) ^ B := by ring

/-! ## 5. Dyadic Type-II boxes in weighted form (Phase 136 / Phase 149) -/

/-- Squared mass of a dyadic bilinear sum over primitive characters mod `d`. -/
noncomputable def dyadicBilSq223 (α β : ℕ → ℂ) (S T : Finset ℕ) (d : ℕ) :
    ℝ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
    ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * ψ ((m * n : ℕ) : ZMod d)‖ ^ 2

theorem dyadicBilSq223_nonneg (α β : ℕ → ℂ) (S T : Finset ℕ) (d : ℕ) :
    0 ≤ dyadicBilSq223 α β S T d :=
  Finset.sum_nonneg fun _ψ _ => pow_nonneg (norm_nonneg _) 2

/-- `1/d`-weighted dyadic bilinear sum over `2 ≤ d ≤ Q`. -/
noncomputable def wDyadic223 (F : ℝ) (α β : ℕ → ℂ) (S T : Finset ℕ)
    (Q : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) * dyadicBilSq223 α β S T d

theorem wDyadic223_le_sum_one223 {F : ℝ} (hF : 0 ≤ F) (α β : ℕ → ℂ)
    (S T : Finset ℕ) (Q : ℕ) :
    wDyadic223 F α β S T Q ≤
      F * ∑ d ∈ Finset.Icc 1 Q, dyadicBilSq223 α β S T d := by
  unfold wDyadic223
  exact weighted_Icc_two_le223 hF
    (fun d => dyadicBilSq223_nonneg α β S T d) Q

theorem sum_dyadicBilSq223_eq223 (α β : ℕ → ℂ) (S T : Finset ℕ) (Q : ℕ) :
    (∑ d ∈ Finset.Icc 1 Q, dyadicBilSq223 α β S T d) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0 := by
  apply Finset.sum_congr rfl
  intro d _
  unfold dyadicBilSq223
  exact Finset.sum_filter _ _

/-- **Weighted dyadic box bound (proved, Phase 136 route):** for `F ≥ 0`
and `T ⊆ [1,N₂]`, the weighted dyadic sum is at most
`F·8·|S|·(N₂+Q²)·(∑|α|²)(∑|β|²)`, from `typeII_box_mean_le`.
This is for `ζ`-free independent boxes; it is not the full Vaughan piece. -/
theorem wDyadic223_le_box223 {F : ℝ} (hF : 0 ≤ F) {Q N₂ : ℕ}
    {S T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 N₂) (α β : ℕ → ℂ) :
    wDyadic223 F α β S T Q ≤
      F * (8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2) *
        (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) := by
  calc wDyadic223 F α β S T Q
      ≤ F * ∑ d ∈ Finset.Icc 1 Q, dyadicBilSq223 α β S T d :=
        wDyadic223_le_sum_one223 hF α β S T Q
    _ = F * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
          else 0) := by
        rw [sum_dyadicBilSq223_eq223]
    _ ≤ F * (8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2) *
          (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (typeII_box_mean_le hT α β) hF

/-- **Weighted central dyadic bound (proved, Phase 149 route):** for
`F ≥ 0`, `ε > 0`, and dyadic boxes with coprime support (`hScop`/`hTcop`),
the weighted dyadic sum is at most `F` times the Phase 149 merged
ε-form bound `typeII_central_bound_epsilon_merged`. The coprime-support
hypotheses are essential (Phase 148 counting step) and are not satisfied
by general Vaughan coefficients. -/
theorem wDyadic223_le_central_epsilon223 {F ε : ℝ} (hF : 0 ≤ F)
    (hε : 0 < ε) (Q M N : ℕ) (α β : ℕ → ℂ)
    (hScop : ∀ m ∈ Finset.Icc (M + 1) (2 * M), ∀ d ∈ Finset.Icc 1 Q,
      m.Coprime d)
    (hTcop : ∀ n ∈ Finset.Icc (N + 1) (2 * N), ∀ d ∈ Finset.Icc 1 Q,
      n.Coprime d) :
    ∃ X0 : ℕ,
      wDyadic223 F α β (Finset.Icc (M + 1) (2 * M))
          (Finset.Icc (N + 1) (2 * N)) Q
        ≤ F * ((ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) *
                (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) +
              2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) +
              (Q : ℝ) * ((Q : ℝ) + 1) / 2) +
            (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1) +
              2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) +
              (Q : ℝ) * ((Q : ℝ) + 1) / 2)) *
          ((∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2) *
            (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2))) := by
  obtain ⟨X0, hbound⟩ := typeII_central_bound_epsilon_merged hε Q M N α β
    hScop hTcop
  refine ⟨X0, ?_⟩
  calc wDyadic223 F α β (Finset.Icc (M + 1) (2 * M))
        (Finset.Icc (N + 1) (2 * N)) Q
      ≤ F * ∑ d ∈ Finset.Icc 1 Q,
          dyadicBilSq223 α β (Finset.Icc (M + 1) (2 * M))
            (Finset.Icc (N + 1) (2 * N)) d :=
        wDyadic223_le_sum_one223 hF α β _ _ Q
    _ = F * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ m ∈ Finset.Icc (M + 1) (2 * M),
              ∑ n ∈ Finset.Icc (N + 1) (2 * N),
              α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
          else 0) := by
        rw [sum_dyadicBilSq223_eq223]
    _ ≤ F * ((ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) *
            (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) +
          2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) +
          (Q : ℝ) * ((Q : ℝ) + 1) / 2) +
        (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1) +
          2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) +
          (Q : ℝ) * ((Q : ℝ) + 1) / 2)) *
      ((∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2) *
        (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hbound hF

/-! ## 6. Full-range quantification: the raw sieve bound at `qFull222` -/

theorem qFull222_sq_le223 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    ((qFull222 X : ℕ) : ℝ) ^ 2 ≤ 4 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have hLnn : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hnn : (0 : ℝ) ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hLnn
  have hfloor : ((qFull222 X : ℕ) : ℝ) ≤
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    unfold qFull222
    exact Nat.floor_le hnn
  have hsqrt : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg X)
  calc ((qFull222 X : ℕ) : ℝ) ^ 2
      ≤ (2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 2
    _ = 4 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, hsqrt]
        ring

/-- **Full-range weighted bound via the direct sieve (proved, wrong scale):**
`wFull223 X ≤ (1+log X)·96·(X+qFull²)·X·log X`. -/
theorem wFull223_le_largeSieve223 {X : ℕ} (hX : 1 ≤ X) :
    wFull223 X ≤
      (1 + Real.log (X : ℝ)) * (96 * ((X : ℝ) + ((qFull222 X : ℕ) : ℝ) ^ 2) *
        (X : ℝ) * Real.log (X : ℝ)) := by
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hX)
  exact wSingleD_vonMangoldt_le_largeSieve223 (by linarith) (qFull222 X) X hX

/-- **Full-range bound at `log⁴` scale (proved):**
`wFull223 X ≤ 960·X²·(log X)⁴` for `1 ≤ log X`. Against a target
`C·X²/(log X)^{A+1}` this proved bound is too large by `(log X)^{A+5}`;
hence the raw sharp sieve (Phase 133) plus `∑Λ² ≤ 12X·log X` (Phase 135)
cannot yield the prompt's full-range target — Vaughan-piece savings are
necessary. (This does not refute the target; it bounds what the direct
route proves.) -/
theorem wFull223_le_logPow223 {X : ℕ} (hX : 1 ≤ X)
    (hlog : 1 ≤ Real.log (X : ℝ)) :
    wFull223 X ≤ 960 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by
  have hLnn : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hQ2 := qFull222_sq_le223 hlog
  have hL2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog 2
    simpa using h
  have hXle : (X : ℝ) ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    calc (X : ℝ) = (X : ℝ) * 1 := by ring
      _ ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 hXnn
  have hsumle : (X : ℝ) + ((qFull222 X : ℕ) : ℝ) ^ 2 ≤
      5 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    linarith [hQ2, hXle]
  have hFle : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
  have hcnn : (0 : ℝ) ≤ 96 * ((X : ℝ) + ((qFull222 X : ℕ) : ℝ) ^ 2) *
      (X : ℝ) * Real.log (X : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hXnn)
      hLnn
  calc wFull223 X
      ≤ (1 + Real.log (X : ℝ)) * (96 * ((X : ℝ) + ((qFull222 X : ℕ) : ℝ) ^ 2) *
          (X : ℝ) * Real.log (X : ℝ)) :=
        wFull223_le_largeSieve223 hX
    _ ≤ (2 * Real.log (X : ℝ)) * (96 * (5 * (X : ℝ) *
            (Real.log (X : ℝ)) ^ 2) * (X : ℝ) * Real.log (X : ℝ)) := by
        apply mul_le_mul hFle _ hcnn (by linarith)
        apply mul_le_mul_of_nonneg_right _ hLnn
        apply mul_le_mul_of_nonneg_right _ hXnn
        exact mul_le_mul_of_nonneg_left hsumle (by norm_num)
    _ = 960 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by ring

/-- Medium weighted bound restated in `wMed223` form (Phase 222
`weightedSingleD_le_largeSieve222` route, wrong scale). -/
theorem wMed223_le_largeSieve223 {X : ℕ} (hX : 1 ≤ X)
    (hlog : 1 ≤ Real.log (X : ℝ)) :
    wMed223 X ≤
      medF223 X * (96 * ((X : ℝ) + ((qMed222 X : ℕ) : ℝ) ^ 2) * (X : ℝ) *
        Real.log (X : ℝ)) :=
  wSingleD_vonMangoldt_le_largeSieve223
    (medF223_nonneg_of_one_le_log hlog) (qMed222 X) X hX

/-! ## 7. ZFR side: Riemann-only sharp width (no Dirichlet analogue) -/

/-- Sharp width for `riemannZeta` only (Phase 219 via Phase 222):
`∃ c₂ > 0, SharpWidth173 c₂`. There is no analogue for `L(s,ψ_d)` in tree;
`DedekindSharpWidth222` (Phase 222) is named open, and even a per-field
Dedekind width would need uniformity in the conductor plus a Perron
assembly to give `SingleDSumHyp222`. -/
theorem exists_sharpWidth173_riemann223 :
    ∃ c2 : ℝ, 0 < c2 ∧ SharpWidth173 c2 :=
  exists_sharpWidth173_riemann222

end ProofGen.Erdos479
