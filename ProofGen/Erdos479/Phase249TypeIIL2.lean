module

public import ProofGen.Erdos479.Phase239BVTypeI
public import ProofGen.Erdos479.Phase224SingleDPieces

/-!
# Erdős Problem 479: Phase 249 — the Type-II `ℓ²` piece: what its structure proves

## The target and its status

The named target of this phase is

`typeIIPieceL2Hyp238_proved249 : ∃ K : ℝ, TypeIIPieceL2Hyp238 K 2`

(`TypeIIPieceL2Hyp238`, `Phase238VaughanTaoForm.lean:514`: for all `X Q u v` on the
Bombieri–Vinogradov range `Q ≤ √X/(log X)³`, the weighted primitive mean square of
`vaughanTypeII u v` is at most `K·X²/Q/(log X)⁴`).

**This target is not proved here, and it cannot be proved from the coefficient
structure alone.**  The honest outcome of this phase, recorded below, is:

1. **§1** the target is named `TypeIIPieceL2Remaining249`, and it is *exactly* the
   remaining BV-strength input: it implies the open weighted ψ mean square
   `∃ K, PsiMeanSqHyp166 K 2` (via the Phase 239 chain), hence
   `∃ C, BVLevelSum183 C primT219` (`bvLevelSum_of_typeIIPieceL2Remaining249`).
   The converse implication cannot be proved for the *same* reason it is stated
   for all `u v`: it needs the Type-I piece at all truncation parameters
   (`TypeIPieceL2Hyp238`, Siegel–Walfisz strength, open), and the assembly is
   proved in full as `typeIIPieceL2Hyp238_of_psiMeanSq_of_typeI249`:
   `TypeIPieceL2Hyp238 K₁ A → PsiMeanSqHyp166 K A → TypeIIPieceL2Hyp238 (3(K+2K₁)) A`.
2. **§2** the exact coefficient structure of `vaughanTypeII u v` is used to get the
   sharpest unconditional bound this route gives, with explicit constants:
   `vaughanTypeII u v = core * ζ` (`core = (μ−μ_{≤u})*(Λ−Λ_{≤v})`), hence
   `|vaughanTypeII u v n| ≤ τ(n)·log n` (`abs_vaughanTypeII_le249`), hence
   `∑_{n≤X}‖…‖² ≤ 2X(X+1)(log X)²` (`sum_sq_vaughanTypeII_le249`, using
   `τ(n) ≤ 2√n`), hence by the sharp large sieve
   `primMeanSq166 Q X (vaughanTypeII u v) ≤ 16(X+Q²)X(X+1)(log X)²`
   (`primMeanSq166_vaughanTypeII_le249`).
3. **§3** the constant comparison: at the top of the BV range the target scale is
   `X^{3/2}/(log X)`, while the §2 bound is `≍ X³(log X)²`; the gap is
   `≍ X^{3/2}(log X)³`.  The exact reason is the one recorded in
   `boxRoute_shortfall238` (`Phase238VaughanTaoForm.lean:575`) and
   `research/wave6/WALL_A_apdev.md` §4.3: at `u = v = 1` the Type-II coefficient is
   `Λ − log`, so a Type-II bound at the consumed parameters *is* a
   Bombieri–Vinogradov estimate; only a genuinely new bilinear input (using
   `min(d,e) ≤ √X` on the hyperbola `de ≤ X`) can close it.

## Statement integrity

Nothing is weakened: `TypeIIPieceL2Hyp238` is used verbatim, and the unproved
statement is recorded as a `Prop` (`TypeIIPieceL2Remaining249`), never as an axiom.
No `sorry`/`admit`/`axiom`/`native_decide` is used.  Erdős 479 remains open, and
no Bombieri–Vinogradov estimate is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The target, and its exact place in the BV chain -/

/-- **The remaining Type-II input, named:** `∃ K, TypeIIPieceL2Hyp238 K 2`.
This is the exact target of the phase; it is *not* proved (BV strength). -/
def TypeIIPieceL2Remaining249 : Prop := ∃ K : ℝ, TypeIIPieceL2Hyp238 K 2

/-- **The target implies the open weighted ψ mean square.**  From the Phase 239
chain: the Type-I piece at `u = v = 1` is Pólya–Vinogradov (`typeIPieceL2AtOne239`,
`K₁ = 1024`) and the three-piece Vaughan split turns a Type-II mean square into
`PsiMeanSqHyp166 (3(2·1024+K)) 2`. -/
theorem psiMeanSq_of_typeIIPieceL2_249 {K : ℝ} (h : TypeIIPieceL2Hyp238 K 2) :
    ∃ K' : ℝ, PsiMeanSqHyp166 K' 2 :=
  ⟨3 * (2 * 1024 + K), psiMeanSqHyp166_of_typeIAtOne_typeII239 typeIPieceL2AtOne239 h⟩

/-- **The target implies the BV level sum** (Phase 239
`bvLevelSum183_primT219_of_typeII239`): `∃ C, BVLevelSum183 C primT219`.
This is the BV-strength wall: `BVLevelSum183` is not proved unconditionally
anywhere in the tree (`Phase237BVLevelSum.lean` header). -/
theorem bvLevelSum_of_typeIIPieceL2Remaining249 (h : TypeIIPieceL2Remaining249) :
    ∃ C : ℝ, BVLevelSum183 C primT219 := by
  obtain ⟨K, hK⟩ := h
  exact ⟨Real.sqrt (3 * (2 * 1024 + K)), bvLevelSum183_primT219_of_typeII239 hK⟩

/-! ### The reverse assembly: Type II from (ψ mean square + Type I) -/

/-- `psiChiOf` is additive in the coefficient sequence. -/
theorem psiChiOf_add249 {q : ℕ} (a b : ℕ → ℝ) (X : ℕ) (χ : DirichletCharacter ℂ q) :
    psiChiOf (fun n => a n + b n) X χ = psiChiOf a X χ + psiChiOf b X χ := by
  unfold psiChiOf
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring

/-- `psiChiOf` is additive in the coefficient sequence (difference form). -/
theorem psiChiOf_sub249 {q : ℕ} (a b : ℕ → ℝ) (X : ℕ) (χ : DirichletCharacter ℂ q) :
    psiChiOf (fun n => a n - b n) X χ = psiChiOf a X χ - psiChiOf b X χ := by
  unfold psiChiOf
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring

/-- **Three-piece reverse assembly:** for real coefficient sequences `a, b, c`,
`primMeanSq166 Q X (a−b−c) ≤ 3(primMeanSq a + primMeanSq b + primMeanSq c)`,
from `‖x−y−z‖² ≤ 3(x²+y²+z²)` and the additivity of `psiChiOf`. -/
theorem primMeanSq166_sub_three_le249 (Q X : ℕ) (a b c : ℕ → ℝ) :
    primMeanSq166 Q X (fun n => a n - b n - c n)
      ≤ 3 * (primMeanSq166 Q X a + primMeanSq166 Q X b + primMeanSq166 Q X c) := by
  have hterm : ∀ q ∈ Finset.Icc 2 Q,
      ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖psiChiOf (fun n => a n - b n - c n) X χ‖ ^ 2 / (q.totient : ℝ)
        ≤ 3 * (‖psiChiOf a X χ‖ ^ 2 / (q.totient : ℝ)
            + ‖psiChiOf b X χ‖ ^ 2 / (q.totient : ℝ)
            + ‖psiChiOf c X χ‖ ^ 2 / (q.totient : ℝ)) := by
    intro q hq χ _
    have hq0 : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
    have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq0
    have hnorm : ‖psiChiOf (fun n => a n - b n - c n) X χ‖ ^ 2
        ≤ 3 * (‖psiChiOf a X χ‖ ^ 2 + ‖psiChiOf b X χ‖ ^ 2
          + ‖psiChiOf c X χ‖ ^ 2) := by
      have hdecomp : psiChiOf (fun n => a n - b n - c n) X χ
          = psiChiOf a X χ - psiChiOf b X χ - psiChiOf c X χ := by
        rw [psiChiOf_sub249, psiChiOf_sub249]
      rw [hdecomp]
      have htri : ‖psiChiOf a X χ - psiChiOf b X χ - psiChiOf c X χ‖
          ≤ ‖psiChiOf a X χ‖ + ‖psiChiOf b X χ‖ + ‖psiChiOf c X χ‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have hnum : (‖psiChiOf a X χ‖ + ‖psiChiOf b X χ‖ + ‖psiChiOf c X χ‖) ^ 2
          ≤ 3 * (‖psiChiOf a X χ‖ ^ 2 + ‖psiChiOf b X χ‖ ^ 2
            + ‖psiChiOf c X χ‖ ^ 2) := by
        nlinarith [sq_nonneg (‖psiChiOf a X χ‖ - ‖psiChiOf b X χ‖),
          sq_nonneg (‖psiChiOf a X χ‖ - ‖psiChiOf c X χ‖),
          sq_nonneg (‖psiChiOf b X χ‖ - ‖psiChiOf c X χ‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hnum
    calc ‖psiChiOf (fun n => a n - b n - c n) X χ‖ ^ 2 / (q.totient : ℝ)
        ≤ 3 * (‖psiChiOf a X χ‖ ^ 2 + ‖psiChiOf b X χ‖ ^ 2
            + ‖psiChiOf c X χ‖ ^ 2) / (q.totient : ℝ) :=
          div_le_div_of_nonneg_right hnorm hφpos.le
      _ = 3 * (‖psiChiOf a X χ‖ ^ 2 / (q.totient : ℝ)
            + ‖psiChiOf b X χ‖ ^ 2 / (q.totient : ℝ)
            + ‖psiChiOf c X χ‖ ^ 2 / (q.totient : ℝ)) := by ring
  calc primMeanSq166 Q X (fun n => a n - b n - c n)
      = ∑ q ∈ Finset.Icc 2 Q,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖psiChiOf (fun n => a n - b n - c n) X χ‖ ^ 2 / (q.totient : ℝ) := rfl
    _ ≤ ∑ q ∈ Finset.Icc 2 Q,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            3 * (‖psiChiOf a X χ‖ ^ 2 / (q.totient : ℝ)
              + ‖psiChiOf b X χ‖ ^ 2 / (q.totient : ℝ)
              + ‖psiChiOf c X χ‖ ^ 2 / (q.totient : ℝ)) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun χ hχ => hterm q hq χ hχ
    _ = 3 * (primMeanSq166 Q X a + primMeanSq166 Q X b + primMeanSq166 Q X c) := by
        simp only [primMeanSq166, ← Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **The converse direction, modulo the Type-I piece.**  If the weighted ψ mean
square `PsiMeanSqHyp166 K A` holds *and* the Type-I pieces hold at all truncation
parameters (`TypeIPieceL2Hyp238 K₁ A`), then the Type-II piece holds:
`TypeIIPieceL2Hyp238 (3(K+2K₁)) A`.

This is the exact assembly `II(u,v) = Λ − I₁(u) − I₂(u,v)`
(`vaughan_identity_apply`) together with `‖x−y−z‖² ≤ 3(x²+y²+z²)`.  It shows that
Type II is the *only* piece not controlled by the pair (ψ mean square, Type I);
it is not a proof of the target, because `TypeIPieceL2Hyp238` is itself open
(its `u = X` clause is literally `PsiMeanSqHyp166`, Phase 239 header). -/
theorem typeIIPieceL2Hyp238_of_psiMeanSq_of_typeI249 {K K₁ : ℝ} {A : ℕ}
    (hI : TypeIPieceL2Hyp238 K₁ A) (h : PsiMeanSqHyp166 K A) :
    TypeIIPieceL2Hyp238 (3 * (K + 2 * K₁)) A := by
  intro X Q u v hQ hX hrange
  have hpsi : primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ K * vaughanScale238 X Q A := by
    have h' := h X Q hQ hX hrange
    unfold vaughanScale238
    calc primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
        ≤ K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A) := h'
      _ = K * ((X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A)) := by ring
  have hI1 := hI.1 X Q u hQ hX hrange
  have hI2 := hI.2 X Q u v hQ hX hrange
  have hscale : (0 : ℝ) ≤ vaughanScale238 X Q A := by
    unfold vaughanScale238
    positivity
  have hsplit : (fun n => vaughanTypeII u v n)
      = fun n => ArithmeticFunction.vonMangoldt n
          - vaughanTypeI1 u n - vaughanTypeI2 u v n := by
    funext n
    have h := vaughan_identity_apply u v n
    linarith
  rw [hsplit]
  calc primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n
          - vaughanTypeI1 u n - vaughanTypeI2 u v n)
      ≤ 3 * (primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
          + primMeanSq166 Q X (fun n => vaughanTypeI1 u n)
          + primMeanSq166 Q X (fun n => vaughanTypeI2 u v n)) :=
        primMeanSq166_sub_three_le249 Q X _ _ _
    _ ≤ 3 * (K * vaughanScale238 X Q A + K₁ * vaughanScale238 X Q A
          + K₁ * vaughanScale238 X Q A) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (add_le_add hpsi hI1) hI2
    _ = 3 * (K + 2 * K₁) * vaughanScale238 X Q A := by ring

/-! ## 2. The coefficient structure of the Type-II piece

`vaughanTypeII u v = core * ζ` with `core = (μ−μ_{≤u})*(Λ−Λ_{≤v})`
(`Phase224SingleDPieces.vaughanTypeII_apply_eq_sum_divisors224`).  The two core
factors satisfy `|μ−μ_{≤u}| ≤ 1` and `|Λ−Λ_{≤v}| ≤ Λ`; the `ζ`-convolution
therefore costs a divisor sum, and `∑_{d|n}Λ(d) = log n`
(`ArithmeticFunction.vonMangoldt_sum`).  The result is `|II(n)| ≤ τ(n)log n`
and then the sharp-sieve mean square bound. -/

/-- `|(μ − μ_{≤u})(n)| ≤ 1`. -/
theorem abs_moebius_sub_trunc_le249 (u n : ℕ) :
    |(moebiusR - truncAF u moebiusR) n| ≤ 1 := by
  have hμ : |moebiusR n| ≤ 1 := by
    have e : moebiusR n = ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
      unfold moebiusR
      rw [ArithmeticFunction.intCoe_apply]
    rw [e, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [sub_apply, truncAF_apply]
  split_ifs with h
  · rw [sub_self, abs_zero]
    norm_num
  · rwa [sub_zero]

/-- `|(Λ − Λ_{≤v})(n)| ≤ Λ(n)`. -/
theorem abs_vonMangoldt_sub_trunc_le249 (v n : ℕ) :
    |(ArithmeticFunction.vonMangoldt - truncAF v ArithmeticFunction.vonMangoldt) n|
      ≤ ArithmeticFunction.vonMangoldt n := by
  rw [sub_apply, truncAF_apply]
  split_ifs with h
  · rw [sub_self, abs_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg
  · rw [sub_zero, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- Antidiagonal sum of `Λ` on the second coordinate is `log d`:
`∑_{xy=d}Λ(y) = ∑_{y|d}Λ(y) = log d`
(`Nat.sum_divisorsAntidiagonal'`, `ArithmeticFunction.vonMangoldt_sum`). -/
theorem sum_divisorsAntidiagonal_vonMangoldt_snd249 (d : ℕ) :
    (∑ x ∈ d.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2) = Real.log d := by
  rw [Nat.sum_divisorsAntidiagonal' (f := fun _ y => ArithmeticFunction.vonMangoldt y)]
  exact ArithmeticFunction.vonMangoldt_sum

/-- **The `ζ`-free core has size `≤ log d`:** `|core d| ≤ ∑_{xy=d}Λ(y) = log d`. -/
theorem abs_typeIICore_le_log249 (u v d : ℕ) :
    |((moebiusR - truncAF u moebiusR)
        * (ArithmeticFunction.vonMangoldt - truncAF v ArithmeticFunction.vonMangoldt)) d|
      ≤ Real.log d := by
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ d.divisorsAntidiagonal,
        (moebiusR - truncAF u moebiusR) x.1
          * (ArithmeticFunction.vonMangoldt - truncAF v ArithmeticFunction.vonMangoldt) x.2|
      ≤ ∑ x ∈ d.divisorsAntidiagonal,
          |(moebiusR - truncAF u moebiusR) x.1
            * (ArithmeticFunction.vonMangoldt - truncAF v
              ArithmeticFunction.vonMangoldt) x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ d.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul]
        refine (mul_le_mul (abs_moebius_sub_trunc_le249 u x.1)
          (abs_vonMangoldt_sub_trunc_le249 v x.2) (abs_nonneg _) (by norm_num)).trans ?_
        rw [one_mul]
    _ = Real.log d := sum_divisorsAntidiagonal_vonMangoldt_snd249 d

/-- **Type-II coefficient bound:** `|vaughanTypeII u v n| ≤ τ(n)·log n`,
where `τ(n) = n.divisors.card`. -/
theorem abs_vaughanTypeII_le249 (u v n : ℕ) :
    |vaughanTypeII u v n| ≤ (n.divisors.card : ℝ) * Real.log n := by
  rw [vaughanTypeII_apply_eq_sum_divisors224]
  calc |∑ d ∈ n.divisors,
        ((moebiusR - truncAF u moebiusR)
          * (ArithmeticFunction.vonMangoldt - truncAF v ArithmeticFunction.vonMangoldt)) d|
      ≤ ∑ d ∈ n.divisors,
          |((moebiusR - truncAF u moebiusR)
            * (ArithmeticFunction.vonMangoldt - truncAF v ArithmeticFunction.vonMangoldt)) d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors, Real.log n := by
        apply Finset.sum_le_sum
        intro d hd
        refine (abs_typeIICore_le_log249 u v d).trans ?_
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
          (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
        exact Real.log_le_log (by exact_mod_cast hpos)
          (by exact_mod_cast Nat.divisor_le hd)
    _ = (n.divisors.card : ℝ) * Real.log n := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Divisor count:** `τ(n) = n.divisors.card ≤ 2√n`: pair each divisor `d`
with `n/d`; `min d (n/d)` has every value with at most two preimages and is
`≤ √n`. -/
theorem card_divisors_le_two_sqrt249 (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hmain : n.divisors.card ≤ 2 * Nat.sqrt n := by
    have hfiber : ∀ b ∈ n.divisors.image (fun d => min d (n / d)),
        (n.divisors.filter (fun a => min a (n / a) = b)).card ≤ 2 := by
      intro b _
      have hsub : n.divisors.filter (fun a => min a (n / a) = b) ⊆
          ({b, n / b} : Finset ℕ) := by
        intro a ha
        obtain ⟨ha, hfa⟩ := Finset.mem_filter.mp ha
        obtain ⟨hadvd, hn0⟩ := Nat.mem_divisors.mp ha
        rcases le_total a (n / a) with hle | hle
        · rw [min_eq_left hle] at hfa
          rw [← hfa]
          exact Finset.mem_insert_self _ _
        · rw [min_eq_right hle] at hfa
          rw [← hfa]
          refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
          exact (Nat.div_div_self hadvd hn0).symm
      calc (n.divisors.filter (fun a => min a (n / a) = b)).card
          ≤ ({b, n / b} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have himage : n.divisors.image (fun d => min d (n / d)) ⊆
        Finset.Icc 1 (Nat.sqrt n) := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hadvd, hn0⟩ := Nat.mem_divisors.mp ha
      have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hipos : 0 < a := Nat.pos_of_dvd_of_pos hadvd hpos
      have h1 : 1 ≤ min a (n / a) :=
        le_min hipos (Nat.div_pos (Nat.le_of_dvd hpos hadvd) hipos)
      have h2 : min a (n / a) ≤ Nat.sqrt n := by
        rw [Nat.le_sqrt]
        have hmul : min a (n / a) * min a (n / a) ≤ a * (n / a) :=
          Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
        rwa [Nat.mul_div_cancel' hadvd] at hmul
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    calc n.divisors.card
        ≤ 2 * (n.divisors.image (fun d => min d (n / d))).card :=
          Finset.card_le_mul_card_image _ 2 hfiber
      _ ≤ 2 * (Finset.Icc 1 (Nat.sqrt n)).card :=
          Nat.mul_le_mul_left 2 (Finset.card_le_card himage)
      _ = 2 * Nat.sqrt n := by
          rw [Nat.card_Icc]
          simp
  have hsqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt
      (show ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) by
        exact_mod_cast Nat.sqrt_le' n)
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h
  calc (n.divisors.card : ℝ) ≤ ((2 * Nat.sqrt n : ℕ) : ℝ) := by exact_mod_cast hmain
    _ = 2 * (Nat.sqrt n : ℝ) := by push_cast; ring
    _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith

/-- **Type-II coefficient `ℓ²` bound:** `∑_{n≤X}‖vaughanTypeII u v n‖²
≤ 2X(X+1)(log X)²` (`|II n| ≤ τ(n)log n`, `τ(n) ≤ 2√n`, `∑_{n≤X}4n = 2X(X+1)`). -/
theorem sum_sq_vaughanTypeII_le249 (u v X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, ‖vaughanTypeII u v n‖ ^ 2
      ≤ 2 * (X : ℝ) * ((X : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 := by
  have hlogX : 0 ≤ Real.log (X : ℝ) := by
    rcases Nat.eq_zero_or_pos X with hX | hX
    · subst hX
      simp
    · exact Real.log_nonneg (by exact_mod_cast hX)
  have hterm : ∀ n ∈ Finset.Icc 1 X, ‖vaughanTypeII u v n‖ ^ 2
      ≤ 4 * (n : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnX := (Finset.mem_Icc.mp hn).2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnX' : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
    have hlogn : Real.log (n : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hnpos hnX'
    have h1 : ‖vaughanTypeII u v n‖ ≤ (n.divisors.card : ℝ) * Real.log (X : ℝ) :=
      (abs_vaughanTypeII_le249 u v n).trans
        (mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg _))
    have h2 : (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := card_divisors_le_two_sqrt249 n
    have h4 : ‖vaughanTypeII u v n‖ ≤ 2 * Real.sqrt (n : ℝ) * Real.log (X : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 hlogX)
    calc ‖vaughanTypeII u v n‖ ^ 2
        ≤ (2 * Real.sqrt (n : ℝ) * Real.log (X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = 4 * (n : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          ring
  have hsum_range : ∀ Y : ℕ,
      (∑ i ∈ Finset.range Y, (((i + 1 : ℕ)) : ℝ)) = (Y : ℝ) * ((Y : ℝ) + 1) / 2 := by
    intro Y
    induction Y with
    | zero => simp
    | succ Y ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hsum : (∑ n ∈ Finset.Icc 1 X, (n : ℝ)) = (X : ℝ) * ((X : ℝ) + 1) / 2 := by
    rw [sum_Icc_one_eq_sum_range239 (fun n => (n : ℝ))]
    exact hsum_range X
  calc ∑ n ∈ Finset.Icc 1 X, ‖vaughanTypeII u v n‖ ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 X, 4 * (n : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = 4 * (Real.log (X : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 X, (n : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
    _ = 4 * (Real.log (X : ℝ)) ^ 2 * ((X : ℝ) * ((X : ℝ) + 1) / 2) := by
        rw [hsum]
    _ = 2 * (X : ℝ) * ((X : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Sharp-sieve weighted mean square of the Type-II piece:**
`primMeanSq166 Q X (vaughanTypeII u v) ≤ 16(X+Q²)X(X+1)(log X)²`.

This is the sharp large sieve `primMeanSq166_le_sieve238` (`≤ 8(X+Q²)∑‖a‖²`)
applied to the coefficient `ℓ²` bound `sum_sq_vaughanTypeII_le249`
(`∑_{n≤X}‖II(n)‖² ≤ 2X(X+1)(log X)²`).  It is unconditional but far from the
target scale `X²/Q/(log X)⁴` of `TypeIIPieceL2Hyp238` (see §3 of the header). -/
theorem primMeanSq166_vaughanTypeII_le249 (u v Q X : ℕ) :
    primMeanSq166 Q X (vaughanTypeII u v)
      ≤ 16 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * ((X : ℝ) + 1)
          * (Real.log (X : ℝ)) ^ 2 := by
  have h := primMeanSq166_le_sieve238 sharpLargeSieve238 Q X (vaughanTypeII u v)
  have h2 := sum_sq_vaughanTypeII_le249 u v X
  have hfac : (0 : ℝ) ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) := by positivity
  calc primMeanSq166 Q X (vaughanTypeII u v)
      ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2)
          * ∑ n ∈ Finset.Icc 1 X, ‖vaughanTypeII u v n‖ ^ 2 := h
    _ ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2)
          * (2 * (X : ℝ) * ((X : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hfac
    _ = 16 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * ((X : ℝ) + 1)
          * (Real.log (X : ℝ)) ^ 2 := by ring

end ProofGen.Erdos479
