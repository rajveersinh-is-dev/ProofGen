module

public import ProofGen.Erdos479.Phase71SquareTests
public import Mathlib.FieldTheory.Galois.Abelian

/-!
# Erdős Problem 479: Phase 72 — The quartic `Dep₁` test

Decision of the sole residual predicate of Phase 71. In the undecided
regime (`m.factorization 2 = 0`, `n.factorization 2 = 1`,
`(sqfInt k).natAbs ∣ oddPart(l)`, `s = 2`), Phase 71 reduced `Dep₁` to

  `(∃ y ∈ Fcyc, y² = u) ∨ (∃ y ∈ Fcyc, y² = -u)`,  `u² = k ∈ ℚ`,

i.e. whether `√√k ∈ ℚ(ζ_{2l})`. Phase 43 §3.4 (T-4)(ii) reduces the
*fourth-power* question for a rational square `c²` to whether `c` or
`-c` is a square; applied here (`y⁴ = k`) it leaves exactly this
quartic test on `u = √k`. The test is decided here completely.

## The criterion

Write `k = d·t²` with `d = sqfInt k` squarefree and `t ∈ ℤˣ`, and
`N = 2l`. Then `√u ∈ ℚ(ζ_N)` (for either sign of `u`) iff one of:

* `d = 1` and `t` or `-t` is a square in `ℚ(ζ_N)` — a (T-sq) test,
  since then `u = ±t ∈ ℚ`;
* `d = -1` and `2|t|` is a square in `ℚ(ζ_N)` — a (T-sq) test, since
  then `u = ±i·t` and `√(i·t)` is built from `√(2|t|)` by
  `(√(2|t|)·(1+i))/2`;
* `d ∉ {1, -1}`: **never**. Indeed if `y² = ±u`, `y ∈ ℚ(ζ_N)`, then
  `ℚ(y)` is a Galois subfield of the abelian cyclotomic extension, so
  it contains `i·y` (via an automorphism negating `√d`); hence
  `y ∈ ℚ(i, √d)` with `y² = t·√d`, which coefficient comparison in the
  biquadratic field `ℚ(i, √d)` (`d` squarefree, `|d| > 1`) rules out.

In particular in the census sub-regime `sqf(k)` odd, `≠ 1`, the test
fails except possibly when `sqf(k) = -1`, where it is the explicit
`|disc(sqf(2|t|))| ∣ N` condition above. The headline theorem
specializes Phase 71's `finrank_KMN_eq_arith_uncond` in the undecided
regime with `Dep₁` replaced by the arithmetic predicate `dep1Arith`,
giving a single-valued `d₂`: the factor is `1` iff `dep1Arith`,
else `2` (`Dep₂` holds in the regime).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField Topology

/-- `ℚ(i) ⊆ ℂ` as an intermediate field (the coefficient field of the
biquadratic representation below). -/
noncomputable abbrev quadI : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I}

/-- Elements of `ℚ⟮i⟯` are `a + b·i` with rational `a, b`. -/
theorem exists_rat_add_rat_mul_I_of_mem_quadI {x : ℂ} (hx : x ∈ quadI) :
    ∃ a b : ℚ, x = (a : ℂ) + (b : ℂ) * Complex.I := by
  have hIint : IsIntegral ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (-1 : ℚ),
      Polynomial.monic_X_pow_sub_C (-1 : ℚ) (by norm_num), ?_⟩
    have hcast : algebraMap ℚ ℂ (-1 : ℚ) = (-1 : ℂ) := by simp
    have hIsq : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hcast, hIsq]
    norm_num
  have halg : ∀ y ∈ ({Complex.I} : Set ℂ), IsAlgebraic ℚ y := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hIint.isAlgebraic
  have hxA : x ∈ Algebra.adjoin ℚ ({Complex.I} : Set ℂ) := by
    have h := (IntermediateField.mem_toSubalgebra _ _).mpr hx
    rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at h
  have key : ∀ y ∈ Algebra.adjoin ℚ ({Complex.I} : Set ℂ),
      ∃ a b : ℚ, y = (a : ℂ) + (b : ℂ) * Complex.I := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨0, 1, by simp⟩
    | algebraMap r =>
        exact ⟨r, 0, by simp⟩
    | add y z _ _ ihy ihz =>
        obtain ⟨a, b, rfl⟩ := ihy
        obtain ⟨c, d, rfl⟩ := ihz
        refine ⟨a + c, b + d, ?_⟩
        push_cast
        ring
    | mul y z _ _ ihy ihz =>
        obtain ⟨a, b, rfl⟩ := ihy
        obtain ⟨c, d, rfl⟩ := ihz
        refine ⟨a * c - b * d, a * d + b * c, ?_⟩
        push_cast
        have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (b : ℂ) * (d : ℂ) * hII
  exact key x hxA

/-- Coefficient extraction for `a + b·i = 0` with rational coefficients. -/
theorem rat_eq_zero_of_add_mul_I_eq_zero {a b : ℚ}
    (h : (a : ℂ) + (b : ℂ) * Complex.I = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- No element of `ℚ(i)` squares to a squarefree integer `e ∉ {±1}`:
`(a+bi)² = e` forces `2ab = 0`, leaving `a² = e` or `b² = -e` in `ℚ`. -/
theorem false_of_sq_eq_intCast_of_mem_quadI {e : ℤ} {z : ℂ}
    (he : Squarefree e) (he1 : e ≠ 1) (hem1 : e ≠ -1)
    (hz : z ∈ quadI) (hzz : z ^ 2 = (e : ℂ)) : False := by
  obtain ⟨a, b, rfl⟩ := exists_rat_add_rat_mul_I_of_mem_quadI hz
  have hsq : ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 =
      (((a ^ 2 - b ^ 2 : ℚ)) : ℂ) + (((2 * a * b : ℚ)) : ℂ) * Complex.I := by
    push_cast
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (b : ℂ) ^ 2 * hII
  have hzz2 : (((a ^ 2 - b ^ 2 : ℚ)) : ℂ) + (((2 * a * b : ℚ)) : ℂ) * Complex.I =
      (e : ℂ) := by rw [← hsq]; exact hzz
  have h0 : (((a ^ 2 - b ^ 2 - (e : ℚ) : ℚ)) : ℂ) +
      (((2 * a * b : ℚ)) : ℂ) * Complex.I = 0 := by
    push_cast
    push_cast at hzz2
    linear_combination hzz2
  obtain ⟨hreal, himag⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
  have hrealQ : a ^ 2 - b ^ 2 = (e : ℚ) := sub_eq_zero.mp hreal
  rcases mul_eq_zero.mp himag with h2a | hb0
  · -- `2a = 0`, so `a = 0`: `b² = -e` in `ℚ`.
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp h2a with h2 | ha0
      · norm_num at h2
      · exact ha0
    have hb2 : b ^ 2 = (((-e : ℤ)) : ℚ) := by
      rw [ha0] at hrealQ
      push_cast at hrealQ ⊢
      linear_combination -hrealQ
    have hsqfneg : Squarefree (-e) :=
      squarefree_int_of_natAbs (by
        rw [Int.natAbs_neg]
        exact squarefree_natAbs_of_squarefree he)
    exact not_isSquare_intCast_rat_of_squarefree (d := -e) hsqfneg (by
      intro hcon; apply hem1; omega) ⟨b, by linear_combination -hb2⟩
  · -- `b = 0`: `a² = e` in `ℚ`.
    have ha2 : a ^ 2 = ((e : ℤ) : ℚ) := by
      rw [hb0] at hrealQ
      simpa using hrealQ
    exact not_isSquare_intCast_rat_of_squarefree he he1
      ⟨a, by linear_combination -ha2⟩

/-- Representations over `ℚ(i)`: every element of `ℚ(i)(s)`, `s² = d`,
is `a + b·s` with `a, b ∈ ℚ(i)`. -/
theorem exists_add_mul_of_mem_quadI_adjoin {d : ℤ} {s x : ℂ} (hs : s ^ 2 = (d : ℂ))
    (hx : x ∈ IntermediateField.adjoin quadI {s}) :
    ∃ a b : ℂ, a ∈ quadI ∧ b ∈ quadI ∧ x = a + b * s := by
  have hsintQ : IsIntegral ℚ s := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℚ),
      Polynomial.monic_X_pow_sub_C (d : ℚ) (by norm_num), ?_⟩
    have hcast : algebraMap ℚ ℂ (d : ℚ) = ((d : ℤ) : ℂ) := by simp
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hcast, hs, sub_self]
  have hsintF : IsIntegral quadI s := hsintQ.tower_top
  have halg : ∀ y ∈ ({s} : Set ℂ), IsAlgebraic quadI y := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hsintF.isAlgebraic
  have hxA : x ∈ Algebra.adjoin quadI ({s} : Set ℂ) := by
    have h := (IntermediateField.mem_toSubalgebra _ _).mpr hx
    rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at h
  have hss : s * s = (d : ℂ) := by rw [← pow_two]; exact hs
  have hdmem : ((d : ℤ) : ℂ) ∈ quadI := IntermediateField.intCast_mem _ _
  have key : ∀ y ∈ Algebra.adjoin quadI ({s} : Set ℂ),
      ∃ a b : ℂ, a ∈ quadI ∧ b ∈ quadI ∧ y = a + b * s := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨0, 1, zero_mem _, one_mem _, by simp⟩
    | algebraMap r =>
        refine ⟨(r : ℂ), 0, r.2, zero_mem _, ?_⟩
        simp
    | add y z _ _ ihy ihz =>
        obtain ⟨a, b, ha, hb, rfl⟩ := ihy
        obtain ⟨c, e, hc, he, rfl⟩ := ihz
        exact ⟨a + c, b + e, add_mem ha hc, add_mem hb he, by ring⟩
    | mul y z _ _ ihy ihz =>
        obtain ⟨a, b, ha, hb, rfl⟩ := ihy
        obtain ⟨c, e, hc, he, rfl⟩ := ihz
        refine ⟨a * c + b * e * (d : ℂ), a * e + b * c,
          add_mem (mul_mem ha hc) (mul_mem (mul_mem hb he) hdmem),
          add_mem (mul_mem ha he) (mul_mem hb hc), ?_⟩
        linear_combination (b * e) * hss
  exact key x hxA

/-- Coercion transfer: elements of `ℚ⟮y⟯` inside `ℚ(ζ_N)` (as a type)
coerce into `ℚ⟮y⟯ ⊆ ℂ`. -/
theorem coe_mem_adjoin_of_mem_adjoin_cycloAdj {ζ y : ℂ} (hy : y ∈ cycloAdj ζ)
    {w : ↥(cycloAdj ζ)}
    (hw : w ∈ IntermediateField.adjoin ℚ ({⟨y, hy⟩} : Set ↥(cycloAdj ζ))) :
    (w : ℂ) ∈ IntermediateField.adjoin ℚ {y} := by
  have key : ∀ w : ↥(cycloAdj ζ),
      w ∈ IntermediateField.adjoin ℚ ({⟨y, hy⟩} : Set ↥(cycloAdj ζ)) →
      (w : ℂ) ∈ IntermediateField.adjoin ℚ {y} := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw =>
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact IntermediateField.subset_adjoin ℚ ({y} : Set ℂ) (Set.mem_singleton y)
    | algebraMap r =>
        exact IntermediateField.algebraMap_mem _ _
    | add x z _ _ ihx ihz => simpa using add_mem ihx ihz
    | inv x _ ihx => simpa using inv_mem ihx
    | mul x z _ _ ihx ihz => simpa using mul_mem ihx ihz
  exact key w hw

/-- **Galois negation.** If `s² = d` (squarefree `d ≠ 1`) lies in
`ℚ(ζ_N)`, some `ℚ`-automorphism of `ℚ(ζ_N)` sends `s` to `-s`:
otherwise `s` would be fixed by all of `Gal`, hence rational. -/
theorem exists_gal_neg_of_sq_eq_mem_cycloAdj {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {s : ℂ} (hsmem : s ∈ cycloAdj ζ) (hs : s ^ 2 = (d : ℂ)) :
    ∃ σ : Gal(↥(cycloAdj ζ)/ℚ), σ ⟨s, hsmem⟩ = -⟨s, hsmem⟩ := by
  haveI : NeZero N := ⟨hN⟩
  haveI : FiniteDimensional ℚ ↥(cycloAdj ζ) :=
    IntermediateField.finiteDimensional_adjoin (fun y hy => by
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact (hζ.isIntegral (Nat.pos_of_ne_zero hN)).tower_top)
  haveI : IsCyclotomicExtension {N} ℚ ↥(cycloAdj ζ) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      N ℚ ℂ (cycloAdj ζ) hζ).mpr rfl
  haveI : IsGalois ℚ ↥(cycloAdj ζ) := IsCyclotomicExtension.isGalois {N} ℚ _
  have hsnot : (⟨s, hsmem⟩ : ↥(cycloAdj ζ)) ∉ (⊥ : IntermediateField ℚ ↥(cycloAdj ζ)) := by
    intro hbot
    rw [IntermediateField.mem_bot] at hbot
    obtain ⟨r, hr⟩ := hbot
    have hsC : s = (r : ℂ) := by
      have h := congrArg (fun w : ↥(cycloAdj ζ) => (w : ℂ)) hr
      simpa using h.symm
    apply not_isSquare_intCast_rat_of_squarefree hd hd1
    refine ⟨r, ?_⟩
    have hcast : (((r * r : ℚ)) : ℂ) = ((d : ℤ) : ℂ) := by
      push_cast
      rw [← hsC, ← pow_two]
      exact hs
    have hgoal : (d : ℚ) = r * r := by exact_mod_cast hcast.symm
    exact hgoal
  have hnotall : ¬ ∀ σ : Gal(↥(cycloAdj ζ)/ℚ), σ ⟨s, hsmem⟩ = ⟨s, hsmem⟩ :=
    fun hall => hsnot ((IsGalois.mem_bot_iff_fixed _).mpr hall)
  push_neg at hnotall
  obtain ⟨σ, hσ⟩ := hnotall
  refine ⟨σ, ?_⟩
  have hs2FC : (⟨s, hsmem⟩ : ↥(cycloAdj ζ)) ^ 2 =
      algebraMap ℚ ↥(cycloAdj ζ) (d : ℚ) := by
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply]
    rw [hs]
    simp
  have hσsq : (σ ⟨s, hsmem⟩) ^ 2 = (⟨s, hsmem⟩ : ↥(cycloAdj ζ)) ^ 2 := by
    calc (σ ⟨s, hsmem⟩) ^ 2 = σ ((⟨s, hsmem⟩ : ↥(cycloAdj ζ)) ^ 2) :=
          (map_pow σ _ 2).symm
      _ = algebraMap ℚ ↥(cycloAdj ζ) (d : ℚ) := by
          rw [hs2FC, AlgEquiv.commutes]
      _ = (⟨s, hsmem⟩ : ↥(cycloAdj ζ)) ^ 2 := hs2FC.symm
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hσsq) with h | h
  · exact absurd h hσ
  · exact h

/-- `{1, i, s, i·s}` is linearly independent over `ℚ` in `ℂ` when
`s² = d`, `d` squarefree `∉ {±1}`: grouping as `A + B·s = 0` with
`A, B ∈ ℚ(i)` forces `B = 0` (else `s ∈ ℚ(i)`), then `A = 0`. -/
theorem linearIndependent_one_I_s_Is {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    (hdm1 : d ≠ -1) {s : ℂ} (hs : s ^ 2 = (d : ℂ)) :
    LinearIndependent ℚ ![1, Complex.I, s, Complex.I * s] := by
  have hsnot : s ∉ quadI :=
    fun h => false_of_sq_eq_intCast_of_mem_quadI hd hd1 hdm1 h hs
  have hImem : Complex.I ∈ quadI :=
    IntermediateField.subset_adjoin ℚ ({Complex.I} : Set ℂ) (Set.mem_singleton _)
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three] at hg
  have hsum : ((g 0 : ℂ) + (g 1 : ℂ) * Complex.I) +
      ((g 2 : ℂ) + (g 3 : ℂ) * Complex.I) * s = 0 := by
    have hmap : ∀ r : ℚ, algebraMap ℚ ℂ r = (r : ℂ) := fun r => by simp
    simp only [Algebra.smul_def, hmap] at hg
    linear_combination hg
  have hBmem : (g 2 : ℂ) + (g 3 : ℂ) * Complex.I ∈ quadI :=
    add_mem (by simpa using IntermediateField.algebraMap_mem quadI (g 2))
      (mul_mem (by simpa using IntermediateField.algebraMap_mem quadI (g 3)) hImem)
  have hAmem : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I ∈ quadI :=
    add_mem (by simpa using IntermediateField.algebraMap_mem quadI (g 0))
      (mul_mem (by simpa using IntermediateField.algebraMap_mem quadI (g 1)) hImem)
  have hB0 : (g 2 : ℂ) + (g 3 : ℂ) * Complex.I = 0 := by
    by_contra hne
    have hs_eq : s = -((g 0 : ℂ) + (g 1 : ℂ) * Complex.I) /
        ((g 2 : ℂ) + (g 3 : ℂ) * Complex.I) := by
      have hBs : ((g 2 : ℂ) + (g 3 : ℂ) * Complex.I) * s =
          -((g 0 : ℂ) + (g 1 : ℂ) * Complex.I) := by linear_combination hsum
      rw [eq_div_iff hne, mul_comm s]
      exact hBs
    exact hsnot (hs_eq.symm ▸ div_mem (neg_mem hAmem) hBmem)
  have hA0 : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I = 0 := by
    rw [hB0] at hsum
    simpa using hsum
  obtain ⟨hg0, hg1⟩ := rat_eq_zero_of_add_mul_I_eq_zero hA0
  obtain ⟨hg2, hg3⟩ := rat_eq_zero_of_add_mul_I_eq_zero hB0
  fin_cases i <;> simp_all

/-- Degree bound: `4 ≤ [ℚ(i, s) : ℚ]` for `s² = d`, `d` squarefree
`∉ {±1}`, from linear independence of `{1, i, s, i·s}`. -/
theorem four_le_finrank_adjoin_I_s {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    (hdm1 : d ≠ -1) {s : ℂ} (hs : s ^ 2 = (d : ℂ)) :
    4 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {Complex.I, s}) := by
  classical
  have hsintQ : IsIntegral ℚ s := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℚ),
      Polynomial.monic_X_pow_sub_C (d : ℚ) (by norm_num), ?_⟩
    have hcast : algebraMap ℚ ℂ (d : ℚ) = ((d : ℤ) : ℂ) := by simp
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hcast, hs, sub_self]
  have hIint : IsIntegral ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (-1 : ℚ),
      Polynomial.monic_X_pow_sub_C (-1 : ℚ) (by norm_num), ?_⟩
    have hcast : algebraMap ℚ ℂ (-1 : ℚ) = (-1 : ℂ) := by simp
    have hIsq : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hcast, hIsq]
    norm_num
  haveI : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ {Complex.I, s}) :=
    IntermediateField.finiteDimensional_adjoin_pair hIint hsintQ
  set B := IntermediateField.adjoin ℚ {Complex.I, s} with hBdef
  have hImem : Complex.I ∈ B :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hsmem : s ∈ B :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton s))
  have hvC := linearIndependent_one_I_s_Is hd hd1 hdm1 hs
  set vB : Fin 4 → ↥B :=
    ![⟨1, one_mem B⟩, ⟨Complex.I, hImem⟩, ⟨s, hsmem⟩,
      ⟨Complex.I * s, mul_mem hImem hsmem⟩] with hvBdef
  have hcomp : LinearIndependent ℚ (B.val.toLinearMap ∘ vB) := by
    convert hvC using 1
    funext i
    fin_cases i <;> rfl
  have hvB : LinearIndependent ℚ vB := LinearIndependent.of_comp _ hcomp
  have hle := hvB.fintype_card_le_finrank
  simpa using hle

/-- **Impossibility for `d ∉ {±1}`.** If `y⁴ = k` with `y ∈ ℚ(ζ_N)`
and `sqfInt k ∉ {1, -1}`, contradiction: a Galois automorphism
negating `s = y²/t` (`s² = sqfInt k`) shows `i·y ∈ ℚ(y)`, hence
`i ∈ ℚ(y)`; degree comparison (`4 ≤ [ℚ(i,s):ℚ] ≤ [ℚ(y):ℚ] ≤ 4`)
forces `y ∈ ℚ(i, s)`, and writing `y = a + b·s` (`a, b ∈ ℚ(i)`)
gives `(a/b)² = -sqfInt k` in `ℚ(i)`, impossible. -/
theorem false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one {N : ℕ} (hN : N ≠ 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {k : ℤ} (hk : k ≠ 0)
    {y : ℂ} (hy : y ∈ cycloAdj ζ) (hy4 : y ^ 4 = (k : ℂ))
    (hd1 : sqfInt k ≠ 1) (hdm1 : sqfInt k ≠ -1) : False := by
  classical
  obtain ⟨t, ht⟩ := exists_sq_mul_sqfInt hk
  have ht0 : t ≠ 0 := fun h => hk (by rw [ht, h]; simp)
  have htC : ((t : ℤ) : ℂ) ≠ 0 := by exact_mod_cast ht0
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at hy4
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hy4
    exact hk (by exact_mod_cast hy4.symm)
  set s : ℂ := y ^ 2 / ((t : ℤ) : ℂ) with hsdef
  have hs2 : s ^ 2 = ((sqfInt k : ℤ) : ℂ) := by
    have hyc : (y ^ 2) ^ 2 = (k : ℂ) := by
      have e : (y ^ 2) ^ 2 = y ^ 4 := by ring
      rw [e]; exact hy4
    have hkC : (k : ℂ) = ((sqfInt k : ℤ) : ℂ) * (((t : ℤ) : ℂ)) ^ 2 := by
      exact_mod_cast ht
    rw [hsdef, div_pow, hyc, hkC]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 htC)
  have hsmem : s ∈ cycloAdj ζ :=
    div_mem (pow_mem hy 2) (IntermediateField.intCast_mem _ _)
  have hsnotI : s ∉ quadI :=
    fun h => false_of_sq_eq_intCast_of_mem_quadI (squarefree_sqfInt k) hd1 hdm1 h hs2
  haveI : NeZero N := ⟨hN⟩
  haveI : IsCyclotomicExtension {N} ℚ ↥(cycloAdj ζ) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      N ℚ ℂ (cycloAdj ζ) hζ).mpr rfl
  haveI : IsAbelianGalois ℚ ↥(cycloAdj ζ) := IsCyclotomicExtension.isAbelianGalois {N} ℚ _
  obtain ⟨σ, hσ⟩ := exists_gal_neg_of_sq_eq_mem_cycloAdj hN hζ
    (squarefree_sqfInt k) hd1 hsmem hs2
  have hyvFC : (⟨y, hy⟩ : ↥(cycloAdj ζ)) ^ 2 =
      algebraMap ℚ ↥(cycloAdj ζ) (((t : ℤ)) : ℚ) * ⟨s, hsmem⟩ := by
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, IntermediateField.coe_mul,
      IntermediateField.coe_algebraMap_apply]
    have htcast : algebraMap ℚ ℂ (((t : ℤ)) : ℚ) = ((t : ℤ) : ℂ) := by simp
    rw [htcast, hsdef]
    field_simp
  have hσyFC : (σ ⟨y, hy⟩) ^ 2 = -((⟨y, hy⟩ : ↥(cycloAdj ζ)) ^ 2) := by
    calc (σ ⟨y, hy⟩) ^ 2 = σ ((⟨y, hy⟩ : ↥(cycloAdj ζ)) ^ 2) := (map_pow σ _ 2).symm
      _ = σ (algebraMap ℚ ↥(cycloAdj ζ) (((t : ℤ)) : ℚ) * ⟨s, hsmem⟩) := by rw [hyvFC]
      _ = algebraMap ℚ ↥(cycloAdj ζ) (((t : ℤ)) : ℚ) * σ ⟨s, hsmem⟩ := by
          rw [map_mul, AlgEquiv.commutes]
      _ = -(algebraMap ℚ ↥(cycloAdj ζ) (((t : ℤ)) : ℚ) * ⟨s, hsmem⟩) := by
          rw [hσ, mul_neg]
      _ = -((⟨y, hy⟩ : ↥(cycloAdj ζ)) ^ 2) := by rw [hyvFC]
  set KFC := IntermediateField.adjoin ℚ ({⟨y, hy⟩} : Set ↥(cycloAdj ζ)) with hKFCdef
  have hmapσ : KFC.map (σ : ↥(cycloAdj ζ) →ₐ[ℚ] ↥(cycloAdj ζ)) = KFC :=
    (IntermediateField.normal_iff_forall_map_eq'.mp inferInstance) σ
  have hzFCmem : σ ⟨y, hy⟩ ∈ KFC := by
    rw [← hmapσ, IntermediateField.mem_map]
    exact ⟨⟨y, hy⟩, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _), rfl⟩
  have hzCmem : ((σ ⟨y, hy⟩ : ↥(cycloAdj ζ)) : ℂ) ∈
      IntermediateField.adjoin ℚ {y} :=
    coe_mem_adjoin_of_mem_adjoin_cycloAdj hy hzFCmem
  have hzC2 : (((σ ⟨y, hy⟩ : ↥(cycloAdj ζ)) : ℂ)) ^ 2 = -(y ^ 2) := by
    have h := congrArg (fun w : ↥(cycloAdj ζ) => (w : ℂ)) hσyFC
    simpa using h
  have hIysq : (Complex.I * y) ^ 2 = -(y ^ 2) := by
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (y ^ 2) * hII
  have hIymem : Complex.I * y ∈ IntermediateField.adjoin ℚ {y} := by
    have hsqeq : (((σ ⟨y, hy⟩ : ↥(cycloAdj ζ)) : ℂ)) ^ 2 = (Complex.I * y) ^ 2 := by
      rw [hzC2, hIysq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqeq with h | h
    · rw [← h]; exact hzCmem
    · have heq : Complex.I * y = -(((σ ⟨y, hy⟩ : ↥(cycloAdj ζ)) : ℂ)) := by
        linear_combination h
      rw [heq]; exact neg_mem hzCmem
  have hImemKC : Complex.I ∈ IntermediateField.adjoin ℚ {y} := by
    have hdiv : Complex.I * y / y ∈ IntermediateField.adjoin ℚ {y} :=
      div_mem hIymem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton y))
    have heq : Complex.I * y / y = Complex.I := mul_div_cancel_right₀ _ hy0
    rwa [heq] at hdiv
  have hsmemKC : s ∈ IntermediateField.adjoin ℚ {y} := by
    rw [hsdef]
    exact div_mem
      (pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton y)) 2)
      (IntermediateField.intCast_mem _ _)
  set B := IntermediateField.adjoin ℚ {Complex.I, s} with hBdef
  have hBleK : B ≤ IntermediateField.adjoin ℚ {y} := by
    rw [hBdef, IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hImemKC
    · exact hsmemKC
  have hyint : IsIntegral ℚ y := by
    refine ⟨Polynomial.X ^ 4 - Polynomial.C (k : ℚ),
      Polynomial.monic_X_pow_sub_C (k : ℚ) (by norm_num), ?_⟩
    have hcast : algebraMap ℚ ℂ (k : ℚ) = ((k : ℤ) : ℂ) := by simp
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hcast, hy4, sub_self]
  haveI : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ {y}) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hyint)
  have hfinrankK : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {y}) ≤ 4 := by
    rw [IntermediateField.adjoin.finrank hyint]
    have haeval0 : Polynomial.aeval y (Polynomial.X ^ 4 - Polynomial.C (k : ℚ)) = 0 := by
      have hcast : algebraMap ℚ ℂ (k : ℚ) = ((k : ℤ) : ℂ) := by simp
      simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, hcast, hy4, sub_self]
    have hdvd : minpoly ℚ y ∣ (Polynomial.X ^ 4 - Polynomial.C (k : ℚ)) :=
      minpoly.dvd ℚ y haeval0
    have hdeg : (Polynomial.X ^ 4 - Polynomial.C (k : ℚ)).natDegree = 4 := by
      compute_degree!
    have hle := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.monic_X_pow_sub_C (k : ℚ) (by norm_num : (4 : ℕ) ≠ 0)).ne_zero
    rwa [hdeg] at hle
  have hBeqK : B = IntermediateField.adjoin ℚ {y} :=
    IntermediateField.eq_of_le_of_finrank_le hBleK
      (le_trans hfinrankK (four_le_finrank_adjoin_I_s (squarefree_sqfInt k) hd1 hdm1 hs2))
  have hymemB : y ∈ B := by
    rw [hBeqK]
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton y)
  have hBleRestrict : B ≤ (IntermediateField.adjoin quadI {s}).restrictScalars ℚ := by
    rw [hBdef, IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have hmem : Complex.I ∈ IntermediateField.adjoin quadI {s} := by
        have h := IntermediateField.algebraMap_mem
          (IntermediateField.adjoin quadI {s})
          (⟨Complex.I, IntermediateField.subset_adjoin ℚ _
            (Set.mem_singleton Complex.I)⟩ : ↥quadI)
        simpa using h
      exact hmem
    · exact IntermediateField.subset_adjoin quadI {s} (Set.mem_singleton s)
  have hymemAdj : y ∈ IntermediateField.adjoin quadI {s} :=
    hBleRestrict hymemB
  obtain ⟨a, b, ha, hb, hrep⟩ := exists_add_mul_of_mem_quadI_adjoin hs2 hymemAdj
  have hy2 : y ^ 2 = ((t : ℤ) : ℂ) * s := by
    rw [hsdef]
    field_simp
  have hexp : (a + b * s) ^ 2 =
      (a ^ 2 + b ^ 2 * ((sqfInt k : ℤ) : ℂ)) + (2 * a * b) * s := by
    have hss : s * s = ((sqfInt k : ℤ) : ℂ) := by rw [← pow_two]; exact hs2
    linear_combination (b * b) * hss
  have hsum0 : (a ^ 2 + b ^ 2 * ((sqfInt k : ℤ) : ℂ)) +
      (2 * a * b - ((t : ℤ) : ℂ)) * s = 0 := by
    have h1 : (a + b * s) ^ 2 = ((t : ℤ) : ℂ) * s := by
      rw [← hrep]; exact hy2
    rw [hexp] at h1
    linear_combination h1
  have htmem : ((t : ℤ) : ℂ) ∈ quadI := IntermediateField.intCast_mem _ _
  have h2mem : (2 : ℂ) ∈ quadI := by
    have h : ((2 : ℤ) : ℂ) ∈ quadI := IntermediateField.intCast_mem _ _
    simpa using h
  have hc2 : 2 * a * b - ((t : ℤ) : ℂ) = 0 := by
    by_contra hne
    have hs_eq : s = -((a ^ 2 + b ^ 2 * ((sqfInt k : ℤ) : ℂ))) /
        (2 * a * b - ((t : ℤ) : ℂ)) := by
      have hBs : (2 * a * b - ((t : ℤ) : ℂ)) * s =
          -((a ^ 2 + b ^ 2 * ((sqfInt k : ℤ) : ℂ))) := by linear_combination hsum0
      rw [eq_div_iff hne, mul_comm s]
      exact hBs
    have hnum : (a ^ 2 + b ^ 2 * ((sqfInt k : ℤ) : ℂ)) ∈ quadI :=
      add_mem (pow_mem ha 2)
        (mul_mem (pow_mem hb 2) (IntermediateField.intCast_mem _ _))
    have hden : (2 * a * b - ((t : ℤ) : ℂ)) ∈ quadI :=
      sub_mem (mul_mem (mul_mem h2mem ha) hb) htmem
    exact hsnotI (hs_eq.symm ▸ div_mem (neg_mem hnum) hden)
  have hc1 : a ^ 2 + b ^ 2 * ((sqfInt k : ℤ) : ℂ) = 0 := by
    rw [hc2] at hsum0
    simpa using hsum0
  have ha0 : a ≠ 0 := by
    intro h
    apply htC
    rw [h] at hc2
    simp only [mul_zero, zero_mul, zero_sub, neg_eq_zero] at hc2
    exact hc2
  have hb0 : b ≠ 0 := by
    intro h
    apply htC
    rw [h] at hc2
    simp only [mul_zero, zero_sub, neg_eq_zero] at hc2
    exact hc2
  have hzmem : a / b ∈ quadI := div_mem ha hb
  have hz2 : (a / b) ^ 2 = ((-(sqfInt k) : ℤ) : ℂ) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb0)]
    push_cast
    linear_combination hc1
  have hsqfneg : Squarefree (-(sqfInt k)) :=
    squarefree_int_of_natAbs (by
      rw [Int.natAbs_neg]
      exact sqfInt_squarefree k)
  exact false_of_sq_eq_intCast_of_mem_quadI hsqfneg (by
    intro hcon; apply hdm1; omega) (by
    intro hcon; apply hd1; omega) hzmem hz2

/-- Normalizing a square root of `k = d·t²`: `v/t` squares to `d`. -/
theorem sq_div_sq_of_sq_eq {k t : ℤ} {w : ℂ} (ht : k = sqfInt k * t ^ 2)
    (ht0 : t ≠ 0) (hw : w ^ 2 = (k : ℂ)) :
    (w / ((t : ℤ) : ℂ)) ^ 2 = ((sqfInt k : ℤ) : ℂ) ∧
      w = ((t : ℤ) : ℂ) * (w / ((t : ℤ) : ℂ)) := by
  have htC : ((t : ℤ) : ℂ) ≠ 0 := by exact_mod_cast ht0
  have hkC : (k : ℂ) = ((sqfInt k : ℤ) : ℂ) * (((t : ℤ) : ℂ)) ^ 2 := by
    exact_mod_cast ht
  constructor
  · rw [div_pow, hw, hkC]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 htC)
  · field_simp

/-- **Quartic criterion in `ℚ(ζ_N)`.** `√u ∈ ℚ(ζ_N)` for some sign of
`u` (with `u² = k`) holds iff `sqfInt k = 1` and `±t` is a square in
`ℚ(ζ_N)`, or `sqfInt k = -1` and `2|t|` is a square there
(`k = sqfInt k · t²`). For `sqfInt k ∉ {±1}` it never holds. -/
theorem exists_sq_sqrt_or_neg_cycloAdj_iff {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {k : ℤ} (hk : k ≠ 0) {u : ℂ}
    (hu : u ^ 2 = (k : ℂ)) (hu0 : u ≠ 0) (humem : u ∈ cycloAdj ζ) :
    ((∃ y ∈ cycloAdj ζ, y ^ 2 = u) ∨ (∃ y ∈ cycloAdj ζ, y ^ 2 = -u)) ↔
      ∃ t : ℤ, k = sqfInt k * t ^ 2 ∧
        ((sqfInt k = 1 ∧
            ((∃ y ∈ cycloAdj ζ, y ^ 2 = ((t : ℤ) : ℂ)) ∨
              (∃ y ∈ cycloAdj ζ, y ^ 2 = ((-t : ℤ) : ℂ)))) ∨
          (sqfInt k = -1 ∧
            ∃ y ∈ cycloAdj ζ, y ^ 2 = (((2 * ((t.natAbs : ℤ))) : ℤ) : ℂ))) := by
  obtain ⟨t0, ht0⟩ := exists_sq_mul_sqfInt hk
  have ht00 : t0 ≠ 0 := fun h => hk (by rw [ht0, h]; simp)
  constructor
  · -- Forward: normalize `v = y²` by `t0`.
    intro hdep
    have hex : ∃ y ∈ cycloAdj ζ, y ^ 2 = u ∨ y ^ 2 = -u := by
      rcases hdep with ⟨y, hm, hy⟩ | ⟨y, hm, hy⟩
      · exact ⟨y, hm, Or.inl hy⟩
      · exact ⟨y, hm, Or.inr hy⟩
    obtain ⟨y, hymem, hyv⟩ := hex
    have hv2 : (y ^ 2) ^ 2 = (k : ℂ) := by
      rcases hyv with h | h <;> rw [h] <;> simpa using hu
    have hy4 : y ^ 4 = (k : ℂ) := by
      have e : (y ^ 2) ^ 2 = y ^ 4 := by ring
      rw [e] at hv2; exact hv2
    set s : ℂ := y ^ 2 / ((t0 : ℤ) : ℂ) with hsdef
    have hs2 : s ^ 2 = ((sqfInt k : ℤ) : ℂ) :=
      (sq_div_sq_of_sq_eq ht0 ht00 hv2).1
    have hv_eq : y ^ 2 = ((t0 : ℤ) : ℂ) * s :=
      (sq_div_sq_of_sq_eq ht0 ht00 hv2).2
    have hsmem : s ∈ cycloAdj ζ :=
      div_mem (pow_mem hymem 2) (IntermediateField.intCast_mem _ _)
    by_cases hd1 : sqfInt k = 1
    · refine ⟨t0, ht0, Or.inl ⟨hd1, ?_⟩⟩
      rw [hd1] at hs2
      simp only [Int.cast_one] at hs2
      rcases sq_eq_one_iff.mp hs2 with hs | hs
      · refine Or.inl ⟨y, hymem, ?_⟩
        rw [hv_eq, hs, mul_one]
      · refine Or.inr ⟨y, hymem, ?_⟩
        rw [hv_eq, hs]
        push_cast
        ring
    · by_cases hdm1 : sqfInt k = -1
      · refine ⟨t0, ht0, Or.inr ⟨hdm1, ?_⟩⟩
        rw [hdm1] at hs2
        have hs2' : s ^ 2 = -1 := by
          rw [hs2]; simp
        by_cases ht0ge : 0 ≤ t0
        · refine ⟨y * (1 - s), mul_mem hymem (sub_mem (one_mem _) hsmem), ?_⟩
          have h1s : (1 - s) ^ 2 = -2 * s := by linear_combination hs2'
          rw [mul_pow, h1s, hv_eq]
          have hcalc : ((t0 : ℤ) : ℂ) * s * (-2 * s) = 2 * ((t0 : ℤ) : ℂ) := by
            linear_combination (-2 * ((t0 : ℤ) : ℂ)) * hs2'
          rw [hcalc]
          push_cast [Int.natAbs_of_nonneg ht0ge]
          ring
        · have ht0lt : t0 < 0 := lt_of_not_ge ht0ge
          refine ⟨y * (1 + s), mul_mem hymem (add_mem (one_mem _) hsmem), ?_⟩
          have h1s : (1 + s) ^ 2 = 2 * s := by linear_combination hs2'
          rw [mul_pow, h1s, hv_eq]
          have hcalc : ((t0 : ℤ) : ℂ) * s * (2 * s) = -2 * ((t0 : ℤ) : ℂ) := by
            linear_combination (2 * ((t0 : ℤ) : ℂ)) * hs2'
          rw [hcalc]
          push_cast [abs_of_neg ht0lt]
          ring
      · exact (false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one hN hζ hk
          hymem hy4 hd1 hdm1).elim
  · -- Backward: work with the witness 	.
    rintro ⟨t, ht, hcase⟩
    have ht0 : t ≠ 0 := fun h => hk (by rw [ht, h]; simp)
    set s : ℂ := u / ((t : ℤ) : ℂ) with hsdef
    have hs2u : s ^ 2 = ((sqfInt k : ℤ) : ℂ) :=
      (sq_div_sq_of_sq_eq ht ht0 hu).1
    have hu_eq : u = ((t : ℤ) : ℂ) * s :=
      (sq_div_sq_of_sq_eq ht ht0 hu).2
    have hsmem : s ∈ cycloAdj ζ :=
      div_mem humem (IntermediateField.intCast_mem _ _)
    rcases hcase with ⟨hd1, htest⟩ | ⟨hdm1, atest⟩
    · -- d = 1: u = ±t, and the test gives y² = ±t.
      rw [hd1] at hs2u
      simp only [Int.cast_one] at hs2u
      have hu_eq' : u = ((t : ℤ) : ℂ) ∨ u = -((t : ℤ) : ℂ) := by
        rcases sq_eq_one_iff.mp hs2u with h | h
        · refine Or.inl ?_
          rw [hu_eq, h, mul_one]
        · refine Or.inr ?_
          rw [hu_eq, h]
          push_cast
          ring
      rcases htest with ⟨y, hm, hy⟩ | ⟨y, hm, hy⟩ <;>
        rcases hu_eq' with hu' | hu'
      · exact Or.inl ⟨y, hm, by rw [hy, hu']⟩
      · exact Or.inr ⟨y, hm, by rw [hy, hu']; ring⟩
      · exact Or.inr ⟨y, hm, by push_cast at hy; rw [hy, hu']⟩
      · exact Or.inl ⟨y, hm, by push_cast at hy; rw [hy, hu']⟩
    · -- d = -1: build y from  with ² = 2|t| and 1 ± s.
      rw [hdm1] at hs2u
      have hs2' : s ^ 2 = -1 := by rw [hs2u]; simp
      obtain ⟨a, amem, ha⟩ := atest
      have h2mem : (2 : ℂ) ∈ cycloAdj ζ := by
        have h : ((2 : ℤ) : ℂ) ∈ cycloAdj ζ := IntermediateField.intCast_mem _ _
        simpa using h
      by_cases htge : 0 ≤ t
      · have h2s : (1 + s) ^ 2 = 2 * s := by linear_combination hs2'
        refine Or.inl ⟨a * (1 + s) / 2,
          div_mem (mul_mem amem (add_mem (one_mem _) hsmem)) h2mem, ?_⟩
        rw [div_pow, mul_pow, ha, h2s, hu_eq]
        push_cast [Int.natAbs_of_nonneg htge]
        field_simp
      · have htlt : t < 0 := lt_of_not_ge htge
        have h1s : (1 - s) ^ 2 = -2 * s := by linear_combination hs2'
        refine Or.inl ⟨a * (1 - s) / 2,
          div_mem (mul_mem amem (sub_mem (one_mem _) hsmem)) h2mem, ?_⟩
        rw [div_pow, mul_pow, ha, h1s, hu_eq]
        push_cast [abs_of_neg htlt]
        field_simp

/-- Necessity form: for `sqfInt k ∉ {±1}`, `√u` is never in
`ℚ(ζ_N)` for either sign of `u` (`u² = k`). -/
theorem not_exists_sq_sqrt_or_neg_cycloAdj_of_sqfInt_ne {N : ℕ} (hN : N ≠ 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {k : ℤ} (hk : k ≠ 0)
    (hd1 : sqfInt k ≠ 1) (hdm1 : sqfInt k ≠ -1) {u : ℂ}
    (hu : u ^ 2 = (k : ℂ)) (hu0 : u ≠ 0) :
    ¬ ((∃ y ∈ cycloAdj ζ, y ^ 2 = u) ∨ (∃ y ∈ cycloAdj ζ, y ^ 2 = -u)) := by
  intro h
  have humem : u ∈ cycloAdj ζ := by
    rcases h with ⟨y, hm, hy⟩ | ⟨y, hm, hy⟩
    · rw [← hy]; exact pow_mem hm 2
    · have : u = -(y ^ 2) := by linear_combination hy
      rw [this]; exact neg_mem (pow_mem hm 2)
  obtain ⟨t, _, (⟨h1, -⟩ | ⟨hm1, -⟩)⟩ :=
    (exists_sq_sqrt_or_neg_cycloAdj_iff hN hζ hk hu hu0 humem).mp h
  · exact hd1 h1
  · exact hdm1 hm1

/-- **The arithmetic `Dep₁` predicate.** With `k = sqfInt k · t²`:
`sqfInt k = 1` and (`t` or `-t` passes (T-sq) against `2l`), or
`sqfInt k = -1` and `2|t|` passes (T-sq) against `2l`. -/
def dep1Arith (m n : ℕ) (k : ℤ) : Prop :=
  ∃ t : ℤ, k = sqfInt k * t ^ 2 ∧
    ((sqfInt k = 1 ∧
        ((quadDisc (sqfInt t)).natAbs ∣ 2 * Nat.lcm m n ∨
          (quadDisc (sqfInt (-t))).natAbs ∣ 2 * Nat.lcm m n)) ∨
      (sqfInt k = -1 ∧
        (quadDisc (sqfInt (2 * ((t.natAbs : ℤ))))).natAbs ∣ 2 * Nat.lcm m n))

/-- `dep1Arith` is false when `sqfInt k ∉ {±1}` (by definition). -/
theorem not_dep1Arith_of_sqfInt_ne_pm_one {m n : ℕ} {k : ℤ}
    (hd1 : sqfInt k ≠ 1) (hdm1 : sqfInt k ≠ -1) : ¬ dep1Arith m n k := by
  rintro ⟨t, -, (⟨h1, -⟩ | ⟨hm1, -⟩)⟩
  · exact hd1 h1
  · exact hdm1 hm1

/-- Bridge: the quartic disjunction in `Fcyc` is the quartic
disjunction for the coerced element in `ℚ(ζ_{2l}) ⊆ ℂ`. -/
theorem exists_sq_sqrt_or_neg_fcyc_iff {m n : ℕ} {k : ℤ} {u : Fcyc m n k} :
    ((∃ y : Fcyc m n k, y ^ 2 = u) ∨ (∃ y : Fcyc m n k, y ^ 2 = -u)) ↔
      ((∃ y ∈ cycloAdj (zetaC (Nat.lcm m n)), y ^ 2 = (((u : KMN m n k) : ℂ))) ∨
        (∃ y ∈ cycloAdj (zetaC (Nat.lcm m n)), y ^ 2 = -(((u : KMN m n k) : ℂ)))) := by
  constructor
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · refine Or.inl ⟨((y : KMN m n k) : ℂ),
        coe_mem_cycloAdj_zetaC_of_mem_fcyc y.2, ?_⟩
      have h2 := congrArg (fun w : Fcyc m n k => (((w : KMN m n k) : ℂ))) hy
      simpa using h2
    · refine Or.inr ⟨((y : KMN m n k) : ℂ),
        coe_mem_cycloAdj_zetaC_of_mem_fcyc y.2, ?_⟩
      have h2 := congrArg (fun w : Fcyc m n k => (((w : KMN m n k) : ℂ))) hy
      simpa using h2
  · rintro (⟨x, hxmem, hxsq⟩ | ⟨x, hxmem, hxsq⟩)
    · obtain ⟨y, hy⟩ := exists_fcyc_val_eq_of_mem_cycloAdj hxmem
      refine Or.inl ⟨y, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      simp only [IntermediateField.coe_pow, hy]
      exact hxsq
    · obtain ⟨y, hy⟩ := exists_fcyc_val_eq_of_mem_cycloAdj hxmem
      refine Or.inr ⟨y, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      simp only [IntermediateField.coe_pow, IntermediateField.coe_neg, hy]
      exact hxsq

/-- **Dep₁ decided in the undecided regime.** Under
`v₂(m) = 0`, `v₂(n) = 1`, `(sqfInt k).natAbs ∣ oddPart(l)`, the
`Dep₁` predicate of Phase 71 holds iff `dep1Arith m n k`. -/
theorem dep1_iff_dep1Arith_undecided {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hk : k ≠ 0) (hmfact : m.factorization 2 = 0)
    (hnfact : n.factorization 2 = 1)
    (hkdvd : (sqfInt k).natAbs ∣
      Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) :
    (∃ c : Fcyc m n k,
        algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
        algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4 * algebraMap ℚ (Fcyc m n k)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      dep1Arith m n k := by
  classical
  obtain ⟨u, hu, hu0, -, -, -, hdep1iff, -⟩ :=
    undecided_regime_dep1 hm hn hk hmfact hnfact hkdvd
  rw [hdep1iff, exists_sq_sqrt_or_neg_fcyc_iff]
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have huC : (((u : KMN m n k) : ℂ)) ^ 2 = (k : ℂ) := by
    have h := congrArg (fun w : Fcyc m n k => (((w : KMN m n k) : ℂ))) hu
    simpa using h
  have huC0 : (((u : KMN m n k) : ℂ)) ≠ 0 := by
    intro h
    apply hu0
    apply Subtype.ext
    apply Subtype.ext
    simpa using h
  have humem : (((u : KMN m n k) : ℂ)) ∈ cycloAdj (zetaC (Nat.lcm m n)) :=
    coe_mem_cycloAdj_zetaC_of_mem_fcyc u.2
  rw [exists_sq_sqrt_or_neg_cycloAdj_iff (by omega : 2 * Nat.lcm m n ≠ 0)
    (zetaC_prim hl_ne) hk huC huC0 humem]
  have htest : ∀ a : ℤ, a ≠ 0 →
      ((∃ y ∈ cycloAdj (zetaC (Nat.lcm m n)), y ^ 2 = ((a : ℤ) : ℂ)) ↔
        (quadDisc (sqfInt a)).natAbs ∣ 2 * Nat.lcm m n) := by
    intro a ha
    rw [← exists_sq_fcyc_iff_mem_cycloAdj (m := m) (n := n) (k := k) (d := a)]
    exact exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond (k := k) hm hn ha
  constructor
  · rintro ⟨t, ht, hcase⟩
    have ht0 : t ≠ 0 := fun h => hk (by rw [ht, h]; simp)
    rcases hcase with ⟨hd1, htest'⟩ | ⟨hdm1, atest⟩
    · refine ⟨t, ht, Or.inl ⟨hd1, ?_⟩⟩
      rcases htest' with h | h
      · exact Or.inl ((htest t ht0).mp h)
      · exact Or.inr ((htest (-t) (neg_ne_zero.mpr ht0)).mp h)
    · refine ⟨t, ht, Or.inr ⟨hdm1, ?_⟩⟩
      have hne : (2 * ((t.natAbs : ℤ))) ≠ 0 :=
        mul_ne_zero (by norm_num) (by exact_mod_cast Int.natAbs_ne_zero.mpr ht0)
      exact (htest (2 * ((t.natAbs : ℤ))) hne).mp atest
  · rintro ⟨t, ht, hcase⟩
    have ht0 : t ≠ 0 := fun h => hk (by rw [ht, h]; simp)
    rcases hcase with ⟨hd1, htest'⟩ | ⟨hdm1, atest⟩
    · refine ⟨t, ht, Or.inl ⟨hd1, ?_⟩⟩
      rcases htest' with h | h
      · exact Or.inl ((htest t ht0).mpr h)
      · exact Or.inr ((htest (-t) (neg_ne_zero.mpr ht0)).mpr h)
    · refine ⟨t, ht, Or.inr ⟨hdm1, ?_⟩⟩
      have hne : (2 * ((t.natAbs : ℤ))) ≠ 0 :=
        mul_ne_zero (by norm_num) (by exact_mod_cast Int.natAbs_ne_zero.mpr ht0)
      exact (htest (2 * ((t.natAbs : ℤ))) hne).mpr atest

/-- **Headline: single-valued `d₂` in the undecided regime.**
Specialization of `finrank_KMN_eq_arith_uncond` under
`v₂(m) = 0`, `v₂(n) = 1`, `(sqfInt k).natAbs ∣ oddPart(l)`: the
first 2-step factor is `1` (`Even (l/m)`), `Dep₂` holds, and `Dep₁`
is replaced by `dep1Arith`. Hence `d₂ = if dep1Arith then 1 else 2`. -/
theorem finrank_KMN_eq_arith_dep1Arith_uncond {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ))
    (hmfact : m.factorization 2 = 0) (hnfact : n.factorization 2 = 1)
    (hkdvd : (sqfInt k).natAbs ∣
      Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient *
        ((Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) *
          (Nat.gcd m n / 2 ^ ((Nat.gcd m n).factorization 2))) *
        (if dep1Arith m n k then 1 else 2) := by
  classical
  obtain ⟨u, hu, hu0, -, hevenlm, -, -, hdep2⟩ :=
    undecided_regime_dep1 hm hn hk hmfact hnfact hkdvd
  have hdep1 := dep1_iff_dep1Arith_undecided hm hn hk hmfact hnfact hkdvd
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hl2 : (Nat.lcm m n).factorization 2 = 1 := by
    rw [Nat.factorization_lcm hm hn]
    simp [Finsupp.sup_apply, hmfact, hnfact]
  have h2fact : (2 : ℕ).factorization 2 = 1 := by
    simp [Nat.Prime.factorization_self Nat.prime_two]
  have hl2fact : (2 * Nat.lcm m n).factorization 2 = 2 := by
    rw [Nat.factorization_mul (by norm_num) hl_ne]
    simp [Finsupp.add_apply, hl2, h2fact]
  rw [finrank_KMN_eq_arith_uncond hm hn hm_sq hn_sq hk hr]
  simp only [hdep1]
  rw [ite_eq_right (by rw [hl2fact]; norm_num), ite_eq_left (Or.inl hevenlm)]
  by_cases harr : dep1Arith m n k
  · rw [ite_eq_left harr, ite_eq_left harr]
  · rw [ite_eq_right harr, ite_eq_right harr, ite_eq_left hdep2]

/-- Headline corollary: if `sqfInt k ∉ {±1}` (the generic census
sub-regime), `d₂ = 2` in the undecided regime. -/
theorem finrank_KMN_eq_arith_dep1Arith_uncond_of_sqfInt_ne {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ))
    (hmfact : m.factorization 2 = 0) (hnfact : n.factorization 2 = 1)
    (hkdvd : (sqfInt k).natAbs ∣
      Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))
    (hd1 : sqfInt k ≠ 1) (hdm1 : sqfInt k ≠ -1) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient *
        ((Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) *
          (Nat.gcd m n / 2 ^ ((Nat.gcd m n).factorization 2))) * 2 := by
  rw [finrank_KMN_eq_arith_dep1Arith_uncond hm hn hm_sq hn_sq hk hr
    hmfact hnfact hkdvd]
  simp [not_dep1Arith_of_sqfInt_ne_pm_one hd1 hdm1]

/-- Unfolding of `dep1Arith` at `sqfInt k = 1` for a chosen
decomposition `k = t²`: the (T-sq) tests for `t` and `-t`. -/
theorem dep1Arith_iff_of_sqfInt_eq_one {m n : ℕ} {k t : ℤ}
    (ht : k = sqfInt k * t ^ 2) (hd : sqfInt k = 1) :
    dep1Arith m n k ↔
      ((quadDisc (sqfInt t)).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-t))).natAbs ∣ 2 * Nat.lcm m n) := by
  constructor
  · rintro ⟨t', ht', hcase⟩
    have htsq : t' ^ 2 = t ^ 2 := by
      have h : sqfInt k * t' ^ 2 = sqfInt k * t ^ 2 := by
        rw [ht'.symm, ht.symm]
      exact mul_left_cancel₀ (sqfInt_ne_zero k) h
    rcases hcase with ⟨-, hdisc⟩ | ⟨hm1, -⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp htsq with rfl | rfl
      · exact hdisc
      · rcases hdisc with h | h
        · exact Or.inr h
        · exact Or.inl (by simpa using h)
    · rw [hd] at hm1
      norm_num at hm1
  · intro h
    exact ⟨t, ht, Or.inl ⟨hd, h⟩⟩

/-- Unfolding of `dep1Arith` at `sqfInt k = -1` for a chosen
decomposition `k = -t²`: the (T-sq) test for `2|t|`. -/
theorem dep1Arith_iff_of_sqfInt_eq_neg_one {m n : ℕ} {k t : ℤ}
    (ht : k = sqfInt k * t ^ 2) (hd : sqfInt k = -1) :
    dep1Arith m n k ↔
      (quadDisc (sqfInt (2 * ((t.natAbs : ℤ))))).natAbs ∣ 2 * Nat.lcm m n := by
  constructor
  · rintro ⟨t', ht', hcase⟩
    have htsq : t' ^ 2 = t ^ 2 := by
      have h : sqfInt k * t' ^ 2 = sqfInt k * t ^ 2 := by
        rw [ht'.symm, ht.symm]
      exact mul_left_cancel₀ (sqfInt_ne_zero k) h
    have hnat : t'.natAbs = t.natAbs := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp htsq with h | h
      · rw [h]
      · rw [h, Int.natAbs_neg]
    rcases hcase with ⟨h1, -⟩ | ⟨-, hdisc⟩
    · rw [hd] at h1
      norm_num at h1
    · rwa [hnat] at hdisc
  · intro h
    exact ⟨t, ht, Or.inr ⟨hd, h⟩⟩

end ProofGen.Erdos479
