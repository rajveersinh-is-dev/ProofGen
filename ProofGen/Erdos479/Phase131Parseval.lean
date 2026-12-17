module

public import ProofGen.Erdos479.Phase26LSQ
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Erdős Problem 479: Phase 131a — Fixed-Modulus Parseval and Primitive Orthogonality

Gate G131 groundwork (scout scope): two self-contained components.

- **(A) Generalized fixed-modulus Parseval.** For `q ≥ 1`, any
  `S : Finset ℕ` and coefficients `a : ℕ → ℂ`,
  `∑ χ, ‖∑ n ∈ S, a n * χ n‖² = φ(q) * ∑_{r : ZMod q, r unit} ‖∑_{n ∈ S, n ≡ r} a n‖²`.
  This is the correct class form: summing the class norms over `n ∈ S`
  (as in the scout's first draft) double-counts each congruence class
  once per representative, and non-unit classes contribute `0` on the
  character side (every `χ n = 0` for `n` non-coprime to `q`), so the
  classes must range over unit residues of `ZMod q`, each once.
  Proved by the Phase 26 pattern (`parseval_sum_norm_sq_four`:
  conj-at-unit via `unit_norm_eq_one`, then
  `sum_char_inv_mul_char_eq`), generalized to arbitrary `S`, `a`, `q`.
  The diagonal corollary (pairwise incongruent coprime `S`) gives
  `φ(q) * ∑ ‖a n‖²`.

- **(B) Primitive orthogonality summed over moduli (Möbius form).**
  For `q ≥ 1` and `m n` coprime to `q`,
  `∑_{χ primitive mod q} χ m * conj (χ n)
    = ∑ d ∣ q, μ (q / d) * φ (d) * [m ≡ n (mod d)]`,
  proved by grouping all characters mod `q` by conductor
  (`conductor_dvd_level`, `changeLevel_injective`,
  `conductor_changeLevel`), i.e. the fibre decomposition
  `∑_{all χ mod q} = ∑_{d ∣ q} ∑_{χ primitive mod d}`, followed by
  Mathlib Möbius inversion on the divisor lattice
  (`ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on`).

No large-sieve inequality beyond Parseval is claimed here; Phase 131b
consumes these identities.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Conj of a character value at a unit is the character of the inverse.
(Phase 26 pattern, lines 51–67 of `Phase26LSQ`, generalized to any level.) -/
theorem conj_char_eq_inv_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) : (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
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

/-- Pair orthogonality for arbitrary residues: `∑ χ, χ x * conj (χ y)` is
`φ(q)` iff `x = y` and `y` is a unit, else `0` (each term vanishes when
`y` is a non-unit, since every Dirichlet character vanishes there). -/
theorem sum_char_mul_conj_char {q : ℕ} [NeZero q] (x y : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, χ x * (starRingEnd ℂ) (χ y)) =
      if x = y ∧ IsUnit y then (q.totient : ℂ) else 0 := by
  by_cases hy : IsUnit y
  · have hswap : (∑ χ : DirichletCharacter ℂ q, χ x * (starRingEnd ℂ) (χ y)) =
        ∑ χ : DirichletCharacter ℂ q, χ y⁻¹ * χ x := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [conj_char_eq_inv_char χ hy, mul_comm]
    rw [hswap, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x]
    by_cases hxy : x = y
    · subst hxy
      simp [hy]
    · have hyx : y ≠ x := fun hh => hxy hh.symm
      simp [hxy, hyx, hy]
  · have hz : ∀ χ : DirichletCharacter ℂ q, χ y = 0 := by
      intro χ
      exact (MulChar.apply_eq_zero_iff).mpr hy
    simp [hz, hy]

/-- Pair-orthogonality at natural arguments coprime to the level. -/
theorem sum_char_mul_conj_char_nat {q : ℕ} [NeZero q] {m n : ℕ}
    (_hm : m.Coprime q) (hn : n.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q, χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))) =
      if m ≡ n [MOD q] then (q.totient : ℂ) else 0 := by
  have hnu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  rw [sum_char_mul_conj_char (m : ZMod q) (n : ZMod q)]
  by_cases h : m ≡ n [MOD q]
  · have hcast : (m : ZMod q) = (n : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff m n q).mpr h
    simp [h, hcast, hnu]
  · have hcast : (m : ZMod q) ≠ (n : ZMod q) := by
      intro hh
      exact h ((ZMod.natCast_eq_natCast_iff m n q).mp hh)
    simp [h, hcast]

/-- **Parseval over ℂ, pair form (general `S`, `a`, `q`):**
`((∑ χ, ‖∑ n ∈ S, a n * χ n‖² : ℝ) : ℂ)
  = φ(q) * ∑ n ∑ m, [n ≡ m (mod q) ∧ m unit] * a n * conj (a m)`. -/
theorem parseval_complex_pair {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) :
    (((∑ χ : DirichletCharacter ℂ q,
        ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 : ℝ)) : ℂ) =
      (q.totient : ℂ) * ∑ n ∈ S, ∑ m ∈ S,
        if (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
          then a n * (starRingEnd ℂ) (a m) else 0 := by
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      ((‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ S, ∑ m ∈ S,
          a n * (starRingEnd ℂ) (a m) *
            (χ (n : ZMod q) * (starRingEnd ℂ) (χ (m : ZMod q))) := by
    intro χ
    have hns : ((‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
        (∑ n ∈ S, a n * χ (n : ZMod q)) *
          (starRingEnd ℂ) (∑ n ∈ S, a n * χ (n : ZMod q)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hns, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul]
    ring
  calc (((∑ χ : DirichletCharacter ℂ q,
          ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 : ℝ)) : ℂ)
      = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ S, ∑ m ∈ S,
          a n * (starRingEnd ℂ) (a m) *
            (χ (n : ZMod q) * (starRingEnd ℂ) (χ (m : ZMod q))) := by
        push_cast
        apply Finset.sum_congr rfl
        intro χ _
        rw [← Complex.ofReal_pow]
        exact hterm χ
    _ = ∑ n ∈ S, ∑ m ∈ S, ∑ χ : DirichletCharacter ℂ q,
          a n * (starRingEnd ℂ) (a m) *
            (χ (n : ZMod q) * (starRingEnd ℂ) (χ (m : ZMod q))) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro n _
        exact Finset.sum_comm
    _ = ∑ n ∈ S, ∑ m ∈ S,
          a n * (starRingEnd ℂ) (a m) *
            (∑ χ : DirichletCharacter ℂ q,
              χ (n : ZMod q) * (starRingEnd ℂ) (χ (m : ZMod q))) := by
        apply Finset.sum_congr rfl
        intro n _
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.mul_sum]
    _ = ∑ n ∈ S, ∑ m ∈ S,
          a n * (starRingEnd ℂ) (a m) *
            (if (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
              then (q.totient : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro n _
        apply Finset.sum_congr rfl
        intro m _
        rw [sum_char_mul_conj_char]
    _ = ∑ n ∈ S, ∑ m ∈ S, (q.totient : ℂ) *
          (if (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
            then a n * (starRingEnd ℂ) (a m) else 0) := by
        apply Finset.sum_congr rfl
        intro n _
        apply Finset.sum_congr rfl
        intro m _
        by_cases hc : (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
        · rw [ite_eq_left hc, ite_eq_left hc]; ring
        · rw [ite_eq_right hc, ite_eq_right hc]; simp
    _ = (q.totient : ℂ) * ∑ n ∈ S, ∑ m ∈ S,
          if (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
            then a n * (starRingEnd ℂ) (a m) else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.mul_sum]

/-- **Generalized fixed-modulus Parseval (real, congruence-class form):**
for `q ≥ 1` (as `[NeZero q]`), any finset `S` of naturals and coefficients `a`,
`∑ χ, ‖∑ n ∈ S, a n * χ n‖²
  = φ(q) * ∑_{r : ZMod q} [r unit] * ‖∑_{n ∈ S, (n : ZMod q) = r} a n‖²` (the
`[r unit]` factor being the `if` in the statement).  Non-unit classes and
unrepresented unit classes contribute `0`, as they must. -/
theorem parseval_general {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) =
      (q.totient : ℝ) * ∑ r : ZMod q,
        if IsUnit r then
          ‖∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), a n‖ ^ 2
        else 0 := by
  -- Group the pair sum by fibres of `n ↦ (n : ZMod q)`.
  have hgroup : (∑ n ∈ S, ∑ m ∈ S,
        if (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
          then a n * (starRingEnd ℂ) (a m) else 0) =
      ∑ r : ZMod q, if IsUnit r then
        (∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), a n) *
          (starRingEnd ℂ) (∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), a n)
      else 0 := by
    have hfiber : (∑ r : ZMod q,
        ∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), ∑ m ∈ S,
          if (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
            then a n * (starRingEnd ℂ) (a m) else 0) =
        ∑ n ∈ S, ∑ m ∈ S,
          if (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
            then a n * (starRingEnd ℂ) (a m) else 0 :=
      Finset.sum_fiberwise S (fun n => (n : ZMod q))
        (fun n => ∑ m ∈ S,
          if (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
            then a n * (starRingEnd ℂ) (a m) else 0)
    rw [← hfiber]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : IsUnit r
    · rw [ite_eq_left hr]
      rw [map_sum, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_filter] at hn
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hmr : (m : ZMod q) = r
      · have hc : (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q) :=
          ⟨hn.2.trans hmr.symm, by rw [hmr]; exact hr⟩
        rw [ite_eq_left hc, ite_eq_left hmr]
      · have hnc : ¬((n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)) :=
          fun hc => hmr (hc.1.symm.trans hn.2)
        rw [ite_eq_right hnc, ite_eq_right hmr]
    · rw [ite_eq_right hr]
      apply Finset.sum_eq_zero
      intro n hn
      rw [Finset.mem_filter] at hn
      apply Finset.sum_eq_zero
      intro m _
      apply ite_eq_right
      rintro ⟨hEq, hUnit⟩
      exact hr (by rw [← hn.2, hEq]; exact hUnit)
  have hC : (((∑ χ : DirichletCharacter ℂ q,
        ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 : ℝ)) : ℂ) =
      (((q.totient : ℝ) * ∑ r : ZMod q,
        if IsUnit r then
          ‖∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), a n‖ ^ 2
        else 0 : ℝ) : ℂ) := by
    rw [parseval_complex_pair S a, hgroup]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : IsUnit r
    · rw [ite_eq_left hr, ite_eq_left hr, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · rw [ite_eq_right hr, ite_eq_right hr]; simp
  exact_mod_cast hC

/-- **Diagonal Parseval corollary:** if `S` consists of pairwise
incongruent (mod `q`) naturals coprime to `q`, then
`∑ χ, ‖∑ n ∈ S, a n * χ n‖² = φ(q) * ∑ n ∈ S, ‖a n‖²`. -/
theorem parseval_diagonal {q : ℕ} (hq : 0 < q) {S : Finset ℕ} {a : ℕ → ℂ}
    (hcop : ∀ n ∈ S, n.Coprime q)
    (hinj : ∀ n ∈ S, ∀ m ∈ S, (n : ZMod q) = (m : ZMod q) → n = m) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) =
      (q.totient : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hpair : (∑ n ∈ S, ∑ m ∈ S,
        if (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
          then a n * (starRingEnd ℂ) (a m) else 0) =
      ∑ n ∈ S, a n * (starRingEnd ℂ) (a n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hunit : IsUnit (n : ZMod q) :=
      (ZMod.isUnit_iff_coprime n q).mpr (hcop n hn)
    have hsingle : (∑ m ∈ S,
          if (n : ZMod q) = (m : ZMod q) ∧ IsUnit (m : ZMod q)
            then a n * (starRingEnd ℂ) (a m) else 0) =
        (if (n : ZMod q) = (n : ZMod q) ∧ IsUnit (n : ZMod q)
          then a n * (starRingEnd ℂ) (a n) else 0) :=
      Finset.sum_eq_single_of_mem n hn (fun m hm hmn => by
        apply ite_eq_right
        rintro ⟨hEq, -⟩
        exact hmn (hinj m hm n hn hEq.symm))
    rw [hsingle, ite_eq_left ⟨rfl, hunit⟩]
  have hC : (((∑ χ : DirichletCharacter ℂ q,
        ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 : ℝ)) : ℂ) =
      (((q.totient : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    rw [parseval_complex_pair S a, hpair]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast hC

/-- `Icc 1 N` specialization of `parseval_general`. -/
theorem parseval_Icc {q : ℕ} [NeZero q] (N : ℕ) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2) =
      (q.totient : ℝ) * ∑ r : ZMod q,
        if IsUnit r then
          ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = r), a n‖ ^ 2
        else 0 :=
  parseval_general (Finset.Icc 1 N) a

/-- The primitive-character sub-sum is bounded by the full Parseval sum
(terms are nonnegative), hence by the class form `φ(q) * ∑_r ‖class‖²`. -/
theorem sum_primitive_norm_sq_le_parseval {q : ℕ} [NeZero q]
    (S : Finset ℕ) (a : ℕ → ℂ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) ≤
      (q.totient : ℝ) * ∑ r : ZMod q,
        if IsUnit r then
          ‖∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), a n‖ ^ 2
        else 0 := by
  rw [← parseval_general S a]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _)
    (fun χ _ _ => by positivity)

/-- Evaluation of a character lifted by `changeLevel` at a natural coprime
to the larger level: it agrees with the original character at the same
natural in the smaller level. -/
theorem changeLevel_natCast {q d : ℕ} [NeZero q] (hd : d ∣ q) {y : ℕ}
    (hy : y.Coprime q) (ψ : DirichletCharacter ℂ d) :
    DirichletCharacter.changeLevel hd ψ (y : ZMod q) = ψ (y : ZMod d) := by
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd
    (ZMod.unitOfCoprime y hy)
  rw [ZMod.coe_unitOfCoprime] at h
  rw [h, ZMod.cast_natCast hd]

/-- The fibre of characters mod `q` of conductor exactly `d` (`d ∣ q`) is
the image of the primitive characters mod `d` under `changeLevel`; hence
the two orthogonality sums agree. -/
theorem sum_conductor_filter_eq_sum_primitive {q d m n : ℕ} [NeZero q]
    (hd : d ∣ q) (hm : m.Coprime q) (hn : n.Coprime q) :
    (∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ.conductor = d),
        χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
        ψ (m : ZMod d) * (starRingEnd ℂ) (ψ (n : ZMod d)) := by
  refine (Finset.sum_bij
    (i := fun ψ _ => DirichletCharacter.changeLevel hd ψ) ?_ ?_ ?_ ?_).symm
  · intro ψ hψ
    obtain ⟨-, hprim⟩ := Finset.mem_filter.mp hψ
    have hcond : (DirichletCharacter.changeLevel hd ψ).conductor = d := by
      rw [DirichletCharacter.conductor_changeLevel]
      exact hprim
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩
  · intro ψ₁ _ ψ₂ _ h
    exact DirichletCharacter.changeLevel_injective hd h
  · intro χ hχ
    obtain ⟨-, hcond⟩ := Finset.mem_filter.mp hχ
    obtain rfl : d = χ.conductor := hcond.symm
    exact ⟨χ.primitiveCharacter,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩,
      DirichletCharacter.changeLevel_primitiveCharacter χ⟩
  · intro ψ _
    rw [changeLevel_natCast hd hm ψ, changeLevel_natCast hd hn ψ]

/-- **Fibre decomposition of all-character orthogonality:** for `m n`
coprime to `q ≥ 1`, the sum over all characters mod `q` splits over
conductors as `∑_{d ∣ q} ∑_{χ primitive mod d}`. -/
theorem sum_char_eq_sum_primitive {q m n : ℕ} [NeZero q]
    (hm : m.Coprime q) (hn : n.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q,
        χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))) =
      ∑ d ∈ q.divisors,
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ψ (m : ZMod d) * (starRingEnd ℂ) (ψ (n : ZMod d)) := by
  have hmaps : ∀ χ : DirichletCharacter ℂ q,
      χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) →
        χ.conductor ∈ q.divisors := fun χ _ =>
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩
  calc (∑ χ : DirichletCharacter ℂ q,
          χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q)))
      = ∑ d ∈ q.divisors, ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ.conductor = d),
          χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q)) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ d ∈ q.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            ψ (m : ZMod d) * (starRingEnd ℂ) (ψ (n : ZMod d)) := by
        apply Finset.sum_congr rfl
        intro d hdmem
        exact sum_conductor_filter_eq_sum_primitive
          (Nat.mem_divisors.mp hdmem).1 hm hn

/-- **Primitive orthogonality summed over moduli (Möbius form):** for
`q ≥ 1` and `m n` coprime to `q`,
`∑_{χ primitive mod q} χ m * conj (χ n)
  = ∑ d ∣ q, (μ (q / d) * φ (d) : ℂ) * [m ≡ n (mod d)]`,
by Möbius inversion (`sum_eq_iff_sum_mul_moebius_eq_on`) applied to the
fibre decomposition `sum_char_eq_sum_primitive`. -/
theorem sum_primitive_char_mul_conj_eq {q m n : ℕ} (hq : 0 < q)
    (hm : m.Coprime q) (hn : n.Coprime q) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))) =
      ∑ d ∈ q.divisors,
        ((ArithmeticFunction.moebius (q / d) : ℂ) * (d.totient : ℂ)) *
          (if m ≡ n [MOD d] then (1 : ℂ) else 0) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hfib : ∀ N : ℕ, 0 < N → N ∣ q →
      (∑ d ∈ N.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            ψ (m : ZMod d) * (starRingEnd ℂ) (ψ (n : ZMod d))) =
        if m ≡ n [MOD N] then (N.totient : ℂ) else 0 := by
    intro N hNpos hNq
    have : NeZero N := ⟨hNpos.ne'⟩
    have hmN : m.Coprime N := hm.coprime_dvd_right hNq
    have hnN : n.Coprime N := hn.coprime_dvd_right hNq
    rw [← sum_char_mul_conj_char_nat hmN hnN]
    exact (sum_char_eq_sum_primitive hmN hnN).symm
  have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (s := {d : ℕ | d ∣ q}) (R := ℂ)
    (f := fun d => ∑ ψ ∈ Finset.univ.filter
      (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
        ψ (m : ZMod d) * (starRingEnd ℂ) (ψ (n : ZMod d)))
    (g := fun d => if m ≡ n [MOD d] then (d.totient : ℂ) else 0)
    (fun _ _ hab hb => dvd_trans hab hb)).mp
    (fun N hNpos hNq => hfib N hNpos hNq) q hq (dvd_refl q)
  rw [Nat.sum_divisorsAntidiagonal'
    (f := fun x y => (ArithmeticFunction.moebius x : ℂ) *
      (if m ≡ n [MOD y] then (y.totient : ℂ) else 0))] at hmob
  have hmob2 : (∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) *
        (if m ≡ n [MOD d] then (d.totient : ℂ) else 0) := hmob.symm
  rw [hmob2]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : m ≡ n [MOD d] <;> simp [h]

end ProofGen.Erdos479
