module

public import ProofGen.Erdos479.Phase70TwoPart
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.NumberTheory.FundamentalDiscriminant

/-!
# Erdős Problem 479: Phase 71 — The quadratic criterion (T-sq)

Arithmetic evaluation of the `Fcyc` square tests left open in Phase 70:
for squarefree `d ≠ 0` and `N ≠ 0`, with `ζ` a primitive `N`-th root of
unity in `ℂ`,

  `(∃ x ∈ ℚ⟮ζ⟯, x² = d) ↔ |disc ℚ(√d)| ∣ N`,

where `disc ℚ(√d) = d` if `d ≡ 1 (4)`, else `4d` (the fundamental
discriminant of `ℚ(√d)`). Mathlib has no `ℚ(√p) ⊆ ℚ(ζ_p)` result, no
quadratic-subfield classification of `ℚ(ζ_N)`, and no
conductor/discriminant criterion, so (T-sq) is built here from:

* **L1 (Gauss sums, sufficiency at odd primes).** For an odd prime `p`
  and primitive `ζ_p`, the quadratic Gauss sum for
  `(quadraticChar (ZMod p))` composed into `ℂ` satisfies
  `τ² = χ₄(p)·p` (`gaussSum_sq`) and `τ ∈ ℚ⟮ζ_p⟯` term-by-term
  (`zmodChar_apply`: `ψ a = ζ^a.val`), so `√(χ₄(p)·p) ∈ ℚ(ζ_p)`.
* **L2 (discriminant).** `NumberField.discr ℚ(√d) = quadDisc d` for
  squarefree `d ∉ {0, 1}`, via `QuadraticAlgebra.Int.algEquivIntegralClosure`
  (the order of fundamental discriminant `quadDisc d` is integrally
  closed) and `Algebra.discr_quadraticAlgebra`.
* **L3 (ramification, necessity).** If `√d ∈ ℚ(ζ_N)`, every prime
  `p ∤ N` is unramified in `ℚ(ζ_N)`
  (`IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd`), hence
  unramified in the subfield `ℚ(√d)`, hence `p ∤ disc`
  (`NumberField.not_dvd_discr_iff_forall_liesOver`). The `2`-part when
  `v₂(N) = 2` and `d` is even is the descent
  `ℚ(ζ_{4m}) = ℚ(ζ_m)(i)` (`m` odd): a square root of an even
  squarefree `d` there would descend to `ℚ(ζ_m)`, where `2` is
  unramified — contradiction. This descent is proved below
  (`twoPartSqNecessity_proved`), so (T-sq) is unconditional.
* **L4 (assembly).** Sufficiency by strong induction on `|d|`,
  stripping one odd prime `p ∣ d` at a time and multiplying by
  `√(χ₄(p)·p) ∈ ℚ(ζ_p) ⊆ ℚ(ζ_N)`; base cases `d ∈ {±1, ±2}` are
  explicit roots (`ζ^{N/4}`, `ζ^{N/8} + ζ^{7N/8}`). Necessity assembles
  prime-by-prime through the factorization bounds in
  `dvd_quadDisc_of_conditions`.

The headline equivalence is stated in `ℂ` (inside `cycloAdj ζ`), and
transferred to the `Fcyc` square tests of Phase 70 in the final
corollary. No statement is weakened; any residual input is a named
hypothesis of the exact theorem that needs it.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField Topology

/-- The cyclotomic subfield `ℚ⟮ζ⟯` of `ℂ`. -/
noncomputable abbrev cycloAdj (ζ : ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {ζ}

/-- The discriminant of `ℚ(√d)`: `d` if `d ≡ 1 (4)`, else `4d`. -/
def quadDisc (d : ℤ) : ℤ := if d % 4 = 1 then d else 4 * d

theorem quadDisc_eq_self_of_mod_four_eq_one {d : ℤ} (h : d % 4 = 1) :
    quadDisc d = d := by
  rw [quadDisc, ite_eq_left h]

theorem quadDisc_eq_four_mul_of_mod_four_ne_one {d : ℤ} (h : d % 4 ≠ 1) :
    quadDisc d = 4 * d := by
  rw [quadDisc, ite_eq_right h]

theorem dvd_quadDisc_of_dvd {p : ℤ} {d : ℤ} (h : p ∣ d) : p ∣ quadDisc d := by
  unfold quadDisc
  split_ifs with hd
  · exact h
  · exact h.trans (Dvd.intro 4 (by ring))

/-- A primitive fourth root of unity squares to `-1`. -/
theorem prim_four_sq_eq_neg_one {η : ℂ} (hη : IsPrimitiveRoot η 4) :
    η ^ 2 = -1 := by
  have h1 : (η ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]
    exact hη.pow_eq_one
  have h2 : η ^ 2 ≠ 1 := by
    intro hcon
    have hdvd : (4 : ℕ) ∣ 2 := hη.dvd_of_pow_eq_one 2 hcon
    omega
  rcases sq_eq_one_iff.mp h1 with h | h
  · exact absurd h h2
  · exact h

/-- `χ₄ p ≡ p (mod 4)` for odd `p`: `χ₄` agrees with `p` on `1, 3 mod 4`. -/
theorem chi4_int_modEq_nat {p : ℕ} (hp : p % 2 = 1) :
    ZMod.χ₄ (p : ℤ) ≡ (p : ℤ) [ZMOD 4] := by
  have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcases with h | h
  · have hχ : ZMod.χ₄ (p : ℤ) = 1 := by
      apply ZMod.χ₄_int_one_mod_four
      omega
    rw [hχ]
    unfold Int.ModEq
    omega
  · have hχ : ZMod.χ₄ (p : ℤ) = -1 := by
      apply ZMod.χ₄_int_three_mod_four
      omega
    rw [hχ]
    unfold Int.ModEq
    omega

theorem chi4_int_sq {p : ℕ} (hp : p % 2 = 1) : (ZMod.χ₄ (p : ℤ)) ^ 2 = 1 := by
  have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcases with h | h
  · rw [ZMod.χ₄_int_one_mod_four (by omega : (p : ℤ) % 4 = 1)]
    norm_num
  · rw [ZMod.χ₄_int_three_mod_four (by omega : (p : ℤ) % 4 = 3)]
    norm_num

theorem chi4_int_eq_one_or_neg_one {p : ℕ} (hp : p % 2 = 1) :
    ZMod.χ₄ (p : ℤ) = 1 ∨ ZMod.χ₄ (p : ℤ) = -1 := by
  have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcases with h | h
  · exact Or.inl (ZMod.χ₄_int_one_mod_four (by omega : (p : ℤ) % 4 = 1))
  · exact Or.inr (ZMod.χ₄_int_three_mod_four (by omega : (p : ℤ) % 4 = 3))

/-- **L1: quadratic Gauss sum at an odd prime.** `√(χ₄(p)·p) ∈ ℚ(ζ_p)`,
nonzero. The Gauss sum `τ = ∑ a, χ a * ψ a` lies in `ℚ⟮ζ⟯`
term-by-term (`χ a ∈ ℤ ⊆ ℚ⟮ζ⟯`, `ψ a = ζ^a.val`) and
`τ² = χ(-1)·p = χ₄(p)·p` by `gaussSum_sq`. -/
theorem exists_sq_eq_chi4_mul_prime_mem_cycloAdj {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∃ x ∈ cycloAdj ζ, x ^ 2 = (ZMod.χ₄ (p : ℤ) : ℂ) * (p : ℂ) ∧ x ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hinj : Function.Injective (Int.castRingHom ℂ) :=
    fun a b hab => by
      have h : (a : ℂ) = (b : ℂ) := hab
      exact_mod_cast h
  set χ : MulChar (ZMod p) ℂ :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχdef
  set ψ : AddChar (ZMod p) ℂ :=
    AddChar.zmodChar p ((IsPrimitiveRoot.iff_def ζ p).mp hζ).left with hψdef
  have hχ1 : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff hinj).mpr
      (quadraticChar_ne_one hchar)
  have hχ2 : χ.IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hψ : ψ.IsPrimitive :=
    AddChar.zmodChar_primitive_of_primitive_root p hζ
  have hsq : gaussSum χ ψ ^ 2 = (ZMod.χ₄ (p : ℤ) : ℂ) * (p : ℂ) := by
    rw [gaussSum_sq hχ1 hχ2 hψ]
    have hneg : χ (-1) = ((quadraticChar (ZMod p)) (-1) : ℂ) := rfl
    rw [hneg, quadraticChar_neg_one hchar, ZMod.card p]
    congr 2
  have hmem : gaussSum χ ψ ∈ cycloAdj ζ := by
    rw [gaussSum]
    apply sum_mem
    intro a _
    apply mul_mem
    · have hχa : χ a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := rfl
      rw [hχa]
      exact IntermediateField.intCast_mem _ _
    · have hψa : ψ a = ζ ^ a.val := AddChar.zmodChar_apply _ a
      rw [hψa]
      exact pow_mem (IntermediateField.subset_adjoin ℚ ({ζ} : Set ℂ)
        (Set.mem_singleton ζ)) _
  have hne : gaussSum χ ψ ≠ 0 := by
    apply gaussSum_ne_zero_of_nontrivial _ hχ1 hψ
    rw [ZMod.card p]
    exact_mod_cast hp.ne_zero
  exact ⟨gaussSum χ ψ, hmem, hsq, hne⟩

/-- Explicit `√(−1) ∈ ℚ(ζ_N)` when `4 ∣ N`: `ζ^{N/4}`. -/
theorem exists_sq_eq_neg_one_mem_cycloAdj {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (h4 : 4 ∣ N) :
    ∃ x ∈ cycloAdj ζ, x ^ 2 = -1 := by
  have hη : IsPrimitiveRoot (ζ ^ (N / 4)) 4 :=
    hζ.pow (Nat.pos_of_ne_zero hN) (Nat.div_mul_cancel h4).symm
  refine ⟨ζ ^ (N / 4), pow_mem (IntermediateField.subset_adjoin ℚ ({ζ} : Set ℂ)
    (Set.mem_singleton ζ)) _, ?_⟩
  exact prim_four_sq_eq_neg_one hη

/-- Explicit `√2 ∈ ℚ(ζ_N)` when `8 ∣ N`: `ζ^{N/8} + ζ^{7N/8}`. -/
theorem exists_sq_eq_two_mem_cycloAdj {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (h8 : 8 ∣ N) :
    ∃ x ∈ cycloAdj ζ, x ^ 2 = 2 := by
  have hη8 : IsPrimitiveRoot (ζ ^ (N / 8)) 8 :=
    hζ.pow (Nat.pos_of_ne_zero hN) (Nat.div_mul_cancel h8).symm
  set η : ℂ := ζ ^ (N / 8) with hηdef
  have hη2 : IsPrimitiveRoot (η ^ 2) 4 := by
    have h := hη8.pow_of_dvd (p := 2) (by norm_num) (by norm_num)
    simpa using h
  have hη2sq : (η ^ 2) ^ 2 = -1 := prim_four_sq_eq_neg_one hη2
  have hη6 : η ^ 6 = -η ^ 2 := by
    have e : η ^ 6 = (η ^ 2) ^ 2 * η ^ 2 := by ring
    rw [e, hη2sq]
    ring
  have hη14 : η ^ 14 = -η ^ 2 := by
    have e : η ^ 14 = η ^ 8 * η ^ 6 := by rw [← pow_add]
    rw [e, hη8.pow_eq_one, hη6, one_mul]
  have hmemη : η ∈ cycloAdj ζ :=
    pow_mem (IntermediateField.subset_adjoin ℚ ({ζ} : Set ℂ) (Set.mem_singleton ζ)) _
  refine ⟨η + η ^ 7, add_mem hmemη (pow_mem hmemη 7), ?_⟩
  have hexp : (η + η ^ 7) ^ 2 = η ^ 2 + 2 * η ^ 8 + η ^ 14 := by ring
  rw [hexp, hη8.pow_eq_one, hη14]
  ring

/-- Membership transfer: `ℚ⟮ζ^{N/p}⟯ ⊆ ℚ⟮ζ⟯` when `p ∣ N`. -/
theorem mem_cycloAdj_of_pow {N p : ℕ} {ζ : ℂ}
    {x : ℂ} (hx : x ∈ cycloAdj (ζ ^ (N / p))) : x ∈ cycloAdj ζ := by
  have hle : cycloAdj (ζ ^ (N / p)) ≤ cycloAdj ζ := by
    rw [cycloAdj, cycloAdj, IntermediateField.adjoin_le_iff]
    apply Set.singleton_subset_iff.mpr
    exact pow_mem (IntermediateField.subset_adjoin ℚ ({ζ} : Set ℂ)
      (Set.mem_singleton ζ)) _
  exact hle hx

/-- A squarefree natural divides `N` iff every prime divisor does. -/
theorem Nat.dvd_of_squarefree_of_prime_dvd {m N : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ N) (hN : N ≠ 0) : m ∣ N := by
  rw [← Nat.factorization_le_iff_dvd hm0 hN]
  intro p
  by_cases hprime : p.Prime
  · have hle1 : m.factorization p ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hm0).mp hsq p
    rcases Nat.lt_or_eq_of_le hle1 with hlt | heq
    · omega
    · have hdvd : p ∣ m := by
        have hmem : p ∈ m.factorization.support :=
          Finsupp.mem_support_iff.mpr (by omega)
        rw [Nat.support_factorization] at hmem
        exact (Nat.mem_primeFactors.mp hmem).2.1
      have hpN : p ∣ N := h p hprime hdvd
      have hposN : 0 < N.factorization p := by
        have hmem : p ∈ N.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hprime, hpN, hN⟩
        rw [← Nat.support_factorization] at hmem
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      omega
  · have : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime m hprime
    omega

/-- `|d|` is squarefree when `d` is. -/
theorem squarefree_natAbs_of_squarefree {d : ℤ} (hd : Squarefree d) :
    Squarefree d.natAbs := by
  intro x hx
  have hxdvd : (x : ℤ) * (x : ℤ) ∣ d := by
    have h2 : ((x * x : ℕ) : ℤ) ∣ (d.natAbs : ℤ) := by exact_mod_cast hx
    rw [Int.natCast_natAbs, dvd_abs] at h2
    push_cast at h2
    exact h2
  have hu := hd (x : ℤ) hxdvd
  rw [Int.isUnit_iff] at hu
  rcases hu with h1 | h1
  · have hx1 : x = 1 := by exact_mod_cast h1
    rw [hx1]
    exact isUnit_one
  · exfalso
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
    omega

/-- Prime-wise divisibility test for `|quadDisc d|`: odd primes dividing
`d` divide `N`, `2 ∣ d` forces `8 ∣ N`, and `d ≢ 1 (4)` forces `4 ∣ N`. -/
theorem natAbs_quadDisc_dvd_of_conditions {N : ℕ} {d : ℤ} (hN : N ≠ 0) (hd0 : d ≠ 0)
    (hsq : Squarefree d)
    (h1 : ∀ q : ℕ, q.Prime → Odd q → (q : ℤ) ∣ d → q ∣ N)
    (h2 : (2 : ℤ) ∣ d → 8 ∣ N)
    (h4 : d % 4 ≠ 1 → 4 ∣ N) :
    (quadDisc d).natAbs ∣ N := by
  have hm0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd0
  have hsqm : Squarefree d.natAbs := squarefree_natAbs_of_squarefree hsq
  by_cases hdmod : d % 4 = 1
  · rw [quadDisc_eq_self_of_mod_four_eq_one hdmod]
    apply Nat.dvd_of_squarefree_of_prime_dvd hm0 hsqm _ hN
    intro q hqprime hqdvd
    have hqdvdInt : (q : ℤ) ∣ d := Int.natCast_dvd.mpr hqdvd
    by_cases hq2 : q = 2
    · subst hq2
      exfalso
      omega
    · exact h1 q hqprime (hqprime.odd_of_ne_two hq2) hqdvdInt
  · rw [quadDisc_eq_four_mul_of_mod_four_ne_one hdmod, Int.natAbs_mul]
    have h4abs : (4 : ℤ).natAbs = 4 := by norm_num
    rw [h4abs, ← Nat.factorization_le_iff_dvd (by positivity) hN]
    intro q
    by_cases hqprime : q.Prime
    · have hfactm : d.natAbs.factorization q ≤ 1 :=
        (Nat.squarefree_iff_factorization_le_one hm0).mp hsqm q
      have hfact : (4 * d.natAbs).factorization q =
          (4 : ℕ).factorization q + d.natAbs.factorization q := by
        rw [Nat.factorization_mul (by norm_num) hm0]
        rfl
      by_cases hq2 : q = 2
      · subst hq2
        have hfact4 : (4 : ℕ).factorization 2 = 2 := by
          have e : (4 : ℕ) = 2 ^ 2 := by norm_num
          rw [e, Nat.factorization_pow]
          simp [Nat.Prime.factorization_self (show Nat.Prime 2 by norm_num)]
        rw [hfact, hfact4]
        rcases Nat.lt_or_eq_of_le hfactm with hlt | heq
        · have h4N : 4 ∣ N := h4 hdmod
          have hle : 2 ≤ N.factorization 2 :=
            (Nat.Prime.pow_dvd_iff_le_factorization (p := 2) (k := 2)
              (by norm_num) hN).mp (show (2 : ℕ) ^ 2 ∣ N from h4N)
          omega
        · have hdvd2 : (2 : ℤ) ∣ d := by
            have h2dvd : 2 ∣ d.natAbs := by
              have hmem : 2 ∈ d.natAbs.factorization.support :=
                Finsupp.mem_support_iff.mpr (by omega)
              rw [Nat.support_factorization] at hmem
              exact (Nat.mem_primeFactors.mp hmem).2.1
            exact Int.natCast_dvd.mpr h2dvd
          have h8N : 8 ∣ N := h2 hdvd2
          have hle : 3 ≤ N.factorization 2 :=
            (Nat.Prime.pow_dvd_iff_le_factorization (p := 2) (k := 3)
              (by norm_num) hN).mp (show (2 : ℕ) ^ 3 ∣ N from h8N)
          omega
      · have hqodd : Odd q := hqprime.odd_of_ne_two hq2
        have hfact4 : (4 : ℕ).factorization q = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hqdvd4
          have hqle : q ≤ 4 := Nat.le_of_dvd (by norm_num) hqdvd4
          have hqe : q = 2 := by
            have h := hqprime.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by norm_num at hqdvd4 ⊢; exact hqdvd4)
            exact (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h
          exact hq2 hqe
        rw [hfact, hfact4, zero_add]
        rcases Nat.lt_or_eq_of_le hfactm with hlt | heq
        · omega
        · have hqdvd : q ∣ d.natAbs := by
            have hmem : q ∈ d.natAbs.factorization.support :=
              Finsupp.mem_support_iff.mpr (by omega)
            rw [Nat.support_factorization] at hmem
            exact (Nat.mem_primeFactors.mp hmem).2.1
          have hqdvdInt : (q : ℤ) ∣ d := Int.natCast_dvd.mpr hqdvd
          have hqN : q ∣ N := h1 q hqprime hqodd hqdvdInt
          have hposN : 0 < N.factorization q := by
            have hmem : q ∈ N.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hqprime, hqN, hN⟩
            rw [← Nat.support_factorization] at hmem
            exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
          omega
    · have : (4 * d.natAbs).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_prime _ hqprime
      omega

/-- **L4 (sufficiency).** Under the three prime-wise conditions,
`√d ∈ ℚ(ζ_N)`. Strong induction on `|d|`: strip an odd prime
`p ∣ d`, apply the induction hypothesis to `χ₄(p)·(d/p)`, and multiply
by the Gauss-sum root `√(χ₄(p)·p) ∈ ℚ(ζ_p) ⊆ ℚ(ζ_N)`. -/
theorem exists_sq_mem_cycloAdj_of_conditions {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) :
    ∀ d : ℤ, Squarefree d → d ≠ 0 →
      (∀ q : ℕ, q.Prime → Odd q → (q : ℤ) ∣ d → q ∣ N) →
      ((2 : ℤ) ∣ d → 8 ∣ N) → (d % 4 ≠ 1 → 4 ∣ N) →
      ∃ x ∈ cycloAdj ζ, x ^ 2 = (d : ℂ) := by
  suffices hgen : ∀ k : ℕ, ∀ d : ℤ, d.natAbs = k → Squarefree d → d ≠ 0 →
      (∀ q : ℕ, q.Prime → Odd q → (q : ℤ) ∣ d → q ∣ N) →
      ((2 : ℤ) ∣ d → 8 ∣ N) → (d % 4 ≠ 1 → 4 ∣ N) →
      ∃ x ∈ cycloAdj ζ, x ^ 2 = (d : ℂ) by
    intro d hsq hd0 h1 h2 h4
    exact hgen _ d rfl hsq hd0 h1 h2 h4
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hk hsq hd0 h1 h2 h4
    by_cases hex : ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p : ℤ) ∣ d
    · obtain ⟨p, hpprime, hpodd, hpdvd⟩ := hex
      obtain ⟨e, he⟩ := hpdvd
      haveI : Fact p.Prime := ⟨hpprime⟩
      have hpmod : p % 2 = 1 := Nat.odd_iff.mp hpodd
      set ε : ℤ := ZMod.χ₄ (p : ℤ) with hεdef
      have hεsq : ε ^ 2 = 1 := chi4_int_sq hpmod
      have hεmod : ε ≡ (p : ℤ) [ZMOD 4] := chi4_int_modEq_nat hpmod
      have hεne : ε ≠ 0 := by
        rw [hεdef]
        rcases chi4_int_eq_one_or_neg_one hpmod with h | h <;> rw [h] <;> norm_num
      set d₁ : ℤ := ε * e with hd₁def
      have he0 : e ≠ 0 := fun h => hd0 (by rw [he, h, mul_zero])
      have hd₁0 : d₁ ≠ 0 := mul_ne_zero hεne he0
      have hεe : e = ε * d₁ := by
        rw [hd₁def]
        have h : ε * (ε * e) = e := by
          rw [← mul_assoc, ← sq, hεsq, one_mul]
        exact h.symm
      have hsqe : Squarefree e := by
        intro x hx
        apply hsq x
        rw [he]
        exact Dvd.dvd.mul_left hx _
      have hsqd₁ : Squarefree d₁ := by
        intro x hx
        apply hsqe x
        rw [hεe]
        exact Dvd.dvd.mul_left hx _
      have h1d₁ : ∀ q : ℕ, q.Prime → Odd q → (q : ℤ) ∣ d₁ → q ∣ N := by
        intro q hqpr hqodd hq
        apply h1 q hqpr hqodd
        have hqe : (q : ℤ) ∣ e := by
          rw [hεe]
          exact Dvd.dvd.mul_left hq _
        rw [he]
        exact Dvd.dvd.mul_left hqe _
      have h2d₁ : (2 : ℤ) ∣ d₁ → 8 ∣ N := by
        intro h2dvd
        apply h2
        have h2e : (2 : ℤ) ∣ e := by
          rw [hεe]
          exact Dvd.dvd.mul_left h2dvd _
        rw [he]
        exact Dvd.dvd.mul_left h2e _
      have h4d₁ : d₁ % 4 ≠ 1 → 4 ∣ N := by
        intro hd₁mod
        by_contra hN4
        have hdodd : ¬ (2 : ℤ) ∣ d := by
          intro h2dvd
          exact hN4 (dvd_trans (by norm_num) (h2 h2dvd))
        have hdmod1 : d % 4 = 1 := by
          by_contra hm
          exact hN4 (h4 hm)
        have hd₁modEq : d₁ ≡ d [ZMOD 4] := by
          rw [hd₁def, he]
          exact hεmod.mul_right e
        unfold Int.ModEq at hd₁modEq
        omega
      have hlt : d₁.natAbs < k := by
        rw [← hk]
        have h1e : 0 < e.natAbs := Int.natAbs_pos.mpr he0
        have e1 : d.natAbs = p * e.natAbs := by
          rw [he, Int.natAbs_mul, Int.natAbs_natCast]
        have hd₁abs : d₁.natAbs = e.natAbs := by
          rw [hd₁def, Int.natAbs_mul, hεdef]
          rcases chi4_int_eq_one_or_neg_one hpmod with h | h <;> rw [h] <;> norm_num
        have hge : 2 * e.natAbs ≤ p * e.natAbs := by
          apply Nat.mul_le_mul_right
          exact hpprime.two_le
        omega
      obtain ⟨x₁, hx₁mem, hx₁sq⟩ := ih d₁.natAbs hlt d₁ rfl hsqd₁ hd₁0 h1d₁ h2d₁ h4d₁
      have hpN : p ∣ N := h1 p hpprime hpodd ⟨e, he⟩
      have hζp : IsPrimitiveRoot (ζ ^ (N / p)) p :=
        hζ.pow (Nat.pos_of_ne_zero hN) (Nat.div_mul_cancel hpN).symm
      have hpne2 : p ≠ 2 := by
        rcases hpodd with ⟨t, ht⟩
        omega
      obtain ⟨x₂, hx₂mem, hx₂sq, -⟩ :=
        exists_sq_eq_chi4_mul_prime_mem_cycloAdj (p := p) hpne2 hζp
      have hx₂memN : x₂ ∈ cycloAdj ζ := mem_cycloAdj_of_pow hx₂mem
      refine ⟨x₂ * x₁, mul_mem hx₂memN hx₁mem, ?_⟩
      rw [mul_pow, hx₂sq, hx₁sq]
      calc ((ZMod.χ₄ (p : ℤ) : ℂ) * (p : ℂ)) * (d₁ : ℂ)
          = ((ε : ℤ) : ℂ) ^ 2 * (((p : ℤ) : ℂ) * ((e : ℤ) : ℂ)) := by
            rw [hd₁def, hεdef]
            push_cast
            ring
        _ = (d : ℂ) := by
            have hε2C : ((ε : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast hεsq
            rw [hε2C, he]
            push_cast
            ring
    · push_neg at hex
      have hm : d.natAbs = 1 ∨ d.natAbs = 2 := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨hcon1, hcon2⟩ := hcon
        set m := d.natAbs with hmdef
        have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hd0
        have hoddpart : ordCompl[2] m ≠ 1 := by
          intro h1comp
          have hfact2 : m.factorization 2 ≤ 1 :=
            (Nat.squarefree_iff_factorization_le_one hm0).mp
              (squarefree_natAbs_of_squarefree hsq) 2
          have hmul := Nat.ordProj_mul_ordCompl_eq_self m 2
          rw [h1comp, mul_one] at hmul
          have hord : (2 : ℕ) ^ (m.factorization 2) = m := hmul
          have hcases : m.factorization 2 = 0 ∨ m.factorization 2 = 1 := by omega
          rcases hcases with h0 | h0 <;> rw [h0] at hord <;> norm_num at hord
          · exact hcon1 hord.symm
          · exact hcon2 hord.symm
        obtain ⟨q, hqprime, hqdvdcomp⟩ := Nat.exists_prime_and_dvd hoddpart
        have hqodd : Odd q := by
          have hq2 : q ≠ 2 := by
            intro hq2eq
            subst hq2eq
            exact Nat.not_dvd_ordCompl (p := 2) (n := m) (by norm_num) hm0 hqdvdcomp
          exact hqprime.odd_of_ne_two hq2
        have hqdnatAbs : q ∣ d.natAbs :=
          hqdvdcomp.trans (Nat.ordCompl_dvd m 2)
        have hqdvd : (q : ℤ) ∣ d := Int.natCast_dvd.mpr hqdnatAbs
        exact hex q hqprime hqodd hqdvd
      have hdvals : d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by
        rcases hm with h | h <;> omega
      rcases hdvals with rfl | rfl | rfl | rfl
      · exact ⟨1, one_mem _, by norm_num⟩
      · obtain ⟨x, hxmem, hxsq⟩ :=
          exists_sq_eq_neg_one_mem_cycloAdj hN hζ (h4 (by norm_num))
        exact ⟨x, hxmem, by rw [hxsq]; norm_num⟩
      · obtain ⟨x, hxmem, hxsq⟩ :=
          exists_sq_eq_two_mem_cycloAdj hN hζ (h2 (by norm_num))
        exact ⟨x, hxmem, by rw [hxsq]; norm_num⟩
      · have h8 : 8 ∣ N := h2 (by norm_num)
        have h4' : 4 ∣ N := dvd_trans (by norm_num) h8
        obtain ⟨x1, h1m, h1s⟩ := exists_sq_eq_neg_one_mem_cycloAdj hN hζ h4'
        obtain ⟨x2, h2m, h2s⟩ := exists_sq_eq_two_mem_cycloAdj hN hζ h8
        exact ⟨x1 * x2, mul_mem h1m h2m, by rw [mul_pow, h1s, h2s]; norm_num⟩

/-- **L4 (sufficiency, discriminant form).** `|disc ℚ(√d)| ∣ N` implies
`√d ∈ ℚ(ζ_N)`. -/
theorem exists_sq_mem_cycloAdj_of_natAbs_dvd {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {d : ℤ} (hsq : Squarefree d) (hd0 : d ≠ 0)
    (hdvd : (quadDisc d).natAbs ∣ N) :
    ∃ x ∈ cycloAdj ζ, x ^ 2 = (d : ℂ) := by
  refine exists_sq_mem_cycloAdj_of_conditions hN hζ d hsq hd0 ?_ ?_ ?_
  · intro q _ _ hqd
    have h1 : (q : ℤ) ∣ quadDisc d := dvd_quadDisc_of_dvd hqd
    have h2 : q ∣ (quadDisc d).natAbs := Int.natCast_dvd.mp h1
    exact h2.trans hdvd
  · intro h2dvd
    have h8dvd : (8 : ℤ) ∣ quadDisc d := by
      by_cases hm : d % 4 = 1
      · exfalso
        omega
      · rw [quadDisc_eq_four_mul_of_mod_four_ne_one hm]
        obtain ⟨e, he⟩ := h2dvd
        exact ⟨e, by rw [he]; ring⟩
    have h8 : (8 : ℕ) ∣ (quadDisc d).natAbs := Int.natCast_dvd.mp h8dvd
    exact h8.trans hdvd
  · intro hm
    have h4dvd : (4 : ℤ) ∣ quadDisc d := by
      rw [quadDisc_eq_four_mul_of_mod_four_ne_one hm]
      exact ⟨d, by ring⟩
    have h4 : (4 : ℕ) ∣ (quadDisc d).natAbs := Int.natCast_dvd.mp h4dvd
    exact h4.trans hdvd

/-- `quadDisc d` is a fundamental discriminant for squarefree `d ≠ 0`. -/
theorem quadDisc_isFundamentalDiscr {d : ℤ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    Int.IsFundamentalDiscr (quadDisc d) := by
  rw [Int.isFundamentalDiscr_iff_squarefree]
  by_cases hdmod : d % 4 = 1
  · left
    rw [quadDisc_eq_self_of_mod_four_eq_one hdmod]
    exact ⟨hdmod, hd⟩
  · right
    rw [quadDisc_eq_four_mul_of_mod_four_ne_one hdmod]
    have hmod0 : (4 * d) % 4 = 0 := by omega
    have hdiv4 : (4 * d) / 4 = d := by
      rw [Int.mul_ediv_cancel_left d (by norm_num : (4 : ℤ) ≠ 0)]
    have hdmod0 : d % 4 ≠ 0 := by
      intro h0
      obtain ⟨e, he⟩ : (4 : ℤ) ∣ d := Int.dvd_iff_emod_eq_zero.mpr h0
      have hunit := hd 2 ⟨e, by rw [he]; ring⟩
      rw [Int.isUnit_iff] at hunit
      norm_num at hunit
    have hdmod23 : d % 4 = 2 ∨ d % 4 = 3 := by omega
    exact ⟨hmod0, by rwa [hdiv4], by rwa [hdiv4]⟩

/-- A squarefree integer `≠ 1` is not a square in `ℚ`. -/
theorem not_isSquare_intCast_rat_of_squarefree {d : ℤ} (hd : Squarefree d)
    (hd1 : d ≠ 1) : ¬ IsSquare (d : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨m, hm⟩
  have hunit := hd m ⟨1, by rw [hm]; ring⟩
  rw [Int.isUnit_iff] at hunit
  rcases hunit with h | h <;> rw [h] at hm <;> norm_num at hm
  · exact hd1 hm
  · exact hd1 hm

/-- `quadDisc d` is not a square in `ℚ` for squarefree `d ∉ {0, 1}`. -/
theorem not_isSquare_quadDisc_rat {d : ℤ} (hd : Squarefree d) (hd0 : d ≠ 0)
    (hd1 : d ≠ 1) : ¬ IsSquare ((quadDisc d : ℤ) : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  by_cases hdmod : d % 4 = 1
  · rw [quadDisc_eq_self_of_mod_four_eq_one hdmod]
    rintro ⟨m, hm⟩
    have hunit := hd m ⟨1, by rw [hm]; ring⟩
    rw [Int.isUnit_iff] at hunit
    rcases hunit with h | h <;> rw [h] at hm <;> norm_num at hm
    · exact hd1 hm
    · exact hd1 hm
  · rw [quadDisc_eq_four_mul_of_mod_four_ne_one hdmod]
    rintro ⟨m, hm⟩
    have h2m : (2 : ℤ) ∣ m := by
      have heven : Even (m * m) := by
        rw [← hm]
        exact ⟨2 * d, by ring⟩
      rw [Int.even_mul] at heven
      rcases heven with h | h
      · exact even_iff_two_dvd.mp h
      · exact even_iff_two_dvd.mp h
    obtain ⟨t, ht⟩ := h2m
    have hdt : d = t * t := by
      have h4 : 4 * d = 4 * (t * t) := by
        have hm' := hm
        rw [ht] at hm'
        calc 4 * d = (2 * t) * (2 * t) := hm'
          _ = 4 * (t * t) := by ring
      exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4
    have hunit := hd t ⟨1, by rw [hdt]; ring⟩
    rw [Int.isUnit_iff] at hunit
    rcases hunit with h | h <;> rw [h] at hdt <;> norm_num at hdt
    · exact hd1 hdt
    · exact hd1 hdt

/-- The no-root fact making `QuadraticAlgebra ℚ a b` a field, from
non-squareness of `b² + 4a` in `ℚ`: a root of `X² = a + bX` would make
`b² + 4a = (2r − b)²`. -/
theorem forall_sq_ne_of_not_isSquare {a b : ℤ}
    (hnsq : ¬ IsSquare (((b ^ 2 + 4 * a : ℤ)) : ℚ)) :
    ∀ r : ℚ, r ^ 2 ≠ (a : ℚ) + (b : ℚ) * r := by
  intro r hr
  apply hnsq
  refine ⟨2 * r - (b : ℚ), ?_⟩
  push_cast
  linear_combination -4 * hr

/-- **L2 (discriminant of the quadratic algebra).** If `b² + 4a` is a
fundamental discriminant, `discr ℚ(QuadraticAlgebra ℚ a b) = b² + 4a`:
transport the standard `ℤ`-basis of `QuadraticAlgebra ℤ a b` along
`algEquivIntegralClosure` to get a `ℤ`-basis of the ring of integers. -/
theorem discr_quadraticAlgebra_rat {a b : ℤ}
    [Fact (∀ r : ℚ, r ^ 2 ≠ (a : ℚ) + (b : ℚ) * r)]
    [NumberField (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ))]
    (hfund : Int.IsFundamentalDiscr (b ^ 2 + 4 * a)) :
    NumberField.discr (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) = b ^ 2 + 4 * a := by
  have hfund' : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b) := by
    rwa [QuadraticAlgebra.discr_def]
  set e := QuadraticAlgebra.Int.algEquivIntegralClosure hfund' with hedef
  set bR : Module.Basis (Fin 2) ℤ (𝓞 (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ))) :=
    (QuadraticAlgebra.basis a b).map e.toLinearEquiv with hbR
  have hcoe : ⇑bR = e ∘ ⇑(QuadraticAlgebra.basis a b) := by
    funext i
    rfl
  calc NumberField.discr (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ))
      = Algebra.discr ℤ bR := (NumberField.discr_eq_discr _ bR).symm
    _ = Algebra.discr ℤ (QuadraticAlgebra.basis a b) := by
        rw [hcoe]
        exact (Algebra.discr_eq_discr_of_algEquiv _ e).symm
    _ = QuadraticAlgebra.discr a b := Algebra.discr_quadraticAlgebra
    _ = b ^ 2 + 4 * a := QuadraticAlgebra.discr_def a b

/-- `w ∉ ℚ` when `w² = d` in `ℂ` and `d` is a squarefree integer `≠ 1`. -/
theorem rat_cast_ne_of_sq_eq {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {w : ℂ} (hw : w ^ 2 = (d : ℂ)) : ∀ r : ℚ, (r : ℂ) ≠ w := by
  intro r hr
  apply not_isSquare_intCast_rat_of_squarefree hd hd1
  refine ⟨r, ?_⟩
  have hcast : ((r * r : ℚ) : ℂ) = ((d : ℤ) : ℂ) := by
    push_cast
    rw [hr, ← pow_two]
    exact hw
  have hgoal : (d : ℚ) = r * r := by exact_mod_cast hcast.symm
  exact hgoal

/-- **Generic quadratic-algebra equiv.** If `ω ∈ ℂ` satisfies
`ω² = a + bω`, generates the same subfield `ℚ⟮w⟯`, and is irrational,
then `QuadraticAlgebra ℚ a b ≃ₐ[ℚ] ℚ⟮w⟯` via `QuadraticAlgebra.lift`.
Surjectivity is by `Algebra.adjoin_induction` in `ℂ`; injectivity by
`lift_injective_iff` + irrationality. -/
noncomputable def algEquiv_quadraticAlgebra_adjoin_of_root {w ω : ℂ} {a b : ℤ}
    (hwint : IsIntegral ℚ w)
    (hωsq : ω * ω = (a : ℂ) + (b : ℂ) * ω)
    (hωmem : ω ∈ IntermediateField.adjoin ℚ {w})
    (hgenSub : Algebra.adjoin ℚ {ω} = Algebra.adjoin ℚ {w})
    (hwQ : ∀ r : ℚ, (r : ℂ) ≠ ω) :
    QuadraticAlgebra ℚ (a : ℚ) (b : ℚ) ≃ₐ[ℚ]
      ↥(IntermediateField.adjoin ℚ {w}) := by
  classical
  set ω' : ↥(IntermediateField.adjoin ℚ {w}) := ⟨ω, hωmem⟩ with hω'def
  have hω' : ω' * ω' = (a : ℚ) • 1 + (b : ℚ) • ω' := by
    apply Subtype.ext
    show ω * ω = (a : ℚ) • (1 : ℂ) + (b : ℚ) • ω
    have hmap : ∀ q : ℚ, algebraMap ℚ ℂ q = (q : ℂ) := fun q => by simp
    simp only [Algebra.smul_def, hmap, Rat.cast_intCast, mul_one]
    linear_combination hωsq
  set φ' := QuadraticAlgebra.lift ⟨ω', hω'⟩ with hφ'def
  have hvalφ : ∀ x : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ),
      ((φ' x : ↥(IntermediateField.adjoin ℚ {w})) : ℂ) =
        ((x.re : ℚ) : ℂ) + ((x.im : ℚ) : ℂ) * ω := by
    intro x
    rw [hφ'def, QuadraticAlgebra.lift_apply_apply]
    push_cast
    simp [hω'def, Algebra.smul_def]
  have hinj : Function.Injective φ' := by
    rw [hφ'def, QuadraticAlgebra.lift_injective_iff hω',
      LinearIndependent.pair_iff' one_ne_zero]
    intro r hr
    apply hwQ r
    have h := congrArg (fun y : ↥(IntermediateField.adjoin ℚ {w}) => (y : ℂ)) hr
    push_cast at h
    simp only [hω'def, Algebra.smul_def, mul_one] at h
    push_cast at h
    exact h
  have hsurjC : ∀ z : ℂ, z ∈ Algebra.adjoin ℚ {ω} →
      ∃ x : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ),
        ((φ' x : ↥(IntermediateField.adjoin ℚ {w})) : ℂ) = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        subst hx
        refine ⟨QuadraticAlgebra.omega, ?_⟩
        rw [hvalφ]
        simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    | algebraMap r =>
        refine ⟨algebraMap ℚ (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) r, ?_⟩
        rw [AlgHom.commutes]
        simp
    | add x y _ _ ihx ihy =>
        obtain ⟨px, hpx⟩ := ihx
        obtain ⟨py, hpy⟩ := ihy
        exact ⟨px + py, by simp [map_add, hpx, hpy]⟩
    | mul x y _ _ ihx ihy =>
        obtain ⟨px, hpx⟩ := ihx
        obtain ⟨py, hpy⟩ := ihy
        exact ⟨px * py, by simp [map_mul, hpx, hpy]⟩
  have hsurj : Function.Surjective φ' := by
    intro y
    have hwalg : ∀ x ∈ ({w} : Set ℂ), IsAlgebraic ℚ x := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hwint.isAlgebraic
    have hmem1 : ((y : ↥(IntermediateField.adjoin ℚ {w})) : ℂ) ∈
        Algebra.adjoin ℚ {w} := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hwalg]
      exact y.property
    rw [← hgenSub] at hmem1
    obtain ⟨x, hx⟩ := hsurjC _ hmem1
    exact ⟨x, Subtype.ext hx⟩
  exact AlgEquiv.ofBijective φ' ⟨hinj, hsurj⟩

/-- **L2 (discriminant of `ℚ⟮√d⟯`), generic root form.** Given
`b² + 4a = quadDisc d` and a root `ω` of `X² = a + bX` generating
`ℚ⟮w⟯` and irrational, `discr ℚ⟮w⟯ = quadDisc d`. -/
theorem discr_adjoin_sqrt_of_root {d : ℤ} (hd : Squarefree d) (hd0 : d ≠ 0)
    (hd1 : d ≠ 1) {w : ℂ} (hw : w ^ 2 = (d : ℂ))
    {a b : ℤ} (hD : b ^ 2 + 4 * a = quadDisc d)
    {ω : ℂ} (hωsq : ω * ω = (a : ℂ) + (b : ℂ) * ω)
    (hωmem : ω ∈ IntermediateField.adjoin ℚ {w})
    (hgenSub : Algebra.adjoin ℚ {ω} = Algebra.adjoin ℚ {w})
    (hwQ : ∀ r : ℚ, (r : ℂ) ≠ ω)
    [NumberField ↥(IntermediateField.adjoin ℚ {w})] :
    NumberField.discr ↥(IntermediateField.adjoin ℚ {w}) = quadDisc d := by
  have hwint : IsIntegral ℚ w := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℚ), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C (d : ℚ) (by norm_num)
    · have hcast : algebraMap ℚ ℂ (d : ℚ) = ((d : ℤ) : ℂ) := by simp
      simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, hcast, hw, sub_self]
  haveI : Fact (∀ r : ℚ, r ^ 2 ≠ (a : ℚ) + (b : ℚ) * r) :=
    ⟨forall_sq_ne_of_not_isSquare (a := a) (b := b) (by
      rw [hD]
      exact not_isSquare_quadDisc_rat hd hd0 hd1)⟩
  haveI : NumberField (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) := by
    haveI := Module.Finite.of_basis (QuadraticAlgebra.basis (a : ℚ) (b : ℚ))
    exact NumberField.of_module_finite ℚ _
  have hfund : Int.IsFundamentalDiscr (b ^ 2 + 4 * a) := by
    rw [hD]
    exact quadDisc_isFundamentalDiscr hd hd0
  set e := algEquiv_quadraticAlgebra_adjoin_of_root hwint hωsq hωmem hgenSub hwQ with hedef
  calc NumberField.discr ↥(IntermediateField.adjoin ℚ {w})
      = NumberField.discr (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) :=
        (NumberField.discr_eq_discr_of_algEquiv _ e).symm
    _ = b ^ 2 + 4 * a := discr_quadraticAlgebra_rat hfund
    _ = quadDisc d := hD

/-- **L2 (discriminant of `ℚ⟮√d⟯`).** For squarefree `d ∉ {0, 1}` and
`w² = d` in `ℂ`, `discr ℚ⟮w⟯ = quadDisc d`. -/
theorem discr_adjoin_sqrt {d : ℤ} (hd : Squarefree d) (hd0 : d ≠ 0)
    (hd1 : d ≠ 1) {w : ℂ} (hw : w ^ 2 = (d : ℂ))
    [NumberField ↥(IntermediateField.adjoin ℚ {w})] :
    NumberField.discr ↥(IntermediateField.adjoin ℚ {w}) = quadDisc d := by
  classical
  have hwQ0 : ∀ r : ℚ, (r : ℂ) ≠ w := rat_cast_ne_of_sq_eq hd hd1 hw
  have hw2 : w * w = (d : ℂ) := by rw [← pow_two]; exact hw
  by_cases hdmod : d % 4 = 1
  · -- case `d ≡ 1 (4)`: `a = (d-1)/4`, `b = 1`, `ω = (w+1)/2`
    obtain ⟨a, ha⟩ : (4 : ℤ) ∣ d - 1 := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    have h4a : (4 : ℤ) * a = d - 1 := ha.symm
    set ω : ℂ := (w + 1) / 2 with hωdef
    have hωsq : ω * ω = (a : ℂ) + ((1 : ℤ) : ℂ) * ω := by
      have h4aC : (4 : ℂ) * (a : ℂ) = (d : ℂ) - 1 := by exact_mod_cast h4a
      rw [hωdef]
      linear_combination (1 / 4 : ℂ) * hw2 - (1 / 4 : ℂ) * h4aC
    have h2mem : ω ∈ IntermediateField.adjoin ℚ {w} := by
      have hmem : (w + 1) ∈ IntermediateField.adjoin ℚ {w} :=
        add_mem (IntermediateField.subset_adjoin ℚ ({w} : Set ℂ)
          (Set.mem_singleton w)) (one_mem _)
      have hhalf : algebraMap ℚ ℂ (1 / 2) ∈ IntermediateField.adjoin ℚ {w} :=
        IntermediateField.algebraMap_mem _ _
      have heq : ω = algebraMap ℚ ℂ (1 / 2) * (w + 1) := by
        rw [hωdef]
        show (w + 1) / 2 = ((1 / 2 : ℚ) : ℂ) * (w + 1)
        push_cast
        ring
      rw [heq]
      exact mul_mem hhalf hmem
    have hwmem : w ∈ IntermediateField.adjoin ℚ {ω} := by
      have h2mem' : (2 : ℂ) ∈ IntermediateField.adjoin ℚ {ω} := by
        have h := IntermediateField.algebraMap_mem
          (IntermediateField.adjoin ℚ {ω}) (2 : ℚ)
        simpa using h
      have heq : w = 2 * ω - 1 := by rw [hωdef]; ring
      rw [heq]
      exact sub_mem (mul_mem h2mem' (IntermediateField.subset_adjoin ℚ ({ω} : Set ℂ)
        (Set.mem_singleton ω))) (one_mem _)
    have hgenInter : IntermediateField.adjoin ℚ {ω} =
        IntermediateField.adjoin ℚ {w} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        exact Set.singleton_subset_iff.mpr h2mem
      · rw [IntermediateField.adjoin_le_iff]
        exact Set.singleton_subset_iff.mpr hwmem
    have hgenSub : Algebra.adjoin ℚ {ω} = Algebra.adjoin ℚ {w} := by
      have hωmemSub : ω ∈ Algebra.adjoin ℚ {w} := by
        have hmem : (w + 1) ∈ Algebra.adjoin ℚ {w} :=
          add_mem (Algebra.subset_adjoin (Set.mem_singleton w)) (one_mem _)
        have hhalf : algebraMap ℚ ℂ (1 / 2) ∈ Algebra.adjoin ℚ {w} :=
          Subalgebra.algebraMap_mem _ _
        have heq : ω = algebraMap ℚ ℂ (1 / 2) * (w + 1) := by
          rw [hωdef]
          show (w + 1) / 2 = ((1 / 2 : ℚ) : ℂ) * (w + 1)
          push_cast
          ring
        rw [heq]
        exact mul_mem hhalf hmem
      have hwmemSub : w ∈ Algebra.adjoin ℚ {ω} := by
        have h2mem' : (2 : ℂ) ∈ Algebra.adjoin ℚ {ω} := by
          have h := Subalgebra.algebraMap_mem (Algebra.adjoin ℚ ({ω} : Set ℂ)) (2 : ℚ)
          simpa using h
        have heq : w = 2 * ω - 1 := by rw [hωdef]; ring
        rw [heq]
        exact sub_mem (mul_mem h2mem' (Algebra.subset_adjoin
          (Set.mem_singleton ω))) (one_mem _)
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        exact Set.singleton_subset_iff.mpr hωmemSub
      · rw [Algebra.adjoin_le_iff]
        exact Set.singleton_subset_iff.mpr hwmemSub
    have hwQ : ∀ r : ℚ, (r : ℂ) ≠ ω := by
      intro r hr
      apply hwQ0 (2 * r - 1)
      rw [hωdef] at hr
      push_cast at hr ⊢
      linear_combination 2 * hr
    have hD : (1 : ℤ) ^ 2 + 4 * a = quadDisc d := by
      rw [quadDisc_eq_self_of_mod_four_eq_one hdmod]
      omega
    exact discr_adjoin_sqrt_of_root hd hd0 hd1 hw hD hωsq h2mem hgenSub hwQ
  · -- case `d ≢ 1 (4)`: `a = d`, `b = 0`, `ω = w`
    have hωsq : w * w = (d : ℂ) + ((0 : ℤ) : ℂ) * w := by rw [hw2]; ring
    have hD : (0 : ℤ) ^ 2 + 4 * d = quadDisc d := by
      rw [quadDisc_eq_four_mul_of_mod_four_ne_one hdmod]
      ring
    exact discr_adjoin_sqrt_of_root hd hd0 hd1 hw hD hωsq
      (IntermediateField.subset_adjoin ℚ ({w} : Set ℂ) (Set.mem_singleton w))
      rfl hwQ0

/-- `ℚ⟮x⟯` is a number field when `x` is integral over `ℚ`. -/
theorem numberField_adjoin_singleton_of_isIntegral {x : ℂ} (hx : IsIntegral ℚ x) :
    NumberField ↥(IntermediateField.adjoin ℚ {x}) := by
  haveI : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.finiteDimensional_adjoin (fun y hy => by
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hx)
  exact NumberField.of_module_finite ℚ _

/-- **L3 core (ramification transfer).** If `w` (integral over `ℚ`)
lies in `ℚ(ζ_N)` and the prime `p ∤ N`, then `p ∤ discr ℚ⟮w⟯`:
every prime above `p` in `𝓞 ℚ⟮w⟯` lies below a prime of `𝓞 ℚ(ζ_N)`,
whose ramification index over `ℤ` is `1`
(`ramificationIdx_eq_of_not_dvd`), and ramification indices multiply
in the tower (`Ideal.ramificationIdx_tower`), so the lower index is
`1`, i.e. the prime is unramified (`ramificationIdx_eq_one_iff`). -/
theorem not_dvd_discr_of_mem_cycloAdj {p N : ℕ} [Fact p.Prime] (hpN : ¬ p ∣ N)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {w : ℂ} (hwint : IsIntegral ℚ w)
    (hwmem : w ∈ cycloAdj ζ)
    [NumberField ↥(IntermediateField.adjoin ℚ {w})] :
    ¬ ((p : ℤ) ∣ NumberField.discr ↥(IntermediateField.adjoin ℚ {w})) := by
  classical
  have hpprime : p.Prime := Fact.out
  have hN : N ≠ 0 := by
    rintro rfl
    exact hpN (dvd_zero p)
  haveI : NeZero N := ⟨hN⟩
  set K' := IntermediateField.adjoin ℚ {w} with hK'def
  set L' := cycloAdj ζ with hL'def
  have hle : K' ≤ L' :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hwmem)
  haveI : NumberField K' := numberField_adjoin_singleton_of_isIntegral hwint
  haveI : NumberField L' :=
    numberField_adjoin_singleton_of_isIntegral
      (IsIntegral.tower_top (hζ.isIntegral (Nat.pos_of_ne_zero hN)))
  haveI : IsCyclotomicExtension {N} ℚ L' := by
    rw [hL'def]
    exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      N ℚ ℂ (cycloAdj ζ) hζ).mpr rfl
  -- tower algebras `ℤ → 𝓞K' → 𝓞L'`
  letI : Algebra K' L' :=
    RingHom.toAlgebra (IntermediateField.inclusion hle).toRingHom
  letI : Algebra (𝓞 K') (𝓞 L') :=
    RingHom.toAlgebra
      (((IntermediateField.inclusion hle).restrictScalars ℤ).mapIntegralClosure).toRingHom
  have hmapIC : ∀ z : 𝓞 K', ((algebraMap (𝓞 K') (𝓞 L') z : 𝓞 L') : ℂ) =
      ((z : 𝓞 K') : ℂ) := by
    intro z
    have hz : ((algebraMap (𝓞 K') (𝓞 L') z : 𝓞 L') : L') =
        IntermediateField.inclusion hle (z : K') := by
      show ((((IntermediateField.inclusion hle).restrictScalars ℤ).mapIntegralClosure z :
        𝓞 L') : L') = _
      exact AlgHom.coe_mapIntegralClosure _ z
    calc ((algebraMap (𝓞 K') (𝓞 L') z : 𝓞 L') : ℂ)
        = ((IntermediateField.inclusion hle (z : K') : L') : ℂ) :=
          congrArg (fun y : L' => (y : ℂ)) hz
      _ = ((z : K') : ℂ) := IntermediateField.coe_inclusion hle _
  haveI : IsScalarTower ℤ (𝓞 K') (𝓞 L') :=
    IsScalarTower.of_algebraMap_eq (R := ℤ) (S := 𝓞 K') (A := 𝓞 L') (fun n => by
      simp only [algebraMap_int_eq, eq_intCast, map_intCast])
  haveI : IsScalarTower ℤ K' L' :=
    IsScalarTower.of_algebraMap_eq (R := ℤ) (S := K') (A := L') (fun n => by
      simp only [algebraMap_int_eq, eq_intCast, map_intCast])
  have hinjIC : Function.Injective (algebraMap (𝓞 K') (𝓞 L')) := by
    intro x y h
    have h2 : ((x : K') : ℂ) = ((y : K') : ℂ) := by
      have h3 : ((algebraMap (𝓞 K') (𝓞 L') x : 𝓞 L') : ℂ) =
          ((algebraMap (𝓞 K') (𝓞 L') y : 𝓞 L') : ℂ) := by rw [h]
      rwa [hmapIC x, hmapIC y] at h3
    exact Subtype.ext (Subtype.ext h2)
  haveI : FaithfulSMul (𝓞 K') (𝓞 L') :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K') (𝓞 L')).mpr hinjIC
  haveI : Algebra.IsIntegral (𝓞 K') (𝓞 L') :=
    Algebra.IsIntegral.tower_top (R := ℤ) (S := 𝓞 K') (T := 𝓞 L')
  haveI : Module.IsTorsionFree (𝓞 K') (𝓞 L') := by
    refine ⟨fun {r} hr x y hxy => ?_⟩
    have hxy' : r • x = r • y := hxy
    have hr0 : r ≠ 0 := isRegular_iff_ne_zero.mp hr
    have hrK : ((r : 𝓞 K') : ℂ) ≠ 0 :=
      fun h => hr0 (Subtype.ext (Subtype.ext h))
    apply Subtype.ext
    apply Subtype.ext
    have h2 : ((r • x : 𝓞 L') : ℂ) = ((r • y : 𝓞 L') : ℂ) := by rw [hxy']
    have h5 : ∀ z : 𝓞 L', ((r • z : 𝓞 L') : ℂ) =
        ((r : 𝓞 K') : ℂ) * ((z : 𝓞 L') : ℂ) := by
      intro z
      rw [Algebra.smul_def]
      push_cast
      rw [hmapIC]
    rw [h5 x, h5 y] at h2
    exact mul_left_cancel₀ hrK h2
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpprime
  rw [NumberField.not_dvd_discr_iff_forall_liesOver K' (𝓞 K') hprime]
  intro P hPmax hPlies
  haveI : P.IsMaximal := hPmax
  haveI : P.LiesOver (Ideal.span {((p : ℤ))}) := hPlies
  obtain ⟨Q, -, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (𝓞 L'))
      (by simp [← RingHom.ker_eq_comap_bot])
  haveI : Q.IsPrime := hQprime
  haveI : Q.LiesOver P := (Ideal.liesOver_iff _ _).mpr hQunder.symm
  haveI : Q.LiesOver (Ideal.span {((p : ℤ))}) := Ideal.LiesOver.trans Q P _
  have heQ : Q.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p L' Q hpN
  have htower := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K') (T := 𝓞 L')
    (q := P) (r := Q)
  rw [heQ] at htower
  have heP : P.ramificationIdx ℤ = 1 :=
    Nat.dvd_one.mp ⟨Q.ramificationIdx (𝓞 K'), htower⟩
  exact Ideal.ramificationIdx_eq_one_iff.mp heP

/-! ## Squarefree kernels (`sqfNat`, `sqfInt`) and discriminant divisibility

Ported elementary API: `sqfInt a` is the signed squarefree kernel of `a`
(`a = sqfInt a · t²`), and `quadDisc` (above) is its discriminant. -/

/-- The squarefree kernel of a natural number: the product of the
primes occurring to an odd power. -/
def sqfNat (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, if Odd (n.factorization p) then p else 1

theorem sqfNat_ne_zero (n : ℕ) : sqfNat n ≠ 0 := by
  rw [sqfNat, Finset.prod_ne_zero_iff]
  intro p hp
  split_ifs with h
  · exact (Nat.prime_of_mem_primeFactors hp).ne_zero
  · exact one_ne_zero

/-- Factorization of the squarefree kernel: `0` or `1` at each
prime, according as the exponent in `n` is even or odd. -/
theorem factorization_sqfNat {n q : ℕ} (hn : n ≠ 0) :
    (sqfNat n).factorization q =
      if q ∈ n.primeFactors ∧ Odd (n.factorization q) then 1 else 0 := by
  rw [sqfNat, Nat.factorization_prod_apply]
  · by_cases hq : q ∈ n.primeFactors ∧ Odd (n.factorization q)
    · rw [if_pos hq, Finset.sum_eq_single q]
      · rw [if_pos hq.2, (Nat.prime_of_mem_primeFactors hq.1).factorization_self]
      · intro p hp hpq
        by_cases hodd : Odd (n.factorization p)
        · rw [if_pos hodd]
          by_cases hqpr : q.Prime
          · exact Nat.factorization_eq_zero_of_not_dvd
              (fun hdvd => hpq
                ((Nat.prime_dvd_prime_iff_eq hqpr
                  (Nat.prime_of_mem_primeFactors hp)).mp hdvd).symm)
          · exact Nat.factorization_eq_zero_of_not_prime p hqpr
        · rw [if_neg hodd]; simp
      · intro hnotmem
        exact absurd hq.1 hnotmem
    · rw [if_neg hq]
      apply Finset.sum_eq_zero
      intro p hp
      by_cases hodd : Odd (n.factorization p)
      · rw [if_pos hodd]
        by_cases hqp : q = p
        · subst hqp
          exact absurd ⟨hp, hodd⟩ hq
        · by_cases hqpr : q.Prime
          · exact Nat.factorization_eq_zero_of_not_dvd
              (fun hdvd => hqp
                ((Nat.prime_dvd_prime_iff_eq hqpr
                  (Nat.prime_of_mem_primeFactors hp)).mp hdvd))
          · exact Nat.factorization_eq_zero_of_not_prime p hqpr
      · rw [if_neg hodd]; simp
  · intro p hp
    split_ifs with h
    · exact (Nat.prime_of_mem_primeFactors hp).ne_zero
    · exact one_ne_zero

theorem sqfNat_squarefree (n : ℕ) : Squarefree (sqfNat n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sqfNat]
  · rw [Nat.squarefree_iff_factorization_le_one (sqfNat_ne_zero n)]
    intro q
    rw [factorization_sqfNat hn]
    split_ifs <;> norm_num

/-- Every nonzero natural is its squarefree kernel times a square. -/
theorem exists_sq_mul_sqfNat {n : ℕ} (hn : n ≠ 0) :
    ∃ s : ℕ, n = sqfNat n * s ^ 2 := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  have hs_ne : (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hs_fact : ∀ q : ℕ,
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)).factorization q =
        if q ∈ n.primeFactors then n.factorization q / 2 else 0 := by
    intro q
    rw [Nat.factorization_prod_apply
      (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    by_cases hq : q ∈ n.primeFactors
    · rw [if_pos hq, Finset.sum_eq_single q]
      · rw [Nat.factorization_pow]
        simp only [Finsupp.smul_apply, smul_eq_mul,
          (Nat.prime_of_mem_primeFactors hq).factorization_self, mul_one]
      · intro p hp hpq
        rw [Nat.factorization_pow]
        simp only [Finsupp.smul_apply, smul_eq_mul]
        by_cases hqpr : q.Prime
        · rw [Nat.factorization_eq_zero_of_not_dvd
            (fun hdvd => hpq
              ((Nat.prime_dvd_prime_iff_eq hqpr
                (Nat.prime_of_mem_primeFactors hp)).mp hdvd).symm), mul_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime p hqpr, mul_zero]
      · intro hnotmem
        exact absurd hq hnotmem
    · rw [if_neg hq]
      apply Finset.sum_eq_zero
      intro p hp
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      by_cases hqpr : q.Prime
      · by_cases hqp : q = p
        · subst hqp
          exact absurd hp hq
        · rw [Nat.factorization_eq_zero_of_not_dvd (n := p) (p := q)
            (fun hdvd => hqp ((Nat.prime_dvd_prime_iff_eq hqpr
              (Nat.prime_of_mem_primeFactors hp)).mp hdvd)), mul_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime p hqpr, mul_zero]
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (sqfNat_ne_zero n) (pow_ne_zero 2 hs_ne))
  intro q
  rw [Nat.factorization_mul (sqfNat_ne_zero n) (pow_ne_zero 2 hs_ne),
    Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    factorization_sqfNat hn, hs_fact q]
  by_cases hq : q ∈ n.primeFactors
  · rw [if_pos hq]
    rcases Nat.even_or_odd (n.factorization q) with hev | hodd
    · obtain ⟨t, ht⟩ := hev
      have hnod : ¬ Odd (n.factorization q) := by
        rintro ⟨u, hu⟩
        omega
      rw [if_neg (fun h => hnod h.2)]
      omega
    · have hodd' := hodd
      obtain ⟨t, ht⟩ := hodd'
      rw [if_pos ⟨hq, hodd⟩]
      omega
  · rw [if_neg hq]
    have hfact0 : n.factorization q = 0 := by
      by_contra hne
      exact hq (by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hne)
    rw [hfact0]
    simp

theorem sqfNat_sqfNat (n : ℕ) : sqfNat (sqfNat n) = sqfNat n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sqfNat]
  · apply Nat.eq_of_factorization_eq (sqfNat_ne_zero _) (sqfNat_ne_zero n)
    intro q
    rw [factorization_sqfNat (sqfNat_ne_zero n)]
    by_cases h1 : q ∈ n.primeFactors ∧ Odd (n.factorization q)
    · have hfact : (sqfNat n).factorization q = 1 := by
        rw [factorization_sqfNat hn, if_pos h1]
      have hmem : q ∈ (sqfNat n).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact]
        norm_num
      have hodd1 : Odd ((sqfNat n).factorization q) := by simp [hfact]
      rw [if_pos ⟨hmem, hodd1⟩, factorization_sqfNat hn, if_pos h1]
    · have hfact : (sqfNat n).factorization q = 0 := by
        rw [factorization_sqfNat hn, if_neg h1]
      have hnmem : q ∉ (sqfNat n).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact]
        simp
      rw [if_neg (fun h => hnmem h.1), factorization_sqfNat hn, if_neg h1]

/-- The signed squarefree kernel of an integer. -/
def sqfInt (d : ℤ) : ℤ :=
  if 0 ≤ d then (sqfNat d.natAbs : ℤ) else -(sqfNat d.natAbs : ℤ)

theorem sqfInt_natAbs (d : ℤ) : (sqfInt d).natAbs = sqfNat d.natAbs := by
  rw [sqfInt]
  split_ifs with h
  · exact Int.natAbs_natCast _
  · rw [Int.natAbs_neg, Int.natAbs_natCast]

theorem sqfInt_ne_zero (d : ℤ) : sqfInt d ≠ 0 := by
  intro h
  have h1 := sqfInt_natAbs d
  rw [h] at h1
  simp only [Int.natAbs_zero] at h1
  exact sqfNat_ne_zero _ h1.symm

theorem sqfInt_squarefree (d : ℤ) : Squarefree (sqfInt d).natAbs := by
  rw [sqfInt_natAbs]
  exact sqfNat_squarefree _

/-- The signed squarefree kernel is squarefree in `ℤ`. -/
theorem squarefree_sqfInt (d : ℤ) : Squarefree (sqfInt d) := by
  intro x hx
  have h1 : x.natAbs * x.natAbs ∣ (sqfInt d).natAbs := by
    have h2 : (x * x).natAbs ∣ (sqfInt d).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hx
    rwa [Int.natAbs_mul] at h2
  have hunit := sqfInt_squarefree d x.natAbs h1
  have hx1 : x.natAbs = 1 := Nat.isUnit_iff.mp hunit
  rw [Int.isUnit_iff]
  omega

/-- An integer is its signed squarefree kernel times a square. -/
theorem exists_sq_mul_sqfInt {d : ℤ} (hd : d ≠ 0) :
    ∃ t : ℤ, d = sqfInt d * t ^ 2 := by
  obtain ⟨s, hs⟩ := exists_sq_mul_sqfNat (Int.natAbs_ne_zero.mpr hd)
  refine ⟨(s : ℤ), ?_⟩
  have hcast : ((d.natAbs : ℤ)) = (sqfNat d.natAbs : ℤ) * (s : ℤ) ^ 2 := by
    exact_mod_cast hs
  by_cases hd0 : 0 ≤ d
  · have habs : (d.natAbs : ℤ) = d := by
      rw [Int.natCast_natAbs, abs_of_nonneg hd0]
    calc d = (d.natAbs : ℤ) := habs.symm
      _ = (sqfNat d.natAbs : ℤ) * (s : ℤ) ^ 2 := hcast
      _ = sqfInt d * (s : ℤ) ^ 2 := by rw [sqfInt, if_pos hd0]
  · have hdneg : d < 0 := lt_of_not_ge hd0
    have habs : (d.natAbs : ℤ) = -d := by
      rw [Int.natCast_natAbs, abs_of_neg hdneg]
    calc d = -(d.natAbs : ℤ) := by rw [habs, neg_neg]
      _ = -(sqfNat d.natAbs : ℤ) * (s : ℤ) ^ 2 := by rw [hcast]; ring
      _ = sqfInt d * (s : ℤ) ^ 2 := by rw [sqfInt, if_neg hd0]

theorem sqfInt_eq_self_of_natAbs_squarefree {d : ℤ} (hd : d ≠ 0)
    (h : Squarefree d.natAbs) : sqfInt d = d := by
  obtain ⟨t, ht⟩ := exists_sq_mul_sqfInt hd
  have ht1 : t.natAbs * t.natAbs ∣ d.natAbs := by
    rw [ht, Int.natAbs_mul, Int.natAbs_pow, pow_two]
    exact ⟨(sqfInt d).natAbs, by ring⟩
  have hunit : IsUnit t.natAbs := h t.natAbs ht1
  have ht1' : t.natAbs = 1 := Nat.isUnit_iff.mp hunit
  have ht2 : t ^ 2 = 1 := by
    have h1 : |(t : ℤ)| = 1 := by
      rw [← Int.natCast_natAbs, ht1', Nat.cast_one]
    rcases abs_choice t with h2 | h2
    · have ht1'' : t = 1 := by rw [← h2]; exact h1
      rw [ht1'']; norm_num
    · have ht1'' : t = -1 := by
        rw [h2] at h1
        omega
      rw [ht1'']; norm_num
  calc sqfInt d = sqfInt d * t ^ 2 := by rw [ht2, mul_one]
    _ = d := ht.symm

theorem sqfInt_sqfInt (d : ℤ) : sqfInt (sqfInt d) = sqfInt d :=
  sqfInt_eq_self_of_natAbs_squarefree (sqfInt_ne_zero d) (sqfInt_squarefree d)

theorem sqfInt_neg {d : ℤ} (hd : d ≠ 0) : sqfInt (-d) = -sqfInt d := by
  rw [sqfInt, sqfInt]
  split_ifs with h1 h2 h2 <;> simp [Int.natAbs_neg] <;> omega

/-- Multiplying by a nonzero square does not change `sqfNat`. -/
theorem sqfNat_mul_sq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sqfNat (a * b ^ 2) = sqfNat a := by
  have hab : a * b ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hb)
  apply Nat.eq_of_factorization_eq (sqfNat_ne_zero _) (sqfNat_ne_zero a)
  intro q
  rw [factorization_sqfNat hab, factorization_sqfNat ha]
  have hfact : (a * b ^ 2).factorization q = a.factorization q + 2 * b.factorization q := by
    rw [Nat.factorization_mul ha (pow_ne_zero 2 hb), Nat.factorization_pow]
    simp [Finsupp.add_apply]
  have hiff : (q ∈ (a * b ^ 2).primeFactors ∧ Odd ((a * b ^ 2).factorization q)) ↔
      (q ∈ a.primeFactors ∧ Odd (a.factorization q)) := by
    constructor
    · rintro ⟨hmem, hodd⟩
      rw [hfact] at hodd
      have hodd' : Odd (a.factorization q) := by
        obtain ⟨u, hu⟩ := hodd
        exact ⟨u - b.factorization q, by omega⟩
      refine ⟨?_, hodd'⟩
      have hpos : 0 < a.factorization q := hodd'.pos
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    · rintro ⟨hmem, hodd⟩
      refine ⟨?_, ?_⟩
      · rw [Nat.mem_primeFactors] at hmem ⊢
        refine ⟨hmem.1, dvd_mul_of_dvd_left hmem.2.1 _, hab⟩
      · rw [hfact]
        obtain ⟨u, hu⟩ := hodd
        exact ⟨u + b.factorization q, by omega⟩
  by_cases h1 : q ∈ (a * b ^ 2).primeFactors ∧ Odd ((a * b ^ 2).factorization q)
  · rw [if_pos h1, if_pos (hiff.mp h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]

/-- Multiplying by a nonzero square does not change `sqfInt`. -/
theorem sqfInt_mul_sq {d t : ℤ} (ht : t ≠ 0) : sqfInt (d * t ^ 2) = sqfInt d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hnat : (d * t ^ 2).natAbs = d.natAbs * t.natAbs ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
    have hsqf : sqfNat (d * t ^ 2).natAbs = sqfNat d.natAbs := by
      rw [hnat]
      exact sqfNat_mul_sq (Int.natAbs_ne_zero.mpr hd0)
        (Int.natAbs_ne_zero.mpr ht)
    have ht2pos : (0 : ℤ) < t ^ 2 := sq_pos_of_ne_zero ht
    by_cases hdpos : 0 ≤ d
    · have hpos : 0 ≤ d * t ^ 2 := mul_nonneg hdpos ht2pos.le
      rw [sqfInt, sqfInt, if_pos hpos, if_pos hdpos, hsqf]
    · have hneg : ¬ 0 ≤ d * t ^ 2 := by
        have hdlt : d < 0 := lt_of_not_ge hdpos
        have : d * t ^ 2 < 0 := mul_neg_of_neg_of_pos hdlt ht2pos
        omega
      rw [sqfInt, sqfInt, if_neg hneg, if_neg hdpos, hsqf]

/-- For odd exponents, `sqfInt (k^e) = sqfInt k`. -/
theorem sqfInt_pow_of_odd {k : ℤ} (hk : k ≠ 0) {e : ℕ} (he : Odd e) :
    sqfInt (k ^ e) = sqfInt k := by
  obtain ⟨t, ht⟩ := exists_sq_mul_sqfInt hk
  have ht0 : t ≠ 0 := fun h => hk (by rw [ht, h]; simp)
  obtain ⟨j, rfl⟩ := he
  have key : ∀ j : ℕ, ∀ s : ℤ,
      (s * t ^ 2) ^ (2 * j + 1) = s * (s ^ j * t ^ (2 * j + 1)) ^ 2 := by
    intro j
    induction j with
    | zero =>
        intro s
        simp
    | succ j ih =>
        intro s
        have e1 : (2 * (j + 1) + 1) = (2 * j + 1) + 2 := by ring
        rw [e1, pow_add, ih s, pow_add, pow_succ s j]
        ring
  have hform : k ^ (2 * j + 1) =
      sqfInt k * (sqfInt k ^ j * t ^ (2 * j + 1)) ^ 2 := by
    have h := key j (sqfInt k)
    rwa [← ht] at h
  rw [hform, sqfInt_mul_sq (mul_ne_zero (pow_ne_zero j (sqfInt_ne_zero k))
    (pow_ne_zero _ ht0)), sqfInt_sqfInt]

theorem quadDisc_natAbs (d : ℤ) :
    (quadDisc d).natAbs = if d % 4 = 1 then d.natAbs else 4 * d.natAbs := by
  by_cases h : d % 4 = 1 <;> simp [quadDisc, h, Int.natAbs_mul]

theorem prime_dvd_quadDisc_natAbs_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (d : ℤ) : p ∣ (quadDisc d).natAbs ↔ p ∣ d.natAbs := by
  rw [quadDisc_natAbs]
  by_cases h : d % 4 = 1
  · rw [if_pos h]
  · rw [if_neg h]
    constructor
    · intro hdvd
      rcases (hp.dvd_mul).mp hdvd with h4 | hd
      · exfalso
        apply hp2
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (by rwa [show (4 : ℕ) = 2 ^ 2 by norm_num] at h4))
      · exact hd
    · intro hd
      exact dvd_mul_of_dvd_right hd 4

theorem four_dvd_quadDisc_iff (d : ℤ) : (4 : ℤ) ∣ quadDisc d ↔ d % 4 ≠ 1 := by
  by_cases h : d % 4 = 1
  · rw [quadDisc_eq_self_of_mod_four_eq_one h]
    constructor
    · rintro ⟨u, hu⟩
      omega
    · intro hh
      exact absurd h hh
  · rw [quadDisc_eq_four_mul_of_mod_four_ne_one h]
    exact ⟨fun _ => h, fun _ => ⟨d, rfl⟩⟩

theorem eight_dvd_quadDisc_iff (d : ℤ) : (8 : ℤ) ∣ quadDisc d ↔ (2 : ℤ) ∣ d := by
  by_cases h : d % 4 = 1
  · rw [quadDisc_eq_self_of_mod_four_eq_one h]
    constructor
    · rintro ⟨u, hu⟩
      omega
    · rintro ⟨u, hu⟩
      omega
  · rw [quadDisc_eq_four_mul_of_mod_four_ne_one h]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, by omega⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, by rw [hu]; ring⟩

theorem quadDisc_one : quadDisc 1 = 1 := by decide
theorem quadDisc_neg_one : quadDisc (-1) = -4 := by decide
theorem quadDisc_two : quadDisc 2 = 8 := by decide
theorem quadDisc_neg_two : quadDisc (-2) = -8 := by decide

/-! ## L1: necessity in `ℂ` (ramification), and the named 2-adic residual -/

/-- A square root of an integer in `ℂ` is integral over `ℚ`. -/
theorem isIntegral_rat_of_sq_eq_intCast {w : ℂ} {d : ℤ} (hw : w ^ 2 = (d : ℂ)) :
    IsIntegral ℚ w := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℚ), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C (d : ℚ) (by norm_num)
  · have hcast : algebraMap ℚ ℂ (d : ℚ) = ((d : ℤ) : ℂ) := by simp
    simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hcast, hw, sub_self]

/-- **L1 core.** If `√d ∈ ℚ(ζ_N)` (`d` squarefree, `d ∉ {0, 1}`) and a prime
`p ∤ N`, then `p ∤ quadDisc d`: transfer `discr ℚ⟮√d⟯ = quadDisc d`
(`discr_adjoin_sqrt`) along `not_dvd_discr_of_mem_cycloAdj`. -/
theorem not_dvd_quadDisc_of_mem_cycloAdj {p N : ℕ} [Fact p.Prime] (hpN : ¬ p ∣ N)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {d : ℤ} (hd : Squarefree d) (hd0 : d ≠ 0)
    (hd1 : d ≠ 1) {w : ℂ} (hw : w ^ 2 = (d : ℂ)) (hwmem : w ∈ cycloAdj ζ) :
    ¬ ((p : ℤ) ∣ quadDisc d) := by
  have hwint : IsIntegral ℚ w := isIntegral_rat_of_sq_eq_intCast hw
  haveI : NumberField ↥(IntermediateField.adjoin ℚ {w}) :=
    numberField_adjoin_singleton_of_isIntegral hwint
  have hdiscr := discr_adjoin_sqrt hd hd0 hd1 hw
  have hnot := not_dvd_discr_of_mem_cycloAdj hpN hζ hwint hwmem
  rwa [hdiscr] at hnot

/-- **L1 (odd-prime necessity).** If `√d ∈ ℚ(ζ_N)`, every odd prime dividing
`quadDisc d` divides `N`. -/
theorem dvd_of_prime_dvd_quadDisc_of_mem_cycloAdj {p N : ℕ} [Fact p.Prime]
    (hpodd : p ≠ 2) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {d : ℤ} (hd : Squarefree d)
    (hd0 : d ≠ 0) (hd1 : d ≠ 1) {w : ℂ} (hw : w ^ 2 = (d : ℂ))
    (hwmem : w ∈ cycloAdj ζ) (hpdvd : (p : ℤ) ∣ quadDisc d) : p ∣ N := by
  by_contra hpN
  exact not_dvd_quadDisc_of_mem_cycloAdj hpN hζ hd hd0 hd1 hw hwmem hpdvd

/-- When `v₂(N) ≤ 1`, `ℚ(ζ_N) = ℚ(ζ_{N_odd})`: the generator may be replaced
by `ζ^{2^{v₂N}}`, a primitive `(N/2^{v₂N})`-th root, without changing the
field. For `v₂(N) = 1`, `N = 2m` with `m` odd and `ζ = -η^{(m+1)/2}`. -/
theorem cycloAdj_pow_two_pow_factorization_two_eq {N : ℕ} (hN : N ≠ 0)
    (hv : N.factorization 2 ≤ 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    cycloAdj (ζ ^ (2 ^ N.factorization 2)) = cycloAdj ζ := by
  have hm0 : ordCompl[2] N ≠ 0 := by
    have h := Nat.ordProj_mul_ordCompl_eq_self N 2
    intro hm
    rw [hm, mul_zero] at h
    exact hN h.symm
  rcases (by omega : N.factorization 2 = 0 ∨ N.factorization 2 = 1) with hv0 | hv1
  · rw [hv0]
    simp
  · have hNm : N = 2 * ordCompl[2] N := by
      calc N = 2 ^ N.factorization 2 * ordCompl[2] N :=
            (Nat.ordProj_mul_ordCompl_eq_self N 2).symm
        _ = 2 * ordCompl[2] N := by simp [hv1]
    have hmOdd : Odd (ordCompl[2] N) := by
      have hndvd : ¬ (2 : ℕ) ∣ ordCompl[2] N :=
        Nat.not_dvd_ordCompl (by norm_num) hN
      exact Nat.not_even_iff_odd.mp
        (fun hev => hndvd (even_iff_two_dvd.mp hev))
    obtain ⟨u, hu⟩ := hmOdd
    have hζm : ζ ^ (ordCompl[2] N) = -1 := by
      have h2 : (ζ ^ (ordCompl[2] N)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm (ordCompl[2] N) 2, ← hNm]
        exact hζ.pow_eq_one
      have hne : ζ ^ (ordCompl[2] N) ≠ 1 := by
        intro h1
        have hdvd : N ∣ ordCompl[2] N := hζ.dvd_of_pow_eq_one _ h1
        have hle : N ≤ ordCompl[2] N :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
        have hpos : 0 < ordCompl[2] N := Nat.pos_of_ne_zero hm0
        omega
      rcases sq_eq_one_iff.mp h2 with h | h
      · exact absurd h hne
      · exact h
    have hζeq : ζ = -((ζ ^ (2 ^ N.factorization 2)) ^ (u + 1)) := by
      have hηpow : (ζ ^ (2 ^ N.factorization 2)) ^ (u + 1) = -ζ := by
        rw [hv1]
        simp only [pow_one]
        have e1 : (ζ ^ 2) ^ (u + 1) = ζ ^ (ordCompl[2] N + 1) := by
          rw [← pow_mul, hu]
          congr 1
        rw [e1, pow_succ, hζm, neg_mul, one_mul]
      have h := congrArg Neg.neg hηpow
      simpa using h.symm
    apply le_antisymm
    · rw [cycloAdj, cycloAdj, IntermediateField.adjoin_le_iff]
      apply Set.singleton_subset_iff.mpr
      exact pow_mem (IntermediateField.subset_adjoin ℚ ({ζ} : Set ℂ)
        (Set.mem_singleton ζ)) _
    · rw [cycloAdj, cycloAdj, IntermediateField.adjoin_le_iff]
      apply Set.singleton_subset_iff.mpr
      have hmem : (-((ζ ^ (2 ^ N.factorization 2)) ^ (u + 1))) ∈
          IntermediateField.adjoin ℚ {ζ ^ (2 ^ N.factorization 2)} :=
        neg_mem (pow_mem (IntermediateField.subset_adjoin ℚ
          ({ζ ^ (2 ^ N.factorization 2)} : Set ℂ)
          (Set.mem_singleton (ζ ^ (2 ^ N.factorization 2)))) _)
      rw [← hζeq] at hmem
      exact hmem

/-- **Necessity of `4 ∣ N` in the odd case.** If `√d ∈ ℚ(ζ_N)` with `d`
squarefree `∉ {0, 1}`, `d` odd and `d ≢ 1 (4)`, then `4 ∣ N`: otherwise
`v₂(N) ≤ 1`, the field equals `ℚ(ζ_{N_odd})`, and `2` (not dividing the odd
part) would have to not divide `disc = 4d` — contradiction. -/
theorem four_dvd_of_mem_cycloAdj_of_odd {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {d : ℤ} (hd : Squarefree d) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hdodd : ¬ (2 : ℤ) ∣ d)
    (hdmod : d % 4 ≠ 1) {w : ℂ} (hw : w ^ 2 = (d : ℂ)) (hwmem : w ∈ cycloAdj ζ) :
    4 ∣ N := by
  by_contra hN4
  have hN : N ≠ 0 := fun h => hN4 (by rw [h]; exact dvd_zero 4)
  have hv : N.factorization 2 ≤ 1 := by
    by_contra hcon
    have hge : 2 ≤ N.factorization 2 := by omega
    have hdvd : (2 : ℕ) ^ 2 ∣ N :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hN).mpr hge
    norm_num at hdvd
    exact hN4 hdvd
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hηprim : IsPrimitiveRoot (ζ ^ (2 ^ N.factorization 2)) (ordCompl[2] N) :=
    hζ.pow (Nat.pos_of_ne_zero hN)
      (Nat.ordProj_mul_ordCompl_eq_self N 2).symm
  have hwmem' : w ∈ cycloAdj (ζ ^ (2 ^ N.factorization 2)) := by
    rw [cycloAdj_pow_two_pow_factorization_two_eq hN hv hζ]
    exact hwmem
  have h2ndvd : ¬ (2 : ℕ) ∣ ordCompl[2] N :=
    Nat.not_dvd_ordCompl (by norm_num) hN
  have hnot := not_dvd_quadDisc_of_mem_cycloAdj h2ndvd hηprim hd hd0 hd1 hw hwmem'
  apply hnot
  rw [quadDisc_eq_four_mul_of_mod_four_ne_one hdmod]
  exact ⟨2 * d, by ring⟩

/-- **The 2-adic case (D4).** When `v₂(N) = 2` and `d` is even
squarefree, `√d ∉ ℚ(ζ_N)`. This is the descent
`ℚ(ζ_{4m}) = ℚ(ζ_m)(i)` case of Phase 46 §4.6. It is stated as a
named predicate because the necessity theorems above it are
conditional on it; it is in fact proved unconditionally below
(`twoPartSqNecessity_proved`), and the `_uncond` variants at the end
of the file use that proof. All other cases of necessity are proved
unconditionally. -/
def TwoPartSqNecessity : Prop :=
  ∀ (N : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ N → N.factorization 2 = 2 →
    ∀ {d : ℤ}, Squarefree d → d ≠ 0 → (2 : ℤ) ∣ d →
      ¬ ∃ x ∈ cycloAdj ζ, x ^ 2 = (d : ℂ)

/-- **Necessity of `8 ∣ N` in the even case**, modulo `TwoPartSqNecessity`:
for `v₂(N) ≥ 3` it is automatic, for `v₂(N) ≤ 1` it follows from the odd-part
reduction (contradiction at `p = 2`), and for `v₂(N) = 2` it is exactly the
named residual. -/
theorem eight_dvd_of_mem_cycloAdj_of_even (hD4 : TwoPartSqNecessity)
    {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {d : ℤ} (hd : Squarefree d) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hdeven : (2 : ℤ) ∣ d)
    {w : ℂ} (hw : w ^ 2 = (d : ℂ)) (hwmem : w ∈ cycloAdj ζ) :
    8 ∣ N := by
  by_cases hN0 : N = 0
  · rw [hN0]; exact dvd_zero 8
  · by_cases hv2 : N.factorization 2 = 2
    · exact absurd ⟨w, hwmem, hw⟩
        (hD4 N ζ hζ hv2 hd hd0 hdeven)
    · by_cases hvge : 3 ≤ N.factorization 2
      · have hdvd : (2 : ℕ) ^ 3 ∣ N :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hN0).mpr hvge
        norm_num at hdvd
        exact hdvd
      · have hv : N.factorization 2 ≤ 1 := by omega
        exfalso
        haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
        have hηprim : IsPrimitiveRoot (ζ ^ (2 ^ N.factorization 2)) (ordCompl[2] N) :=
          hζ.pow (Nat.pos_of_ne_zero hN0)
            (Nat.ordProj_mul_ordCompl_eq_self N 2).symm
        have hwmem' : w ∈ cycloAdj (ζ ^ (2 ^ N.factorization 2)) := by
          rw [cycloAdj_pow_two_pow_factorization_two_eq hN0 hv hζ]
          exact hwmem
        have h2ndvd : ¬ (2 : ℕ) ∣ ordCompl[2] N :=
          Nat.not_dvd_ordCompl (by norm_num) hN0
        have hnot := not_dvd_quadDisc_of_mem_cycloAdj h2ndvd hηprim hd hd0 hd1 hw
          hwmem'
        apply hnot
        have hdmod : d % 4 ≠ 1 := by
          obtain ⟨u, hu⟩ := hdeven
          omega
        rw [quadDisc_eq_four_mul_of_mod_four_ne_one hdmod]
        exact ⟨2 * d, by ring⟩

/-- **Necessity (full).** `√d ∈ ℚ(ζ_N)` implies `|quadDisc d| ∣ N`, modulo
the named residual `TwoPartSqNecessity` (only used when `v₂(N) = 2` and
`2 ∣ d`). -/
theorem natAbs_quadDisc_dvd_of_mem_cycloAdj (hD4 : TwoPartSqNecessity)
    {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {d : ℤ} (hd : Squarefree d)
    (hd0 : d ≠ 0) (hd1 : d ≠ 1) {w : ℂ} (hw : w ^ 2 = (d : ℂ))
    (hwmem : w ∈ cycloAdj ζ) :
    (quadDisc d).natAbs ∣ N := by
  by_cases hN0 : N = 0
  · rw [hN0]; exact dvd_zero _
  · apply natAbs_quadDisc_dvd_of_conditions hN0 hd0 hd
    · intro q hqprime hqodd hqdvd
      haveI : Fact q.Prime := ⟨hqprime⟩
      have hq2 : q ≠ 2 := by
        rcases hqodd with ⟨t, ht⟩
        omega
      exact dvd_of_prime_dvd_quadDisc_of_mem_cycloAdj hq2 hζ hd hd0 hd1 hw hwmem
        (dvd_quadDisc_of_dvd hqdvd)
    · intro h2dvd
      exact eight_dvd_of_mem_cycloAdj_of_even hD4 hζ hd hd0 hd1 h2dvd hw hwmem
    · intro hdmod
      by_cases h2dvd : (2 : ℤ) ∣ d
      · exact dvd_trans (by norm_num)
          (eight_dvd_of_mem_cycloAdj_of_even hD4 hζ hd hd0 hd1 h2dvd hw hwmem)
      · exact four_dvd_of_mem_cycloAdj_of_odd hζ hd hd0 hd1 h2dvd hdmod hw hwmem

/-- **(T-sq) in `ℂ`, full equivalence**, modulo the named residual
`TwoPartSqNecessity`. -/
theorem exists_sq_mem_cycloAdj_iff (hD4 : TwoPartSqNecessity) {N : ℕ}
    (hN : N ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {d : ℤ} (hd : Squarefree d)
    (hd0 : d ≠ 0) :
    (∃ x ∈ cycloAdj ζ, x ^ 2 = (d : ℂ)) ↔ (quadDisc d).natAbs ∣ N := by
  constructor
  · rintro ⟨w, hwmem, hw⟩
    by_cases hd1 : d = 1
    · subst hd1
      rw [quadDisc_one]
      simp
    · exact natAbs_quadDisc_dvd_of_mem_cycloAdj hD4 hζ hd hd0 hd1 hw hwmem
  · intro hdvd
    exact exists_sq_mem_cycloAdj_of_natAbs_dvd hN hζ hd hd0 hdvd

/-! ## Bridge: `Fcyc` square tests `↔` square roots in `ℚ(ζ_{2l}) ⊆ ℂ`

`Fcyc m n k = ℚ⟮zetaK⟯ ⊆ K_{m,n} ⊆ ℂ` and `zetaK` coerces to
`zetaC (lcm m n)`; membership and square roots transfer by
`IntermediateField.adjoin_induction` in both directions. -/

/-- Elements of `Fcyc` coerce into `ℚ(ζ_{2l}) ⊆ ℂ`. -/
theorem coe_mem_cycloAdj_zetaC_of_mem_fcyc {m n : ℕ} {k : ℤ} {z : KMN m n k}
    (hz : z ∈ Fcyc m n k) :
    ((z : ℂ)) ∈ cycloAdj (zetaC (Nat.lcm m n)) := by
  have hz' : z ∈ IntermediateField.adjoin ℚ {zetaK m n k} := hz
  have key : ∀ w : KMN m n k, w ∈ IntermediateField.adjoin ℚ {zetaK m n k} →
      ((w : ℂ)) ∈ cycloAdj (zetaC (Nat.lcm m n)) := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw =>
        rw [Set.mem_singleton_iff] at hw
        subst hw
        have hv : ((zetaK m n k : KMN m n k) : ℂ) = zetaC (Nat.lcm m n) := rfl
        rw [hv]
        exact IntermediateField.subset_adjoin ℚ ({zetaC (Nat.lcm m n)} : Set ℂ)
          (Set.mem_singleton _)
    | algebraMap r =>
        exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ ihx ihy =>
        simpa using add_mem ihx ihy
    | inv x _ ihx =>
        simpa using inv_mem ihx
    | mul x y _ _ ihx ihy =>
        simpa using mul_mem ihx ihy
  exact key z hz'

/-- Elements of `ℚ(ζ_{2l}) ⊆ ℂ` lift to `Fcyc`. -/
theorem exists_fcyc_val_eq_of_mem_cycloAdj {m n : ℕ} {k : ℤ} {x : ℂ}
    (hx : x ∈ cycloAdj (zetaC (Nat.lcm m n))) :
    ∃ y : Fcyc m n k, (((y : KMN m n k) : ℂ)) = x := by
  have hx' : x ∈ IntermediateField.adjoin ℚ {zetaC (Nat.lcm m n)} := hx
  have key : ∀ w : ℂ, w ∈ IntermediateField.adjoin ℚ {zetaC (Nat.lcm m n)} →
      ∃ y : Fcyc m n k, (((y : KMN m n k) : ℂ)) = w := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw =>
        rw [Set.mem_singleton_iff] at hw
        subst hw
        refine ⟨⟨zetaK m n k, IntermediateField.subset_adjoin ℚ
          ({zetaK m n k} : Set (KMN m n k)) (Set.mem_singleton _)⟩, ?_⟩
        rfl
    | algebraMap r =>
        refine ⟨algebraMap ℚ (Fcyc m n k) r, ?_⟩
        simp
    | add x y _ _ ihx ihy =>
        obtain ⟨u, hu⟩ := ihx
        obtain ⟨v, hv⟩ := ihy
        refine ⟨u + v, ?_⟩
        simp only [IntermediateField.coe_add, hu, hv]
    | inv x _ ihx =>
        obtain ⟨u, hu⟩ := ihx
        refine ⟨u⁻¹, ?_⟩
        simp only [IntermediateField.coe_inv, hu]
    | mul x y _ _ ihx ihy =>
        obtain ⟨u, hu⟩ := ihx
        obtain ⟨v, hv⟩ := ihy
        refine ⟨u * v, ?_⟩
        simp only [IntermediateField.coe_mul, hu, hv]
  exact key x hx'

/-- **Bridge.** Square roots of integers in `Fcyc` are exactly square roots
in `cycloAdj (zetaC l) ⊆ ℂ`. -/
theorem exists_sq_fcyc_iff_mem_cycloAdj {m n : ℕ} {k : ℤ} {d : ℤ} :
    (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (d : ℚ)) ↔
      ∃ x ∈ cycloAdj (zetaC (Nat.lcm m n)), x ^ 2 = (d : ℂ) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨((x : KMN m n k) : ℂ), coe_mem_cycloAdj_zetaC_of_mem_fcyc x.2, ?_⟩
    have h2 := congrArg (fun y : Fcyc m n k => (((y : KMN m n k) : ℂ))) hx
    simp only [IntermediateField.coe_pow] at h2
    have hcast : ((algebraMap ℚ (Fcyc m n k) ((d : ℤ) : ℚ) : KMN m n k) : ℂ) =
        (d : ℂ) := by simp
    rwa [hcast] at h2
  · rintro ⟨x, hxmem, hxsq⟩
    obtain ⟨y, hy⟩ := exists_fcyc_val_eq_of_mem_cycloAdj hxmem
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, hy]
    rw [hxsq]
    simp

/-- **(T-sq) for `Fcyc`, squarefree radicand**, modulo the named residual
`TwoPartSqNecessity`. -/
theorem exists_sq_fcyc_iff_natAbs_quadDisc_dvd (hD4 : TwoPartSqNecessity)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} {d : ℤ} (hd : Squarefree d)
    (hd0 : d ≠ 0) :
    (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (d : ℚ)) ↔
      (quadDisc d).natAbs ∣ 2 * Nat.lcm m n := by
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  rw [exists_sq_fcyc_iff_mem_cycloAdj]
  exact exists_sq_mem_cycloAdj_iff hD4 (by omega) (zetaC_prim hl) hd hd0

/-- **L1 in `Fcyc` form.** If `√d ∈ Fcyc` (`d` squarefree `∉ {0,1}`), every
odd prime dividing `quadDisc d` divides `2l`. Unconditional (no D4 residual:
`p` odd). -/
theorem dvd_two_mul_lcm_of_dvd_quadDisc_of_exists_sq_fcyc {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k : ℤ} {d : ℤ} (hd : Squarefree d) (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    (hpdvd : (p : ℤ) ∣ quadDisc d)
    (h : ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (d : ℚ)) :
    p ∣ 2 * Nat.lcm m n := by
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  obtain ⟨w, hwmem, hw⟩ := exists_sq_fcyc_iff_mem_cycloAdj.mp h
  exact dvd_of_prime_dvd_quadDisc_of_mem_cycloAdj hpodd (zetaC_prim hl) hd hd0 hd1
    hw hwmem hpdvd

/-- **(T-sq) for `Fcyc`, arbitrary integer radicand** (via `sqfInt`),
modulo `TwoPartSqNecessity`. -/
theorem exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd (hD4 : TwoPartSqNecessity)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} {a : ℤ} (ha : a ≠ 0) :
    (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (a : ℚ)) ↔
      (quadDisc (sqfInt a)).natAbs ∣ 2 * Nat.lcm m n := by
  obtain ⟨t, ht⟩ := exists_sq_mul_sqfInt ha
  have ht0 : t ≠ 0 := fun h => ha (by rw [ht, h]; simp)
  have htQ : (a : ℚ) = ((sqfInt a : ℤ) : ℚ) * (((t : ℤ) : ℚ)) ^ 2 := by
    exact_mod_cast ht
  have hscale : (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (a : ℚ)) ↔
      ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) ((sqfInt a : ℤ) : ℚ) :=
    exists_sq_algebraMap_iff_of_mul_sq (by exact_mod_cast ht0) htQ
  exact hscale.trans (exists_sq_fcyc_iff_natAbs_quadDisc_dvd hD4 hm hn
    (squarefree_sqfInt a) (sqfInt_ne_zero a))

/-- **(T-sq) for rational radicands with an integer representative**:
`r = d·s²`, `s ∈ ℚˣ`, is a square in `Fcyc` iff `|disc (sqfInt d)| ∣ 2l`. -/
theorem exists_sq_fcyc_iff_of_rat_rep (hD4 : TwoPartSqNecessity)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} {r : ℚ} (hr : r ≠ 0)
    {d : ℤ} {s : ℚ} (hs : s ≠ 0) (hrep : r = (d : ℚ) * s ^ 2) :
    (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) r) ↔
      (quadDisc (sqfInt d)).natAbs ∣ 2 * Nat.lcm m n := by
  have hd0 : d ≠ 0 := by
    intro hd0
    apply hr
    rw [hrep, hd0]
    simp
  have hscale : (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) r) ↔
      ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (d : ℚ) :=
    exists_sq_algebraMap_iff_of_mul_sq hs hrep
  exact hscale.trans (exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd hD4 hm hn hd0)

/-- Squarefreeness in `ℤ` from squarefreeness of `natAbs`. -/
theorem squarefree_int_of_natAbs {d : ℤ} (h : Squarefree d.natAbs) :
    Squarefree d := by
  intro x hx
  have h1 : x.natAbs * x.natAbs ∣ d.natAbs := by
    have h2 : (x * x).natAbs ∣ d.natAbs := Int.natAbs_dvd_natAbs.mpr hx
    rwa [Int.natAbs_mul] at h2
  have hunit := h x.natAbs h1
  have hx1 : x.natAbs = 1 := Nat.isUnit_iff.mp hunit
  rw [Int.isUnit_iff]
  omega

theorem squarefree_neg_one_int : Squarefree (-1 : ℤ) :=
  squarefree_int_of_natAbs (by simpa using (squarefree_one : Squarefree (1 : ℕ)))

theorem squarefree_two_int : Squarefree (2 : ℤ) :=
  squarefree_int_of_natAbs (by
    simpa using (Nat.prime_iff.mp Nat.prime_two).squarefree)

theorem squarefree_neg_two_int : Squarefree (-2 : ℤ) :=
  squarefree_int_of_natAbs (by
    simpa using (Nat.prime_iff.mp Nat.prime_two).squarefree)

/-- **Explicit test `√(-1) ∈ Fcyc ↔ 2 ∣ l`** — unconditional (the necessity
is the odd case of L1 at `p = 2`, `disc (-1) = -4`). -/
theorem exists_sq_neg_one_fcyc_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} :
    (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (((-1 : ℤ)) : ℚ)) ↔
      2 ∣ Nat.lcm m n := by
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  rw [exists_sq_fcyc_iff_mem_cycloAdj]
  constructor
  · rintro ⟨w, hwmem, hw⟩
    have h4 : 4 ∣ 2 * Nat.lcm m n :=
      four_dvd_of_mem_cycloAdj_of_odd (zetaC_prim hl) squarefree_neg_one_int
        (by norm_num) (by norm_num) (by decide) (by decide) hw hwmem
    obtain ⟨c, hc⟩ := h4
    exact ⟨c, by omega⟩
  · intro h2l
    obtain ⟨c, hc⟩ := h2l
    have h4 : 4 ∣ 2 * Nat.lcm m n := ⟨c, by omega⟩
    obtain ⟨x, hxmem, hxsq⟩ := exists_sq_eq_neg_one_mem_cycloAdj
      (by omega : 2 * Nat.lcm m n ≠ 0) (zetaC_prim hl) h4
    refine ⟨x, hxmem, ?_⟩
    rw [hxsq]
    norm_num

/-- **Explicit test `√2 ∈ Fcyc ↔ 8 ∣ 2l`**, modulo `TwoPartSqNecessity`
(the `⟹` direction at `v₂(2l) = 2` is exactly D4). -/
theorem exists_sq_two_fcyc_iff (hD4 : TwoPartSqNecessity) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k : ℤ} :
    (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (((2 : ℤ)) : ℚ)) ↔
      8 ∣ 2 * Nat.lcm m n := by
  have h := exists_sq_fcyc_iff_natAbs_quadDisc_dvd hD4 hm hn
    (d := (2 : ℤ)) (k := k) squarefree_two_int (by norm_num)
  simpa [quadDisc_two] using h

/-- **Explicit test `√(-2) ∈ Fcyc ↔ 8 ∣ 2l`**, modulo `TwoPartSqNecessity`. -/
theorem exists_sq_neg_two_fcyc_iff (hD4 : TwoPartSqNecessity) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} :
    (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (((-2 : ℤ)) : ℚ)) ↔
      8 ∣ 2 * Nat.lcm m n := by
  have h := exists_sq_fcyc_iff_natAbs_quadDisc_dvd hD4 hm hn
    (d := (-2 : ℤ)) (k := k) squarefree_neg_two_int (by norm_num)
  have hnat : (quadDisc (-2 : ℤ)).natAbs = 8 := by decide
  rwa [hnat] at h

/-- Under squarefree `m, n`, `v₂(2l) ≤ 2`, so `√2 ∉ Fcyc` (modulo D4). -/
theorem not_exists_sq_two_fcyc (hD4 : TwoPartSqNecessity) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} :
    ¬ ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (((2 : ℤ)) : ℚ) := by
  rw [exists_sq_two_fcyc_iff hD4 hm hn]
  intro h8
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hN : 2 * Nat.lcm m n ≠ 0 := mul_ne_zero (by norm_num) hl
  have hdvd : (2 : ℕ) ^ 3 ∣ 2 * Nat.lcm m n := by simpa using h8
  have hge : 3 ≤ (2 * Nat.lcm m n).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hN).mp hdvd
  rcases factorization_two_mul_lcm_cases hm hn hm_sq hn_sq with ⟨hs, -⟩ | ⟨hs, -⟩ <;>
    omega

/-- Under squarefree `m, n`, `√(-2) ∉ Fcyc` (modulo D4). -/
theorem not_exists_sq_neg_two_fcyc (hD4 : TwoPartSqNecessity) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hm_sq : Squarefree m) (hn_sq : Squarefree n)
    {k : ℤ} :
    ¬ ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (((-2 : ℤ)) : ℚ) := by
  rw [exists_sq_neg_two_fcyc_iff hD4 hm hn]
  intro h8
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hN : 2 * Nat.lcm m n ≠ 0 := mul_ne_zero (by norm_num) hl
  have hdvd : (2 : ℕ) ^ 3 ∣ 2 * Nat.lcm m n := by simpa using h8
  have hge : 3 ≤ (2 * Nat.lcm m n).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hN).mp hdvd
  rcases factorization_two_mul_lcm_cases hm hn hm_sq hn_sq with ⟨hs, -⟩ | ⟨hs, -⟩ <;>
    omega

/-- Under odd `m, n`, `√(-1) ∉ Fcyc` unconditionally (the `s = 1` case of
`exists_sq_neg_one_fcyc_iff`). -/
theorem not_exists_sq_neg_one_fcyc_of_odd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h2m : ¬ (2 : ℕ) ∣ m) (h2n : ¬ (2 : ℕ) ∣ n) {k : ℤ} :
    ¬ ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (((-1 : ℤ)) : ℚ) := by
  rw [exists_sq_neg_one_fcyc_iff hm hn]
  intro h2l
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hpos := Nat.prime_two.factorization_pos_of_dvd hl_ne h2l
  rw [Nat.factorization_lcm hm hn] at hpos
  simp only [Finsupp.sup_apply] at hpos
  have e1 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2m
  have e2 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2n
  omega

/-! ## The `Dep₁` quartic test in the undecided regime

In the Phase 70 census regime (`s = 2`, `v₂(n) = 1`, `sqf(k)` odd `≠ 1`,
`|sqf(k)| ∣ l_odd`), `a₂ = k^(l/n)` *is* a square in `Fcyc` by (T-sq)
sufficiency, so (T-4)(i) does not kill `Dep₁`; and `Dep₂` *holds*
(`a₂²` is a fourth power since `a₂` is a square). The remaining unknown
is exactly whether `√k` or `-√k` is a square in `Fcyc` — a quartic
cyclotomic test not reducible to (T-sq). It is isolated below as the
named residual of the regime theorem. -/

/-- **Odd powers preserve squareness (field form).** For `u ≠ 0` and odd
`e`, `u^e` is a square iff `u` is. -/
theorem exists_sq_pow_iff_of_odd_field {F : Type*} [Field F] {u : F} (hu : u ≠ 0)
    {e : ℕ} (he : Odd e) :
    (∃ y : F, y ^ 2 = u ^ e) ↔ ∃ y : F, y ^ 2 = u := by
  obtain ⟨j, rfl⟩ := he
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y / u ^ j, ?_⟩
    have hne : (u ^ j) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hu)
    rw [div_pow, hy, div_eq_iff hne, ← pow_mul, mul_comm j 2, pow_succ']
  · rintro ⟨y, hy⟩
    refine ⟨y * u ^ j, ?_⟩
    rw [mul_pow, hy, ← pow_mul, mul_comm j 2, ← pow_succ']

/-- **Dep₁ reduction to the quartic test on `√k`.** Let `u² = k` in
`Fcyc` with `u ≠ 0`. If `l/n` is odd and `l/m` is even (so `a₁ = 4^(l/m)`
is a rational fourth power), then `Dep₁` holds iff `u` or `-u` is a
square in `Fcyc`. -/
theorem dep1_iff_exists_sq_sqrt_or_neg {m n : ℕ} {k : ℤ} {u : Fcyc m n k}
    (hu : u ^ 2 = algebraMap ℚ (Fcyc m n k) (k : ℚ)) (hu0 : u ≠ 0)
    (hodd : Odd (Nat.lcm m n / n)) (heven : Even (Nat.lcm m n / m)) :
    (∃ c : Fcyc m n k,
        algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
        algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4 * algebraMap ℚ (Fcyc m n k)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      (∃ y : Fcyc m n k, y ^ 2 = u) ∨ (∃ y : Fcyc m n k, y ^ 2 = -u) := by
  obtain ⟨j, hj⟩ := heven
  have h4Q : ((2 : ℚ) ^ j) ^ 4 = (4 : ℚ) ^ (Nat.lcm m n / m) := by
    rw [hj, ← pow_mul, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  have hs4 : algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m)) =
      (algebraMap ℚ (Fcyc m n k) ((2 : ℚ) ^ j)) ^ 4 := by
    rw [← h4Q, map_pow]
  have ht2 : (u ^ (Nat.lcm m n / n)) ^ 2 =
      algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) := by
    rw [← pow_mul, mul_comm (Nat.lcm m n / n) 2, pow_mul, hu, map_pow]
  have step1 : (∃ c : Fcyc m n k,
        algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
        algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
          c ^ 4 * algebraMap ℚ (Fcyc m n k)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
      ∃ c : Fcyc m n k,
        algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 := by
    constructor
    · rintro ⟨c, hc | hc⟩
      · exact ⟨c, hc⟩
      · refine ⟨c * algebraMap ℚ (Fcyc m n k) ((2 : ℚ) ^ j), ?_⟩
        rw [mul_pow, ← hs4]
        exact hc
    · rintro ⟨c, hc⟩
      exact ⟨c, Or.inl hc⟩
  have step2 : (∃ c : Fcyc m n k,
        algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4) ↔
      (∃ y : Fcyc m n k, y ^ 2 = u ^ (Nat.lcm m n / n)) ∨
        ∃ y : Fcyc m n k, y ^ 2 = -(u ^ (Nat.lcm m n / n)) := by
    have h := exists_pow_four_eq_sq_iff (F := Fcyc m n k)
      (a := u ^ (Nat.lcm m n / n))
    rw [ht2] at h
    constructor
    · rintro ⟨c, hc⟩
      exact h.mp ⟨c, hc.symm⟩
    · rintro h'
      obtain ⟨x, hx⟩ := h.mpr h'
      exact ⟨x, hx.symm⟩
  have step3 : (∃ y : Fcyc m n k, y ^ 2 = -(u ^ (Nat.lcm m n / n))) ↔
      ∃ y : Fcyc m n k, y ^ 2 = -u := by
    rw [← hodd.neg_pow]
    exact exists_sq_pow_iff_of_odd_field (neg_ne_zero.mpr hu0) hodd
  exact step1.trans (step2.trans
    (or_congr (exists_sq_pow_iff_of_odd_field hu0 hodd) step3))

/-- **Undecided regime: `a₂` is a square, `Dep₂` holds, `Dep₁` is the
quartic test on `√k`.** Under `v₂(m) = 0`, `v₂(n) = 1` and
`|sqfInt k| ∣ l_odd` (the arithmetic content of the census regime
`s = 2`, `v₂(n) = 1`, `|sqf(k)| ∣ l₀`; the side conditions `sqf(k)` odd
`≠ 1` of the census are not needed for the reduction): (T-sq)
sufficiency puts `√(sqfInt k)`, hence `√k =: u`, in `Fcyc`
*unconditionally* (sufficiency needs no D4 residual); `a₂` is then a
square in `Fcyc`; `Dep₂` holds since a square squared is a fourth
power; and `Dep₁` holds iff `u` or `-u` is a square in `Fcyc`. That
last disjunction — whether the quartic subfield `ℚ(ζ_{2l})(√(√k))`
lies in `ℚ(ζ_{2l})` — is the precise named residual of the regime; no
(T-sq) argument decides it. -/
theorem undecided_regime_dep1 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hk : k ≠ 0) (_hmfact : m.factorization 2 = 0)
    (hnfact : n.factorization 2 = 1)
    (hkdvd : (sqfInt k).natAbs ∣
      Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) :
    ∃ u : Fcyc m n k, u ^ 2 = algebraMap ℚ (Fcyc m n k) (k : ℚ) ∧ u ≠ 0 ∧
      (∃ x : Fcyc m n k, x ^ 2 =
        algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ∧
      Even (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n) ∧
      ((∃ c : Fcyc m n k,
          algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
          algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
            c ^ 4 * algebraMap ℚ (Fcyc m n k)
              ((4 : ℚ) ^ (Nat.lcm m n / m))) ↔
        (∃ y : Fcyc m n k, y ^ 2 = u) ∨ (∃ y : Fcyc m n k, y ^ 2 = -u)) ∧
      (∃ c : Fcyc m n k,
        (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 ∨
        (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
          c ^ 4 * algebraMap ℚ (Fcyc m n k)
            ((4 : ℚ) ^ (Nat.lcm m n / m))) := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hl2 : (Nat.lcm m n).factorization 2 = 1 := by
    rw [Nat.factorization_lcm hm hn]
    simp [Finsupp.sup_apply, _hmfact, hnfact]
  have hoddln : Odd (Nat.lcm m n / n) := by
    rcases Nat.even_or_odd (Nat.lcm m n / n) with hev | hodd
    · exfalso
      have hdivpos : 0 < Nat.lcm m n / n :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl_ne)
          (Nat.dvd_lcm_right m n)) (Nat.pos_of_ne_zero hn)
      have hdiv0 : Nat.lcm m n / n ≠ 0 := hdivpos.ne'
      have hpos : 0 < (Nat.lcm m n / n).factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd hdiv0 (even_iff_two_dvd.mp hev)
      have hmul : n * (Nat.lcm m n / n) = Nat.lcm m n :=
        Nat.mul_div_cancel' (Nat.dvd_lcm_right m n)
      have hfact : (Nat.lcm m n).factorization 2 =
          n.factorization 2 + (Nat.lcm m n / n).factorization 2 := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul hn hdiv0]
        simp [Finsupp.add_apply]
      omega
    · exact hodd
  have hevenlm : Even (Nat.lcm m n / m) := by
    rcases Nat.even_or_odd (Nat.lcm m n / m) with hev | hodd
    · exact hev
    · exfalso
      have hdivpos : 0 < Nat.lcm m n / m :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl_ne)
          (Nat.dvd_lcm_left m n)) (Nat.pos_of_ne_zero hm)
      have hdiv0 : Nat.lcm m n / m ≠ 0 := hdivpos.ne'
      have h0 : (Nat.lcm m n / m).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd
          (fun hdvd => (Nat.not_even_iff_odd.mpr hodd)
            (even_iff_two_dvd.mpr hdvd))
      have hmul : m * (Nat.lcm m n / m) = Nat.lcm m n :=
        Nat.mul_div_cancel' (Nat.dvd_lcm_left m n)
      have hfact : (Nat.lcm m n).factorization 2 =
          m.factorization 2 + (Nat.lcm m n / m).factorization 2 := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul hm hdiv0]
        simp [Finsupp.add_apply]
      omega
  -- Discriminant divisibility: `|disc (sqfInt k)| ∣ 2l` from `∣ l_odd`.
  have h21 : (2 : ℕ) ∣ Nat.lcm m n := by
    have h := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
      hl_ne).mpr (show 1 ≤ (Nat.lcm m n).factorization 2 by simp [hl2])
    simpa using h
  obtain ⟨w, hw⟩ := h21
  have hoddpart : Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2) = w := by
    rw [hl2, hw, pow_one, Nat.mul_div_cancel_left w (by norm_num)]
  have hkdvd' : (sqfInt k).natAbs ∣ w := hoddpart ▸ hkdvd
  have hdisc : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n := by
    rcases eq_or_ne (sqfInt k % 4) 1 with hm1 | hm1
    · rw [quadDisc_eq_self_of_mod_four_eq_one hm1]
      obtain ⟨c, hc⟩ := hkdvd'
      exact ⟨4 * c, by rw [hw, hc]; ring⟩
    · rw [quadDisc_eq_four_mul_of_mod_four_ne_one hm1, Int.natAbs_mul]
      have h4 : (4 : ℤ).natAbs = 4 := by decide
      rw [h4]
      obtain ⟨c, hc⟩ := hkdvd'
      exact ⟨c, by rw [hw, hc]; ring⟩
  -- `√k ∈ Fcyc` by (T-sq) sufficiency + rational-square scaling.
  have hsqrtC := exists_sq_mem_cycloAdj_of_natAbs_dvd
    (mul_ne_zero (by norm_num) hl_ne) (zetaC_prim hl_ne)
    (squarefree_sqfInt k) (sqfInt_ne_zero k) hdisc
  have hsqrtF : ∃ y : Fcyc m n k, y ^ 2 =
      algebraMap ℚ (Fcyc m n k) (((sqfInt k : ℤ)) : ℚ) :=
    exists_sq_fcyc_iff_mem_cycloAdj.mpr hsqrtC
  obtain ⟨t, ht⟩ := exists_sq_mul_sqfInt hk
  have ht0 : t ≠ 0 := fun h => hk (by rw [ht, h]; simp)
  have hkQ : (k : ℚ) = ((sqfInt k : ℤ) : ℚ) * (((t : ℤ)) : ℚ) ^ 2 := by
    exact_mod_cast ht
  obtain ⟨u, hu⟩ := (exists_sq_algebraMap_iff_of_mul_sq
    (by exact_mod_cast ht0) hkQ).mpr hsqrtF
  have hkF : algebraMap ℚ (Fcyc m n k) (k : ℚ) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ
      (Fcyc m n k))).mpr (by exact_mod_cast hk)
  have hu0 : u ≠ 0 := fun h => hkF (by rw [← hu, h]; simp)
  have ht2 : (u ^ (Nat.lcm m n / n)) ^ 2 =
      algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) := by
    rw [← pow_mul, mul_comm (Nat.lcm m n / n) 2, pow_mul, hu, map_pow]
  have hdep1 := dep1_iff_exists_sq_sqrt_or_neg hu hu0 hoddln hevenlm
  have hdep2 : ∃ c : Fcyc m n k,
      (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 = c ^ 4 ∨
      (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
        c ^ 4 * algebraMap ℚ (Fcyc m n k)
          ((4 : ℚ) ^ (Nat.lcm m n / m)) := by
    refine ⟨u ^ (Nat.lcm m n / n), Or.inl ?_⟩
    calc (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2
        = ((u ^ (Nat.lcm m n / n)) ^ 2) ^ 2 := by rw [ht2]
      _ = (u ^ (Nat.lcm m n / n)) ^ 4 := by rw [← pow_mul]
  exact ⟨u, hu, hu0, ⟨u ^ (Nat.lcm m n / n), ht2⟩, hevenlm, hoddln, hdep1,
    hdep2⟩

/-! ## Headline: Phase 70 closed form with arithmetic square tests -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Headline (arithmetic form).** Specialization of Phase 70's
`finrank_KMN_eq_twoPart_closed`: every `∃`-square predicate in
`d₂closed` is replaced by its (T-sq) divisibility arithmetic
(`|disc (sqfInt k)| ∣ 2l` at `s = 1`; `8 ∣ 2l` for the `±2` tests at
`s = 2`), for squarefree `m, n` under Phase 69's hypothesis `hr`.
The `Dep₁`/`Dep₂` quartic predicates remain — in the undecided
regime `Dep₂` holds and `Dep₁` is the quartic test on `√k`
(`undecided_regime_dep1`). The 2-part of (T-sq) necessity at
`v₂(2l) = 2` for even radicands is the named residual
`TwoPartSqNecessity`, assumed here. -/
theorem finrank_KMN_eq_arith (hD4 : TwoPartSqNecessity) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient *
        ((Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) *
          (Nat.gcd m n / 2 ^ ((Nat.gcd m n).factorization 2))) *
        (if (2 * Nat.lcm m n).factorization 2 = 1 then
          (if (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n then 1 else 2)
         else
          ((if (Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n) then 1 else 2) *
            (if (∃ c : Fcyc m n k,
                  algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
                    c ^ 4 ∨
                  algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
                    c ^ 4 * algebraMap ℚ (Fcyc m n k)
                      ((4 : ℚ) ^ (Nat.lcm m n / m))) then 1
             else if (∃ c : Fcyc m n k,
                  (algebraMap ℚ (Fcyc m n k)
                    ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 = c ^ 4 ∨
                  (algebraMap ℚ (Fcyc m n k)
                    ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
                    c ^ 4 * algebraMap ℚ (Fcyc m n k)
                      ((4 : ℚ) ^ (Nat.lcm m n / m))) then 2
             else 4))) := by
  classical
  rw [finrank_KMN_eq_twoPart_closed hm hn hm_sq hn_sq hk hr]
  have hkiff := exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd (k := k) (a := k)
    hD4 hm hn hk
  have h2iff : (∃ x : Fcyc m n k, x ^ 2 =
        algebraMap ℚ (Fcyc m n k) (2 : ℚ)) ↔ 8 ∣ 2 * Nat.lcm m n := by
    simpa using exists_sq_two_fcyc_iff hD4 hm hn (k := k)
  have hneg2iff : (∃ x : Fcyc m n k, x ^ 2 =
        algebraMap ℚ (Fcyc m n k) (-2 : ℚ)) ↔ 8 ∣ 2 * Nat.lcm m n := by
    simpa using exists_sq_neg_two_fcyc_iff hD4 hm hn (k := k)
  simp only [hkiff, h2iff, hneg2iff, or_self]

/-! ## The D4 residual discharged: `TwoPartSqNecessity` proved

For `v₂(N) = 2`, write `N = 4m` with `m` odd. Then
`ℚ⟮ζ⟯ = ℚ⟮ζ⁴⟯⟮ζ^m⟯ = ℚ(ζ_m)(i)`, and `ζ^m ∉ ℚ(ζ_m)` by odd-prime
necessity at `p = 2` (`disc (-1) = -4`). A square root `w` of an even
squarefree `d` writes `w = a + b·ζ^m` with `a, b ∈ ℚ(ζ_m)`; comparing
coefficients in `w² = (a²-b²) + 2ab·ζ^m` forces `ab = 0`, and both
`√d ∈ ℚ(ζ_m)` and `√(-d) ∈ ℚ(ζ_m)` contradict necessity at `p = 2`. -/

/-- **D4 proved: the named 2-adic residual is true.** When `v₂(N) = 2`
and `d` is even squarefree, `√d ∉ ℚ(ζ_N)`, by descent along
`ℚ(ζ_{4m}) = ℚ(ζ_m)(i)`. -/
theorem twoPartSqNecessity_proved : TwoPartSqNecessity := by
  intro N ζ hζ hv2 d hd hd0 hdvd
  rintro ⟨w, hwmem, hw⟩
  have hN0 : N ≠ 0 := by
    intro hN
    rw [hN] at hv2
    simp at hv2
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hm0 : ordCompl[2] N ≠ 0 := by
    have h := Nat.ordProj_mul_ordCompl_eq_self N 2
    intro hm
    rw [hm, mul_zero] at h
    exact hN0 h.symm
  have hN4m : N = 4 * ordCompl[2] N := by
    have h := (Nat.ordProj_mul_ordCompl_eq_self N 2).symm
    rw [hv2] at h
    rw [hv2]
    exact h
  have hmndvd : ¬ (2 : ℕ) ∣ ordCompl[2] N :=
    Nat.not_dvd_ordCompl (by norm_num) hN0
  set m := ordCompl[2] N with hmdef
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hηprim : IsPrimitiveRoot (ζ ^ m) 4 :=
    hζ.pow (Nat.pos_of_ne_zero hN0) (hN4m.trans (mul_comm 4 m))
  have hξprim : IsPrimitiveRoot (ζ ^ 4) m :=
    hζ.pow (Nat.pos_of_ne_zero hN0) hN4m
  have hηsq : (ζ ^ m) ^ 2 = -1 := prim_four_sq_eq_neg_one hηprim
  have hηnotmem : (ζ ^ m) ∉ cycloAdj (ζ ^ 4) := by
    intro hmem
    have hw' : (ζ ^ m) ^ 2 = (((-1 : ℤ)) : ℂ) := by
      rw [hηsq]; norm_num
    have hnot := not_dvd_quadDisc_of_mem_cycloAdj hmndvd hξprim
      squarefree_neg_one_int (by norm_num) (by norm_num) hw' hmem
    apply hnot
    rw [quadDisc_neg_one]
    exact ⟨-2, by norm_num⟩
  have hF0le : ∀ w ∈ cycloAdj (ζ ^ 4),
      w ∈ IntermediateField.adjoin (cycloAdj (ζ ^ 4)) {ζ ^ m} := by
    intro w hw
    have h := IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (cycloAdj (ζ ^ 4)) {ζ ^ m}) ⟨w, hw⟩
    simpa using h
  have hζint : IsIntegral ℚ ζ := by
    refine ⟨Polynomial.X ^ N - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hN0, ?_⟩
    simp [hζ.pow_eq_one]
  have hηint : IsIntegral (cycloAdj (ζ ^ 4)) (ζ ^ m) :=
    (hζint.pow m).tower_top
  have hζne : ζ ≠ 0 := by
    intro h0
    have h1 := hζ.pow_eq_one
    rw [h0, zero_pow hN0] at h1
    exact zero_ne_one h1
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, 4 * a + (m : ℤ) * b = 1 := by
    have h2 : Nat.Coprime 2 m :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hmndvd
    have hcop : Nat.Coprime 4 m := by simpa using h2.pow_left 2
    refine ⟨Nat.gcdA 4 m, Nat.gcdB 4 m, ?_⟩
    have h := Nat.gcd_eq_gcd_ab 4 m
    rw [hcop] at h
    simpa using h.symm
  have e1 : (ζ ^ (4 : ℕ)) ^ a = ζ ^ ((4 : ℤ) * a) := by
    rw [← zpow_natCast ζ (4 : ℕ), ← zpow_mul]
    congr 1
  have e2 : (ζ ^ m) ^ b = ζ ^ ((m : ℤ) * b) := by
    rw [← zpow_natCast ζ m, ← zpow_mul]
  have hζexpr : ζ = (ζ ^ 4) ^ a * (ζ ^ m) ^ b := by
    calc ζ = ζ ^ ((4 : ℤ) * a + (m : ℤ) * b) := by
          rw [hab]; simp
      _ = ζ ^ ((4 : ℤ) * a) * ζ ^ ((m : ℤ) * b) := zpow_add₀ hζne _ _
      _ = (ζ ^ 4) ^ a * (ζ ^ m) ^ b := by rw [e1, e2]
  have hζmem : ζ ∈ IntermediateField.adjoin (cycloAdj (ζ ^ 4)) {ζ ^ m} := by
    have hprodmem : (ζ ^ 4) ^ a * (ζ ^ m) ^ b ∈
        IntermediateField.adjoin (cycloAdj (ζ ^ 4)) {ζ ^ m} := by
      apply mul_mem
      · exact zpow_mem (hF0le _ (IntermediateField.subset_adjoin ℚ
          ({ζ ^ 4} : Set ℂ) (Set.mem_singleton _))) a
      · exact zpow_mem (IntermediateField.subset_adjoin _
          ({ζ ^ m} : Set ℂ) (Set.mem_singleton _)) b
    convert hprodmem using 1
  have hwG : w ∈ IntermediateField.adjoin (cycloAdj (ζ ^ 4)) {ζ ^ m} := by
    have key : ∀ x ∈ IntermediateField.adjoin ℚ {ζ},
        x ∈ IntermediateField.adjoin (cycloAdj (ζ ^ 4)) {ζ ^ m} := by
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact hζmem
      | algebraMap r =>
          apply hF0le
          exact IntermediateField.algebraMap_mem _ _
      | add x y _ _ ihx ihy => exact add_mem ihx ihy
      | inv x _ ihx => exact inv_mem ihx
      | mul x y _ _ ihx ihy => exact mul_mem ihx ihy
    exact key w hwmem
  have halg : ∀ x ∈ ({ζ ^ m} : Set ℂ), IsAlgebraic (cycloAdj (ζ ^ 4)) x := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hηint.isAlgebraic
  have hwAlg : w ∈ Algebra.adjoin (cycloAdj (ζ ^ 4)) {ζ ^ m} := by
    have h := (IntermediateField.mem_toSubalgebra _ _).mpr hwG
    rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at h
  have key : ∀ w ∈ Algebra.adjoin (cycloAdj (ζ ^ 4)) {ζ ^ m},
      ∃ a b : ℂ, a ∈ cycloAdj (ζ ^ 4) ∧ b ∈ cycloAdj (ζ ^ 4) ∧
        w = a + b * (ζ ^ m) := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨0, 1, zero_mem _, one_mem _, by simp⟩
    | algebraMap r =>
        refine ⟨(r : ℂ), 0, r.2, zero_mem _, ?_⟩
        simp
    | add x y _ _ ihx ihy =>
        obtain ⟨a, b, ha, hb, rfl⟩ := ihx
        obtain ⟨c, e, hc, he, rfl⟩ := ihy
        exact ⟨a + c, b + e, add_mem ha hc, add_mem hb he, by ring⟩
    | mul x y _ _ ihx ihy =>
        obtain ⟨a, b, ha, hb, rfl⟩ := ihx
        obtain ⟨c, e, hc, he, rfl⟩ := ihy
        refine ⟨a * c - b * e, a * e + b * c,
          sub_mem (mul_mem ha hc) (mul_mem hb he),
          add_mem (mul_mem ha he) (mul_mem hb hc), ?_⟩
        have hexp : (a + b * (ζ ^ m)) * (c + e * (ζ ^ m)) =
            (a * c + b * e * (ζ ^ m) ^ 2) + (a * e + b * c) * (ζ ^ m) := by
          ring
        rw [hexp, hηsq]; ring
  obtain ⟨a, b, ha, hb, hwr⟩ := key w hwAlg
  have huniq : ∀ p q : ℂ, p ∈ cycloAdj (ζ ^ 4) → q ∈ cycloAdj (ζ ^ 4) →
      p + q * (ζ ^ m) = 0 → q = 0 := by
    intro p q hp hq h
    by_contra hq0
    apply hηnotmem
    have hmem : -p / q ∈ cycloAdj (ζ ^ 4) := div_mem (neg_mem hp) hq
    have hηeq : (ζ ^ m) = -p / q := by
      rw [eq_div_iff hq0]
      linear_combination h
    rwa [hηeq]
  have hdmem : (d : ℂ) ∈ cycloAdj (ζ ^ 4) := IntermediateField.intCast_mem _ _
  have h2mem : (2 : ℂ) ∈ cycloAdj (ζ ^ 4) := by
    simpa using IntermediateField.algebraMap_mem (cycloAdj (ζ ^ 4)) (2 : ℚ)
  have hexp : (d : ℂ) = (a ^ 2 - b ^ 2) + (2 * a * b) * (ζ ^ m) := by
    have h1 : w ^ 2 = (a ^ 2 + b ^ 2 * (ζ ^ m) ^ 2) + (2 * a * b) * (ζ ^ m) := by
      rw [hwr]; ring
    rw [hηsq] at h1
    rw [hw] at h1
    linear_combination h1
  have h2ab : 2 * a * b = 0 := by
    apply huniq ((a ^ 2 - b ^ 2) - (d : ℂ)) (2 * a * b)
    · exact sub_mem (sub_mem (pow_mem ha 2) (pow_mem hb 2)) hdmem
    · exact mul_mem (mul_mem h2mem ha) hb
    · linear_combination -hexp
  have hcontra : ∀ {e : ℤ} {v : ℂ}, Squarefree e → e ≠ 0 → e ≠ 1 →
      (2 : ℤ) ∣ e → v ^ 2 = (e : ℂ) → v ∈ cycloAdj (ζ ^ 4) → False := by
    intro e v he he0 he1 he2 hv hvmem
    exact not_dvd_quadDisc_of_mem_cycloAdj hmndvd hξprim he he0 he1 hv
      hvmem (dvd_quadDisc_of_dvd he2)
  have hd1 : d ≠ 1 := by
    obtain ⟨e, he⟩ := hdvd
    omega
  rcases mul_eq_zero.mp h2ab with h2a | hb0
  · rcases mul_eq_zero.mp h2a with h2 | ha0
    · norm_num at h2
    · -- `a = 0`: `b² = -d` in `ℚ(ζ_m)`, contradicting necessity at 2.
      have hb2 : b ^ 2 = (((-d : ℤ)) : ℂ) := by
        have e1 : w ^ 2 = -(b ^ 2) := by
          simp [hwr, ha0, mul_pow, hηsq]
        rw [hw] at e1
        have e2 : (((-d : ℤ)) : ℂ) = -((d : ℤ) : ℂ) := by simp
        rw [e2]
        linear_combination e1
      have hdneg_sq : Squarefree (-d) :=
        squarefree_int_of_natAbs (by
          rw [Int.natAbs_neg]; exact squarefree_natAbs_of_squarefree hd)
      obtain ⟨e, he⟩ := hdvd
      exact hcontra hdneg_sq (neg_ne_zero.mpr hd0) (by omega)
        ⟨-e, by rw [he]; ring⟩ hb2 hb
  · -- `b = 0`: `√d ∈ ℚ(ζ_m)`, contradicting necessity at 2.
    have ha2 : a ^ 2 = (d : ℂ) := by
      rw [← hw, hwr, hb0]; simp
    exact hcontra hd hd0 hd1 hdvd ha2 ha

/-- **(T-sq) for `Fcyc`, unconditional** (the D4 residual discharged by
`twoPartSqNecessity_proved`). -/
theorem exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} {a : ℤ} (ha : a ≠ 0) :
    (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (a : ℚ)) ↔
      (quadDisc (sqfInt a)).natAbs ∣ 2 * Nat.lcm m n :=
  exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd twoPartSqNecessity_proved
    hm hn ha

/-- **Headline (arithmetic form), unconditional.** As
`finrank_KMN_eq_arith`, with `TwoPartSqNecessity` supplied by
`twoPartSqNecessity_proved`. The only remaining unevaluated input in
`d₂` is the `Dep₁` quartic test (in the undecided regime: whether
`√k` or `-√k` is a square in `Fcyc`, `undecided_regime_dep1`). -/
theorem finrank_KMN_eq_arith_uncond {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient *
        ((Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) *
          (Nat.gcd m n / 2 ^ ((Nat.gcd m n).factorization 2))) *
        (if (2 * Nat.lcm m n).factorization 2 = 1 then
          (if (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n then 1 else 2)
         else
          ((if (Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n) then 1 else 2) *
            (if (∃ c : Fcyc m n k,
                  algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
                    c ^ 4 ∨
                  algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
                    c ^ 4 * algebraMap ℚ (Fcyc m n k)
                      ((4 : ℚ) ^ (Nat.lcm m n / m))) then 1
             else if (∃ c : Fcyc m n k,
                  (algebraMap ℚ (Fcyc m n k)
                    ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 = c ^ 4 ∨
                  (algebraMap ℚ (Fcyc m n k)
                    ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
                    c ^ 4 * algebraMap ℚ (Fcyc m n k)
                      ((4 : ℚ) ^ (Nat.lcm m n / m))) then 2
             else 4))) :=
  finrank_KMN_eq_arith twoPartSqNecessity_proved hm hn hm_sq hn_sq hk hr

end ProofGen.Erdos479
