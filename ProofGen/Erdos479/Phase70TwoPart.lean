module

public import ProofGen.Erdos479.Phase69OddProduct

/-!
# Erdős Problem 479: Phase 70 — The 2-Part `d₂` (G7–G8)

Closed-form evaluation of the `2`-step degree
`d₂ = [Fcyc⟮α^e₂, β^e₂⟯ : Fcyc]`, `e₂ = 2l / 2^s`,
`s = (2l).factorization 2 ∈ {1, 2}` (squarefree `m, n`; Phase 69).

## Tests transcribed from Phase 43 §3.4 / Phase 46 audit §4 (G7–G8)

Let `F = Fcyc = ℚ(ζ_{2l})`, `N = 2l`, `a₁ = 4^(l/m)`, `a₂ = k^(l/n)`
(rational radicands; `A = α^e₂`, `B = β^e₂` satisfy `A^(2^s) = a₁`,
`B^(2^s) = a₂` over `F`).

* **(T-sq) Quadratic criterion (Phase 43 §3.4, "named input"):** for
  squarefree `d ≠ 0`, `ℚ(√d) ⊆ ℚ(ζ_N)` iff `|disc ℚ(√d)| ∣ N`
  (`disc = d` if `d ≡ 1 (4)`, else `4d`); hence a rational `a` is a
  square in `F` iff `|disc (sqf a)| ∣ N`.
* **(T-4) Fourth-power criterion (Phase 43 §3.4):** (i) if `a` is not
  a square in `F`, it is not a fourth power in `F`; (ii) if
  `a = c²` with `c ∈ ℚˣ`, then `a ∈ (Fˣ)⁴` iff `c ∈ (Fˣ)²` or
  `-c ∈ (Fˣ)²` (since `x⁴ = c² ⇒ x² = ±c`).
* **(T-table) Table 3.2** (Phase 43 §3.4; five values
  `k ∈ {36, 18, 10, 6, -30}` only): `d₂` depends only on
  `(v₂ m, v₂ n)` and `(3 ∣ l_odd, 5 ∣ l_odd)`; `s₂ = 1` row:
  `d₂ = 1` for `k = 36`, else `2`; `s₂ = 2` rows range over
  `{2, 4, 8}` with the `h₃/h₅` drops recorded there.

## What is proved here, and the precise missing input

(T-sq) necessity at the prime `2` when `v₂(N) = 2` and `d` is even
is the hardest sublemma of G7 (Phase 46 audit §4.6: it needs the
linear-disjointness/character argument for `ℚ(ζ_{4l₀}) =
ℚ(i, ζ_{l₀})`), and (T-4)/Table 3.2 in the literature are verified
only for the five values of `k` above (for general `k` the
dependence relations `a₂ = c⁴·a₁^i` in `F` are quartic-subfield
tests not reducible to (T-sq) alone). Neither is in Mathlib nor in
Phases 61–69, so — per the Phase 70 brief — this file proves the
largest unconditional chunk:

* **(A)** both D1 step degrees, for `s = 1` (values in `{1, 2}`)
  and for `s = 2` (values in `{1, 2}` and `{1, 2, 4}`), as
  explicit `if`-`then`-`else` formulas in power-existence tests
  in `Fcyc` (proved reductions: the `a₁`-test becomes the square
  tests for `±2^(l/m)`, the `s = 1` `a₂`-test becomes the square
  test for `k`);
* **(B)** the pairing at `2`: for `s = 1`, Phase 65's prime
  pairing at `q = 2` (`η = -1`; hypotheses check out verbatim);
  for `s = 2`, a new descent lemma over the quadratic first step
  (`A² ∈ F` since `a₁` is a rational square up to sign), giving
  `d₂` as the product of the two step values with the dependence
  correction stated as fourth-power relations in `F`;
* **(C)** the headline closed form
  `[K_{m,n} : ℚ] = φ(2l) · l_odd · gcd(m,n)_odd · d₂closed`
  with `d₂closed` the explicit `if`-`then`-`else` formula of
  (A)/(B) in the `Fcyc` power tests — no finrank expression.

**Missing statement (not proved here, named explicitly):** the
arithmetic evaluation of the `Fcyc` tests `(∃ x ∈ Fcyc, x² = d)`
resp. `(∃ x ∈ Fcyc, x⁴ = d)` for rational `d` — i.e. (T-sq)
(D4 of Phase 46 §4.6, finite list `d ∈ ±{1,2,3,5,6,10,15,30}` for
the five `k`, with `v₂(N) = 2`, `d` even the hard case) together
with (T-4)(i) applied through (T-sq) and (T-4)(ii). Supplying
that evaluation specializes `d₂closed` here to Phase 43
Table 3.2 for the five values of `k`. No statement is weakened:
every formula below is proved as written, with the tests kept as
the named `∃`-predicates they are.

The Phase 70 census (`research/phase70/computational/`) locates
the regime §3.4 does not decide: `s = 2`, `v₂(n) = 1`,
`sqf(k)` odd `≠ 1`, `|sqf(k)| ∣ l₀` (5.59% of its census; there
`d₂` is a priori only in `{(1, 2)}` resp. `{(2, 4)}` by pattern).
In the language here that regime is exactly where `a₂` *is* a
square in `Fcyc` (so (T-4)(i) does not kill `Dep₁`) but the
quartic relation `Dep₁` is unevaluated. The boundary is proved
below (`not_exists_pow_four_mul_algebraMap_of_not_exists_sq`
and its corollary): outside it `Dep₁` is false and `d₂` is
single-valued modulo the remaining square tests; inside it
this file makes no guess — `d₂closed` keeps `Dep₁` as a named
predicate, and specializing it there is precisely the missing
quartic test.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- **Fourth powers of squares (Phase 43 §3.4 (T-4)(ii), field form).**
`a²` is a fourth power iff `a` or `-a` is a square. -/
theorem exists_pow_four_eq_sq_iff {F : Type*} [Field F] {a : F} :
    (∃ x : F, x ^ 4 = a ^ 2) ↔
      (∃ y : F, y ^ 2 = a) ∨ (∃ y : F, y ^ 2 = -a) := by
  constructor
  · rintro ⟨x, hx⟩
    have h2 : (x ^ 2) ^ 2 = a ^ 2 := by
      have e : (x ^ 2) ^ 2 = x ^ 4 := by rw [← pow_mul]
      rw [e]; exact hx
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp h2) with h | h
    · exact Or.inl ⟨x, h⟩
    · exact Or.inr ⟨x, h⟩
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · refine ⟨y, ?_⟩
      have e : y ^ 4 = (y ^ 2) ^ 2 := by rw [← pow_mul]
      rw [e, hy]
    · refine ⟨y, ?_⟩
      have e : y ^ 4 = (y ^ 2) ^ 2 := by rw [← pow_mul]
      rw [e, hy]; simp

/-- **Order-4 step degree (D1 at `N = 4`).** `[F⟮α⟯ : F]` is `1`, `2`
or `4` according as `a`, `a²` is a fourth power in `F`. -/
theorem finrank_adjoin_radical_pow_four {F E : Type*} [Field F] [Field E]
    [Algebra F E] {α : E} (hαint : IsIntegral F α) {a : F} (ha : a ≠ 0)
    (hα4 : α ^ 4 = algebraMap F E a)
    (η : F) (hη : IsPrimitiveRoot η 4) :
    Module.finrank F (IntermediateField.adjoin F {α}) =
      if ∃ x : F, x ^ 4 = a then 1
      else if ∃ x : F, x ^ 4 = a ^ 2 then 2 else 4 := by
  classical
  rw [finrank_adjoin_radical hαint hα4 (by norm_num) ha η hη]
  set d := sInf {t : ℕ | 0 < t ∧ ∃ x : F, x ^ 4 = a ^ t} with hddef
  have hmem4 : (4 : ℕ) ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ 4 = a ^ t} :=
    ⟨by norm_num, a, rfl⟩
  have hdmem : d ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ 4 = a ^ t} :=
    Nat.sInf_mem ⟨4, hmem4⟩
  obtain ⟨hdpos, b, hb⟩ := hdmem
  have hdvd4 : d ∣ 4 := by
    have h := finrank_adjoin_radical_dvd hαint hα4 (by norm_num) ha η hη
    rwa [finrank_adjoin_radical hαint hα4 (by norm_num) ha η hη] at h
  by_cases h1 : ∃ x : F, x ^ 4 = a
  · rw [ite_eq_left h1]
    obtain ⟨x, hx⟩ := h1
    have h1mem : (1 : ℕ) ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ 4 = a ^ t} :=
      ⟨by norm_num, x, by rw [pow_one]; exact hx⟩
    have hle1 : d ≤ 1 := Nat.sInf_le h1mem
    omega
  · rw [ite_eq_right h1]
    have hd1 : d ≠ 1 := by
      intro hd1
      rw [hd1] at hb
      rw [pow_one] at hb
      exact h1 ⟨b, hb⟩
    by_cases h2 : ∃ x : F, x ^ 4 = a ^ 2
    · rw [ite_eq_left h2]
      obtain ⟨x, hx⟩ := h2
      have h2mem : (2 : ℕ) ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ 4 = a ^ t} :=
        ⟨by norm_num, x, hx⟩
      have hle2 : d ≤ 2 := Nat.sInf_le h2mem
      omega
    · rw [ite_eq_right h2]
      have hd2 : d ≠ 2 := by
        intro hd2
        rw [hd2] at hb
        exact h2 ⟨b, hb⟩
      have hdle : d ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
      have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases hcases with h | h | h | h
      · exact absurd h hd1
      · exact absurd h hd2
      · rw [h] at hdvd4
        norm_num at hdvd4
      · exact h

/-- **Square scaling over `ℚ`.** Multiplying the radicand by a
rational square does not change being a square in any `ℚ`-algebra
field. -/
theorem exists_sq_algebraMap_iff_of_mul_sq {F : Type*} [Field F] [Algebra ℚ F]
    {a b s : ℚ} (hs : s ≠ 0) (h : a = b * s ^ 2) :
    (∃ x : F, x ^ 2 = algebraMap ℚ F a) ↔
      ∃ x : F, x ^ 2 = algebraMap ℚ F b := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x / algebraMap ℚ F s, ?_⟩
    have hsF : algebraMap ℚ F s ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ F)).mpr hs
    rw [div_pow, hx, ← map_pow, ← map_div₀]
    congr 1
    rw [h]
    field_simp
  · rintro ⟨x, hx⟩
    refine ⟨x * algebraMap ℚ F s, ?_⟩
    rw [mul_pow, hx, ← map_pow, ← map_mul, h]

/-- **Odd-exponent reduction.** For odd `e`, `c^e` is a square in
`F` iff `c` is. -/
theorem exists_sq_algebraMap_pow_iff_of_odd {F : Type*} [Field F]
    [Algebra ℚ F] {c : ℚ} (hc : c ≠ 0) {e : ℕ} (he : Odd e) :
    (∃ x : F, x ^ 2 = algebraMap ℚ F (c ^ e)) ↔
      ∃ x : F, x ^ 2 = algebraMap ℚ F c := by
  obtain ⟨t, ht⟩ := he
  have h2t : (c ^ t) ^ 2 = c ^ (2 * t) := by
    rw [← pow_mul, mul_comm t 2]
  have hpow : c ^ e = c * (c ^ t) ^ 2 := by
    rw [ht, pow_add, pow_one, ← h2t]
    exact mul_comm _ _
  exact exists_sq_algebraMap_iff_of_mul_sq (pow_ne_zero t hc) hpow

/-- **Even-exponent reduction.** For even `e`, `c^e` is a rational
square, hence a square in `F`. -/
theorem exists_sq_algebraMap_pow_of_even {F : Type*} [Field F]
    [Algebra ℚ F] {c : ℚ} {e : ℕ} (he : Even e) :
    ∃ x : F, x ^ 2 = algebraMap ℚ F (c ^ e) := by
  obtain ⟨t, ht⟩ := he
  refine ⟨algebraMap ℚ F (c ^ t), ?_⟩
  rw [← map_pow]
  congr 1
  rw [← pow_mul, mul_comm t 2, two_mul, ← ht]

/-- **Step degrees at `s = 1` (prime-`2` pairing).** If `a₁` is a
square in `F` (in the application `a₁ = 4^(l/m)` is a rational
square), the first step has degree `1` and the pair degree is
the second step degree: `1` iff `a₂` is a square in `F`, else
`2`. This is Phase 65's `finrank_adjoin_pair_prime` pattern at
`q = 2` with the first generator already in `F`. -/
theorem finrank_adjoin_pair_sq {F E : Type*} [Field F] [Field E]
    [Algebra F E] {a1 a2 : F} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η 2)
    {α β : E} (_hαint : IsIntegral F α) (hβint : IsIntegral F β)
    (hα2 : α ^ 2 = algebraMap F E a1) (hβ2 : β ^ 2 = algebraMap F E a2)
    (hA1 : ∃ x : F, x ^ 2 = a1) :
    Module.finrank F (IntermediateField.adjoin F {α, β}) =
      if ∃ x : F, x ^ 2 = a2 then 1 else 2 := by
  classical
  obtain ⟨z, hz⟩ := hA1
  obtain ⟨y, hy⟩ := exists_algebraMap_eq_pow_of_exists_pow hα2 ha1
    (by norm_num) η hη (t := 1) ⟨z, by simpa using hz⟩
  have hadj_eq : IntermediateField.adjoin F {α, β} =
      IntermediateField.adjoin F {β} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw | hw
      · rw [hw]
        have hαeq : α =
            ((algebraMap F (IntermediateField.adjoin F {β}) y :
              IntermediateField.adjoin F {β}) : E) := by
          rw [IntermediateField.coe_algebraMap_apply, hy, pow_one]
        rw [hαeq]
        exact (algebraMap F (IntermediateField.adjoin F {β}) y).2
      · rw [hw]
        exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    · exact IntermediateField.adjoin.mono F _ _ (by
        intro w hw
        simp only [Set.mem_singleton_iff] at hw
        rw [hw]
        simp)
  rw [hadj_eq, finrank_adjoin_prime_pow_order Nat.prime_two ha2 η hη
    hβint hβ2]

/-- **Descent for fourth powers over a quadratic radical step.**
If `[F⟮α⟯ : F] = 2` with `α² = algebraMap b`, `α⁴ = algebraMap a₁`,
and `a₂` is a fourth power in `F⟮α⟯`, then `a₂ = c⁴` or
`a₂ = c⁴·a₁` in `F`. This is Phase 64's PowerBasis eigenvalue
argument with `σ(α) = -α` and eigenvalues in `μ₄ ⊆ F`: the action
on `y` forces `σ(y) = ±y`, so `y ∈ F` or `y ∈ F·α`. -/
theorem exists_pow_four_eq_of_mem_adjoin_sq {F E : Type*} [Field F]
    [Field E] [Algebra F E] [CharZero F]
    {a1 a2 b : F} (ha2 : a2 ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η 4)
    {α : E} (hαint : IsIntegral F α) (hα4 : α ^ 4 = algebraMap F E a1)
    (hα2 : α ^ 2 = algebraMap F E b)
    (hdeg : (minpoly F α).natDegree = 2)
    {y : IntermediateField.adjoin F {α}}
    (hy : y ^ 4 = algebraMap F (IntermediateField.adjoin F {α}) a2) :
    ∃ c : F, a2 = c ^ 4 ∨ a2 = c ^ 4 * a1 := by
  classical
  haveI : NeZero (4 : ℕ) := ⟨by norm_num⟩
  let αE : IntermediateField.adjoin F {α} :=
    ⟨α, IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)⟩
  haveI : FiniteDimensional F (IntermediateField.adjoin F {α}) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hαint)
  have hαEint : IsIntegral F αE := IsIntegral.of_finite F αE
  have hηE : IsPrimitiveRoot
      (algebraMap F (IntermediateField.adjoin F {α}) η) 4 :=
    hη.map_of_injective
      (FaithfulSMul.algebraMap_injective F (IntermediateField.adjoin F {α}))
  have hαEpow4 : αE ^ 4 = algebraMap F (IntermediateField.adjoin F {α}) a1 := by
    apply Subtype.ext
    show α ^ 4 = algebraMap F E a1
    exact hα4
  have hαEpow2 : αE ^ 2 = algebraMap F (IntermediateField.adjoin F {α}) b := by
    apply Subtype.ext
    show α ^ 2 = algebraMap F E b
    exact hα2
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (show (4 : ℕ) ≠ 0 by norm_num)] at hy
    exact ha2 ((FaithfulSMul.algebraMap_injective F
      (IntermediateField.adjoin F {α})) (by rw [← hy, map_zero]))
  have hfin : Module.finrank F (IntermediateField.adjoin F {α}) = 2 := by
    rw [IntermediateField.adjoin.finrank hαint, hdeg]
  have hαEdeg : (minpoly F αE).natDegree = 2 := by
    have hadjtop : IntermediateField.adjoin F {αE} = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : (z : E) ∈ Algebra.adjoin F {α} := by
        have h2 : (z : E) ∈ (IntermediateField.adjoin F {α}).toSubalgebra :=
          (IntermediateField.mem_toSubalgebra _ _).mpr z.2
        rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
          (fun w hw => by
            rw [Set.mem_singleton_iff] at hw
            rw [hw]
            exact hαint.isAlgebraic)] at h2
      have key : ∀ w ∈ Algebra.adjoin F {α},
          ∃ v ∈ Algebra.adjoin F {αE}, (v : E) = w := by
        intro w hw
        induction hw using Algebra.adjoin_induction with
        | mem w hw =>
          rw [Set.mem_singleton_iff] at hw
          exact ⟨αE, Algebra.subset_adjoin (Set.mem_singleton _), by
            cases hw
            rfl⟩
        | algebraMap r =>
          exact ⟨algebraMap F (IntermediateField.adjoin F {α}) r,
            Subalgebra.algebraMap_mem _ r, by
            simp⟩
        | add x y _ _ ihx ihy =>
          obtain ⟨vx, hvx, hx⟩ := ihx
          obtain ⟨vy, hvy, hy⟩ := ihy
          exact ⟨vx + vy, add_mem hvx hvy, by simp [hx, hy]⟩
        | mul x y _ _ ihx ihy =>
          obtain ⟨vx, hvx, hx⟩ := ihx
          obtain ⟨vy, hvy, hy⟩ := ihy
          exact ⟨vx * vy, mul_mem hvx hvy, by simp [hx, hy]⟩
      obtain ⟨v, hv, hvz⟩ := key _ hz
      have hvz' : v = z := Subtype.ext hvz
      rw [← hvz']
      rw [← IntermediateField.mem_toSubalgebra]
      show v ∈ (IntermediateField.adjoin F {αE}).toSubalgebra
      rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun w hw => by
        rw [Set.mem_singleton_iff] at hw
        rw [hw]
        exact hαEint.isAlgebraic)]
      exact hv
    have h3 : Module.finrank F (IntermediateField.adjoin F {αE}) =
        (minpoly F αE).natDegree :=
      IntermediateField.adjoin.finrank hαEint
    rw [hadjtop, IntermediateField.finrank_top', hfin] at h3
    exact h3.symm
  have hminEeq : minpoly F αE = X ^ 2 - C b := by
    apply Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff
    · apply minpoly.dvd F αE
      rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, hαEpow2, sub_self]
    · rw [Polynomial.natDegree_X_pow_sub_C, hαEdeg]
    · rw [(minpoly.monic hαEint).leadingCoeff,
        (Polynomial.monic_X_pow_sub_C _
          (show (2 : ℕ) ≠ 0 by norm_num)).leadingCoeff]
  let pb := IntermediateField.adjoin.powerBasis hαint
  have hpbgen : pb.gen = αE := by
    apply Subtype.ext
    show ((IntermediateField.adjoin.powerBasis hαint).gen : E) = α
    simp
  have hdim : pb.dim = 2 := by
    rw [← pb.finrank]
    exact hfin
  have hroot : Polynomial.aeval (-αE) (minpoly F αE) = 0 := by
    rw [hminEeq]
    simp only [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C,
      neg_sq, hαEpow2, sub_self]
  let σ : (IntermediateField.adjoin F {α}) →ₐ[F]
      (IntermediateField.adjoin F {α}) :=
    pb.lift (-pb.gen) (by rw [hpbgen]; exact hroot)
  have hσgen : σ pb.gen = -pb.gen := pb.lift_gen _ _
  have hσy_pow : (σ y / y) ^ 4 = 1 := by
    have hs1 : (σ y) ^ 4 = y ^ 4 := by
      rw [← map_pow, hy, AlgHom.commutes, ← hy]
    rw [div_pow, hs1]
    exact div_self (pow_ne_zero 4 hy0)
  obtain ⟨i, hi4, hi⟩ := hηE.eq_pow_of_pow_eq_one hσy_pow
  have hσy : σ y = algebraMap F (IntermediateField.adjoin F {α}) (η ^ i) * y := by
    rw [map_pow, hi]
    exact (div_mul_cancel₀ (σ y) hy0).symm
  have hsum : σ y = ∑ k : Fin pb.dim,
      (pb.basis.repr y k * (-1 : F) ^ (k : ℕ)) • pb.basis k := by
    conv_lhs => rw [← pb.basis.sum_repr y]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [PowerBasis.basis_eq_pow, AlgHom.map_smul_of_tower, map_pow, hσgen]
    have hnegpow : (-pb.gen) ^ (k : ℕ) =
        (-1 : IntermediateField.adjoin F {α}) ^ (k : ℕ) * pb.gen ^ (k : ℕ) :=
      neg_pow _ _
    rw [hnegpow]
    simp only [Algebra.smul_def, map_pow, map_mul, map_neg, map_one]
    ring
  have hrepr : ∀ j : Fin pb.dim, pb.basis.repr (σ y) j =
      (-1 : F) ^ (j : ℕ) * pb.basis.repr y j := by
    intro j
    rw [hsum]
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, mul_one, mul_comm]
    · intro b _ hb
      rw [ite_eq_right hb, mul_zero]
    · simp
  have hcoeff : ∀ j : Fin pb.dim, (-1 : F) ^ (j : ℕ) * pb.basis.repr y j =
      η ^ i * pb.basis.repr y j := by
    intro j
    have e1 := congrArg (fun z => pb.basis.repr z j) hσy
    rw [hrepr j] at e1
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at e1
    exact e1
  have hall : ∀ j : Fin pb.dim, (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by
    intro j
    have hj2 : (j : ℕ) < 2 := by
      rw [← hdim]
      exact j.2
    omega
  have h20 : (2 : F) ≠ 0 := two_ne_zero
  by_cases hζ1 : η ^ i = 1
  · -- Eigenvalue `1`: only the `gen⁰` coefficient survives.
    have hvan1 : ∀ j : Fin pb.dim, (j : ℕ) = 1 → pb.basis.repr y j = 0 := by
      intro j hj
      have e := hcoeff j
      rw [hj, pow_one, hζ1, one_mul] at e
      rw [neg_one_mul] at e
      have h2 : (2 : F) * pb.basis.repr y j = 0 := by
        have he := congrArg (· + pb.basis.repr y j) e
        simp only [neg_add_cancel, ← two_mul] at he
        exact he.symm
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h h20
      · exact h
    have hy_eq : y = pb.basis.repr y ⟨0, by rw [hdim]; norm_num⟩ •
        pb.gen ^ 0 := by
      conv_lhs => rw [← pb.basis.sum_repr y]
      rw [Finset.sum_eq_single ⟨0, by rw [hdim]; norm_num⟩]
      · rw [PowerBasis.basis_eq_pow]
      · intro j _ hjne
        have hj1 : (j : ℕ) = 1 := by
          rcases hall j with h | h
          · exfalso
            exact hjne (Fin.ext h)
          · exact h
        rw [hvan1 j hj1]
        simp
      · simp
    refine ⟨pb.basis.repr y ⟨0, by rw [hdim]; norm_num⟩, Or.inl ?_⟩
    apply FaithfulSMul.algebraMap_injective F
      (IntermediateField.adjoin F {α})
    calc algebraMap F (IntermediateField.adjoin F {α}) a2 = y ^ 4 := hy.symm
      _ = (pb.basis.repr y ⟨0, by rw [hdim]; norm_num⟩ •
            pb.gen ^ 0) ^ 4 := by
          nth_rewrite 1 [hy_eq]
          rfl
      _ = algebraMap F (IntermediateField.adjoin F {α})
            (pb.basis.repr y ⟨0, by rw [hdim]; norm_num⟩ ^ 4) := by
          have e : pb.basis.repr y ⟨0, by rw [hdim]; norm_num⟩ •
              pb.gen ^ 0 =
              algebraMap F (IntermediateField.adjoin F {α})
                (pb.basis.repr y ⟨0, by rw [hdim]; norm_num⟩) := by
            simp [Algebra.smul_def]
          rw [e, map_pow]
  · -- Eigenvalue `-1`: only the `gen¹` coefficient survives.
    have hvan0 : ∀ j : Fin pb.dim, (j : ℕ) = 0 → pb.basis.repr y j = 0 := by
      intro j hj
      by_contra hne
      have e := hcoeff j
      rw [hj, pow_zero, one_mul] at e
      have hζeq : η ^ i = 1 := by
        apply mul_right_cancel₀ hne
        rw [← e, one_mul]
      exact hζ1 hζeq
    have hr1ne : pb.basis.repr y ⟨1, by rw [hdim]; norm_num⟩ ≠ 0 := by
      intro h0
      apply hy0
      rw [← pb.basis.sum_repr y]
      apply Finset.sum_eq_zero
      intro j _
      rcases hall j with hj | hj
      · rw [hvan0 j hj]
        exact zero_smul _ _
      · have hjj : j = ⟨1, by rw [hdim]; norm_num⟩ := Fin.ext hj
        rw [hjj, h0]
        exact zero_smul _ _
    have hζneg : η ^ i = -1 := by
      have e := hcoeff ⟨1, by rw [hdim]; norm_num⟩
      have e1val : ((⟨1, by rw [hdim]; norm_num⟩ : Fin pb.dim) : ℕ) = 1 := rfl
      rw [e1val, pow_one] at e
      exact mul_right_cancel₀ hr1ne e.symm
    have hy_eq : y = pb.basis.repr y ⟨1, by rw [hdim]; norm_num⟩ •
        pb.gen ^ 1 := by
      conv_lhs => rw [← pb.basis.sum_repr y]
      rw [Finset.sum_eq_single ⟨1, by rw [hdim]; norm_num⟩]
      · rw [PowerBasis.basis_eq_pow]
      · intro j _ hjne
        have hj0 : (j : ℕ) = 0 := by
          rcases hall j with h | h
          · exact h
          · exfalso
            exact hjne (Fin.ext h)
        rw [hvan0 j hj0]
        simp
      · simp
    refine ⟨pb.basis.repr y ⟨1, by rw [hdim]; norm_num⟩, Or.inr ?_⟩
    apply FaithfulSMul.algebraMap_injective F
      (IntermediateField.adjoin F {α})
    calc algebraMap F (IntermediateField.adjoin F {α}) a2 = y ^ 4 := hy.symm
      _ = (pb.basis.repr y ⟨1, by rw [hdim]; norm_num⟩ •
            pb.gen ^ 1) ^ 4 := by
          nth_rewrite 1 [hy_eq]
          rfl
      _ = algebraMap F (IntermediateField.adjoin F {α})
            (pb.basis.repr y ⟨1, by rw [hdim]; norm_num⟩ ^ 4 * a1) := by
          have e : pb.basis.repr y ⟨1, by rw [hdim]; norm_num⟩ •
              pb.gen ^ 1 =
              algebraMap F (IntermediateField.adjoin F {α})
                (pb.basis.repr y ⟨1, by rw [hdim]; norm_num⟩) * αE := by
            rw [hpbgen, pow_one, Algebra.smul_def]
          rw [e, mul_pow, hαEpow4, ← map_pow, ← map_mul]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Step degrees at `s = 2` (fourth-power pairing).** With
`α² ∈ F` (in the application `a₁ = 4^(l/m)` is a rational square
up to sign, so `α² = ±2^(l/m) ∈ F`) and `a₁²` a fourth power in
`F`, the pair degree over `F` is the product of the first-step
degree (`1` iff `a₁` is a fourth power, else `2`) and the
second-step degree over `F⟮α⟯`, which by the descent lemma is
`1` iff `a₂ = c⁴·a₁^i` (`i ∈ {0, 1}`) in `F`, `2` iff
`a₂² = c⁴·a₁^i` in `F`, else `4`. -/
theorem finrank_adjoin_pair_four {F E : Type*} [Field F] [Field E]
    [Algebra F E] [CharZero F]
    {a1 a2 b : F} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η 4)
    {α β : E} (hαint : IsIntegral F α) (hβint : IsIntegral F β)
    (hα4 : α ^ 4 = algebraMap F E a1) (hβ4 : β ^ 4 = algebraMap F E a2)
    (hα2 : α ^ 2 = algebraMap F E b)
    (hA1sq : ∃ x : F, x ^ 4 = a1 ^ 2) :
    Module.finrank F (IntermediateField.adjoin F {α, β}) =
      (if ∃ x : F, x ^ 4 = a1 then 1 else 2) *
        (if (∃ c : F, a2 = c ^ 4 ∨ a2 = c ^ 4 * a1) then 1
         else if (∃ c : F, a2 ^ 2 = c ^ 4 ∨ a2 ^ 2 = c ^ 4 * a1) then 2
         else 4) := by
  classical
  haveI : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hdA : Module.finrank F (IntermediateField.adjoin F {α}) =
      if ∃ x : F, x ^ 4 = a1 then 1 else 2 := by
    rw [finrank_adjoin_radical_pow_four hαint ha1 hα4 η hη]
    by_cases h1 : ∃ x : F, x ^ 4 = a1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left hA1sq]
  by_cases hP1 : ∃ x : F, x ^ 4 = a1
  · -- First generator already in `F`: dependence is trivial.
    obtain ⟨x0, hx0⟩ := hP1
    obtain ⟨y, hy⟩ := exists_algebraMap_eq_pow_of_exists_pow hα4 ha1
      (by norm_num) η hη (t := 1) ⟨x0, by simpa using hx0⟩
    have hadj_eq : IntermediateField.adjoin F {α, β} =
        IntermediateField.adjoin F {β} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with hw | hw
        · rw [hw]
          have hαeq : α =
              ((algebraMap F (IntermediateField.adjoin F {β}) y :
                IntermediateField.adjoin F {β}) : E) := by
            rw [IntermediateField.coe_algebraMap_apply, hy, pow_one]
          rw [hαeq]
          exact (algebraMap F (IntermediateField.adjoin F {β}) y).2
        · rw [hw]
          exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      · exact IntermediateField.adjoin.mono F _ _ (by
          intro w hw
          simp only [Set.mem_singleton_iff] at hw
          rw [hw]
          simp)
    have hDep1 : (∃ c : F, a2 = c ^ 4 ∨ a2 = c ^ 4 * a1) ↔
        ∃ x : F, x ^ 4 = a2 := by
      constructor
      · rintro ⟨c, rfl | rfl⟩
        · exact ⟨c, rfl⟩
        · exact ⟨c * x0, by rw [mul_pow, hx0]⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, Or.inl hx.symm⟩
    have hDep2 : (∃ c : F, a2 ^ 2 = c ^ 4 ∨ a2 ^ 2 = c ^ 4 * a1) ↔
        ∃ x : F, x ^ 4 = a2 ^ 2 := by
      constructor
      · rintro ⟨c, hc | hc⟩
        · exact ⟨c, hc.symm⟩
        · exact ⟨c * x0, by rw [mul_pow, hx0]; exact hc.symm⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, Or.inl hx.symm⟩
    rw [hadj_eq, finrank_adjoin_radical_pow_four hβint ha2 hβ4 η hη]
    by_cases hP2 : ∃ x : F, x ^ 4 = a2
    · rw [ite_eq_left (show ∃ x : F, x ^ 4 = a1 from ⟨x0, hx0⟩), ite_eq_left hP2, ite_eq_left (hDep1.mpr hP2)]
    · rw [ite_eq_right hP2]
      by_cases hP2sq : ∃ x : F, x ^ 4 = a2 ^ 2
      · rw [ite_eq_left hP2sq, ite_eq_left (hDep2.mpr hP2sq),
          ite_eq_left (show ∃ x : F, x ^ 4 = a1 from ⟨x0, hx0⟩), ite_eq_right (fun h => hP2 (hDep1.mp h))]
      · rw [ite_eq_right hP2sq, ite_eq_right (fun h => hP2sq (hDep2.mp h)),
          ite_eq_left (show ∃ x : F, x ^ 4 = a1 from ⟨x0, hx0⟩), ite_eq_right (fun h => hP2 (hDep1.mp h))]
  · -- First step genuinely quadratic: descent applies.
    have hdA2 : Module.finrank F (IntermediateField.adjoin F {α}) = 2 := by
      rw [hdA, ite_eq_right hP1]
    have hdeg2 : (minpoly F α).natDegree = 2 := by
      rw [← IntermediateField.adjoin.finrank hαint]
      exact hdA2
    let αE : IntermediateField.adjoin F {α} :=
      ⟨α, IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)⟩
    have hαE4 : αE ^ 4 = algebraMap F (IntermediateField.adjoin F {α}) a1 := by
      apply Subtype.ext
      show α ^ 4 = algebraMap F E a1
      exact hα4
    have hStep1 : (∃ z : IntermediateField.adjoin F {α},
          z ^ 4 = algebraMap F (IntermediateField.adjoin F {α}) a2) ↔
        (∃ c : F, a2 = c ^ 4 ∨ a2 = c ^ 4 * a1) := by
      constructor
      · rintro ⟨z, hz⟩
        exact exists_pow_four_eq_of_mem_adjoin_sq ha2 η hη hαint hα4 hα2
          hdeg2 hz
      · rintro ⟨c, hc | hc⟩
        · refine ⟨algebraMap F (IntermediateField.adjoin F {α}) c, ?_⟩
          rw [← map_pow, hc]
        · refine ⟨algebraMap F (IntermediateField.adjoin F {α}) c * αE, ?_⟩
          rw [mul_pow, hαE4, ← map_pow, ← map_mul, ← hc]
    have hStep2 : (∃ z : IntermediateField.adjoin F {α},
          z ^ 4 = (algebraMap F (IntermediateField.adjoin F {α}) a2) ^ 2) ↔
        (∃ c : F, a2 ^ 2 = c ^ 4 ∨ a2 ^ 2 = c ^ 4 * a1) := by
      constructor
      · rintro ⟨z, hz⟩
        rw [← map_pow] at hz
        exact exists_pow_four_eq_of_mem_adjoin_sq (pow_ne_zero 2 ha2) η hη
          hαint hα4 hα2 hdeg2 hz
      · rintro ⟨c, hc | hc⟩
        · refine ⟨algebraMap F (IntermediateField.adjoin F {α}) c, ?_⟩
          rw [← map_pow, ← map_pow, hc]
        · refine ⟨algebraMap F (IntermediateField.adjoin F {α}) c * αE, ?_⟩
          rw [mul_pow, hαE4, ← map_pow, ← map_mul, ← map_pow, ← hc]
    -- Second step over `F⟮α⟯`, inlined (Phase 65/68 pattern).
    have hle : IntermediateField.adjoin F {α} ≤
        IntermediateField.adjoin F {α, β} :=
      IntermediateField.adjoin.mono F _ _ (by
        intro w hw
        simp only [Set.mem_singleton_iff] at hw
        rw [hw]
        simp)
    letI : Algebra (IntermediateField.adjoin F {α})
        (IntermediateField.adjoin F {α, β}) :=
      (IntermediateField.inclusion hle).toRingHom.toAlgebra
    haveI : IsScalarTower F (IntermediateField.adjoin F {α})
        (IntermediateField.adjoin F {α, β}) :=
      IsScalarTower.of_algebraMap_eq' (by
        ext y
        show algebraMap F E y =
          algebraMap (IntermediateField.adjoin F {α}) E
            (algebraMap F (IntermediateField.adjoin F {α}) y)
        exact IsScalarTower.algebraMap_apply F
          (IntermediateField.adjoin F {α}) E y)
    let β' : IntermediateField.adjoin F {α, β} :=
      ⟨β, IntermediateField.subset_adjoin F _ (by simp)⟩
    have hβ'pow : β' ^ 4 =
        algebraMap (IntermediateField.adjoin F {α})
          (IntermediateField.adjoin F {α, β})
          (algebraMap F (IntermediateField.adjoin F {α}) a2) := by
      apply Subtype.ext
      show β ^ 4 = algebraMap F E a2
      exact hβ4
    have hβ'int : IsIntegral (IntermediateField.adjoin F {α}) β' := by
      refine ⟨X ^ 4 - C (algebraMap F (IntermediateField.adjoin F {α}) a2),
        Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hβ'pow, sub_self]
    have hadjtop : IntermediateField.adjoin (IntermediateField.adjoin F {α})
        {β'} = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : (z : E) ∈ Algebra.adjoin F {α, β} := by
        have h2 : (z : E) ∈ (IntermediateField.adjoin F {α, β}).toSubalgebra :=
          (IntermediateField.mem_toSubalgebra _ _).mpr z.2
        rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
          (fun w hw => by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with hw | hw
            · rw [hw]
              exact hαint.isAlgebraic
            · rw [hw]
              exact hβint.isAlgebraic)] at h2
      have key : ∀ w ∈ Algebra.adjoin F {α, β},
          ∃ v ∈ Algebra.adjoin (IntermediateField.adjoin F {α}) {β'},
            (v : E) = w := by
        intro w hw
        induction hw using Algebra.adjoin_induction with
        | mem w hw =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            exact ⟨algebraMap (IntermediateField.adjoin F {α})
                (IntermediateField.adjoin F {α, β})
                ⟨α, IntermediateField.subset_adjoin F _
                  (Set.mem_singleton α)⟩,
              Subalgebra.algebraMap_mem _ _, by
              show (α : E) = α
              rfl⟩
          · rw [hw]
            exact ⟨β', Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩
        | algebraMap r =>
          exact ⟨algebraMap (IntermediateField.adjoin F {α})
              (IntermediateField.adjoin F {α, β})
              (algebraMap F (IntermediateField.adjoin F {α}) r),
            Subalgebra.algebraMap_mem _ _, by
            show algebraMap (IntermediateField.adjoin F {α}) E
                (algebraMap F (IntermediateField.adjoin F {α}) r) =
              algebraMap F E r
            exact (IsScalarTower.algebraMap_apply F
              (IntermediateField.adjoin F {α}) E r).symm⟩
        | add x y _ _ ihx ihy =>
          obtain ⟨vx, hvx, hx⟩ := ihx
          obtain ⟨vy, hvy, hy⟩ := ihy
          exact ⟨vx + vy, add_mem hvx hvy, by simp [hx, hy]⟩
        | mul x y _ _ ihx ihy =>
          obtain ⟨vx, hvx, hx⟩ := ihx
          obtain ⟨vy, hvy, hy⟩ := ihy
          exact ⟨vx * vy, mul_mem hvx hvy, by simp [hx, hy]⟩
      obtain ⟨v, hv, hvz⟩ := key _ hz
      have hvz' : v = z := Subtype.ext hvz
      rw [← hvz']
      rw [← IntermediateField.mem_toSubalgebra]
      show v ∈ (IntermediateField.adjoin
        (IntermediateField.adjoin F {α}) {β'}).toSubalgebra
      rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun w hw => by
        rw [Set.mem_singleton_iff] at hw
        rw [hw]
        exact hβ'int.isAlgebraic)]
      exact hv
    have hstep2 : Module.finrank (IntermediateField.adjoin F {α})
        (IntermediateField.adjoin F {α, β}) =
        if ∃ z : IntermediateField.adjoin F {α},
            z ^ 4 = algebraMap F (IntermediateField.adjoin F {α}) a2 then 1
        else if ∃ z : IntermediateField.adjoin F {α},
            z ^ 4 = (algebraMap F (IntermediateField.adjoin F {α}) a2) ^ 2
          then 2 else 4 := by
      have hord := finrank_adjoin_radical_pow_four
        (F := IntermediateField.adjoin F {α})
        (E := IntermediateField.adjoin F {α, β}) hβ'int
        (a := algebraMap F (IntermediateField.adjoin F {α}) a2)
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F _)).mpr ha2)
        hβ'pow
        (algebraMap F (IntermediateField.adjoin F {α}) η)
        (hη.map_of_injective (FaithfulSMul.algebraMap_injective F _))
      rwa [hadjtop, IntermediateField.finrank_top'] at hord
    have htower : Module.finrank F (IntermediateField.adjoin F {α, β}) =
        Module.finrank F (IntermediateField.adjoin F {α}) *
          Module.finrank (IntermediateField.adjoin F {α})
            (IntermediateField.adjoin F {α, β}) :=
      (Module.finrank_mul_finrank F _ _).symm
    rw [htower, hdA2, hstep2]
    by_cases hD1 : ∃ c : F, a2 = c ^ 4 ∨ a2 = c ^ 4 * a1
    · rw [ite_eq_left (hStep1.mpr hD1), ite_eq_left hD1, ite_eq_right hP1]
    · by_cases hD2 : ∃ c : F, a2 ^ 2 = c ^ 4 ∨ a2 ^ 2 = c ^ 4 * a1
      · rw [ite_eq_right (fun h => hD1 (hStep1.mp h)),
          ite_eq_left (hStep2.mpr hD2), ite_eq_right hD1, ite_eq_left hD2,
          ite_eq_right hP1]
      · rw [ite_eq_right (fun h => hD1 (hStep1.mp h)),
          ite_eq_right (fun h => hD2 (hStep2.mp h)), ite_eq_right hD1,
          ite_eq_right hD2, ite_eq_right hP1]

/-- **(T-4)(i) for the dependence relation.** If `a` is not a
square in `F`, no fourth-power relation `a = c⁴` or
`a = c⁴·a₁` can hold in `F` when `a₁` is a rational square:
a fourth power is a square, and `a/a₁` is a square iff `a` is
(scaling by the rational square `a₁`). This is the exact
boundary of the undecided regime in §3.4: the first dependence
test `Dep₁` can only hold when `a₂` is already a square in
`F` (for odd `l/n`, iff `k` is). -/
theorem not_exists_pow_four_mul_algebraMap_of_not_exists_sq
    {F : Type*} [Field F] [Algebra ℚ F] {a a1 : ℚ}
    (ha1 : ∃ s : ℚ, s ≠ 0 ∧ a1 = s ^ 2)
    (h : ¬ ∃ x : F, x ^ 2 = algebraMap ℚ F a) :
    ¬ ∃ c : F, algebraMap ℚ F a = c ^ 4 ∨
      algebraMap ℚ F a = c ^ 4 * algebraMap ℚ F a1 := by
  obtain ⟨s, hs0, hs1⟩ := ha1
  have ha10 : a1 ≠ 0 := by
    rw [hs1]
    exact pow_ne_zero 2 hs0
  have ha1F : algebraMap ℚ F a1 ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ F)).mpr ha10
  rintro ⟨c, hc | hc⟩
  · apply h
    refine ⟨c ^ 2, ?_⟩
    have e : (c ^ 2) ^ 2 = c ^ 4 := by rw [← pow_mul]
    rw [e]
    exact hc.symm
  · apply h
    have hscale : (∃ x : F, x ^ 2 = algebraMap ℚ F (a / a1)) ↔
        ∃ x : F, x ^ 2 = algebraMap ℚ F a :=
      exists_sq_algebraMap_iff_of_mul_sq (inv_ne_zero hs0) (by
        rw [hs1]
        field_simp)
    apply hscale.mp
    refine ⟨c ^ 2, ?_⟩
    have e : (c ^ 2) ^ 2 = c ^ 4 := by rw [← pow_mul]
    rw [e, map_div₀, eq_div_iff ha1F]
    exact hc.symm

/-- **First-factor reduction at `s = 2`.** `4^e` is a fourth
power in `F` iff `e` is even (then `4^e` is a rational fourth-power
root squared) or `2` or `-2` is a square in `F`: by (T-4)(ii)
applied to `c = 2^e`, plus rational-square scaling. -/
theorem exists_pow_four_algebraMap_four_pow_iff {F : Type*} [Field F]
    [Algebra ℚ F] {e : ℕ} :
    (∃ x : F, x ^ 4 = algebraMap ℚ F ((4 : ℚ) ^ e)) ↔
      (Even e ∨ (∃ x : F, x ^ 2 = algebraMap ℚ F (2 : ℚ)) ∨
        ∃ x : F, x ^ 2 = algebraMap ℚ F (-2 : ℚ)) := by
  have h4eq : ((2 : ℚ) ^ e) ^ 2 = (4 : ℚ) ^ e := by
    rw [← pow_mul, mul_comm e 2, pow_mul]
    norm_num
  have stepA : (∃ x : F, x ^ 4 = algebraMap ℚ F ((4 : ℚ) ^ e)) ↔
      (∃ y : F, y ^ 2 = algebraMap ℚ F ((2 : ℚ) ^ e)) ∨
        ∃ y : F, y ^ 2 = algebraMap ℚ F (-((2 : ℚ) ^ e)) := by
    have h := exists_pow_four_eq_sq_iff (F := F)
      (a := algebraMap ℚ F ((2 : ℚ) ^ e))
    rw [← map_pow, h4eq, ← map_neg] at h
    exact h
  by_cases hev : Even e
  · constructor
    · intro _
      exact Or.inl hev
    · intro _
      exact stepA.mpr (Or.inl (exists_sq_algebraMap_pow_of_even hev))
  · have heodd : Odd e := Nat.not_even_iff_odd.mp hev
    have hodd2 : (∃ y : F, y ^ 2 = algebraMap ℚ F ((2 : ℚ) ^ e)) ↔
        ∃ y : F, y ^ 2 = algebraMap ℚ F (2 : ℚ) :=
      exists_sq_algebraMap_pow_iff_of_odd (by norm_num) heodd
    have hoddneg : (∃ y : F, y ^ 2 = algebraMap ℚ F (-((2 : ℚ) ^ e))) ↔
        ∃ y : F, y ^ 2 = algebraMap ℚ F (-2 : ℚ) := by
      rw [← heodd.neg_pow]
      exact exists_sq_algebraMap_pow_iff_of_odd (by norm_num) heodd
    constructor
    · intro h
      rcases stepA.mp h with h1 | h2
      · exact Or.inr (Or.inl (hodd2.mp h1))
      · exact Or.inr (Or.inr (hoddneg.mp h2))
    · intro h
      rcases h with hev' | h2 | h3
      · exact absurd hev' hev
      · exact stepA.mpr (Or.inl (hodd2.mpr h2))
      · exact stepA.mpr (Or.inr (hoddneg.mpr h3))

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Concrete `s = 1` step evaluation.** For
`(2l).factorization 2 = 1`, the `2`-step degree is `1` iff `k`
is a square in `Fcyc` (the `a₁`-step is trivial since
`4^(l/m)` is a rational square, and `k^(l/n)` with `l/n` odd
is a square in `Fcyc` iff `k` is). -/
theorem finrank_two_step_eq_of_factorization_two_eq_one {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hs : (2 * Nat.lcm m n).factorization 2 = 1) :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2)),
           betaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2))}) =
      if ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (k : ℚ)
      then 1 else 2 := by
  classical
  set l := Nat.lcm m n with hldef
  set s := (2 * l).factorization 2 with hsdef
  set e2 := 2 * l / 2 ^ s with he2def
  set A : KMN m n k := alphaK m n k ^ e2 with hAdef
  set B : KMN m n k := betaK m n k ^ e2 with hBdef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have h2pow_dvd : 2 ^ s ∣ 2 * l := Nat.ordProj_dvd (2 * l) 2
  have he2mul : e2 * 2 ^ s = 2 * l := Nat.div_mul_cancel h2pow_dvd
  have h2s_eq : (2 : ℕ) ^ s = 2 := by rw [hs]; norm_num
  have h4neQ : ((4 : ℚ) ^ (l / m)) ≠ 0 := by positivity
  have hkneQ : ((k : ℚ) ^ (l / n)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hk)
  have h4neF : algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4neQ
  have hkneF : algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hkneQ
  have hAint : IsIntegral (Fcyc m n k) A := by
    have h1 : IsIntegral ℚ A := ((isIntegral_alphaK_int hm k).pow e2).tower_top
    exact h1.tower_top
  have hBint : IsIntegral (Fcyc m n k) B := by
    have h1 : IsIntegral ℚ B := ((isIntegral_betaK_int hn hk).pow e2).tower_top
    exact h1.tower_top
  have hαpow2l : alphaK m n k ^ (2 * l) = (4 : KMN m n k) ^ (l / m) := by
    have hml : m ∣ l := by
      rw [hldef]
      exact Nat.dvd_lcm_left m n
    obtain ⟨u, hu⟩ := hml
    have hmul : 2 * l = (2 * m) * u := by rw [hu]; ring
    rw [hmul, pow_mul, alphaK_pow hm k,
      show u = l / m from by
        rw [hu]
        exact (Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hm)).symm]
  have hβpow2l : betaK m n k ^ (2 * l) = ((k : ℤ) : KMN m n k) ^ (l / n) := by
    have hnl : n ∣ l := by
      rw [hldef]
      exact Nat.dvd_lcm_right m n
    obtain ⟨u, hu⟩ := hnl
    have hmul : 2 * l = (2 * n) * u := by rw [hu]; ring
    rw [hmul, pow_mul, betaK_pow hn hk,
      show u = l / n from by
        rw [hu]
        exact (Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hn)).symm]
  have hApow : A ^ (2 ^ s) =
      algebraMap (Fcyc m n k) (KMN m n k)
        (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) := by
    calc A ^ (2 ^ s) = alphaK m n k ^ (2 * l) := by
          rw [hAdef, ← pow_mul, he2mul]
      _ = (4 : KMN m n k) ^ (l / m) := hαpow2l
      _ = algebraMap (Fcyc m n k) (KMN m n k)
            (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) := by
          simp only [map_pow, map_ofNat]
  have hBpow : B ^ (2 ^ s) =
      algebraMap (Fcyc m n k) (KMN m n k)
        (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) := by
    calc B ^ (2 ^ s) = betaK m n k ^ (2 * l) := by
          rw [hBdef, ← pow_mul, he2mul]
      _ = ((k : ℤ) : KMN m n k) ^ (l / n) := hβpow2l
      _ = algebraMap (Fcyc m n k) (KMN m n k)
            (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) := by
          simp only [map_pow, map_intCast]
  rw [h2s_eq] at hApow hBpow
  set ζF : Fcyc m n k :=
    ⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    with hζFdef
  have hζprim : IsPrimitiveRoot ζF (2 * l) := by
    constructor
    · apply Subtype.ext
      show (zetaK m n k) ^ (2 * l) = 1
      exact (zetaK_prim hm hn k).pow_eq_one
    · intro t ht
      apply (zetaK_prim hm hn k).dvd_of_pow_eq_one
      have h2 := congrArg Subtype.val ht
      simpa using h2
  have hη : IsPrimitiveRoot (ζF ^ e2) (2 ^ s) :=
    hζprim.pow (by positivity) he2mul.symm
  rw [h2s_eq] at hη
  have hA1sq : ∃ x : Fcyc m n k, x ^ 2 =
      algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m)) := by
    refine ⟨algebraMap ℚ (Fcyc m n k) ((2 : ℚ) ^ (l / m)), ?_⟩
    rw [← map_pow]
    congr 1
    rw [← pow_mul, mul_comm (l / m) 2, pow_mul]
    norm_num
  have hpair := finrank_adjoin_pair_sq h4neF hkneF (ζF ^ e2) hη
    hAint hBint hApow hBpow hA1sq
  -- `l/n` is odd when `s = 1`
  have hl2 : l.factorization 2 = 0 := by
    have h2 : (2 * l).factorization 2 = 1 + l.factorization 2 := by
      rw [Nat.factorization_mul (by norm_num) hl_ne]
      simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
    rw [← hsdef, hs] at h2
    omega
  have hnot2l : ¬ (2 : ℕ) ∣ l := by
    intro hdvd
    have hpos := Nat.prime_two.factorization_pos_of_dvd hl_ne hdvd
    rw [hl2] at hpos
    exact lt_irrefl 0 hpos
  have hoddln : Odd (l / n) := by
    have hmul : n * (l / n) = l :=
      Nat.mul_div_cancel' (by rw [hldef]; exact Nat.dvd_lcm_right m n)
    rcases Nat.even_or_odd (l / n) with hev | hodd
    · exfalso
      apply hnot2l
      rw [← hmul]
      exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hev) n
    · exact hodd
  have hred : (∃ x : Fcyc m n k, x ^ 2 =
        algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) ↔
      ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (k : ℚ) :=
    exists_sq_algebraMap_pow_iff_of_odd (by exact_mod_cast hk) hoddln
  rw [hpair, hred]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Concrete `s = 2` step evaluation.** For
`(2l).factorization 2 = 2`, the `2`-step degree is the product
of the first-step degree (`1` iff `l/m` is even or `±2` is a
square in `Fcyc`, else `2`) and the second-step degree over
`Fcyc⟮α^e₂⟯`, which is `1` iff the dependence relation
`Dep₁ : a₂ = c⁴·a₁^i` (`i ∈ {0, 1}`) holds in `Fcyc`, `2` iff
`Dep₂ : a₂² = c⁴·a₁^i` holds, else `4` (Phase 43 §3.4 pattern
`{1, 2, 4}`; the product can be `8`). `A² ∈ Fcyc` holds since
`a₁` is a rational square up to sign. -/
theorem finrank_two_step_eq_of_factorization_two_eq_two {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hs : (2 * Nat.lcm m n).factorization 2 = 2) :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2)),
           betaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2))}) =
      (if (Even (Nat.lcm m n / m) ∨
            (∃ x : Fcyc m n k, x ^ 2 =
              algebraMap ℚ (Fcyc m n k) (2 : ℚ)) ∨
            ∃ x : Fcyc m n k, x ^ 2 =
              algebraMap ℚ (Fcyc m n k) (-2 : ℚ)) then 1 else 2) *
        (if (∃ c : Fcyc m n k,
              algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
              algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
                c ^ 4 * algebraMap ℚ (Fcyc m n k)
                  ((4 : ℚ) ^ (Nat.lcm m n / m))) then 1
         else if (∃ c : Fcyc m n k,
              (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
                c ^ 4 ∨
              (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
                c ^ 4 * algebraMap ℚ (Fcyc m n k)
                  ((4 : ℚ) ^ (Nat.lcm m n / m))) then 2
         else 4) := by
  classical
  set l := Nat.lcm m n with hldef
  set s := (2 * l).factorization 2 with hsdef
  set e2 := 2 * l / 2 ^ s with he2def
  set A : KMN m n k := alphaK m n k ^ e2 with hAdef
  set B : KMN m n k := betaK m n k ^ e2 with hBdef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have h2pow_dvd : 2 ^ s ∣ 2 * l := Nat.ordProj_dvd (2 * l) 2
  have he2mul : e2 * 2 ^ s = 2 * l := Nat.div_mul_cancel h2pow_dvd
  have h4s_eq : (2 : ℕ) ^ s = 4 := by rw [hs]; norm_num
  have h4neQ : ((4 : ℚ) ^ (l / m)) ≠ 0 := by positivity
  have hkneQ : ((k : ℚ) ^ (l / n)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hk)
  have h4neF : algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4neQ
  have hkneF : algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hkneQ
  have hAint : IsIntegral (Fcyc m n k) A := by
    have h1 : IsIntegral ℚ A := ((isIntegral_alphaK_int hm k).pow e2).tower_top
    exact h1.tower_top
  have hBint : IsIntegral (Fcyc m n k) B := by
    have h1 : IsIntegral ℚ B := ((isIntegral_betaK_int hn hk).pow e2).tower_top
    exact h1.tower_top
  have hαpow2l : alphaK m n k ^ (2 * l) = (4 : KMN m n k) ^ (l / m) := by
    have hml : m ∣ l := by
      rw [hldef]
      exact Nat.dvd_lcm_left m n
    obtain ⟨u, hu⟩ := hml
    have hmul : 2 * l = (2 * m) * u := by rw [hu]; ring
    rw [hmul, pow_mul, alphaK_pow hm k,
      show u = l / m from by
        rw [hu]
        exact (Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hm)).symm]
  have hβpow2l : betaK m n k ^ (2 * l) = ((k : ℤ) : KMN m n k) ^ (l / n) := by
    have hnl : n ∣ l := by
      rw [hldef]
      exact Nat.dvd_lcm_right m n
    obtain ⟨u, hu⟩ := hnl
    have hmul : 2 * l = (2 * n) * u := by rw [hu]; ring
    rw [hmul, pow_mul, betaK_pow hn hk,
      show u = l / n from by
        rw [hu]
        exact (Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hn)).symm]
  have hApow : A ^ (2 ^ s) =
      algebraMap (Fcyc m n k) (KMN m n k)
        (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) := by
    calc A ^ (2 ^ s) = alphaK m n k ^ (2 * l) := by
          rw [hAdef, ← pow_mul, he2mul]
      _ = (4 : KMN m n k) ^ (l / m) := hαpow2l
      _ = algebraMap (Fcyc m n k) (KMN m n k)
            (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) := by
          simp only [map_pow, map_ofNat]
  have hBpow : B ^ (2 ^ s) =
      algebraMap (Fcyc m n k) (KMN m n k)
        (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) := by
    calc B ^ (2 ^ s) = betaK m n k ^ (2 * l) := by
          rw [hBdef, ← pow_mul, he2mul]
      _ = ((k : ℤ) : KMN m n k) ^ (l / n) := hβpow2l
      _ = algebraMap (Fcyc m n k) (KMN m n k)
            (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) := by
          simp only [map_pow, map_intCast]
  rw [h4s_eq] at hApow hBpow
  set ζF : Fcyc m n k :=
    ⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    with hζFdef
  have hζprim : IsPrimitiveRoot ζF (2 * l) := by
    constructor
    · apply Subtype.ext
      show (zetaK m n k) ^ (2 * l) = 1
      exact (zetaK_prim hm hn k).pow_eq_one
    · intro t ht
      apply (zetaK_prim hm hn k).dvd_of_pow_eq_one
      have h2 := congrArg Subtype.val ht
      simpa using h2
  have hη : IsPrimitiveRoot (ζF ^ e2) (2 ^ s) :=
    hζprim.pow (by positivity) he2mul.symm
  rw [h4s_eq] at hη
  have h4eq : ((2 : ℚ) ^ (l / m)) ^ 2 = (4 : ℚ) ^ (l / m) := by
    rw [← pow_mul, mul_comm (l / m) 2, pow_mul]
    norm_num
  have hA1sq : ∃ x : Fcyc m n k, x ^ 4 =
      (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ^ 2 := by
    refine ⟨algebraMap ℚ (Fcyc m n k) ((2 : ℚ) ^ (l / m)), ?_⟩
    rw [← map_pow, ← map_pow]
    congr 1
    calc ((2 : ℚ) ^ (l / m)) ^ 4 = (((2 : ℚ) ^ (l / m)) ^ 2) ^ 2 :=
          pow_mul _ 2 2
      _ = ((4 : ℚ) ^ (l / m)) ^ 2 := by rw [h4eq]
  -- `A² ∈ Fcyc`: `A²` is `±2^(l/m)` since `a₁` is a rational square.
  have hAsq : ((alphaK m n k ^ e2) ^ 2) ^ 2 =
      (algebraMap ℚ (KMN m n k) ((2 : ℚ) ^ (l / m))) ^ 2 := by
    calc ((alphaK m n k ^ e2) ^ 2) ^ 2 = (alphaK m n k ^ e2) ^ 4 := by
          rw [← pow_mul]
      _ = algebraMap (Fcyc m n k) (KMN m n k)
            (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) := hApow
      _ = algebraMap ℚ (KMN m n k) ((4 : ℚ) ^ (l / m)) :=
          IsScalarTower.algebraMap_apply ℚ (Fcyc m n k) (KMN m n k) _
      _ = (algebraMap ℚ (KMN m n k) ((2 : ℚ) ^ (l / m))) ^ 2 := by
          rw [← map_pow, h4eq]
  obtain ⟨b, hb⟩ : ∃ b : Fcyc m n k,
      (alphaK m n k ^ e2) ^ 2 = algebraMap (Fcyc m n k) (KMN m n k) b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hAsq with h | h
    · exact ⟨algebraMap ℚ (Fcyc m n k) ((2 : ℚ) ^ (l / m)), by
        rw [← IsScalarTower.algebraMap_apply ℚ (Fcyc m n k) (KMN m n k)];
        exact h⟩
    · exact ⟨-algebraMap ℚ (Fcyc m n k) ((2 : ℚ) ^ (l / m)), by
        rw [map_neg, ← IsScalarTower.algebraMap_apply ℚ (Fcyc m n k)
          (KMN m n k)]; exact h⟩
  have hpair := finrank_adjoin_pair_four h4neF hkneF (ζF ^ e2) hη
    hAint hBint hApow hBpow hb hA1sq
  have hfirst : (∃ x : Fcyc m n k, x ^ 4 =
        algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ↔
      (Even (l / m) ∨
        (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (2 : ℚ)) ∨
        ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (-2 : ℚ)) :=
    exists_pow_four_algebraMap_four_pow_iff
  rw [hpair, hfirst]
  congr 1
  by_cases hcond : Even (l / m) ∨
      (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (2 : ℚ)) ∨
      ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (-2 : ℚ) <;>
    simp [hcond]

/-- **Decided-regime corollary (`Dep₁` eliminated).** If `a₂` is
not a square in `Fcyc`, the first dependence test fails by
(T-4)(i), so the `s = 2` degree is single-valued modulo the
remaining tests. The complementary regime — `a₂` a square in
`Fcyc` but `Dep₁` unevaluated — is exactly the undecided
regime of the Phase 70 census (§3.4 tests (i)/(ii) do not
decide it); no value is asserted there. -/
theorem finrank_two_step_eq_two_of_not_exists_sq {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hs : (2 * Nat.lcm m n).factorization 2 = 2)
    (hnot : ¬ ∃ x : Fcyc m n k, x ^ 2 =
      algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2)),
           betaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2))}) =
      (if (Even (Nat.lcm m n / m) ∨
            (∃ x : Fcyc m n k, x ^ 2 =
              algebraMap ℚ (Fcyc m n k) (2 : ℚ)) ∨
            ∃ x : Fcyc m n k, x ^ 2 =
              algebraMap ℚ (Fcyc m n k) (-2 : ℚ)) then 1 else 2) *
        (if (∃ c : Fcyc m n k,
              (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
                c ^ 4 ∨
              (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
                c ^ 4 * algebraMap ℚ (Fcyc m n k)
                  ((4 : ℚ) ^ (Nat.lcm m n / m))) then 2
         else 4) := by
  have hdep1 : ¬ ∃ c : Fcyc m n k,
      algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
      algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
        c ^ 4 * algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m)) :=
    not_exists_pow_four_mul_algebraMap_of_not_exists_sq (F := Fcyc m n k)
      ⟨(2 : ℚ) ^ (Nat.lcm m n / m), pow_ne_zero _ (by norm_num), by
        rw [← pow_mul, mul_comm (Nat.lcm m n / m) 2, pow_mul]; norm_num⟩
      hnot
  rw [finrank_two_step_eq_of_factorization_two_eq_two hm hn hk hs,
    ite_eq_right hdep1]

/-- **The `s` cases (squarefree arithmetic).** For squarefree
`m, n ≠ 0`, `(2l).factorization 2 = 1` iff `m, n` are both odd,
and `= 2` iff at least one is even. -/
theorem factorization_two_mul_lcm_cases {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) :
    ((2 * Nat.lcm m n).factorization 2 = 1 ∧ ¬ (2 : ℕ) ∣ m ∧ ¬ (2 : ℕ) ∣ n) ∨
      ((2 * Nat.lcm m n).factorization 2 = 2 ∧
        ((2 : ℕ) ∣ m ∨ (2 : ℕ) ∣ n)) := by
  classical
  set l := Nat.lcm m n with hldef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hfact2l : (2 * l).factorization 2 = 1 + l.factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) hl_ne]
    simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
  have hlmax : l.factorization 2 =
      max (m.factorization 2) (n.factorization 2) := by
    rw [hldef, Nat.factorization_lcm hm hn]
    simp [Finsupp.sup_apply]
  have hmle : m.factorization 2 ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one hm).mp hm_sq 2
  have hnle : n.factorization 2 ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one hn).mp hn_sq 2
  have hdvd_iff : ∀ {a : ℕ}, a ≠ 0 → ((2 : ℕ) ∣ a ↔ 0 < a.factorization 2) := by
    intro a ha
    constructor
    · intro hdvd
      exact Nat.prime_two.factorization_pos_of_dvd ha hdvd
    · intro hpos
      by_contra hndvd
      have h0 : a.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      rw [h0] at hpos
      exact lt_irrefl 0 hpos
  by_cases h2m : (2 : ℕ) ∣ m
  · right
    have hm1 : m.factorization 2 = 1 := by
      have hpos := (hdvd_iff hm).mp h2m
      omega
    have hmax1 : l.factorization 2 = 1 := by
      rw [hlmax]
      omega
    exact ⟨by rw [hfact2l, hmax1], Or.inl h2m⟩
  · by_cases h2n : (2 : ℕ) ∣ n
    · right
      have hn1 : n.factorization 2 = 1 := by
        have hpos := (hdvd_iff hn).mp h2n
        omega
      have hmax1 : l.factorization 2 = 1 := by
        rw [hlmax]
        omega
      exact ⟨by rw [hfact2l, hmax1], Or.inr h2n⟩
    · left
      have hm0 : m.factorization 2 = 0 := by
        have hnot : ¬ 0 < m.factorization 2 :=
          fun hpos => h2m ((hdvd_iff hm).mpr hpos)
        omega
      have hn0 : n.factorization 2 = 0 := by
        have hnot : ¬ 0 < n.factorization 2 :=
          fun hpos => h2n ((hdvd_iff hn).mpr hpos)
        omega
      have hl0 : l.factorization 2 = 0 := by
        rw [hlmax, hm0, hn0]
        simp
      exact ⟨by rw [hfact2l, hl0], h2m, h2n⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Headline closed form (G8 assembly).** For squarefree
`m, n ≠ 0`, `k ≠ 0` satisfying Phase 69's odd-prime hypothesis
`hr`,
`[K_{m,n} : ℚ] = φ(2l) · l_odd · gcd(m,n)_odd · d₂closed`,
where `d₂closed` is the explicit `if`-`then`-`else` formula of
the `s = 1` / `s = 2` step evaluations above in the `Fcyc`
power tests. In the undecided regime (Phase 70 census:
`s = 2`, `v₂(n) = 1`, `sqf(k)` odd `≠ 1`, `|sqf(k)| ∣ l₀`) the
`Dep₁` condition inside `d₂closed` is the named quartic test
that §3.4 (i)/(ii) do not evaluate; no value is guessed there.
Arithmetic evaluation of the square tests is the missing
(T-sq)/D4 input documented at the top of this file. -/
theorem finrank_KMN_eq_twoPart_closed {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient *
        ((Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) *
          (Nat.gcd m n / 2 ^ ((Nat.gcd m n).factorization 2))) *
        (if (2 * Nat.lcm m n).factorization 2 = 1 then
          (if ∃ x : Fcyc m n k, x ^ 2 =
              algebraMap ℚ (Fcyc m n k) (k : ℚ) then 1 else 2)
         else
          ((if (Even (Nat.lcm m n / m) ∨
                (∃ x : Fcyc m n k, x ^ 2 =
                  algebraMap ℚ (Fcyc m n k) (2 : ℚ)) ∨
                ∃ x : Fcyc m n k, x ^ 2 =
                  algebraMap ℚ (Fcyc m n k) (-2 : ℚ)) then 1 else 2) *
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
  have h69 := finrank_fcyc_KMN_eq_d2_mul_odd_prod hm hn hm_sq hn_sq hk hr
  have hoddprod := prod_odd_primeFactors_erase_two_eq hm hn hm_sq hn_sq
  rw [finrank_KMN_eq hm hn k, h69, hoddprod]
  rcases factorization_two_mul_lcm_cases hm hn hm_sq hn_sq with
    ⟨hs, -⟩ | ⟨hs, -⟩
  · rw [finrank_two_step_eq_of_factorization_two_eq_one hm hn hk hs,
      ite_eq_left hs]
    ring
  · have hsne : ¬ (2 * Nat.lcm m n).factorization 2 = 1 := by
      rw [hs]
      norm_num
    rw [finrank_two_step_eq_of_factorization_two_eq_two hm hn hk hs,
      ite_eq_right hsne]
    ring

/-- **Headline in the decided regime.** Under `s = 2` and
`a₂` not a square in `Fcyc`, `Dep₁` is false by (T-4)(i), so
the closed form is single-valued modulo the remaining square
tests (`±2` in `Fcyc`, and `Dep₂`). -/
theorem finrank_KMN_eq_twoPart_closed_of_not_exists_sq {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ))
    (hs : (2 * Nat.lcm m n).factorization 2 = 2)
    (hnot : ¬ ∃ x : Fcyc m n k, x ^ 2 =
      algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient *
        ((Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) *
          (Nat.gcd m n / 2 ^ ((Nat.gcd m n).factorization 2))) *
        ((if (Even (Nat.lcm m n / m) ∨
              (∃ x : Fcyc m n k, x ^ 2 =
                algebraMap ℚ (Fcyc m n k) (2 : ℚ)) ∨
              ∃ x : Fcyc m n k, x ^ 2 =
                algebraMap ℚ (Fcyc m n k) (-2 : ℚ)) then 1 else 2) *
          (if (∃ c : Fcyc m n k,
                (algebraMap ℚ (Fcyc m n k)
                  ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 = c ^ 4 ∨
                (algebraMap ℚ (Fcyc m n k)
                  ((k : ℚ) ^ (Nat.lcm m n / n))) ^ 2 =
                  c ^ 4 * algebraMap ℚ (Fcyc m n k)
                    ((4 : ℚ) ^ (Nat.lcm m n / m))) then 2
           else 4)) := by
  have hsne : ¬ (2 * Nat.lcm m n).factorization 2 = 1 := by
    rw [hs]
    norm_num
  have hdep1 : ¬ ∃ c : Fcyc m n k,
      algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) = c ^ 4 ∨
      algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n)) =
        c ^ 4 * algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m)) :=
    not_exists_pow_four_mul_algebraMap_of_not_exists_sq (F := Fcyc m n k)
      ⟨(2 : ℚ) ^ (Nat.lcm m n / m), pow_ne_zero _ (by norm_num), by
        rw [← pow_mul, mul_comm (Nat.lcm m n / m) 2, pow_mul]; norm_num⟩
      hnot
  rw [finrank_KMN_eq_twoPart_closed hm hn hm_sq hn_sq hk hr,
    ite_eq_right hsne, ite_eq_right hdep1]

end ProofGen.Erdos479
