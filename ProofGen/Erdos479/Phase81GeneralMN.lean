module

public import ProofGen.Erdos479.Phase73ArithComplete

/-!
# Erdős Problem 479: Phase 81 — General (non-squarefree) Degree Formula

Removing the `Squarefree m`, `Squarefree n` hypotheses from the
degree formula of Phases 68–73.  For odd prime `q ∣ l = lcm(m,n)`,
write `a = v_q(m)`, `b = v_q(n)`, `s = max a b = v_q(l)`.  The
squarefree step degree `q^(1 + [q ∣ gcd(m,n)])` (Phase 68) becomes
`q^(a+b)`: the `α`-step (order of `4^(l/m)` in
`Fcycˣ/(Fcycˣ)^(q^s)`) has degree `q^a` since `v_q(l/m) = s - a`,
and the relative `β`-step has degree `q^b`.  Assembly over odd
primes gives `oddPart(m) · oddPart(n)` (Phase 43 §3.3 in general
form: `d_q = q^(a_q + b_q)`, whose squarefree specialization is
`q^(1 + [q ∣ gcd])` since then `a, b ∈ {0,1}`).

Key inputs proved here:

* **DescentPP** (`exists_pow_eq_mul_pow_of_mem_adjoin_pow`): the
  Phase 64 prime-exponent descent generalized to arbitrary
  exponent `N` with a primitive `N`-th root of unity in the base:
  if `y^N = a₂ ∈ F` for `y ∈ F⟮α⟯`, `α^N = a₁ ∈ F`, then
  `a₂ = c^N · a₁^i` for some `i < N`, `c ∈ F`.  (Phase 64's proof
  used `[F⟮α⟯:F] = q` to get `minpoly = X^q - C a₁`; here the
  automorphism sends `α` to a *maximal-order conjugate root* of
  the minimal polynomial, forcing its order to equal the degree.)
* **G6PP** (`exists_pow_prime_pow_eq_of_cyclotomic`): odd prime
  powers descend from `ℚ(ζ_N)` to `ℚ`, by induction on the
  exponent using prime G6 (Phase 62) and a `μ_(q^{j+1})`
  adjustment.
* The `padicValRat` criterion in `ℚ` generalized from prime to
  arbitrary odd exponent (Phase 66 pattern).

The generalized `hr` hypothesis (same form as Phase 68, derived
below in the odd-step proof): for each odd prime `q ∣ l` there is
an odd prime `r₀` with `q ∤ v_{r₀}(k)`.  This is exactly the
condition `v_q(v_{r₀}(k)) = 0`; it is needed only when
`b = v_q(n) ≥ 1` (when `b = 0` the `β`-class vanishes mod
`q^s` outright), and without it `q^(a+b)` is false in general
(e.g. `q = 3`, `m = 3`, `n = 9`, `k = 27`: the pair degree is at
most `9 < 27 = q^(a+b)`).

The `2`-part for general `s₂ = v₂(2l)`: the abstract two-step
formula (`finrank_twoStep_general`) expresses `d₂` as a product of
two `sInf` order predicates for arbitrary `s₂`; for `s₂ ≤ 2` it
recovers the Phase 70/73 values exactly (the Phase 70 theorems
have no squarefree hypothesis, and `s₂ ≤ 2` forces
`v₂(m), v₂(n) ≤ 1`).  For `s₂ ≥ 3` the `2`-part is left in the
named-predicate form.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- `e`-th powers in `ℚ` (odd `e`) via `padicValRat`.  This is
Phase 66's `exists_pow_rat_iff_forall_dvd` with the prime
exponent generalized to an arbitrary odd exponent (same proof). -/
theorem exists_pow_rat_iff_forall_dvd_of_odd {e : ℕ} (he : Odd e) (hepos : 0 < e)
    {a : ℚ} (ha : a ≠ 0) :
    (∃ c : ℚ, c ^ e = a) ↔ ∀ r : ℕ, r.Prime → (e : ℤ) ∣ padicValRat r a := by
  constructor
  · rintro ⟨c, rfl⟩ r hr
    haveI : Fact r.Prime := ⟨hr⟩
    rw [padicValRat.pow]
    exact dvd_mul_right (e : ℤ) _
  · intro hval
    have hnumden : ∀ r : ℕ, r.Prime →
        e ∣ a.num.natAbs.factorization r ∧ e ∣ a.den.factorization r := by
      intro r hr
      have h := hval r hr
      rw [padicValRat_eq_factorization_sub hr] at h
      have hcop : Nat.Coprime a.num.natAbs a.den := a.reduced
      by_cases hden0 : a.den.factorization r = 0
      · refine ⟨?_, by simp [hden0]⟩
        rw [hden0] at h
        simp only [Nat.cast_zero, sub_zero] at h
        exact Int.natCast_dvd_natCast.mp h
      · have hrden_dvd : r ∣ a.den := by
          have hmem : r ∈ a.den.factorization.support :=
            Finsupp.mem_support_iff.mpr hden0
          rw [Nat.support_factorization] at hmem
          exact (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hmem)).2.1
        have hrnum_ndvd : ¬ r ∣ a.num.natAbs := by
          intro hrdvd
          have hgcd : r ∣ Nat.gcd a.num.natAbs a.den := Nat.dvd_gcd hrdvd hrden_dvd
          rw [hcop] at hgcd
          have hle := Nat.le_of_dvd one_pos hgcd
          have hq2 : 2 ≤ r := hr.two_le
          omega
        have hnum0 : a.num.natAbs.factorization r = 0 := by
          by_contra hne
          have hmem : r ∈ a.num.natAbs.factorization.support :=
            Finsupp.mem_support_iff.mpr hne
          rw [Nat.support_factorization] at hmem
          exact hrnum_ndvd (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hmem)).2.1
        refine ⟨by simp [hnum0], ?_⟩
        rw [hnum0] at h
        exact Int.natCast_dvd_natCast.mp (by simpa using h)
    obtain ⟨m, hm⟩ := exists_pow_eq_of_forall_prime_dvd_factorization hepos
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ha)) (fun r hr => (hnumden r hr).1)
    obtain ⟨n, hn⟩ := exists_pow_eq_of_forall_prime_dvd_factorization hepos
      a.den_ne_zero (fun r hr => (hnumden r hr).2)
    by_cases hsign : 0 ≤ a
    · have hnum_nn : 0 ≤ a.num := Rat.num_nonneg.mpr hsign
      refine ⟨(m : ℚ) / (n : ℚ), ?_⟩
      rw [div_pow, ← Rat.num_div_den a]
      have h1 : ((m : ℚ)) ^ e = (a.num : ℚ) := by
        have e1 : ((m ^ e : ℕ) : ℚ) = (a.num.natAbs : ℚ) := by exact_mod_cast hm
        rw [Nat.cast_pow] at e1
        rw [e1, ← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nn]
      have h2 : ((n : ℚ)) ^ e = (a.den : ℚ) := by
        have e2 : ((n ^ e : ℕ) : ℚ) = (a.den : ℚ) := by exact_mod_cast hn
        rwa [Nat.cast_pow] at e2
      rw [h1, h2]
    · have hnum_neg : a.num < 0 := by
        by_contra hcon
        have : 0 ≤ a.num := by omega
        exact hsign (Rat.num_nonneg.mp this)
      refine ⟨-((m : ℚ) / (n : ℚ)), ?_⟩
      rw [he.neg_pow, div_pow]
      have h1 : ((m : ℚ)) ^ e = -(a.num : ℚ) := by
        have e1 : ((m ^ e : ℕ) : ℚ) = (a.num.natAbs : ℚ) := by exact_mod_cast hm
        rw [Nat.cast_pow] at e1
        rw [e1, ← Int.cast_natCast,
          show (a.num.natAbs : ℤ) = -a.num from by
            rw [← Int.natAbs_neg]
            exact Int.natAbs_of_nonneg (by omega), Int.cast_neg]
      have h2 : ((n : ℚ)) ^ e = (a.den : ℚ) := by
        have e2 : ((n ^ e : ℕ) : ℚ) = (a.den : ℚ) := by exact_mod_cast hn
        rwa [Nat.cast_pow] at e2
      rw [h1, h2, ← Rat.num_div_den a]
      have h3 : (a.num : ℚ) = -(a.num.natAbs : ℚ) := by
        rw [← Int.cast_natCast,
          show (a.num.natAbs : ℤ) = -a.num from by
            rw [← Int.natAbs_neg]
            exact Int.natAbs_of_nonneg (by omega), Int.cast_neg, neg_neg]
      rw [h3, neg_div, neg_neg]
      exact Rat.num_div_den _

/-- **G6 for prime powers.** If `a ∈ ℚˣ` is a `q^j`-th power in
`ℚ(ζ_N)` (odd prime `q`, `q^j ∣ N`), it is a `q^j`-th power in
`ℚ`.  Induction on `j`: prime G6 (Phase 62) gives `a = c^q` in
`ℚ`, and a `μ_(q^{j+1})`-adjustment (available since
`q^{j+1} ∣ N`) shows `c` is a `q^j`-th power in `ℚ(ζ_N)`. -/
theorem exists_pow_prime_pow_eq_of_cyclotomic {N q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    (hNpos : 0 < N) {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {N} ℚ F] :
    ∀ j : ℕ, q ^ j ∣ N → ∀ {a : ℚ}, a ≠ 0 →
      (∃ x : F, x ^ (q ^ j) = algebraMap ℚ F a) → ∃ y : ℚ, y ^ (q ^ j) = a := by
  intro j
  induction j with
  | zero =>
    intro _ a _ h
    obtain ⟨x, hx⟩ := h
    simp only [pow_zero, pow_one] at hx ⊢
    exact ⟨a, rfl⟩
  | succ j ih =>
    intro hN a ha h
    haveI : NeZero q := ⟨hq.pos.ne'⟩
    have hqjN : q ^ j ∣ N := dvd_trans (pow_dvd_pow q (Nat.le_succ j)) hN
    obtain ⟨x, hx⟩ := h
    have hqpos : 0 < q := hq.pos
    have hx0 : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_pow (pow_pos hqpos _).ne'] at hx
      exact ha ((FaithfulSMul.algebraMap_injective ℚ F) (by rw [← hx, map_zero]))
    -- `a = c^q` in `ℚ` by prime G6 applied to `x^(q^j)`.
    have hyq : (x ^ (q ^ j)) ^ q = algebraMap ℚ F a := by
      rw [← pow_mul, ← pow_succ]
      exact hx
    have hqdvdN : q ∣ N := dvd_trans (dvd_pow_self q (Nat.succ_ne_zero j)) hN
    obtain ⟨c, hc⟩ := exists_pow_eq_of_cyclotomic hq hqodd hqdvdN hNpos ha
      ⟨x ^ (q ^ j), hyq⟩
    have hc0 : c ≠ 0 := fun hc0 => ha (by rw [← hc, hc0, zero_pow hqpos.ne'])
    have hcF0 : algebraMap ℚ F c ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ F)).mpr hc0
    -- the ratio `ζ' = x^(q^j) / c ∈ μ_q(F)`.
    have hxj0 : x ^ (q ^ j) ≠ 0 := pow_ne_zero _ hx0
    have hζ'pow : (x ^ (q ^ j) / algebraMap ℚ F c) ^ q = 1 := by
      rw [div_pow, hyq, ← map_pow, hc]
      exact div_self ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ F)).mpr ha)
    -- primitive `q^{j+1}`-th and `q`-th roots in `F`.
    haveI : NeZero (q ^ (j + 1)) := ⟨(pow_pos hqpos _).ne'⟩
    haveI : NeZero N := ⟨hNpos.ne'⟩
    set ζN := IsCyclotomicExtension.zeta N ℚ F with hζdef
    have hζN : IsPrimitiveRoot ζN N := IsCyclotomicExtension.zeta_spec N ℚ F
    have hζj1 : IsPrimitiveRoot (ζN ^ (N / q ^ (j + 1))) (q ^ (j + 1)) :=
      hζN.pow hNpos (Nat.div_mul_cancel hN).symm
    have hηq : IsPrimitiveRoot ((ζN ^ (N / q ^ (j + 1))) ^ (q ^ j)) q :=
      hζj1.pow (pow_pos hqpos _) (pow_succ q j)
    obtain ⟨k, hkq, hk⟩ := hηq.eq_pow_of_pow_eq_one hζ'pow
    -- adjust by `ξ = ζ_{j+1}^k` so `(x/ξ)^(q^j) = c` in `F`.
    have hξ : ((ζN ^ (N / q ^ (j + 1))) ^ k) ^ (q ^ j) =
        x ^ (q ^ j) / algebraMap ℚ F c := by
      rw [← hk]
      exact pow_right_comm _ _ _
    have hw : (x / ((ζN ^ (N / q ^ (j + 1))) ^ k)) ^ (q ^ j) = algebraMap ℚ F c := by
      rw [div_pow, hξ, div_div_cancel₀ hxj0]
    obtain ⟨y, hy⟩ := ih hqjN hc0 ⟨x / ((ζN ^ (N / q ^ (j + 1))) ^ k), hw⟩
    exact ⟨y, by rw [pow_succ, pow_mul, hy, hc]⟩

/-- **G6PP as iff.** `q^j`-th powers of rationals in `ℚ(ζ_N)` are
exactly the `q^j`-th powers in `ℚ` (for `q^j ∣ N`). -/
theorem exists_pow_prime_pow_cyclotomic_iff {N q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    (hNpos : 0 < N) {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {N} ℚ F] {j : ℕ} (hjN : q ^ j ∣ N) {a : ℚ} (ha : a ≠ 0) :
    (∃ x : F, x ^ (q ^ j) = algebraMap ℚ F a) ↔ (∃ y : ℚ, y ^ (q ^ j) = a) :=
  ⟨fun h => exists_pow_prime_pow_eq_of_cyclotomic hq hqodd hNpos j hjN ha h,
   fun ⟨y, hy⟩ => ⟨algebraMap ℚ F y, by rw [← map_pow, hy]⟩⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Descent for prime-power exponents (G5 generalized).** Let
`α^N = a₁ ∈ F` with `N = q^s` a prime power and a primitive
`N`-th root of unity `η ∈ F`.  If `a₂ ∈ F` becomes an `N`-th
power in `F⟮α⟯`, then `a₂ = c^N · a₁^i` in `F` for some `i < N`,
`c ∈ F`: the class of `a₂` lies in the subgroup generated by
`[a₁]` in `Fˣ/(Fˣ)^N`.  This generalizes Phase 64
(`exists_pow_eq_mul_pow_of_mem_adjoin`, prime exponent, degree
`q`) to prime powers without assuming `[F⟮α⟯:F] = N`: the
automorphism used is `σ(α) = β₀`, where `β₀` is a conjugate root
of `minpoly α` maximizing the order of `β₀/α ∈ μ_N`; maximality
forces that order to equal `[F⟮α⟯:F]` (distinct conjugates bound
it above, and every root's ratio has order dividing it, bounding
the number of roots below), so the eigenvalue comparison in the
power basis kills all but one coefficient, exactly as in
Phase 64. -/
theorem exists_pow_eq_mul_pow_of_mem_adjoin_pow {F E : Type*} [Field F] [Field E]
    [Algebra F E] {q s : ℕ} (hq : q.Prime) (hs : 0 < s) {a1 a2 : F} (ha1 : a1 ≠ 0)
    (ha2 : a2 ≠ 0) (η : F) (hη : IsPrimitiveRoot η (q ^ s))
    {α : E} (hαint : IsIntegral F α) (hαN : α ^ (q ^ s) = algebraMap F E a1)
    {y : IntermediateField.adjoin F {α}}
    (hy : y ^ (q ^ s) = algebraMap F (IntermediateField.adjoin F {α}) a2) :
    ∃ i : ℕ, i < q ^ s ∧ ∃ c : F, a2 = c ^ (q ^ s) * a1 ^ i := by
  classical
  set N := q ^ s with hNdef
  have hN : 0 < N := pow_pos hq.pos s
  haveI : NeZero N := ⟨hN.ne'⟩
  let αE : IntermediateField.adjoin F {α} :=
    ⟨α, IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)⟩
  haveI : FiniteDimensional F (IntermediateField.adjoin F {α}) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hαint)
  have hαEint : IsIntegral F αE := IsIntegral.of_finite F αE
  have hηE : IsPrimitiveRoot (algebraMap F (IntermediateField.adjoin F {α}) η) N :=
    hη.map_of_injective (FaithfulSMul.algebraMap_injective F (IntermediateField.adjoin F {α}))
  have hαEpow : αE ^ N = algebraMap F (IntermediateField.adjoin F {α}) a1 := by
    apply Subtype.ext
    show α ^ N = algebraMap F E a1
    exact hαN
  have hy' : y ^ N = algebraMap F (IntermediateField.adjoin F {α}) a2 := hy
  have hadjtop : IntermediateField.adjoin F {αE} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : (z : E) ∈ Algebra.adjoin F {α} := by
      have h2 : (z : E) ∈ (IntermediateField.adjoin F {α}).toSubalgebra :=
        (IntermediateField.mem_toSubalgebra _ _).mpr z.2
      rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun w hw => by
          simp only [Set.mem_singleton_iff] at hw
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
        exact ⟨algebraMap F (IntermediateField.adjoin F {α}) r, Subalgebra.algebraMap_mem _ r, by
          simp [IsScalarTower.algebraMap_apply]⟩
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
  rw [hadjtop, IntermediateField.finrank_top'] at h3
  let pb := IntermediateField.adjoin.powerBasis hαint
  have hpbgen : pb.gen = αE := by
    apply Subtype.ext
    show ((IntermediateField.adjoin.powerBasis hαint).gen : E) = α
    simp
  have hdim : pb.dim = (minpoly F αE).natDegree := by
    rw [← pb.finrank]
    exact h3
  have hαE0 : αE ≠ 0 := by
    intro h0
    rw [h0, zero_pow hN.ne'] at hαEpow
    exact ha1 ((FaithfulSMul.algebraMap_injective F (IntermediateField.adjoin F {α})) (by
      rw [← hαEpow, map_zero]))
  have ha1L0 : algebraMap F (IntermediateField.adjoin F {α}) a1 ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F _)).mpr ha1
  -- divisibility of minimal polynomials
  have hdvdF : minpoly F αE ∣ X ^ N - C a1 := by
    apply minpoly.dvd F αE
    rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, hαEpow, sub_self]
  set pL := (minpoly F αE).map (algebraMap F (IntermediateField.adjoin F {α})) with hpLdef
  set XNL := X ^ N - C (algebraMap F (IntermediateField.adjoin F {α}) a1) with hXdef
  have hpLmonic : pL.Monic := (minpoly.monic hαEint).map _
  have hpL0 : pL ≠ 0 := hpLmonic.ne_zero
  have hXmonic : XNL.Monic := Polynomial.monic_X_pow_sub_C _ hN.ne'
  have hX0 : XNL ≠ 0 := hXmonic.ne_zero
  have hdvdL : pL ∣ XNL := by
    obtain ⟨g, hg⟩ := hdvdF
    refine ⟨g.map (algebraMap F (IntermediateField.adjoin F {α})), ?_⟩
    rw [hpLdef, hXdef, ← Polynomial.map_mul, ← hg]
    simp [Polynomial.map_sub, Polynomial.map_pow]
  have hroot_iff : ∀ β : IntermediateField.adjoin F {α},
      β ∈ pL.roots ↔ Polynomial.aeval β (minpoly F αE) = 0 := by
    intro β
    rw [hpLdef, Polynomial.mem_roots hpL0, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Polynomial.aeval_def]
  have hβpow_of_root : ∀ β : IntermediateField.adjoin F {α},
      Polynomial.aeval β (minpoly F αE) = 0 →
      β ^ N = algebraMap F (IntermediateField.adjoin F {α}) a1 := by
    intro β hβ
    have h0 : Polynomial.aeval β (X ^ N - C a1) = 0 := by
      obtain ⟨g, hg⟩ := hdvdF
      rw [hg, map_mul, hβ, zero_mul]
    rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, sub_eq_zero] at h0
    exact h0
  -- roots of `X^N - a₁` in the adjoin field: the `η^i αE`
  set T : Finset (IntermediateField.adjoin F {α}) :=
    (Finset.range N).image
      (fun i => (algebraMap F (IntermediateField.adjoin F {α}) η) ^ i * αE) with hTdef
  have hηE0 : algebraMap F (IntermediateField.adjoin F {α}) η ≠ 0 :=
    hηE.ne_zero hN.ne'
  have hTcard : T.card = N := by
    rw [hTdef, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hij' : (algebraMap F (IntermediateField.adjoin F {α}) η) ^ i * αE =
        (algebraMap F (IntermediateField.adjoin F {α}) η) ^ j * αE := hij
    have h1 : (algebraMap F (IntermediateField.adjoin F {α}) η) ^ i =
        (algebraMap F (IntermediateField.adjoin F {α}) η) ^ j :=
      mul_right_cancel₀ hαE0 hij'
    exact hηE.pow_inj hi hj h1
  have hTX : T ⊆ XNL.roots.toFinset := by
    intro t ht
    rw [hTdef, Finset.mem_image] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hX0, Polynomial.IsRoot.def, hXdef]
    rw [eval_sub, eval_pow, eval_X, eval_C, mul_pow, ← pow_mul, mul_comm i N, pow_mul,
      hηE.pow_eq_one, one_pow, hαEpow, one_mul, sub_self]
  have hXcard : XNL.roots.card = N := by
    have hle : XNL.roots.card ≤ N := by
      have h := Polynomial.card_roots' XNL
      rwa [hXdef, Polynomial.natDegree_X_pow_sub_C] at h
    have hge : N ≤ XNL.roots.card := by
      rw [← hTcard]
      exact le_trans (Finset.card_le_card hTX) (Multiset.toFinset_card_le _)
    omega
  have hXsplit : XNL.Splits := by
    rw [Polynomial.splits_iff_card_roots, hXcard, hXdef, Polynomial.natDegree_X_pow_sub_C]
  have hpLsplit : pL.Splits := Polynomial.Splits.of_dvd hXsplit hX0 hdvdL
  have hpLcard : pL.roots.card = pb.dim := by
    rw [← hpLsplit.natDegree_eq_card_roots, hpLdef,
      (minpoly.monic hαEint).natDegree_map, ← hdim]
  have hXnodup : XNL.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, hXcard]
    exact le_antisymm (by
      rw [← hXcard]
      exact Multiset.toFinset_card_le _)
      (by rw [← hTcard]; exact Finset.card_le_card hTX)
  have hpLnodup : pL.roots.Nodup :=
    Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hX0 hdvdL) hXnodup
  have hRcard : pL.roots.toFinset.card = pb.dim := by
    rw [Multiset.toFinset_card_of_nodup hpLnodup, hpLcard]
  -- a root maximizing the order of the ratio
  have hαEmem : αE ∈ pL.roots.toFinset := by
    rw [Multiset.mem_toFinset, hroot_iff αE]
    simp
  obtain ⟨β₀, hβ₀R, hβ₀max⟩ := Finset.exists_max_image pL.roots.toFinset
    (fun β => orderOf (β / αE)) ⟨αE, hαEmem⟩
  have hβ₀root : Polynomial.aeval β₀ (minpoly F αE) = 0 := by
    rw [Multiset.mem_toFinset, hroot_iff β₀] at hβ₀R
    exact hβ₀R
  have hβ₀pow : β₀ ^ N = algebraMap F (IntermediateField.adjoin F {α}) a1 :=
    hβpow_of_root β₀ hβ₀root
  have hβ₀0 : β₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hN.ne'] at hβ₀pow
    exact ha1L0 hβ₀pow.symm
  have hratio0 : β₀ / αE ≠ 0 := div_ne_zero hβ₀0 hαE0
  have hratio_pow : (β₀ / αE) ^ N = 1 := by
    rw [div_pow, hβ₀pow, hαEpow]
    exact div_self ha1L0
  set e := orderOf (β₀ / αE) with hedef
  have hepos : 0 < e := by
    have hfin : IsOfFinOrder (β₀ / αE) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hratio_pow⟩
    exact hfin.orderOf_pos
  obtain ⟨i₀, hi₀N, hi₀⟩ := hηE.eq_pow_of_pow_eq_one hratio_pow
  have hβ₀eq : β₀ = (algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀ * αE := by
    rw [hi₀]
    exact (div_mul_cancel₀ β₀ hαE0).symm
  have heη : orderOf ((algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀) = e := by
    rw [hedef, hi₀]
  -- the automorphism `σ : α ↦ β₀`
  let σ : (IntermediateField.adjoin F {α}) →ₐ[F] (IntermediateField.adjoin F {α}) :=
    pb.lift β₀ (by rw [hpbgen]; exact hβ₀root)
  have hσgenβ : σ pb.gen = β₀ := pb.lift_gen _ _
  have hσgen : σ pb.gen =
      (algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀ * pb.gen := by
    rw [hσgenβ, hβ₀eq, ← hpbgen]
  have hσpow_form : ∀ k : ℕ, ((algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀) ^ k =
      algebraMap F (IntermediateField.adjoin F {α}) ((η ^ i₀) ^ k) := by
    intro k
    rw [← map_pow, ← map_pow]
  have hσk : ∀ k : ℕ, σ^[k] pb.gen =
      ((algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀) ^ k * pb.gen := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hσpow_form k, map_mul, AlgHom.commutes, hσgen,
        ← hσpow_form k, ← mul_assoc, pow_succ]
  have hσkroot : ∀ k : ℕ, Polynomial.aeval (σ^[k] pb.gen) (minpoly F αE) = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      rw [hpbgen]
      simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Polynomial.aeval_algHom_apply, ih, map_zero]
  -- key arithmetic: equal powers below `e` have equal exponents
  have hpow_inj_below : ∀ {k k' : ℕ}, k ≤ k' → k' < e →
      ((algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀) ^ k =
        ((algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀) ^ k' → k = k' := by
    intro k k' hkk' hke' hpow
    by_contra hne
    have hlt : k < k' := lt_of_le_of_ne hkk' hne
    have hne0 : (algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀ ≠ 0 :=
      pow_ne_zero _ hηE0
    have h1 : ((algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀) ^ (k' - k) = 1 := by
      rw [pow_sub₀ _ hne0 hkk', hpow]
      exact mul_inv_cancel₀ (pow_ne_zero _ hne0)
    have hdvd : e ∣ k' - k := by
      rw [← heη]
      exact orderOf_dvd_iff_pow_eq_one.mpr h1
    have hpos : 0 < k' - k := by omega
    have hlt2 : k' - k < e := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have hgen0 : pb.gen ≠ 0 := by rw [hpbgen]; exact hαE0
  have he_le_dim : e ≤ pb.dim := by
    have hcard := Finset.card_le_card_of_injOn (s := Finset.range e)
      (t := pL.roots.toFinset) (fun k => σ^[k] pb.gen)
      (fun k _ => by
        show σ^[k] pb.gen ∈ pL.roots.toFinset
        rw [Multiset.mem_toFinset, hroot_iff]
        exact hσkroot k)
      (fun a ha b hb hab => by
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        have hab' : σ^[a] pb.gen = σ^[b] pb.gen := hab
        rw [hσk a, hσk b] at hab'
        have h1 : ((algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀) ^ a =
            ((algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀) ^ b :=
          mul_right_cancel₀ hgen0 hab'
        rcases le_total a b with h | h
        · exact hpow_inj_below h hb h1
        · exact (hpow_inj_below h ha h1.symm).symm)
    rwa [Finset.card_range, hRcard] at hcard
  have hdim_le_e : pb.dim ≤ e := by
    have hcard := Finset.card_le_card_of_injOn (s := pL.roots.toFinset)
      (t := (X ^ e - C (1 : IntermediateField.adjoin F {α})).roots.toFinset)
      (fun β => β / αE)
      (fun β hβ => by
        have hβroot : Polynomial.aeval β (minpoly F αE) = 0 := by
          rw [Finset.mem_coe, Multiset.mem_toFinset, hroot_iff β] at hβ
          exact hβ
        have hβpow : β ^ N = algebraMap F (IntermediateField.adjoin F {α}) a1 :=
          hβpow_of_root β hβroot
        have hβ0 : β ≠ 0 := by
          intro h0
          rw [h0, zero_pow hN.ne'] at hβpow
          exact ha1L0 hβpow.symm
        have hrpow : (β / αE) ^ N = 1 := by
          rw [div_pow, hβpow, hαEpow]
          exact div_self ha1L0
        have hβmem : β ∈ pL.roots.toFinset := by
          rw [Multiset.mem_toFinset, hroot_iff β]
          exact hβroot
        have hord_le : orderOf (β / αE) ≤ e := hβ₀max β hβmem
        have hord_dvd : orderOf (β / αE) ∣ N :=
          orderOf_dvd_iff_pow_eq_one.mpr hrpow
        have he_dvd : e ∣ N := by
          rw [← heη]
          apply orderOf_dvd_iff_pow_eq_one.mpr
          rw [← pow_mul, mul_comm i₀ N, pow_mul, hηE.pow_eq_one, one_pow]
        rw [hNdef] at hord_dvd he_dvd
        obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow hq).mp hord_dvd
        obtain ⟨t₀, -, ht₀⟩ := (Nat.dvd_prime_pow hq).mp he_dvd
        have htt₀ : t ≤ t₀ := by
          have hle : q ^ t ≤ q ^ t₀ := by rw [← ht, ← ht₀]; exact hord_le
          exact (pow_right_strictMono₀ hq.one_lt).le_iff_le.mp hle
        have hdvd_e : orderOf (β / αE) ∣ e := by
          rw [ht, ht₀]
          exact pow_dvd_pow q htt₀
        obtain ⟨c, hc⟩ := hdvd_e
        have hρe : (β / αE) ^ e = 1 := by
          rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
        rw [Finset.mem_coe]
        show β / αE ∈ (X ^ e - C (1 : IntermediateField.adjoin F {α})).roots.toFinset
        rw [Multiset.mem_toFinset,
          Polynomial.mem_roots (Polynomial.monic_X_pow_sub_C (1 :
            IntermediateField.adjoin F {α}) hepos.ne').ne_zero, Polynomial.IsRoot.def]
        simp only [eval_sub, eval_pow, eval_X, eval_C, hρe, sub_self])
      (fun a _ b _ hab => by
        have hab' : a / αE = b / αE := hab
        rw [← div_mul_cancel₀ a hαE0, ← div_mul_cancel₀ b hαE0, hab'])
    have hle2 : (X ^ e - C (1 : IntermediateField.adjoin F {α})).roots.toFinset.card ≤ e := by
      refine le_trans (Multiset.toFinset_card_le _) ?_
      have h := Polynomial.card_roots' (X ^ e - C (1 : IntermediateField.adjoin F {α}))
      rwa [Polynomial.natDegree_X_pow_sub_C] at h
    rw [hRcard] at hcard
    exact le_trans hcard hle2
  have hdim_le_N : pb.dim ≤ N := by
    rw [hdim]
    have h := Polynomial.natDegree_le_of_dvd hdvdF
      (Polynomial.monic_X_pow_sub_C a1 hN.ne').ne_zero
    rwa [Polynomial.natDegree_X_pow_sub_C] at h
  -- eigenvalue comparison in the power basis (Phase 64 pattern)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hN.ne'] at hy'
    exact ha2 ((FaithfulSMul.algebraMap_injective F (IntermediateField.adjoin F {α})) (by
      rw [← hy', map_zero]))
  have hσy_pow : (σ y / y) ^ N = 1 := by
    have hs1 : (σ y) ^ N = y ^ N := by
      rw [← map_pow, hy', AlgHom.commutes, ← hy']
    rw [div_pow, hs1]
    exact div_self (pow_ne_zero N hy0)
  obtain ⟨i, hiN, hi⟩ := hηE.eq_pow_of_pow_eq_one hσy_pow
  have hσy : σ y = algebraMap F (IntermediateField.adjoin F {α}) (η ^ i) * y := by
    rw [map_pow, hi]
    exact (div_mul_cancel₀ (σ y) hy0).symm
  have hsum : σ y = ∑ k : Fin pb.dim,
      (pb.basis.repr y k * (η ^ i₀) ^ (k : ℕ)) • pb.basis k := by
    conv_lhs => rw [← pb.basis.sum_repr y]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [PowerBasis.basis_eq_pow, map_smul, map_pow, hσgen, mul_pow, hσpow_form]
    simp only [Algebra.smul_def]
    rw [← mul_assoc, ← map_mul]
  have hrepr : ∀ j : Fin pb.dim,
      pb.basis.repr (σ y) j = (η ^ i₀) ^ (j : ℕ) * pb.basis.repr y j := by
    intro j
    rw [hsum]
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, mul_one, mul_comm]
    · intro b _ hb
      rw [if_neg hb, mul_zero]
    · simp
  have hcoeff : ∀ j : Fin pb.dim, (η ^ i₀) ^ (j : ℕ) * pb.basis.repr y j =
      η ^ i * pb.basis.repr y j := by
    intro j
    have e1 := congrArg (fun z => pb.basis.repr z j) hσy
    rw [hrepr j] at e1
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at e1
    exact e1
  obtain ⟨j0, hj0ne⟩ : ∃ j0 : Fin pb.dim, pb.basis.repr y j0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hy0
    conv_lhs => rw [← pb.basis.sum_repr y]
    simp [hcon]
  have hηi_eq : η ^ i = (η ^ i₀) ^ (j0 : ℕ) := by
    have h := hcoeff j0
    exact (mul_right_cancel₀ hj0ne h).symm
  have hvanish : ∀ j : Fin pb.dim, j ≠ j0 → pb.basis.repr y j = 0 := by
    intro j hjne
    by_contra hjne0
    have hpowF : (η ^ i₀) ^ (j : ℕ) = (η ^ i₀) ^ (j0 : ℕ) := by
      have h1 := hcoeff j
      rw [hηi_eq] at h1
      exact mul_right_cancel₀ hjne0 h1
    have hpowL : ((algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀) ^ (j : ℕ) =
        ((algebraMap F (IntermediateField.adjoin F {α}) η) ^ i₀) ^ (j0 : ℕ) := by
      have h2 := congrArg (algebraMap F (IntermediateField.adjoin F {α})) hpowF
      simp only [map_pow] at h2
      exact h2
    have hjeq : (j : ℕ) = (j0 : ℕ) := by
      have hjlt : (j : ℕ) < e := lt_of_lt_of_le j.2 hdim_le_e
      have hj0lt : (j0 : ℕ) < e := lt_of_lt_of_le j0.2 hdim_le_e
      rcases le_total (j : ℕ) (j0 : ℕ) with h | h
      · exact hpow_inj_below h hj0lt hpowL
      · exact (hpow_inj_below h hjlt hpowL.symm).symm
    exact hjne (Fin.ext hjeq)
  have hy_eq : y = pb.basis.repr y j0 • pb.gen ^ (j0 : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr y]
    rw [Finset.sum_eq_single j0]
    · rw [PowerBasis.basis_eq_pow]
    · intro j _ hjne
      rw [hvanish j hjne]
      simp
    · simp
  refine ⟨(j0 : ℕ), lt_of_lt_of_le j0.2 hdim_le_N,
    pb.basis.repr y j0, ?_⟩
  apply FaithfulSMul.algebraMap_injective F (IntermediateField.adjoin F {α})
  calc algebraMap F (IntermediateField.adjoin F {α}) a2
      = y ^ N := hy'.symm
    _ = (pb.basis.repr y j0 • pb.gen ^ (j0 : ℕ)) ^ N := by
        nth_rewrite 1 [hy_eq]
        rfl
    _ = (algebraMap F (IntermediateField.adjoin F {α})
          (pb.basis.repr y j0)) ^ N *
          (algebraMap F (IntermediateField.adjoin F {α}) a1) ^ (j0 : ℕ) := by
        rw [hpbgen, smul_pow, Algebra.smul_def, ← hαEpow, ← pow_mul,
          mul_comm (j0 : ℕ) N, pow_mul, map_pow]
    _ = algebraMap F (IntermediateField.adjoin F {α})
          (pb.basis.repr y j0 ^ N * a1 ^ (j0 : ℕ)) := by
        simp [map_mul, map_pow]

/-- **Pair degree for exponent `N` (tower + D1).** For
`α^N = a₁`, `β^N = a₂` over `F` with a primitive `N`-th root of
unity in `F`, `[F⟮α,β⟯:F] = [F⟮α⟯:F] · ord(a₂ over F⟮α⟯)`, where
the second factor is the D1 order of `a₂` in
`F⟮α⟯ˣ/(F⟮α⟯ˣ)^N` (Phase 61 `finrank_adjoin_radical` over the
intermediate field; tower and `adjoin`-top pattern from
Phase 68).  No primality of `N` is used. -/
theorem finrank_adjoin_pair_pow {F E : Type*} [Field F] [Field E] [Algebra F E]
    {N : ℕ} (hN : 0 < N) {a1 a2 : F} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η N)
    {α β : E} (hαint : IsIntegral F α) (hβint : IsIntegral F β)
    (hαN : α ^ N = algebraMap F E a1) (hβN : β ^ N = algebraMap F E a2) :
    Module.finrank F (IntermediateField.adjoin F {α, β}) =
      Module.finrank F (IntermediateField.adjoin F {α}) *
        sInf {t : ℕ | 0 < t ∧ ∃ x : IntermediateField.adjoin F {α},
          x ^ N = (algebraMap F (IntermediateField.adjoin F {α}) a2) ^ t} := by
  classical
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
      exact IsScalarTower.algebraMap_apply F (IntermediateField.adjoin F {α}) E y)
  let β' : IntermediateField.adjoin F {α, β} :=
    ⟨β, IntermediateField.subset_adjoin F _ (by simp)⟩
  have hβ'pow : β' ^ N =
      algebraMap (IntermediateField.adjoin F {α})
        (IntermediateField.adjoin F {α, β})
        (algebraMap F (IntermediateField.adjoin F {α}) a2) := by
    apply Subtype.ext
    show β ^ N = algebraMap F E a2
    exact hβN
  have hβ'int : IsIntegral (IntermediateField.adjoin F {α}) β' := by
    refine ⟨X ^ N - C (algebraMap F (IntermediateField.adjoin F {α}) a2),
      Polynomial.monic_X_pow_sub_C _ hN.ne', ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hβ'pow, sub_self]
  have hadjtop : IntermediateField.adjoin (IntermediateField.adjoin F {α}) {β'} =
      ⊤ := by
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
        ∃ v ∈ Algebra.adjoin (IntermediateField.adjoin F {α}) {β'}, (v : E) = w := by
      intro w hw
      induction hw using Algebra.adjoin_induction with
      | mem w hw =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with hw | hw
        · rw [hw]
          exact ⟨algebraMap (IntermediateField.adjoin F {α})
              (IntermediateField.adjoin F {α, β})
              ⟨α, IntermediateField.subset_adjoin F _ (Set.mem_singleton α)⟩,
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
          exact (IsScalarTower.algebraMap_apply F (IntermediateField.adjoin F {α}) E r).symm⟩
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
    show v ∈ (IntermediateField.adjoin (IntermediateField.adjoin F {α}) {β'}).toSubalgebra
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun w hw => by
      rw [Set.mem_singleton_iff] at hw
      rw [hw]
      exact hβ'int.isAlgebraic)]
    exact hv
  have hord := finrank_adjoin_radical (F := IntermediateField.adjoin F {α})
    (E := IntermediateField.adjoin F {α, β}) hβ'int hβ'pow hN
    (by exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F _)).mpr ha2)
    (algebraMap F (IntermediateField.adjoin F {α}) η)
    (hη.map_of_injective (FaithfulSMul.algebraMap_injective F _))
  rw [hadjtop, IntermediateField.finrank_top'] at hord
  have htower : Module.finrank F (IntermediateField.adjoin F {α, β}) =
      Module.finrank F (IntermediateField.adjoin F {α}) *
        Module.finrank (IntermediateField.adjoin F {α})
          (IntermediateField.adjoin F {α, β}) :=
    (Module.finrank_mul_finrank F _ _).symm
  rw [htower, hord]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6400000 in
/-- **Odd prime-power step degree (general `m, n`).** For odd
prime `q ∣ l = lcm(m,n)` (no squarefreeness), with
`s = v_q(l)`, `A = v_q(m)`, `B = v_q(n)`, the `q^s`-step
`Fcyc⟮α^(2l/q^s), β^(2l/q^s)⟯` has degree `q^(A+B)` over
`Fcyc`, under the same `hr` as Phase 68 (some odd prime `r₀`
with `q ∤ v_{r₀}(k)`; needed only when `B ≥ 1`).  The
`α`-order is `q^A` (D1 + G6PP + valuations, since
`v_q(l/m) = s - A`), and the relative `β`-order is `q^B`
(DescentPP reduces to `F`, then valuations at `r₀` force
`q^B ∣ t`).  Specializes to Phase 68 `finrank_step_odd_prime`
when `A, B ∈ {0,1}`. -/
theorem finrank_step_odd_prime_pow {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) (hql : q ∣ Nat.lcm m n)
    (hr : ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n / q ^ ((Nat.lcm m n).factorization q)),
           betaK m n k ^ (2 * Nat.lcm m n / q ^ ((Nat.lcm m n).factorization q))}) =
      q ^ (m.factorization q + n.factorization q) := by
  classical
  set l := Nat.lcm m n with hldef
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl_ne
  have h2lpos : 0 < 2 * l := by omega
  have hqpow_dvd_l : q ^ (l.factorization q) ∣ l := Nat.ordProj_dvd l q
  have hqpow_dvd_2l : q ^ (l.factorization q) ∣ 2 * l :=
    dvd_trans hqpow_dvd_l (dvd_mul_left l 2)
  have hs_pos : 0 < l.factorization q := hq.factorization_pos_of_dvd hl_ne hql
  -- primitivity
  haveI : IsCyclotomicExtension {2 * l} ℚ (Fcyc m n k) :=
    isCyclotomicExtension_fcyc hm hn k
  set ζF : Fcyc m n k :=
    ⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ with hζFdef
  have hprim : IsPrimitiveRoot ζF (2 * l) := by
    constructor
    · apply Subtype.ext
      show (zetaK m n k) ^ (2 * l) = 1
      exact (zetaK_prim hm hn k).pow_eq_one
    · intro t ht
      apply (zetaK_prim hm hn k).dvd_of_pow_eq_one
      have h2 := congrArg Subtype.val ht
      simpa using h2
  have hζ : IsPrimitiveRoot (ζF ^ (2 * l / q ^ (l.factorization q)))
      (q ^ (l.factorization q)) :=
    hprim.pow h2lpos (Nat.div_mul_cancel hqpow_dvd_2l).symm
  -- power laws
  have hαpow : (alphaK m n k ^ (2 * l / q ^ (l.factorization q))) ^
        (q ^ (l.factorization q)) =
      algebraMap (Fcyc m n k) (KMN m n k)
        (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) := by
    have e1 : (alphaK m n k ^ (2 * l / q ^ (l.factorization q))) ^
          (q ^ (l.factorization q)) = alphaK m n k ^ (2 * l) := by
      rw [← pow_mul, Nat.div_mul_cancel hqpow_dvd_2l]
    rw [e1]
    have e2 : alphaK m n k ^ (2 * l) = (4 : KMN m n k) ^ (l / m) := by
      have hml : m ∣ l := Nat.dvd_lcm_left m n
      obtain ⟨u, hu⟩ := hml
      have : 2 * l = (2 * m) * u := by rw [hu]; ring
      rw [this, pow_mul, alphaK_pow hm k,
        show u = l / m from by
          rw [hu]
          exact (Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hm)).symm]
    rw [e2]
    simp only [← IsScalarTower.algebraMap_apply, map_pow, map_ofNat]
  have hβpow : (betaK m n k ^ (2 * l / q ^ (l.factorization q))) ^
        (q ^ (l.factorization q)) =
      algebraMap (Fcyc m n k) (KMN m n k)
        (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) := by
    have e1 : (betaK m n k ^ (2 * l / q ^ (l.factorization q))) ^
          (q ^ (l.factorization q)) = betaK m n k ^ (2 * l) := by
      rw [← pow_mul, Nat.div_mul_cancel hqpow_dvd_2l]
    rw [e1]
    have e2 : betaK m n k ^ (2 * l) = ((k : ℤ) : KMN m n k) ^ (l / n) := by
      have hnl : n ∣ l := Nat.dvd_lcm_right m n
      obtain ⟨u, hu⟩ := hnl
      have : 2 * l = (2 * n) * u := by rw [hu]; ring
      rw [this, pow_mul, betaK_pow hn hk,
        show u = l / n from by
          rw [hu]
          exact (Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hn)).symm]
    rw [e2]
    simp only [← IsScalarTower.algebraMap_apply, map_pow, map_intCast]
  have hαint' : IsIntegral (Fcyc m n k)
      (alphaK m n k ^ (2 * l / q ^ (l.factorization q))) := by
    have h1 : IsIntegral ℚ (alphaK m n k ^ (2 * l / q ^ (l.factorization q))) :=
      ((isIntegral_alphaK_int hm k).pow _).tower_top
    exact h1.tower_top
  have hβint' : IsIntegral (Fcyc m n k)
      (betaK m n k ^ (2 * l / q ^ (l.factorization q))) := by
    have h1 : IsIntegral ℚ (betaK m n k ^ (2 * l / q ^ (l.factorization q))) :=
      ((isIntegral_betaK_int hn hk).pow _).tower_top
    exact h1.tower_top
  have h4ne : ((4 : ℚ) ^ (l / m)) ≠ 0 := by positivity
  have hkne : ((k : ℚ) ^ (l / n)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hk)
  have h4ne' : algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4ne
  have hkne' : algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hkne
  -- factorization arithmetic at `q`
  have hfact_eq : l.factorization q =
      max (m.factorization q) (n.factorization q) := by
    rw [hldef, Nat.factorization_lcm hm hn]
    simp [Finsupp.sup_apply]
  have hA_le : m.factorization q ≤ l.factorization q := by
    rw [hfact_eq]; exact le_max_left _ _
  have hB_le : n.factorization q ≤ l.factorization q := by
    rw [hfact_eq]; exact le_max_right _ _
  have hdivm : (l / m).factorization q = l.factorization q - m.factorization q := by
    rw [hldef, Nat.factorization_div (Nat.dvd_lcm_left m n)]
    simp
  have hdivn : (l / n).factorization q = l.factorization q - n.factorization q := by
    rw [hldef, Nat.factorization_div (Nat.dvd_lcm_right m n)]
    simp
  have hl_m : l / m ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hlpos (Nat.dvd_lcm_left m n)) (Nat.pos_of_ne_zero hm)).ne'
  have hl_n : l / n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hlpos (Nat.dvd_lcm_right m n)) (Nat.pos_of_ne_zero hn)).ne'
  have h2factq : (2 : ℕ).factorization q = 0 := by
    rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply,
      if_neg (fun h => hqodd h.symm)]
  -- the `α`-order criterion
  have hα_crit : ∀ t : ℕ, t ≠ 0 →
      ((∃ x : Fcyc m n k, x ^ (q ^ (l.factorization q)) =
        (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ^ t) ↔
        q ^ (m.factorization q) ∣ t) := by
    intro t ht0
    have hne : ((4 : ℚ) ^ (l / m)) ^ t ≠ 0 := pow_ne_zero _ h4ne
    have e1 : (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ^ t =
        algebraMap ℚ (Fcyc m n k) (((4 : ℚ) ^ (l / m)) ^ t) := (map_pow ..).symm
    rw [e1, exists_pow_prime_pow_cyclotomic_iff hq hqodd h2lpos hqpow_dvd_2l hne,
      exists_pow_rat_iff_forall_dvd_of_odd (hq.odd_of_ne_two hqodd).pow
        (pow_pos hq.pos _) hne]
    have hfact_mul : ((l / m) * t * 2).factorization q =
        (l.factorization q - m.factorization q) + t.factorization q := by
      rw [Nat.factorization_mul (mul_ne_zero hl_m ht0) (by norm_num),
        Nat.factorization_mul hl_m ht0]
      simp [Finsupp.add_apply, hdivm, h2factq]
    have hiff : (q ^ (l.factorization q) ∣ (l / m) * t * 2) ↔
        q ^ (m.factorization q) ∣ t := by
      rw [hq.pow_dvd_iff_le_factorization (mul_ne_zero (mul_ne_zero hl_m ht0) (by norm_num)),
        hq.pow_dvd_iff_le_factorization ht0, hfact_mul]
      constructor <;> intro h <;> omega
    constructor
    · intro hval
      have h2 := hval 2 (by norm_num)
      rw [padicValRat.pow, padicValRat.pow, padicValRat_two_four] at h2
      have h2' : q ^ (l.factorization q) ∣ (l / m) * t * 2 := by
        have h3 : ((q ^ (l.factorization q) : ℕ) : ℤ) ∣
            (((l / m) * t * 2 : ℕ) : ℤ) := by
          push_cast
          push_cast at h2
          obtain ⟨c, hc⟩ := h2
          exact ⟨c, by linear_combination hc⟩
        exact Int.natCast_dvd_natCast.mp h3
      exact hiff.mp h2'
    · intro ht_dvd r hr
      haveI : Fact r.Prime := ⟨hr⟩
      obtain ⟨t', ht'⟩ := ht_dvd
      obtain ⟨u1, hu1⟩ : q ^ (l.factorization q - m.factorization q) ∣ l / m :=
        (hq.pow_dvd_iff_le_factorization hl_m).mpr (by rw [hdivm])
      by_cases hr2 : r = 2
      · subst hr2
        rw [padicValRat.pow, padicValRat.pow, padicValRat_two_four]
        refine ⟨((u1 * t' * 2 : ℕ) : ℤ), ?_⟩
        have hu1z : ((l / m : ℕ) : ℤ) =
            (q : ℤ) ^ (l.factorization q - m.factorization q) * (u1 : ℤ) := by
          exact_mod_cast hu1
        have htz : (t : ℤ) = (q : ℤ) ^ (m.factorization q) * (t' : ℤ) := by
          exact_mod_cast ht'
        have hpowz : (q : ℤ) ^ (l.factorization q) =
            (q : ℤ) ^ (l.factorization q - m.factorization q) *
              (q : ℤ) ^ (m.factorization q) := by
          rw [← pow_add, Nat.sub_add_cancel hA_le]
        rw [hu1z, htz]
        push_cast
        rw [hpowz]
        ring
      · rw [padicValRat.pow, padicValRat.pow, padicValRat_four_eq_zero hr hr2]
        simp
  have hαdeg : Module.finrank (Fcyc m n k)
      (IntermediateField.adjoin (Fcyc m n k)
        {alphaK m n k ^ (2 * l / q ^ (l.factorization q))}) =
      q ^ (m.factorization q) := by
    rw [finrank_adjoin_radical hαint' hαpow (pow_pos hq.pos _) h4ne'
      (ζF ^ (2 * l / q ^ (l.factorization q))) hζ]
    have hmemA : q ^ (m.factorization q) ∈
        {t : ℕ | 0 < t ∧ ∃ x : Fcyc m n k, x ^ (q ^ (l.factorization q)) =
          (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ^ t} :=
      ⟨pow_pos hq.pos _, (hα_crit _ (pow_pos hq.pos _).ne').mpr dvd_rfl⟩
    apply le_antisymm
    · exact Nat.sInf_le hmemA
    · apply le_csInf ⟨q ^ (m.factorization q), hmemA⟩
      intro t ht
      exact Nat.le_of_dvd ht.1 ((hα_crit t ht.1.ne').mp ht.2)
  -- the `β`-order: `q^B` works (in `F`)
  have hβmem : ∃ i : ℕ, i < q ^ (l.factorization q) ∧ ∃ c : Fcyc m n k,
      (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) ^ (q ^ (n.factorization q)) =
        c ^ (q ^ (l.factorization q)) *
          (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ^ i := by
    refine ⟨0, pow_pos hq.pos _, ?_⟩
    have hne : (((k : ℚ) ^ (l / n)) ^ (q ^ (n.factorization q))) ≠ 0 :=
      pow_ne_zero _ hkne
    have hex : ∃ y : ℚ, y ^ (q ^ (l.factorization q)) =
        ((k : ℚ) ^ (l / n)) ^ (q ^ (n.factorization q)) := by
      rw [exists_pow_rat_iff_forall_dvd_of_odd (hq.odd_of_ne_two hqodd).pow
        (pow_pos hq.pos _) hne]
      intro r hr
      obtain ⟨u2, hu2⟩ : q ^ (l.factorization q - n.factorization q) ∣ l / n :=
        (hq.pow_dvd_iff_le_factorization hl_n).mpr (by rw [hdivn])
      haveI : Fact r.Prime := ⟨hr⟩
      rw [padicValRat.pow, padicValRat.pow]
      refine ⟨(u2 : ℤ) * padicValRat r (k : ℚ), ?_⟩
      have hu2z : ((l / n : ℕ) : ℤ) =
          (q : ℤ) ^ (l.factorization q - n.factorization q) * (u2 : ℤ) := by
        exact_mod_cast hu2
      have hpowz : (q : ℤ) ^ (l.factorization q) =
          (q : ℤ) ^ (l.factorization q - n.factorization q) *
            (q : ℤ) ^ (n.factorization q) := by
        rw [← pow_add, Nat.sub_add_cancel hB_le]
      rw [hu2z]
      push_cast
      rw [hpowz]
      ring
    obtain ⟨y, hy⟩ := hex
    obtain ⟨c, hc⟩ : ∃ x : Fcyc m n k, x ^ (q ^ (l.factorization q)) =
        algebraMap ℚ (Fcyc m n k) (((k : ℚ) ^ (l / n)) ^ (q ^ (n.factorization q))) :=
      (exists_pow_prime_pow_cyclotomic_iff hq hqodd h2lpos
        hqpow_dvd_2l hne).mpr ⟨y, hy⟩
    refine ⟨c, ?_⟩
    rw [pow_zero, mul_one, ← map_pow, ← hc]
  -- the `β`-order is minimal: valuations at `r₀` force `q^B ∣ t`
  have hβmin : ∀ t : ℕ, 0 < t →
      (∃ i : ℕ, i < q ^ (l.factorization q) ∧ ∃ c : Fcyc m n k,
        (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) ^ t =
          c ^ (q ^ (l.factorization q)) *
            (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ^ i) →
      q ^ (n.factorization q) ∣ t := by
    intro t _ht0 hdep
    obtain ⟨i, _hi, c, hc⟩ := hdep
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have hne3 : ((k : ℚ) ^ (l / n)) ^ t / ((4 : ℚ) ^ (l / m)) ^ i ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hkne) (pow_ne_zero _ h4ne)
    have hex3 : ∃ d : ℚ, d ^ (q ^ (l.factorization q)) =
        ((k : ℚ) ^ (l / n)) ^ t / ((4 : ℚ) ^ (l / m)) ^ i := by
      have hFc : ∃ x : Fcyc m n k, x ^ (q ^ (l.factorization q)) =
          algebraMap ℚ (Fcyc m n k)
            (((k : ℚ) ^ (l / n)) ^ t / ((4 : ℚ) ^ (l / m)) ^ i) := by
        refine ⟨c, ?_⟩
        have hne' : algebraMap ℚ (Fcyc m n k) (((4 : ℚ) ^ (l / m)) ^ i) ≠ 0 :=
          (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr
            (pow_ne_zero _ h4ne)
        rw [map_div₀, eq_div_iff hne']
        simp only [← map_pow] at hc
        exact hc.symm
      exact (exists_pow_prime_pow_cyclotomic_iff hq hqodd h2lpos
        hqpow_dvd_2l hne3).mp hFc
    obtain ⟨d, hd⟩ := hex3
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_pos hq.pos _).ne'] at hd
      exact hne3 hd.symm
    have hd2 : (k : ℚ) ^ ((l / n) * t) =
        d ^ (q ^ (l.factorization q)) * ((4 : ℚ) ^ (l / m)) ^ i := by
      rw [hd, div_mul_cancel₀ _ (pow_ne_zero _ h4ne), ← pow_mul]
    obtain ⟨r₀, hr₀p, hr₀2, hr₀ndvd⟩ := hr
    haveI : Fact r₀.Prime := ⟨hr₀p⟩
    have hval : ((q ^ (l.factorization q) : ℕ) : ℤ) ∣
        ((l / n : ℕ) : ℤ) * (t : ℤ) * padicValRat r₀ (k : ℚ) := by
      have h1 : padicValRat r₀ ((k : ℚ) ^ ((l / n) * t)) =
          padicValRat r₀
            (d ^ (q ^ (l.factorization q)) * ((4 : ℚ) ^ (l / m)) ^ i) := by
        rw [hd2]
      rw [padicValRat.pow,
        padicValRat.mul (pow_ne_zero _ hd0) (pow_ne_zero _ h4ne),
        padicValRat.pow, padicValRat.pow, padicValRat.pow,
        padicValRat_four_eq_zero hr₀p hr₀2] at h1
      simp only [nsmul_eq_mul, mul_zero, add_zero] at h1
      push_cast at h1
      refine ⟨padicValRat r₀ d, ?_⟩
      push_cast
      linear_combination h1
    have hvalN : q ^ (l.factorization q) ∣
        (l / n) * t * (padicValRat r₀ (k : ℚ)).natAbs := by
      have h3 : ((q ^ (l.factorization q) : ℕ) : ℤ) ∣
          (((l / n) * t * (padicValRat r₀ (k : ℚ)).natAbs : ℕ) : ℤ) := by
        push_cast
        push_cast at hval
        by_cases hv : 0 ≤ padicValRat r₀ (k : ℚ)
        · rw [abs_of_nonneg hv]
          exact hval
        · rw [abs_of_neg (lt_of_not_ge hv), mul_neg]
          exact dvd_neg.mpr hval
      exact Int.natCast_dvd_natCast.mp h3
    have hqdvd_v0 : ¬ q ∣ (padicValRat r₀ (k : ℚ)).natAbs := by
      intro hdvdq
      apply hr₀ndvd
      have hcast : (q : ℤ) ∣ ((padicValRat r₀ (k : ℚ)).natAbs : ℤ) :=
        Int.natCast_dvd_natCast.mpr hdvdq
      by_cases hv : 0 ≤ padicValRat r₀ (k : ℚ)
      · rwa [Int.natAbs_of_nonneg hv] at hcast
      · have hneg : ((padicValRat r₀ (k : ℚ)).natAbs : ℤ) =
            -padicValRat r₀ (k : ℚ) := by
          rw [← Int.natAbs_neg,
            Int.natAbs_of_nonneg (by omega : (0 : ℤ) ≤ -padicValRat r₀ (k : ℚ))]
        rw [hneg] at hcast
        exact dvd_neg.mp hcast
    have hcop_v0 : Nat.Coprime (q ^ (l.factorization q))
        (padicValRat r₀ (k : ℚ)).natAbs :=
      (hq.coprime_iff_not_dvd.mpr hqdvd_v0).pow_left _
    have hu2 : ∃ u : ℕ, l / n = q ^ (l.factorization q - n.factorization q) * u ∧
        ¬ q ∣ u := by
      obtain ⟨u, hu⟩ : q ^ (l.factorization q - n.factorization q) ∣ l / n :=
        (hq.pow_dvd_iff_le_factorization hl_n).mpr (by rw [hdivn])
      refine ⟨u, hu, ?_⟩
      intro hqu
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hu
        exact hl_n hu
      have hpos := hq.factorization_pos_of_dvd hu0 hqu
      have hfactu : u.factorization q = 0 := by
        have hudef : u = (l / n) / q ^ (l.factorization q - n.factorization q) := by
          rw [hu, Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]
        rw [hudef, Nat.factorization_div ⟨u, hu⟩]
        simp [Finsupp.tsub_apply, hdivn, Nat.factorization_pow_self hq,
          Nat.Prime.factorization_self hq]
      omega
    obtain ⟨u2, hu2eq, hqu2⟩ := hu2
    have hcop_u2 : Nat.Coprime (q ^ (l.factorization q)) u2 :=
      (hq.coprime_iff_not_dvd.mpr hqu2).pow_left _
    have hstep1 : q ^ (l.factorization q) ∣ (l / n) * t :=
      hcop_v0.dvd_of_dvd_mul_right hvalN
    have hstep2 : q ^ (l.factorization q) ∣
        q ^ (l.factorization q - n.factorization q) * t := by
      apply hcop_u2.dvd_of_dvd_mul_right
      rw [hu2eq] at hstep1
      rwa [show (q ^ (l.factorization q - n.factorization q) * u2) * t =
          (q ^ (l.factorization q - n.factorization q) * t) * u2 from by ring] at hstep1
    have hpow_rw : q ^ (l.factorization q) =
        q ^ (l.factorization q - n.factorization q) * q ^ (n.factorization q) := by
      rw [← pow_add, Nat.sub_add_cancel hB_le]
    rw [hpow_rw] at hstep2
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos _) hstep2
  -- convert the relative order from `F⟮α⟯` to `F` via DescentPP
  have hset_eq : {t : ℕ | 0 < t ∧ ∃ x : IntermediateField.adjoin (Fcyc m n k)
        {alphaK m n k ^ (2 * l / q ^ (l.factorization q))},
        x ^ (q ^ (l.factorization q)) =
          (algebraMap (Fcyc m n k)
            (IntermediateField.adjoin (Fcyc m n k)
              {alphaK m n k ^ (2 * l / q ^ (l.factorization q))})
            (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)))) ^ t} =
      {t : ℕ | 0 < t ∧ ∃ i : ℕ, i < q ^ (l.factorization q) ∧ ∃ c : Fcyc m n k,
        (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) ^ t =
          c ^ (q ^ (l.factorization q)) *
            (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ^ i} := by
    ext t
    constructor
    · rintro ⟨ht, y, hy⟩
      refine ⟨ht, ?_⟩
      have hy' : y ^ (q ^ (l.factorization q)) =
          algebraMap (Fcyc m n k)
            (IntermediateField.adjoin (Fcyc m n k)
              {alphaK m n k ^ (2 * l / q ^ (l.factorization q))})
            ((algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) ^ t) := by
        have h := hy
        rw [← map_pow] at h
        exact h
      exact exists_pow_eq_mul_pow_of_mem_adjoin_pow hq hs_pos h4ne'
        (pow_ne_zero _ hkne') (ζF ^ (2 * l / q ^ (l.factorization q))) hζ
        hαint' hαpow hy'
    · rintro ⟨ht, i, hi, c, hc⟩
      set α1ad : IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * l / q ^ (l.factorization q))} :=
        ⟨alphaK m n k ^ (2 * l / q ^ (l.factorization q)),
          IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ with hα1addef
      have hα1adpow : α1ad ^ (q ^ (l.factorization q)) =
          algebraMap (Fcyc m n k)
            (IntermediateField.adjoin (Fcyc m n k)
              {alphaK m n k ^ (2 * l / q ^ (l.factorization q))})
            (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) := by
        apply Subtype.ext
        show (alphaK m n k ^ (2 * l / q ^ (l.factorization q))) ^
            (q ^ (l.factorization q)) =
          algebraMap (Fcyc m n k) (KMN m n k)
            (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m)))
        exact hαpow
      refine ⟨ht, algebraMap (Fcyc m n k) _ c * α1ad ^ i, ?_⟩
      calc (algebraMap (Fcyc m n k) _ c * α1ad ^ i) ^ (q ^ (l.factorization q))
          = algebraMap (Fcyc m n k) _ (c ^ (q ^ (l.factorization q))) *
              (algebraMap (Fcyc m n k) _
                (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m)))) ^ i := by
            rw [mul_pow, ← map_pow, pow_right_comm, hα1adpow]
        _ = algebraMap (Fcyc m n k) _
              ((algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) ^ t) := by
            rw [← map_pow, ← map_mul, ← hc]
        _ = (algebraMap (Fcyc m n k) _
              (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)))) ^ t :=
            (map_pow ..)
  have hsInf2 : sInf {t : ℕ | 0 < t ∧ ∃ x : IntermediateField.adjoin (Fcyc m n k)
        {alphaK m n k ^ (2 * l / q ^ (l.factorization q))},
        x ^ (q ^ (l.factorization q)) =
          (algebraMap (Fcyc m n k)
            (IntermediateField.adjoin (Fcyc m n k)
              {alphaK m n k ^ (2 * l / q ^ (l.factorization q))})
            (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)))) ^ t} =
      q ^ (n.factorization q) := by
    rw [hset_eq]
    have hmemB : q ^ (n.factorization q) ∈
        {t : ℕ | 0 < t ∧ ∃ i : ℕ, i < q ^ (l.factorization q) ∧ ∃ c : Fcyc m n k,
          (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) ^ t =
            c ^ (q ^ (l.factorization q)) *
              (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ^ i} :=
      ⟨pow_pos hq.pos _, hβmem⟩
    apply le_antisymm
    · exact Nat.sInf_le hmemB
    · apply le_csInf ⟨q ^ (n.factorization q), hmemB⟩
      intro t ht
      exact Nat.le_of_dvd ht.1 (hβmin t ht.1 ht.2)
  rw [finrank_adjoin_pair_pow (pow_pos hq.pos _) h4ne' hkne'
    (ζF ^ (2 * l / q ^ (l.factorization q))) hζ hαint' hβint' hαpow hβpow,
    hαdeg, hsInf2, ← pow_add]

/-- **Odd-part product identity (general).** The product over odd
primes dividing `l = lcm(m,n)` of `q^(v_q(m) + v_q(n))` equals
`oddPart(m) · oddPart(n)`.  Squarefree specialization is
Phase 69's `prod_odd_primeFactors_erase_two_eq` body
`l_odd · gcd_odd` (since then `v_q(m)+v_q(n) = 1 + [q ∣ gcd]`). -/
theorem prod_odd_primeFactors_erase_two_pow_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (∏ q ∈ ((Nat.lcm m n).primeFactors.erase 2),
      q ^ (m.factorization q + n.factorization q)) =
    oddPart m * oddPart n := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hoddPart_eq : ∀ x : ℕ, x ≠ 0 →
      oddPart x = ∏ q ∈ x.primeFactors.erase 2, q ^ (x.factorization q) := by
    intro x hx
    have hprod : ∏ q ∈ x.factorization.support, q ^ (x.factorization q) = x :=
      Nat.prod_factorization_pow_eq_self hx
    rw [Nat.support_factorization] at hprod
    by_cases h2mem : 2 ∈ x.primeFactors
    · have hprodeq : x = 2 ^ (x.factorization 2) *
          ∏ q ∈ x.primeFactors.erase 2, q ^ (x.factorization q) := by
        nth_rewrite 1 [← hprod]
        exact (Finset.mul_prod_erase x.primeFactors
          (fun q => q ^ (x.factorization q)) h2mem).symm
      show x / 2 ^ (x.factorization 2) = _
      nth_rewrite 1 [hprodeq]
      rw [Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)]
    · have hfact2 : x.factorization 2 = 0 := by
        by_contra hne
        have hmem : 2 ∈ x.factorization.support := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hmem
        exact h2mem hmem
      show x / 2 ^ (x.factorization 2) = _
      rw [hfact2, Finset.erase_eq_of_notMem h2mem]
      simp [hprod]
  have hsub : ∀ {x y : ℕ}, y ≠ 0 → x ∣ y →
      x.primeFactors.erase 2 ⊆ y.primeFactors.erase 2 := by
    intro x y hy hdvd q hq
    rw [Finset.mem_erase] at hq ⊢
    refine ⟨hq.1, ?_⟩
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hq.2.1, dvd_trans hq.2.2.1 hdvd, hy⟩
  have hzero : ∀ {x q : ℕ}, q ∉ x.primeFactors → x.factorization q = 0 := by
    intro x q hq
    by_contra hne
    have hmem : q ∈ x.factorization.support := Finsupp.mem_support_iff.mpr hne
    rw [Nat.support_factorization] at hmem
    exact hq hmem
  have hprod_m : (∏ q ∈ (Nat.lcm m n).primeFactors.erase 2, q ^ (m.factorization q)) =
      ∏ q ∈ m.primeFactors.erase 2, q ^ (m.factorization q) :=
    (Finset.prod_subset (hsub hl_ne (Nat.dvd_lcm_left m n)) (fun q hq hqnot => by
      have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
      have hqpf : q ∉ m.primeFactors := fun h => hqnot (Finset.mem_erase.mpr ⟨hq2, h⟩)
      rw [hzero hqpf, pow_zero])).symm
  have hprod_n : (∏ q ∈ (Nat.lcm m n).primeFactors.erase 2, q ^ (n.factorization q)) =
      ∏ q ∈ n.primeFactors.erase 2, q ^ (n.factorization q) :=
    (Finset.prod_subset (hsub hl_ne (Nat.dvd_lcm_right m n)) (fun q hq hqnot => by
      have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
      have hqpf : q ∉ n.primeFactors := fun h => hqnot (Finset.mem_erase.mpr ⟨hq2, h⟩)
      rw [hzero hqpf, pow_zero])).symm
  rw [hoddPart_eq m hm, hoddPart_eq n hn, ← hprod_m, ← hprod_n, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q _
  rw [pow_add]

/-- **Bézout exponents gcd (general).** For general `m, n ≠ 0`,
the exponents `e_q = 2l / q^(v_q(2l))` over `q ∣ 2l` have
gcd `1` (Phase 69's `gcd_two_mul_lcm_exponents_eq_one`
generalized from squarefree exponents `2l/q` to prime-power
exponents `2l/q^(v_q(2l))`). -/
theorem gcd_two_mul_lcm_exponents_general {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (2 * Nat.lcm m n).primeFactors.gcd
        (fun q => 2 * Nat.lcm m n / q ^ ((2 * Nat.lcm m n).factorization q)) = 1 := by
  classical
  set l := Nat.lcm m n with hldef
  set S := (2 * l).primeFactors with hSdef
  set e : ℕ → ℕ := fun q => 2 * l / q ^ ((2 * l).factorization q) with hedef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hN_ne : 2 * l ≠ 0 := by positivity
  have hnot_dvd : ∀ {p : ℕ}, p.Prime → p ∣ 2 * l → ¬ p ∣ e p := by
    intro p hp hpl hdvd
    have hpow_dvd : p ^ ((2 * l).factorization p) ∣ 2 * l := Nat.ordProj_dvd (2 * l) p
    have hdiv_ne : e p ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (by positivity) hpow_dvd) (pow_pos hp.pos _)).ne'
    have hpos : 0 < (e p).factorization p := hp.factorization_pos_of_dvd hdiv_ne hdvd
    have hfact0 : (e p).factorization p = 0 := by
      show (2 * l / p ^ ((2 * l).factorization p)).factorization p = 0
      rw [Nat.factorization_div hpow_dvd, Finsupp.tsub_apply,
        Nat.factorization_pow_self hp, Nat.sub_self]
    omega
  have h2mem : 2 ∈ S :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 l, hN_ne⟩
  by_contra hne
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpe2 : p ∣ e 2 := dvd_trans hpdvd (Finset.gcd_dvd h2mem)
  have hpl : p ∣ 2 * l := by
    have h2dvd : e 2 ∣ 2 * l :=
      Nat.div_dvd_of_dvd (Nat.ordProj_dvd (2 * l) 2)
    exact dvd_trans hpe2 h2dvd
  have hpmem : p ∈ S :=
    Nat.mem_primeFactors.mpr ⟨hpprime, hpl, hN_ne⟩
  have hpep : p ∣ e p := dvd_trans hpdvd (Finset.gcd_dvd hpmem)
  exact hnot_dvd hpprime hpl hpep

/-- **Pair degree with descended relative order (prime-power
exponent).** `[F⟮α,β⟯:F] = ord_F(a₁) · ord'(a₂)` where the
second factor is the least `t > 0` with `a₂^t = c^(q^s)·a₁^i`
in `F` (DescentPP converts the relative order over `F⟮α⟯` to
this `F`-predicate). -/
theorem finrank_adjoin_pair_pow_descent {F E : Type*} [Field F] [Field E] [Algebra F E]
    {q s : ℕ} (hq : q.Prime) (hs : 0 < s) {a1 a2 : F} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η (q ^ s))
    {α β : E} (hαint : IsIntegral F α) (hβint : IsIntegral F β)
    (hαN : α ^ (q ^ s) = algebraMap F E a1) (hβN : β ^ (q ^ s) = algebraMap F E a2) :
    Module.finrank F (IntermediateField.adjoin F {α, β}) =
      sInf {t : ℕ | 0 < t ∧ ∃ x : F, x ^ (q ^ s) = a1 ^ t} *
        sInf {t : ℕ | 0 < t ∧ ∃ i : ℕ, i < q ^ s ∧ ∃ c : F,
          a2 ^ t = c ^ (q ^ s) * a1 ^ i} := by
  classical
  have hN : 0 < q ^ s := pow_pos hq.pos s
  have hαdeg : Module.finrank F (IntermediateField.adjoin F {α}) =
      sInf {t : ℕ | 0 < t ∧ ∃ x : F, x ^ (q ^ s) = a1 ^ t} :=
    finrank_adjoin_radical hαint hαN hN ha1 η hη
  have hset_eq : {t : ℕ | 0 < t ∧ ∃ x : IntermediateField.adjoin F {α},
        x ^ (q ^ s) = (algebraMap F (IntermediateField.adjoin F {α}) a2) ^ t} =
      {t : ℕ | 0 < t ∧ ∃ i : ℕ, i < q ^ s ∧ ∃ c : F,
        a2 ^ t = c ^ (q ^ s) * a1 ^ i} := by
    ext t
    constructor
    · rintro ⟨ht, y, hy⟩
      refine ⟨ht, ?_⟩
      have hy' : y ^ (q ^ s) =
          algebraMap F (IntermediateField.adjoin F {α}) (a2 ^ t) := by
        have h := hy
        rw [← map_pow] at h
        exact h
      exact exists_pow_eq_mul_pow_of_mem_adjoin_pow hq hs ha1
        (pow_ne_zero _ ha2) η hη hαint hαN hy'
    · rintro ⟨ht, i, hi, c, hc⟩
      set α1ad : IntermediateField.adjoin F {α} :=
        ⟨α, IntermediateField.subset_adjoin F _ (Set.mem_singleton α)⟩ with hα1addef
      have hα1adpow : α1ad ^ (q ^ s) =
          algebraMap F (IntermediateField.adjoin F {α}) a1 := by
        apply Subtype.ext
        show α ^ (q ^ s) = algebraMap F E a1
        exact hαN
      refine ⟨ht, algebraMap F _ c * α1ad ^ i, ?_⟩
      calc (algebraMap F _ c * α1ad ^ i) ^ (q ^ s)
          = algebraMap F _ (c ^ (q ^ s)) *
              (algebraMap F _ a1) ^ i := by
            rw [mul_pow, ← map_pow, pow_right_comm, hα1adpow]
        _ = algebraMap F _ (a2 ^ t) := by
            rw [← map_pow, ← map_mul, ← hc]
        _ = (algebraMap F _ a2) ^ t := (map_pow ..)
  rw [finrank_adjoin_pair_pow hN ha1 ha2 η hη hαint hβint hαN hβN, hαdeg, hset_eq]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Odd product assembly (general `m, n`).** For general
`m, n ≠ 0` and `k ≠ 0` with the odd-prime valuation hypothesis
`hr`, `[K_{m,n} : Fcyc]` is the `2`-step degree `d₂` (stated as
the finrank over `Fcyc⟮α^e₂, β^e₂⟯`, `e₂ = 2l/2^s`,
`s = v₂(2l)`; no closed form for `d₂` at general `s` is claimed)
times `oddPart(m) · oddPart(n)`.  This is Phase 69's
`finrank_fcyc_KMN_eq_d2_mul_odd_prod` with squarefreeness
removed: prime-power Bézout exponents (general gcd lemma),
prime-power odd steps (`q^(A+B)`), and the general odd-part
product identity. -/
theorem finrank_fcyc_KMN_eq_general {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank (Fcyc m n k) (KMN m n k) =
      Module.finrank (Fcyc m n k)
          (IntermediateField.adjoin (Fcyc m n k)
            {alphaK m n k ^ (2 * Nat.lcm m n /
                2 ^ ((2 * Nat.lcm m n).factorization 2)),
             betaK m n k ^ (2 * Nat.lcm m n /
                2 ^ ((2 * Nat.lcm m n).factorization 2))}) *
        (oddPart m * oddPart n) := by
  classical
  set l := Nat.lcm m n with hldef
  set s := (2 * l).factorization 2 with hsdef
  set e2 := 2 * l / 2 ^ s with he2def
  set S := (2 * l).primeFactors with hSdef
  set e : ℕ → ℕ := fun q => 2 * l / q ^ ((2 * l).factorization q) with hedef
  set d : ℕ → ℕ := fun q => if q = 2 then
      Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ e2, betaK m n k ^ e2})
    else q ^ (m.factorization q + n.factorization q) with hddef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hN_ne : 2 * l ≠ 0 := by positivity
  have hfact_eq_l : ∀ p : ℕ, l.factorization p =
      max (m.factorization p) (n.factorization p) := by
    intro p
    rw [hldef, Nat.factorization_lcm hm hn]
    simp [Finsupp.sup_apply]
  have h2mem : 2 ∈ S :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 l, hN_ne⟩
  have hprime_of_mem : ∀ {q : ℕ}, q ∈ S → q.Prime :=
    fun hq => Nat.prime_of_mem_primeFactors hq
  have hdvd_l_of_mem : ∀ {q : ℕ}, q ∈ S → q ≠ 2 → q ∣ l := by
    intro q hq hq2
    have hqprime : q.Prime := hprime_of_mem hq
    have hqN : q ∣ 2 * l := Nat.dvd_of_mem_primeFactors hq
    rcases (hqprime.dvd_mul.mp hqN) with h | h
    · exfalso
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp h)
    · exact h
  have he2val : e 2 = e2 := by simp [hedef, he2def, hsdef]
  have hd2val : d 2 = Module.finrank (Fcyc m n k)
      (IntermediateField.adjoin (Fcyc m n k)
        {alphaK m n k ^ e2, betaK m n k ^ e2}) := by
    simp [hddef]
  have hdodd : ∀ {q : ℕ}, q ≠ 2 →
      d q = q ^ (m.factorization q + n.factorization q) := by
    intro q hq
    simp [hddef, hq]
  have hNfact_odd : ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      (2 * l).factorization p = l.factorization p := by
    intro p hp hp2
    have h2fact : (2 : ℕ).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    rw [Nat.factorization_mul (by norm_num) hl_ne]
    simp [h2fact]
  -- generators are nonzero
  have hα0 : alphaK m n k ≠ 0 := by
    intro h0
    have hpow : alphaK m n k ^ (2 * m) = 4 := alphaK_pow hm k
    rw [h0, zero_pow (Nat.mul_ne_zero (by norm_num) hm)] at hpow
    norm_num at hpow
  have hβ0 : betaK m n k ≠ 0 := by
    intro h0
    have hpow : betaK m n k ^ (2 * n) = ((k : ℤ) : KMN m n k) := betaK_pow hn hk
    rw [h0, zero_pow (Nat.mul_ne_zero (by norm_num) hn)] at hpow
    have hkKMN : ((k : ℤ) : KMN m n k) ≠ 0 := by exact_mod_cast hk
    exact hkKMN hpow.symm
  -- Bézout combination of the exponents
  have hgcd_e : S.gcd e = 1 := gcd_two_mul_lcm_exponents_general hm hn
  have hbez : ∃ u : ℕ → ℤ, ∑ i ∈ S, u i * (e i : ℤ) = 1 := by
    obtain ⟨u, hu⟩ := exists_sum_mul_eq_gcd S e
    rw [hgcd_e] at hu
    exact ⟨u, by simpa using hu⟩
  -- step degrees
  have hd_step : ∀ i ∈ S,
      Module.finrank (Fcyc m n k)
          (IntermediateField.adjoin (Fcyc m n k) {alphaK m n k ^ (e i), betaK m n k ^ (e i)}) =
        d i := by
    intro i hi
    have hiprime : i.Prime := hprime_of_mem hi
    by_cases hi2 : i = 2
    · subst hi2
      rw [he2val, hd2val]
    · have hql : i ∣ l := hdvd_l_of_mem hi hi2
      have hei : e i = 2 * l / i ^ (l.factorization i) := by
        simp only [hedef, hNfact_odd hiprime hi2]
      rw [hei, hdodd hi2]
      exact finrank_step_odd_prime_pow hm hn hk hiprime hi2 hql
        (hr i hiprime hi2 hql)
  -- coprimality of `d 2` with odd primes
  have hdvd2 : Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ e2, betaK m n k ^ e2}) ∣ 2 ^ (2 * s) :=
    finrank_two_step_dvd_pow_two hm hn hk
  have hd2_coprime : ∀ {q : ℕ}, q.Prime → q ≠ 2 → Nat.Coprime (d 2) q := by
    intro q hq hq2
    rw [hd2val]
    have hnotdvd : ¬ q ∣ 2 ^ (2 * s) := by
      intro hd
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
    have hcop1 : Nat.Coprime (2 ^ (2 * s)) (q ^ 1) :=
      hq.coprime_pow_of_not_dvd hnotdvd
    rw [pow_one] at hcop1
    exact Nat.Coprime.of_dvd_left hdvd2 hcop1
  have hexp_pos : ∀ {q : ℕ}, q.Prime → q ≠ 2 → q ∣ l →
      0 < m.factorization q + n.factorization q := by
    intro q hq _ hql
    have hpos : 0 < l.factorization q := hq.factorization_pos_of_dvd hl_ne hql
    rw [hfact_eq_l q] at hpos
    omega
  -- pairwise coprimality of step degrees
  have hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (d i) (d j) := by
    intro i hi j hj hij
    have hiprime : i.Prime := hprime_of_mem hi
    have hjprime : j.Prime := hprime_of_mem hj
    by_cases hi2 : i = 2
    · subst hi2
      have hj2 : j ≠ 2 := Ne.symm hij
      rw [hdodd hj2, Nat.coprime_pow_right_iff
        (hexp_pos hjprime hj2 (hdvd_l_of_mem hj hj2))]
      exact hd2_coprime hjprime hj2
    · by_cases hj2 : j = 2
      · subst hj2
        rw [hdodd hi2, Nat.coprime_pow_left_iff
          (hexp_pos hiprime hi2 (hdvd_l_of_mem hi hi2))]
        exact (hd2_coprime hiprime hi2).symm
      · rw [hdodd hi2, hdodd hj2]
        exact Nat.coprime_pow_primes _ _ hiprime hjprime hij
  -- product formula over the adjoin, then transport to KMN
  have hpair := finrank_adjoin_pair_eq_prod hα0 hβ0 hbez hd_step hcop
  have hadjtopKMN := adjoin_fcyc_alphaK_betaK_eq_top hm hn hk
  rw [hadjtopKMN, IntermediateField.finrank_top'] at hpair
  -- split the product at `2`
  have hS_eq_insert : S = insert 2 l.primeFactors := by
    rw [hSdef, Nat.primeFactors_mul (by norm_num) hl_ne,
      Nat.Prime.primeFactors Nat.prime_two]
    simp
  have hS_erase : S.erase 2 = l.primeFactors.erase 2 := by
    rw [hS_eq_insert]
    ext q
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Or.inr h2⟩
  have hprod_split : (∏ i ∈ S, d i) =
      Module.finrank (Fcyc m n k)
          (IntermediateField.adjoin (Fcyc m n k)
            {alphaK m n k ^ e2, betaK m n k ^ e2}) *
        ∏ q ∈ (l.primeFactors.erase 2),
          q ^ (m.factorization q + n.factorization q) := by
    calc (∏ i ∈ S, d i) = d 2 * ∏ i ∈ S.erase 2, d i :=
          (Finset.mul_prod_erase S d h2mem).symm
      _ = Module.finrank (Fcyc m n k)
              (IntermediateField.adjoin (Fcyc m n k)
                {alphaK m n k ^ e2, betaK m n k ^ e2}) *
            ∏ i ∈ S.erase 2, i ^ (m.factorization i + n.factorization i) := by
          rw [hd2val]
          congr 1
          apply Finset.prod_congr rfl
          intro i hi
          have hi2 : i ≠ 2 := (Finset.mem_erase.mp hi).1
          rw [hdodd hi2]
      _ = Module.finrank (Fcyc m n k)
              (IntermediateField.adjoin (Fcyc m n k)
                {alphaK m n k ^ e2, betaK m n k ^ e2}) *
            ∏ q ∈ (l.primeFactors.erase 2),
              q ^ (m.factorization q + n.factorization q) := by
          rw [hS_erase]
  rw [hpair, hprod_split]
  congr 1
  exact prod_odd_primeFactors_erase_two_pow_eq hm hn

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Abstract two-step formula (general `s₂`).** The `2`-part
degree `d₂` at arbitrary `s₂ = v₂(2l)` is the product of the
`a₁`-order and the relative `a₂`-order predicates over `Fcyc`
(via `finrank_adjoin_pair_pow_descent` at `q = 2`).  For
`s₂ ≤ 2` these evaluate to the Phase 70/73 values (see
corollaries below); for `s₂ ≥ 3` they are the named-predicate
residuals. -/
theorem finrank_twoStep_general {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)] :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2)),
           betaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2))}) =
      sInf {t : ℕ | 0 < t ∧ ∃ x : Fcyc m n k,
          x ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) =
            (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ t} *
        sInf {t : ℕ | 0 < t ∧ ∃ i : ℕ,
          i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧ ∃ c : Fcyc m n k,
            (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ t =
              c ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) *
                (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i} := by
  classical
  set l := Nat.lcm m n with hldef
  set s := (2 * l).factorization 2 with hsdef
  set e2 := 2 * l / 2 ^ s with he2def
  set A : KMN m n k := alphaK m n k ^ e2 with hAdef
  set B : KMN m n k := betaK m n k ^ e2 with hBdef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hN_ne : 2 * l ≠ 0 := by positivity
  have h2pow_dvd : 2 ^ s ∣ 2 * l := Nat.ordProj_dvd (2 * l) 2
  have he2mul : e2 * 2 ^ s = 2 * l := Nat.div_mul_cancel h2pow_dvd
  have hs_pos : 0 < s :=
    Nat.prime_two.factorization_pos_of_dvd hN_ne (dvd_mul_right 2 l)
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
  exact finrank_adjoin_pair_pow_descent Nat.prime_two hs_pos h4neF hkneF
    (ζF ^ e2) hη hAint hBint hApow hBpow

/-- **Headline: general degree formula.** For general
`m, n ≠ 0`, `k ≠ 0`, under `hr` (for each odd prime `q ∣ l`, an
odd prime `r₀` with `q ∤ v_{r₀}(k)`):
`[K_{m,n} : ℚ] = φ(2l) · oddPart(m) · oddPart(n) · d₂` with
`d₂` the two-step finrank (named-predicate form
`finrank_twoStep_general`; explicit arithmetic for
`v₂(2l) ≤ 2` by the corollaries below).  This removes the
squarefree hypotheses from Phase 73's `finrank_KMN_eq_arithComplete`
odd part `l_odd · gcd_odd = oddPart(m) · oddPart(n)`. -/
theorem finrank_KMN_eq_general {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient * oddPart m * oddPart n *
        Module.finrank (Fcyc m n k)
          (IntermediateField.adjoin (Fcyc m n k)
            {alphaK m n k ^ (2 * Nat.lcm m n /
                2 ^ ((2 * Nat.lcm m n).factorization 2)),
             betaK m n k ^ (2 * Nat.lcm m n /
                2 ^ ((2 * Nat.lcm m n).factorization 2))}) := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  haveI : NeZero (2 * Nat.lcm m n) := ⟨mul_ne_zero (by norm_num) hl_ne⟩
  haveI : IsCyclotomicExtension {2 * Nat.lcm m n} ℚ (Fcyc m n k) :=
    isCyclotomicExtension_fcyc hm hn k
  rw [← Module.finrank_mul_finrank ℚ (Fcyc m n k) (KMN m n k),
    IsCyclotomicExtension.Rat.finrank (2 * Nat.lcm m n) (Fcyc m n k),
    finrank_fcyc_KMN_eq_general hm hn hk hr]
  ring

/-- **`s₂ = 1` recovery.** At `(2l).factorization 2 = 1` the
two-step degree equals Phase 73's `d2arith` (Phase 70's `s = 1`
evaluation plus unconditional (T-sq); no squarefreeness was
used anywhere). -/
theorem finrank_twoStep_eq_d2arith_of_factorization_two_eq_one {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hs1 : (2 * Nat.lcm m n).factorization 2 = 1) :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2)),
           betaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2))}) =
      d2arith m n k := by
  rw [finrank_two_step_eq_of_factorization_two_eq_one hm hn hk hs1]
  have hd2 : d2arith m n k =
      (if (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n then 1 else 2) := by
    unfold d2arith
    rw [ite_eq_left hs1]
  rw [hd2]
  have htsq := exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond (k := k) hm hn hk
  simp only [htsq]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **`s₂ = 2` recovery.** At `(2l).factorization 2 = 2` the
two-step degree equals Phase 73's `d2arith`.  Proof adapts
Phase 73's case analysis: the first factor conversion
(`√2, √-2 ∈ Fcyc ↔ 8 ∣ 2l`, unconditional (T-sq) via
`exists_sq_two_fcyc_iff`), and `Dep₁`/`Dep₂` evaluations by
parity case.  The only squarefree input in Phase 73 was
`v₂(m), v₂(n) ≤ 1`, which here follows from
`v₂(l) = max(v₂m, v₂n) = 1`. -/
theorem finrank_twoStep_eq_d2arith_of_factorization_two_eq_two {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hs2 : (2 * Nat.lcm m n).factorization 2 = 2) :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2)),
           betaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2))}) =
      d2arith m n k := by
  classical
  rw [finrank_two_step_eq_of_factorization_two_eq_two hm hn hk hs2]
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hsne : ¬ (2 * Nat.lcm m n).factorization 2 = 1 := by
    rw [hs2]; norm_num
  have hd2 : d2arith m n k =
      (if Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n then 1 else 2) *
        d2SecondArith m n k := by
    unfold d2arith
    rw [ite_eq_right hsne]
  rw [hd2]
  have hmul2 : (2 * Nat.lcm m n).factorization 2 =
      1 + (Nat.lcm m n).factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) hl_ne]
    simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
  have hl1 : (Nat.lcm m n).factorization 2 = 1 := by omega
  have h4dvd : 4 ∣ 2 * Nat.lcm m n := by
    have h := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
      (mul_ne_zero (by norm_num) hl_ne)).mpr
      (show 2 ≤ (2 * Nat.lcm m n).factorization 2 by rw [hs2])
    simpa using h
  have hlmax : (Nat.lcm m n).factorization 2 =
      max (m.factorization 2) (n.factorization 2) := by
    rw [Nat.factorization_lcm hm hn]
    simp [Finsupp.sup_apply]
  have hm01 : m.factorization 2 = 0 ∨ m.factorization 2 = 1 := by omega
  have hn01 : n.factorization 2 = 0 ∨ n.factorization 2 = 1 := by omega
  -- first factor: convert `√2, √-2` tests to `8 ∣ 2l`
  have hsq2 : (∃ x : Fcyc m n k, x ^ 2 =
      algebraMap ℚ (Fcyc m n k) (2 : ℚ)) ↔ 8 ∣ 2 * Nat.lcm m n := by
    simpa using exists_sq_two_fcyc_iff twoPartSqNecessity_proved hm hn (k := k)
  have hsqm2 : (∃ x : Fcyc m n k, x ^ 2 =
      algebraMap ℚ (Fcyc m n k) (-2 : ℚ)) ↔ 8 ∣ 2 * Nat.lcm m n := by
    simpa using exists_sq_neg_two_fcyc_iff twoPartSqNecessity_proved hm hn (k := k)
  have hfirst : (if (Even (Nat.lcm m n / m) ∨
        (∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (2 : ℚ)) ∨
        ∃ x : Fcyc m n k, x ^ 2 = algebraMap ℚ (Fcyc m n k) (-2 : ℚ)) then 1 else 2) =
      (if Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n then 1 else 2) := by
    simp only [hsq2, hsqm2, or_self]
  rw [hfirst]
  congr 1
  rcases hm01 with hm0 | hm1 <;> rcases hn01 with hn0 | hn1
  · -- `(0,0)` is impossible at `s = 2`.
    exfalso
    rw [hm0, hn0] at hlmax
    simp at hlmax
    omega
  · -- Case A `(0,1)`: `e_m` even, `e_n` odd.
    have heven_m : Even (Nat.lcm m n / m) :=
      (even_div_iff_factorization_lt hm hl_ne (Nat.dvd_lcm_left m n)).mpr
        (by rw [hm0, hl1]; norm_num)
    have hodd_n : Odd (Nat.lcm m n / n) :=
      Nat.not_even_iff_odd.mp (fun hev =>
        absurd ((even_div_iff_factorization_lt hn hl_ne
          (Nat.dvd_lcm_right m n)).mp hev) (by rw [hn1, hl1]; norm_num))
    have hDep1 := dep1_iff_quarticArith_of_even_odd hm hn hk heven_m hodd_n
      h4dvd
    have hDep2 := dep2_iff_dvd_or_dvd_of_even_odd hm hn hk heven_m hodd_n
    have hsecond : d2SecondArith m n k =
        (if quarticArith (Nat.lcm m n) k then 1
         else if ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
            (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n) then 2
         else 4) := by
      unfold d2SecondArith
      rw [ite_eq_left ⟨heven_m, hodd_n⟩]
    rw [hsecond]
    simp only [hDep1, hDep2]
  · -- Case B `(1,0)`: `e_m` odd, `e_n` even.
    have hodd_m : Odd (Nat.lcm m n / m) :=
      Nat.not_even_iff_odd.mp (fun hev =>
        absurd ((even_div_iff_factorization_lt hm hl_ne
          (Nat.dvd_lcm_left m n)).mp hev) (by rw [hm1, hl1]; norm_num))
    have heven_n : Even (Nat.lcm m n / n) :=
      (even_div_iff_factorization_lt hn hl_ne (Nat.dvd_lcm_right m n)).mpr
        (by rw [hn0, hl1]; norm_num)
    have hDep1 := dep1_iff_dvd_of_odd_even hm hn hk heven_n
    have hDep2true := dep2_of_even (k0 := k) heven_n
    have hsecond : d2SecondArith m n k =
        (if ((quadDisc (sqfInt (k ^ (Nat.lcm m n / n / 2)))).natAbs ∣
              2 * Nat.lcm m n ∨
            (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n / 2))))).natAbs ∣
              2 * Nat.lcm m n ∨
            (quadDisc (sqfInt (k ^ (Nat.lcm m n / n / 2) *
              (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
            (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n / 2) *
              (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣
              2 * Nat.lcm m n) then 1
         else 2) := by
      unfold d2SecondArith
      rw [ite_eq_right (fun h => (Nat.not_even_iff_odd.mpr hodd_m) h.1),
        ite_eq_left ⟨hodd_m, heven_n⟩]
    rw [hsecond]
    simp only [hDep1]
    by_cases ha : ((quadDisc (sqfInt (k ^ (Nat.lcm m n / n / 2)))).natAbs ∣
          2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n / 2))))).natAbs ∣
          2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (k ^ (Nat.lcm m n / n / 2) *
          (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
        (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n / 2) *
          (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n)
    · rw [ite_eq_left ha, ite_eq_left ha]
    · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_left hDep2true]
  · -- Case C `(1,1)`: `e_m`, `e_n` both odd.
    have hodd_m : Odd (Nat.lcm m n / m) :=
      Nat.not_even_iff_odd.mp (fun hev =>
        absurd ((even_div_iff_factorization_lt hm hl_ne
          (Nat.dvd_lcm_left m n)).mp hev) (by rw [hm1, hl1]; norm_num))
    have hodd_n : Odd (Nat.lcm m n / n) :=
      Nat.not_even_iff_odd.mp (fun hev =>
        absurd ((even_div_iff_factorization_lt hn hl_ne
          (Nat.dvd_lcm_right m n)).mp hev) (by rw [hn1, hl1]; norm_num))
    have hDep1 := dep1_iff_quarticArith_or_of_odd_odd hm hn hk hodd_m hodd_n
      h4dvd
    have hDep2 := dep2_iff_dvd_of_odd_odd hm hn hk hodd_n
    have hsecond : d2SecondArith m n k =
        (if (quarticArith (Nat.lcm m n) k ∨
            quarticArith (Nat.lcm m n) (4 * k)) then 1
         else if ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
            (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n ∨
            (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
              (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
            (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
              (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣
              2 * Nat.lcm m n) then 2
         else 4) := by
      unfold d2SecondArith
      rw [ite_eq_right (fun h => (Nat.not_even_iff_odd.mpr hodd_m) h.1),
        ite_eq_right (fun h => (Nat.not_even_iff_odd.mpr hodd_n) h.2),
        ite_eq_left ⟨hodd_m, hodd_n⟩]
    rw [hsecond]
    simp only [hDep1, hDep2]

/-- **Headline at `v₂(2l) ≤ 2`: fully arithmetic general
formula.** For general `m, n ≠ 0` with `(2l).factorization 2 ≤ 2`
(which forces `v₂(m), v₂(n) ≤ 1`), under `hr`:
`[K_{m,n} : ℚ] = φ(2l) · oddPart(m) · oddPart(n) · d2arith`.
For `(2l).factorization 2 ≥ 3`, use `finrank_KMN_eq_general`
with the named-predicate two-step form
`finrank_twoStep_general`. -/
theorem finrank_KMN_eq_d2arith_general {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ))
    (hsle : (2 * Nat.lcm m n).factorization 2 ≤ 2) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arith m n k := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hsge : 1 ≤ (2 * Nat.lcm m n).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (mul_ne_zero (by norm_num) hl_ne)
      (dvd_mul_right 2 _)
  rw [finrank_KMN_eq_general hm hn hk hr]
  rcases (by omega : (2 * Nat.lcm m n).factorization 2 = 1 ∨
      (2 * Nat.lcm m n).factorization 2 = 2) with hs | hs
  · rw [finrank_twoStep_eq_d2arith_of_factorization_two_eq_one hm hn hk hs]
  · rw [finrank_twoStep_eq_d2arith_of_factorization_two_eq_two hm hn hk hs]

end ProofGen.Erdos479
