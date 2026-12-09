module

public import ProofGen.Erdos479.Phase67OddProduct

/-!
# Erdős Problem 479: Phase 68 — Odd Prime Step Degree

For odd prime `q ∣ l = lcm(m,n)` (`m,n` squarefree), the `q`-step
`Fcyc⟮α^(2l/q), β^(2l/q)⟯` has degree `q^(1 + [q ∣ gcd(m,n)])`
over `Fcyc` (Phase 43 §3.3): both-divisible gives `q²`
(independence via valuations at `2` and `r₀`), exactly-one gives
`q` (one generator already a `q`-th power). Inputs: pairing
assembly (Phase 65), descents (Phase 66), evaluation (Phase 67).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- Independence gives `q²`: if neither `a₁` is a `q`-th power nor
`a₂` a `q`-th power over `F⟮α⟯` (descent), the degree is `q²`. -/
theorem finrank_adjoin_pair_prime_eq_sq {F E : Type*} [Field F] [Field E]
    [Algebra F E] {q : ℕ} (hq : q.Prime) {a1 a2 : F} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η q)
    {α β : E} (hαint : IsIntegral F α) (hβint : IsIntegral F β)
    (hαN : α ^ q = algebraMap F E a1) (hβN : β ^ q = algebraMap F E a2)
    (hA1 : ¬ ∃ x : F, x ^ q = a1)
    (hDep : ¬ ∃ i : ℕ, i < q ∧ ∃ c : F, a2 = c ^ q * a1 ^ i)
    (hdeg : (minpoly F α).natDegree = q) :
    Module.finrank F (IntermediateField.adjoin F {α, β}) = q ^ 2 := by
  classical
  have ho1 : Module.finrank F (IntermediateField.adjoin F {α}) = q := by
    rw [finrank_adjoin_prime_pow_order hq ha1 η hη hαint hαN, if_neg hA1]
  have h2pow' : ¬ ∃ z : IntermediateField.adjoin F {α},
      z ^ q = algebraMap F (IntermediateField.adjoin F {α}) a2 := by
    rintro ⟨z, hz⟩
    obtain ⟨i, hiq, c, hc⟩ := exists_pow_eq_mul_pow_of_mem_adjoin hq ha1 ha2 η hη
      hαint hαN hdeg hz
    exact hDep ⟨i, hiq, c, hc⟩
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
  have hβ'pow : β' ^ q =
      algebraMap (IntermediateField.adjoin F {α})
        (IntermediateField.adjoin F {α, β})
        (algebraMap F (IntermediateField.adjoin F {α}) a2) := by
    apply Subtype.ext
    show β ^ q = algebraMap F E a2
    exact hβN
  have hβ'int : IsIntegral (IntermediateField.adjoin F {α}) β' := by
    refine ⟨X ^ q - C (algebraMap F (IntermediateField.adjoin F {α}) a2),
      Polynomial.monic_X_pow_sub_C _ hq.pos.ne', ?_⟩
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
  have hstep2 : Module.finrank (IntermediateField.adjoin F {α})
      (IntermediateField.adjoin F {α, β}) = q := by
    have hord := finrank_adjoin_prime_pow_order (F := IntermediateField.adjoin F {α})
      (E := IntermediateField.adjoin F {α, β}) hq
      (a := algebraMap F (IntermediateField.adjoin F {α}) a2)
      (by
        exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F _)).mpr ha2)
      (algebraMap F (IntermediateField.adjoin F {α}) η)
      (hη.map_of_injective (FaithfulSMul.algebraMap_injective F _))
      hβ'int hβ'pow
    rw [hadjtop, IntermediateField.finrank_top', if_neg h2pow'] at hord
    exact hord
  have htower : Module.finrank F (IntermediateField.adjoin F {α, β}) =
      Module.finrank F (IntermediateField.adjoin F {α}) *
        Module.finrank (IntermediateField.adjoin F {α})
          (IntermediateField.adjoin F {α, β}) :=
    (Module.finrank_mul_finrank F _ _).symm
  rw [htower, ho1, hstep2, pow_two]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6400000 in
/-- **Odd prime step degree.** For odd prime `q ∣ l`, squarefree
`m, n`, and `k` with an odd prime divisor `r₀` at which
`q ∤ v_{r₀}(k)`, the `q`-step degree over `Fcyc` is
`q^(1 + [q ∣ gcd(m,n)])`. -/
theorem finrank_step_odd_prime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) (hql : q ∣ Nat.lcm m n)
    (hr : ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n / q), betaK m n k ^ (2 * Nat.lcm m n / q)}) =
      q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) := by
  classical
  set l := Nat.lcm m n with hldef
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  have h2lpos : 0 < 2 * l := by
    have : 0 < l := Nat.pos_of_ne_zero (by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn])
    omega
  have hq2l : q ∣ 2 * l := dvd_mul_of_dvd_right hql 2
  -- primitivity
  haveI : IsCyclotomicExtension {2 * l} ℚ (Fcyc m n k) :=
    isCyclotomicExtension_fcyc hm hn k
  have hζ : IsPrimitiveRoot
      ((⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _
        (Set.mem_singleton _)⟩ : Fcyc m n k) ^ (2 * l / q)) q := by
    have hprim : IsPrimitiveRoot
        (⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _
          (Set.mem_singleton _)⟩ : Fcyc m n k) (2 * l) := by
      constructor
      · apply Subtype.ext
        show (zetaK m n k) ^ (2 * l) = 1
        exact (zetaK_prim hm hn k).pow_eq_one
      · intro t ht
        apply (zetaK_prim hm hn k).dvd_of_pow_eq_one
        have h2 := congrArg Subtype.val ht
        simpa using h2
    exact hprim.pow h2lpos (Nat.div_mul_cancel hq2l).symm
  -- power laws
  have hαpow : (alphaK m n k ^ (2 * l / q)) ^ q =
      algebraMap (Fcyc m n k) (KMN m n k)
        (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) := by
    have e1 : (alphaK m n k ^ (2 * l / q)) ^ q = alphaK m n k ^ (2 * l) := by
      rw [← pow_mul, Nat.div_mul_cancel hq2l]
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
  have hβpow : (betaK m n k ^ (2 * l / q)) ^ q =
      algebraMap (Fcyc m n k) (KMN m n k)
        (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) := by
    have e1 : (betaK m n k ^ (2 * l / q)) ^ q = betaK m n k ^ (2 * l) := by
      rw [← pow_mul, Nat.div_mul_cancel hq2l]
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
  have hαint' : IsIntegral (Fcyc m n k) (alphaK m n k ^ (2 * l / q)) := by
    have h1 : IsIntegral ℚ (alphaK m n k ^ (2 * l / q)) :=
      ((isIntegral_alphaK_int hm k).pow _).tower_top
    exact h1.tower_top
  have hβint' : IsIntegral (Fcyc m n k) (betaK m n k ^ (2 * l / q)) := by
    have h1 : IsIntegral ℚ (betaK m n k ^ (2 * l / q)) :=
      ((isIntegral_betaK_int hn hk).pow _).tower_top
    exact h1.tower_top
  have h4ne : ((4 : ℚ) ^ (l / m)) ≠ 0 := by positivity
  have hkne : ((k : ℚ) ^ (l / n)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hk)
  have h4ne' : algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4ne
  have hkne' : algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hkne
  -- power criteria over Fcyc (via G6 + Phase 67)
  have hA1 : (∃ x : Fcyc m n k, x ^ q =
      algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ↔ q ∣ l / m :=
    (exists_pow_cyclotomic_iff hq hqodd hq2l h2lpos h4ne).trans
      (exists_pow_four_pow_iff hq hqodd)
  have hA2 : (∃ x : Fcyc m n k, x ^ q =
      algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) ↔ q ∣ l / n :=
    (exists_pow_cyclotomic_iff hq hqodd hq2l h2lpos hkne).trans
      (exists_pow_k_pow_iff hq hqodd hk hr)
  have hDep12 : (∃ i : ℕ, i < q ∧ ∃ c : Fcyc m n k,
      algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)) =
        c ^ q * (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m))) ^ i) → q ∣ l / n := by
    intro hdep
    have hdepℚ : ∃ i : ℕ, i < q ∧ ∃ c : ℚ, (k : ℚ) ^ (l / n) = c ^ q * ((4 : ℚ) ^ (l / m)) ^ i :=
      (depends_cyclotomic_iff hq hqodd hq2l h2lpos h4ne hkne).mp hdep
    exact dvd_of_depends_k_four hq hqodd hk hr
      (by simpa [pow_mul] using hdepℚ)
  have hDep21 : (∃ i : ℕ, i < q ∧ ∃ c : Fcyc m n k,
      algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m)) =
        c ^ q * (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))) ^ i) →
      q ∣ l / m ∨ q ∣ l / n := by
    intro hdep
    have hdepℚ : ∃ i : ℕ, i < q ∧ ∃ c : ℚ, (4 : ℚ) ^ (l / m) = c ^ q * ((k : ℚ) ^ (l / n)) ^ i :=
      (depends_cyclotomic_iff hq hqodd hq2l h2lpos hkne h4ne).mp hdep
    exact dvd_of_depends_four_k hq hqodd hk hr
      (by simpa [pow_mul] using hdepℚ)
  -- squarefree arithmetic: (l/m).factorization q = fact l q - fact m q, etc.
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hl_sq : Squarefree l := by
    rw [Nat.squarefree_iff_factorization_le_one hl_ne]
    intro p
    have h1 := (Nat.squarefree_iff_factorization_le_one hm).mp hm_sq p
    have h2 := (Nat.squarefree_iff_factorization_le_one hn).mp hn_sq p
    have hmax : l.factorization p = max (m.factorization p) (n.factorization p) := by
      rw [hldef, Nat.factorization_lcm hm hn]
      simp [Finsupp.sup_apply]
    rw [hmax]
    omega
  have hfact : ∀ p : ℕ, l.factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one hl_ne).mp hl_sq
  have hfactl : l.factorization q = 1 := by
    have h1 : 0 < l.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq hl_ne hql
    have h2 := hfact q
    omega
  have hfact_eq : l.factorization q = max (m.factorization q) (n.factorization q) := by
    rw [hldef, Nat.factorization_lcm hm hn]
    simp [Finsupp.sup_apply]
  have hdivm : (l / m).factorization q = l.factorization q - m.factorization q := by
    rw [hldef, Nat.factorization_div (Nat.dvd_lcm_left m n)]
    simp
  have hdivn : (l / n).factorization q = l.factorization q - n.factorization q := by
    rw [hldef, Nat.factorization_div (Nat.dvd_lcm_right m n)]
    simp
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl_ne
  have hl_m : l / m ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hlpos (Nat.dvd_lcm_left m n)) (Nat.pos_of_ne_zero hm)).ne'
  have hl_n : l / n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hlpos (Nat.dvd_lcm_right m n)) (Nat.pos_of_ne_zero hn)).ne'
  have hqdvd_iff : ∀ e : ℕ, e ≠ 0 → (q ∣ e ↔ 0 < e.factorization q) := by
    intro e he
    constructor
    · intro hdvd
      exact Nat.Prime.factorization_pos_of_dvd hq he hdvd
    · intro hpos
      have hmem : q ∈ e.factorization.support := Finsupp.mem_support_iff.mpr hpos.ne'
      rw [Nat.support_factorization] at hmem
      exact (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hmem)).2.1
  by_cases hqm : q ∣ m
  · by_cases hqn : q ∣ n
    · -- both divide: finrank q^2
      have hfm : m.factorization q = 1 := by
        have h1 : 0 < m.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq hm hqm
        have h2 : m.factorization q ≤ 1 :=
          (Nat.squarefree_iff_factorization_le_one hm).mp hm_sq q
        omega
      have hfn : n.factorization q = 1 := by
        have h1 : 0 < n.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq hn hqn
        have h2 : n.factorization q ≤ 1 :=
          (Nat.squarefree_iff_factorization_le_one hn).mp hn_sq q
        omega
      have hnot1 : ¬ q ∣ l / m := by
        rw [hqdvd_iff _ hl_m, hdivm, hfactl, hfm]
        simp
      have hnot2 : ¬ q ∣ l / n := by
        rw [hqdvd_iff _ hl_n, hdivn, hfactl, hfn]
        simp
      have hgcd : q ∣ Nat.gcd m n := Nat.dvd_gcd hqm hqn
      rw [if_pos hgcd]
      have ho1' : Module.finrank (Fcyc m n k)
          (IntermediateField.adjoin (Fcyc m n k) {alphaK m n k ^ (2 * l / q)}) = q := by
        rw [finrank_adjoin_prime_pow_order hq
          ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4ne)
          ((⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _
            (Set.mem_singleton _)⟩ : Fcyc m n k) ^ (2 * l / q)) hζ
          hαint' hαpow, if_neg (fun h => hnot1 (hA1.mp h))]
      have hdeg' : (minpoly (Fcyc m n k) (alphaK m n k ^ (2 * l / q))).natDegree = q := by
        rw [← IntermediateField.adjoin.finrank hαint']
        exact ho1'
      exact finrank_adjoin_pair_prime_eq_sq hq
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4ne)
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hkne)
        _ hζ hαint' hβint' hαpow hβpow
        (fun h => hnot1 (hA1.mp h))
        (fun h => hnot2 (hDep12 h)) hdeg'
    · -- q∣m, q∤n: A2 power, finrank q
      have hfm : m.factorization q = 1 := by
        have h1 : 0 < m.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq hm hqm
        have h2 : m.factorization q ≤ 1 :=
          (Nat.squarefree_iff_factorization_le_one hm).mp hm_sq q
        omega
      have hfn : n.factorization q = 0 := by
        by_contra hne
        have hpos : 0 < n.factorization q := Nat.pos_of_ne_zero hne
        have hdvd : q ∣ n := (hqdvd_iff n hn).mpr hpos
        exact hqn hdvd
      have hdvd2 : q ∣ l / n := by
        rw [hqdvd_iff _ hl_n, hdivn, hfactl, hfn]
        simp
      have hgcd : ¬ q ∣ Nat.gcd m n := by
        intro hg
        exact hqn (dvd_trans hg (Nat.gcd_dvd_right m n))
      rw [if_neg hgcd]
      have hA2' : ∃ x : Fcyc m n k, x ^ q =
          algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)) := hA2.mpr hdvd2
      have hnot1 : ¬ q ∣ l / m := by
        rw [hqdvd_iff _ hl_m, hdivm, hfactl, hfm]
        simp
      obtain ⟨z, hz⟩ := hA2'
      obtain ⟨y, hy⟩ := exists_algebraMap_eq_pow_of_exists_pow hβpow hkne' hq.pos
        ((⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _
          (Set.mem_singleton _)⟩ : Fcyc m n k) ^ (2 * l / q)) hζ
        (t := 1) ⟨z, by simpa using hz⟩
      have hadj_eq : IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * l / q), betaK m n k ^ (2 * l / q)} =
          IntermediateField.adjoin (Fcyc m n k) {alphaK m n k ^ (2 * l / q)} := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
          · rw [hw]
            have hβeq : betaK m n k ^ (2 * l / q) =
                ((algebraMap (Fcyc m n k)
                  (IntermediateField.adjoin (Fcyc m n k) {alphaK m n k ^ (2 * l / q)}) y :
                    IntermediateField.adjoin (Fcyc m n k)
                      {alphaK m n k ^ (2 * l / q)}) : KMN m n k) := by
              rw [IntermediateField.coe_algebraMap_apply, hy, pow_one]
            rw [hβeq]
            exact (algebraMap (Fcyc m n k)
              (IntermediateField.adjoin (Fcyc m n k) {alphaK m n k ^ (2 * l / q)}) y).2
        · exact IntermediateField.adjoin.mono (Fcyc m n k) _ _ (by
            intro w hw
            simp only [Set.mem_singleton_iff] at hw
            rw [hw]
            simp)
      rw [hadj_eq]
      have ho1' : Module.finrank (Fcyc m n k)
          (IntermediateField.adjoin (Fcyc m n k) {alphaK m n k ^ (2 * l / q)}) = q := by
        rw [finrank_adjoin_prime_pow_order hq
          ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4ne)
          ((⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _
            (Set.mem_singleton _)⟩ : Fcyc m n k) ^ (2 * l / q)) hζ
          hαint' hαpow, if_neg (fun h => hnot1 (hA1.mp h))]
      exact ho1'.trans (pow_one q).symm
  · -- q∤m: then q∣n, A1 power, finrank q
    have hqn : q ∣ n := by
      by_contra hcon
      have hfm : m.factorization q = 0 := by
        by_contra hne
        have hpos : 0 < m.factorization q := Nat.pos_of_ne_zero hne
        exact hqm ((hqdvd_iff m hm).mpr hpos)
      have hfn : n.factorization q = 0 := by
        by_contra hne
        have hpos : 0 < n.factorization q := Nat.pos_of_ne_zero hne
        exact hcon ((hqdvd_iff n hn).mpr hpos)
      rw [hfact_eq, hfm, hfn] at hfactl
      simp at hfactl
    have hfm : m.factorization q = 0 := by
      by_contra hne
      have hpos : 0 < m.factorization q := Nat.pos_of_ne_zero hne
      exact hqm ((hqdvd_iff m hm).mpr hpos)
    have hfn : n.factorization q = 1 := by
      have h1 : 0 < n.factorization q :=
        Nat.Prime.factorization_pos_of_dvd hq hn hqn
      have h2 : n.factorization q ≤ 1 :=
        (Nat.squarefree_iff_factorization_le_one hn).mp hn_sq q
      omega
    have hdvd1 : q ∣ l / m := by
      rw [hqdvd_iff _ hl_m, hdivm, hfactl, hfm]
      simp
    have hgcd : ¬ q ∣ Nat.gcd m n := by
      intro hg
      exact hqm (dvd_trans hg (Nat.gcd_dvd_left m n))
    rw [if_neg hgcd]
    have hA1' : ∃ x : Fcyc m n k, x ^ q =
        algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m)) := hA1.mpr hdvd1
    have hnot2 : ¬ q ∣ l / n := by
      rw [hqdvd_iff _ hl_n, hdivn, hfactl, hfn]
      simp
    obtain ⟨z, hz⟩ := hA1'
    obtain ⟨y, hy⟩ := exists_algebraMap_eq_pow_of_exists_pow hαpow h4ne' hq.pos
      ((⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _
        (Set.mem_singleton _)⟩ : Fcyc m n k) ^ (2 * l / q)) hζ
      (t := 1) ⟨z, by simpa using hz⟩
    have hadj_eq : IntermediateField.adjoin (Fcyc m n k)
        {alphaK m n k ^ (2 * l / q), betaK m n k ^ (2 * l / q)} =
        IntermediateField.adjoin (Fcyc m n k) {betaK m n k ^ (2 * l / q)} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with hw | hw
        · rw [hw]
          have hαeq : alphaK m n k ^ (2 * l / q) =
              ((algebraMap (Fcyc m n k)
                (IntermediateField.adjoin (Fcyc m n k) {betaK m n k ^ (2 * l / q)}) y :
                  IntermediateField.adjoin (Fcyc m n k)
                    {betaK m n k ^ (2 * l / q)}) : KMN m n k) := by
            rw [IntermediateField.coe_algebraMap_apply, hy, pow_one]
          rw [hαeq]
          exact (algebraMap (Fcyc m n k)
            (IntermediateField.adjoin (Fcyc m n k) {betaK m n k ^ (2 * l / q)}) y).2
        · rw [hw]
          exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      · exact IntermediateField.adjoin.mono (Fcyc m n k) _ _ (by
          intro w hw
          simp only [Set.mem_singleton_iff] at hw
          rw [hw]
          simp)
    rw [hadj_eq]
    have ho2' : Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k) {betaK m n k ^ (2 * l / q)}) = q := by
      rw [finrank_adjoin_prime_pow_order hq
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hkne)
        ((⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _
          (Set.mem_singleton _)⟩ : Fcyc m n k) ^ (2 * l / q)) hζ
        hβint' hβpow, if_neg (fun h => hnot2 (hA2.mp h))]
    exact ho2'.trans (pow_one q).symm

end ProofGen.Erdos479
