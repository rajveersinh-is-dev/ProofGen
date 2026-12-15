module

public import ProofGen.Erdos479.Phase240K2MNSplit
public import ProofGen.Erdos479.Phase239K2MN
public import ProofGen.Erdos479.Phase69OddProduct
public import ProofGen.Erdos479.Phase61Degree
public import ProofGen.Erdos479.MultiPrimeExtensions

/-!
# Erdős Problem 479: Phase 240 (degree) — base-2 degree chain for `K2MN`

Base-2 analogue of the base-4 degree chain Phases 61–69, along the tower
`ℚ ⊆ Fcyc2 = ℚ(ζ_l) ⊆ Falpha2 = Fcyc2(2^{1/m}) ⊆ K2MN = Falpha2(k^{1/n})`,
`l = lcm m n`.

## Main results

* `finrank_step_odd_prime_two` (target T4, odd step): for an odd prime
  `q ∣ l` with a `q`-valuation witness `r₀` for `k`, the `q`-step
  `[Fcyc2⟮2^{l/q}, k^{l/q}⟯ : Fcyc2]` equals `q^(1 + [q ∣ gcd(m,n)])`
  (base-2 mirror of `finrank_step_odd_prime`, `Phase68OddStep.lean:158`).
* `finrank_two_step_dvd_pow_two_two`: the `2`-step degree divides
  `2^(2s)`, `s = l.factorization 2` (base-2 mirror of the Phase 69 bound).
* `gcd_lcm_exponents_one`: the exponents at the primes of `l`
  (with the `2`-part exponent `e₂ = l / 2^s`) have gcd `1`.
* `finrank_fcyc2_K2MN_eq_d2_mul_odd_prod240`: for squarefree `m, n` and
  `k ≠ 0` satisfying the odd-valuation hypothesis `hr`,
  `[K2MN : Fcyc2] = d₂ · ∏_{q odd, q∣l} q^(1 + [q∣gcd(m,n)])`, where `d₂`
  is the `2`-step degree `[Fcyc2⟮2^e₂, k^e₂⟯ : Fcyc2]`
  (`e₂ = l / 2^s`; no closed form for `d₂` is claimed here).

The odd product equals `(l/2^s)·(gcd/2^gcd₂)` by the arithmetic lemma
`prod_odd_primeFactors_erase_two_eq` (`Phase69OddProduct.lean:85`).

No infinitude claim is made: Erdős 479 is **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-! ## 1. Odd-prime evaluation at base 2

Base-2 analogues of `exists_pow_four_pow_iff` / `dvd_of_depends_k_four` /
`dvd_of_depends_four_k` (`Phase67OddProduct.lean`), with `2` in place of
`4`. -/

/-- `v₂(2) = 1`. -/
theorem padicValRat_two_two : padicValRat 2 (2 : ℚ) = 1 := by
  have h := padicValRat.self (p := 2) (by norm_num : 1 < 2)
  norm_num at h
  exact h

/-- `v_r(2) = 0` for odd primes `r`. -/
theorem padicValRat_two_eq_zero {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    padicValRat r (2 : ℚ) = 0 := by
  have hnum : (2 : ℚ).num.natAbs = 2 := by norm_num
  have hden : (2 : ℚ).den = 1 := by norm_num
  rw [padicValRat_eq_factorization_sub hr, hnum, hden]
  simp only [Nat.factorization_one, Finsupp.zero_apply, Nat.cast_zero, sub_zero]
  have hnotdvd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  rw [Nat.factorization_eq_zero_of_not_dvd hnotdvd, Nat.cast_zero]

/-- `2^e` is a `q`-th power in `ℚ` (odd prime `q`) iff `q ∣ e`. -/
theorem exists_pow_two_pow_iff {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) {e : ℕ} :
    (∃ x : ℚ, x ^ q = (2 : ℚ) ^ e) ↔ q ∣ e := by
  constructor
  · rintro ⟨x, hx⟩
    have h2 := (exists_pow_rat_iff_forall_dvd hq hqodd
      (show (2 : ℚ) ^ e ≠ 0 by positivity)).mp ⟨x, hx⟩ 2 (by norm_num)
    rw [padicValRat.pow, padicValRat_two_two, mul_one] at h2
    exact Int.natCast_dvd_natCast.mp h2
  · intro hqe
    obtain ⟨f, hf⟩ := hqe
    exact ⟨(2 : ℚ) ^ f, by rw [hf, ← pow_mul, mul_comm f q]⟩

/-- Dependence `k^e₂ = c^q·(2^e₁)^i` forces `q ∣ e₂`. -/
theorem dvd_of_depends_k_two {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) {e1 e2 : ℕ}
    {k : ℤ} (hk : k ≠ 0)
    (hr : ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ))
    (hdep : ∃ i : ℕ, i < q ∧ ∃ c : ℚ, (k : ℚ) ^ e2 = c ^ q * ((2 : ℚ) ^ e1) ^ i) :
    q ∣ e2 := by
  obtain ⟨i, -, c, hc⟩ := hdep
  obtain ⟨r₀, hr₀prime, hr₀2, hr₀ndvd⟩ := hr
  haveI : Fact r₀.Prime := ⟨hr₀prime⟩
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow hq.pos.ne', zero_mul] at hc
    exact pow_ne_zero e2 (by exact_mod_cast hk) hc
  have hval : (q : ℤ) ∣ (e2 : ℤ) * padicValRat r₀ (k : ℚ) := by
    have h1 : padicValRat r₀ ((k : ℚ) ^ e2) =
        padicValRat r₀ (c ^ q * ((2 : ℚ) ^ e1) ^ i) := by rw [hc]
    rw [padicValRat.pow, padicValRat.mul (pow_ne_zero q hc0)
      (pow_ne_zero i (by norm_num)), padicValRat.pow, padicValRat.pow, padicValRat.pow,
      padicValRat_two_eq_zero hr₀prime hr₀2] at h1
    simp at h1
    refine ⟨padicValRat r₀ c, ?_⟩
    simp only [padicValRat.of_int] at h1 ⊢
    linear_combination h1
  rcases (Prime.dvd_mul (Nat.prime_iff_prime_int.mp hq)).mp hval with h1 | h1
  · exact Int.natCast_dvd_natCast.mp h1
  · exact absurd h1 hr₀ndvd

/-- Dependence `2^e₁ = c^q·(k^e₂)^i` forces `q ∣ e₁ ∨ q ∣ e₂`. -/
theorem dvd_of_depends_two_k {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) {e1 e2 : ℕ}
    {k : ℤ} (hk : k ≠ 0)
    (hr : ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ))
    (hdep : ∃ i : ℕ, i < q ∧ ∃ c : ℚ, (2 : ℚ) ^ e1 = c ^ q * ((k : ℚ) ^ e2) ^ i) :
    q ∣ e1 ∨ q ∣ e2 := by
  obtain ⟨i, hiq, c, hc⟩ := hdep
  obtain ⟨r₀, hr₀prime, hr₀2, hr₀ndvd⟩ := hr
  haveI : Fact r₀.Prime := ⟨hr₀prime⟩
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow hq.pos.ne', zero_mul] at hc
    exact pow_ne_zero e1 (by norm_num) hc
  have hval : (q : ℤ) ∣ (i : ℤ) * ((e2 : ℤ) * padicValRat r₀ (k : ℚ)) := by
    have h1 : padicValRat r₀ ((2 : ℚ) ^ e1) =
        padicValRat r₀ (c ^ q * ((k : ℚ) ^ e2) ^ i) := by rw [hc]
    rw [padicValRat.pow, padicValRat_two_eq_zero hr₀prime hr₀2,
      padicValRat.mul (pow_ne_zero q hc0) (pow_ne_zero i
        (pow_ne_zero e2 (by exact_mod_cast hk))),
      padicValRat.pow, padicValRat.pow] at h1
    simp at h1
    refine ⟨-padicValRat r₀ c, ?_⟩
    rw [padicValRat.of_int]
    linear_combination -h1
  rcases (Prime.dvd_mul (Nat.prime_iff_prime_int.mp hq)).mp hval with h1 | h1
  · -- `q ∣ i`, so `i = 0` and `2^e₁` is a power.
    have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp h1) hiq
    left
    apply (exists_pow_two_pow_iff hq hqodd).mp
    refine ⟨c, ?_⟩
    rw [hi0] at hc
    simpa using hc.symm
  · rcases (Prime.dvd_mul (Nat.prime_iff_prime_int.mp hq)).mp h1 with h2 | h2
    · right
      exact Int.natCast_dvd_natCast.mp h2
    · exact absurd h2 hr₀ndvd

/-! ## 2. Odd-prime step degree at base 2

Base-2 mirror of `finrank_step_odd_prime` (`Phase68OddStep.lean:158`):
for odd `q ∣ l` the `q`-step over `Fcyc2 = ℚ(ζ_l)` has degree
`q^(1 + [q ∣ gcd(m,n)])`.  The generic assembly lemmas
(`finrank_adjoin_prime_pow_order`, `finrank_adjoin_pair_prime_eq_sq`,
`exists_algebraMap_eq_pow_of_exists_pow`, `exists_pow_cyclotomic_iff`,
`depends_cyclotomic_iff`) are reused verbatim; only the evaluations at
`2` (instead of `4`) are base-2 specific. -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6400000 in
/-- **Odd prime step degree (base 2).** For odd prime `q ∣ l`,
squarefree `m, n`, and `k` with an odd prime divisor `r₀` at which
`q ∤ v_{r₀}(k)`, the `q`-step degree over `Fcyc2` is
`q^(1 + [q ∣ gcd(m,n)])`. -/
theorem finrank_step_odd_prime_two {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc2 m n k)] [NumberField (K2MN m n k)]
    {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) (hql : q ∣ Nat.lcm m n)
    (hr : ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank (Fcyc2 m n k)
        (IntermediateField.adjoin (Fcyc2 m n k)
          {twoK m n k ^ (Nat.lcm m n / q), kK m n k ^ (Nat.lcm m n / q)}) =
      q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) := by
  classical
  set l := Nat.lcm m n with hldef
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  have hlpos : 0 < l := Nat.pos_of_ne_zero (by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn])
  -- primitivity
  haveI : IsCyclotomicExtension {l} ℚ (Fcyc2 m n k) :=
    isCyclotomicExtension_fcyc2 hm hn k
  have hζ : IsPrimitiveRoot
      ((⟨zeta2K m n k, IntermediateField.subset_adjoin ℚ _
        (Set.mem_singleton _)⟩ : Fcyc2 m n k) ^ (l / q)) q := by
    have hprim : IsPrimitiveRoot
        (⟨zeta2K m n k, IntermediateField.subset_adjoin ℚ _
          (Set.mem_singleton _)⟩ : Fcyc2 m n k) l := by
      constructor
      · apply Subtype.ext
        show (zeta2K m n k) ^ l = 1
        exact (zeta2K_prim hm hn k).pow_eq_one
      · intro t ht
        apply (zeta2K_prim hm hn k).dvd_of_pow_eq_one
        have h2 := congrArg Subtype.val ht
        simpa using h2
    exact hprim.pow hlpos (Nat.div_mul_cancel hql).symm
  -- power laws
  have hαpow : (twoK m n k ^ (l / q)) ^ q =
      algebraMap (Fcyc2 m n k) (K2MN m n k)
        (algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (l / m))) := by
    have e1 : (twoK m n k ^ (l / q)) ^ q = twoK m n k ^ l := by
      rw [← pow_mul, Nat.div_mul_cancel hql]
    rw [e1]
    have e2 : twoK m n k ^ l = (2 : K2MN m n k) ^ (l / m) := by
      have hml : m ∣ l := Nat.dvd_lcm_left m n
      obtain ⟨u, hu⟩ := hml
      have hu' : l / m = u := by
        rw [hu]
        exact Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hm)
      calc twoK m n k ^ l = twoK m n k ^ (m * u) := by rw [hu]
        _ = (twoK m n k ^ m) ^ u := by rw [pow_mul]
        _ = (2 : K2MN m n k) ^ u := by rw [twoK_pow hm k]
        _ = (2 : K2MN m n k) ^ (l / m) := by rw [hu']
    rw [e2]
    simp only [← IsScalarTower.algebraMap_apply, map_pow, map_ofNat]
  have hβpow : (kK m n k ^ (l / q)) ^ q =
      algebraMap (Fcyc2 m n k) (K2MN m n k)
        (algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n))) := by
    have e1 : (kK m n k ^ (l / q)) ^ q = kK m n k ^ l := by
      rw [← pow_mul, Nat.div_mul_cancel hql]
    rw [e1]
    have e2 : kK m n k ^ l = ((k : ℤ) : K2MN m n k) ^ (l / n) := by
      have hnl : n ∣ l := Nat.dvd_lcm_right m n
      obtain ⟨u, hu⟩ := hnl
      have hu' : l / n = u := by
        rw [hu]
        exact Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hn)
      calc kK m n k ^ l = kK m n k ^ (n * u) := by rw [hu]
        _ = (kK m n k ^ n) ^ u := by rw [pow_mul]
        _ = (((k : ℤ) : K2MN m n k)) ^ u := by rw [kK_pow hn hk]
        _ = ((k : ℤ) : K2MN m n k) ^ (l / n) := by rw [hu']
    rw [e2]
    simp only [← IsScalarTower.algebraMap_apply, map_pow, map_intCast]
  have hαint' : IsIntegral (Fcyc2 m n k) (twoK m n k ^ (l / q)) := by
    have h1 : IsIntegral ℚ (twoK m n k ^ (l / q)) :=
      ((isIntegral_twoK_int hm k).pow _).tower_top
    exact h1.tower_top
  have hβint' : IsIntegral (Fcyc2 m n k) (kK m n k ^ (l / q)) := by
    have h1 : IsIntegral ℚ (kK m n k ^ (l / q)) :=
      ((isIntegral_kK_int hn hk).pow _).tower_top
    exact h1.tower_top
  have h2ne : ((2 : ℚ) ^ (l / m)) ≠ 0 := by positivity
  have hkne : ((k : ℚ) ^ (l / n)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hk)
  have h2ne' : algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (l / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h2ne
  have hkne' : algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hkne
  -- power criteria over Fcyc2 (via G6 + Phase 67 at base 2)
  have hA1 : (∃ x : Fcyc2 m n k, x ^ q =
      algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (l / m))) ↔ q ∣ l / m :=
    (exists_pow_cyclotomic_iff hq hqodd hql hlpos h2ne).trans
      (exists_pow_two_pow_iff hq hqodd)
  have hA2 : (∃ x : Fcyc2 m n k, x ^ q =
      algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n))) ↔ q ∣ l / n :=
    (exists_pow_cyclotomic_iff hq hqodd hql hlpos hkne).trans
      (exists_pow_k_pow_iff hq hqodd hk hr)
  have hDep12 : (∃ i : ℕ, i < q ∧ ∃ c : Fcyc2 m n k,
      algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n)) =
        c ^ q * (algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (l / m))) ^ i) → q ∣ l / n := by
    intro hdep
    have hdepℚ : ∃ i : ℕ, i < q ∧ ∃ c : ℚ,
        (k : ℚ) ^ (l / n) = c ^ q * ((2 : ℚ) ^ (l / m)) ^ i :=
      (depends_cyclotomic_iff hq hqodd hql hlpos h2ne hkne).mp hdep
    exact dvd_of_depends_k_two hq hqodd hk hr (by simpa [pow_mul] using hdepℚ)
  have hDep21 : (∃ i : ℕ, i < q ∧ ∃ c : Fcyc2 m n k,
      algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (l / m)) =
        c ^ q * (algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n))) ^ i) →
      q ∣ l / m ∨ q ∣ l / n := by
    intro hdep
    have hdepℚ : ∃ i : ℕ, i < q ∧ ∃ c : ℚ,
        (2 : ℚ) ^ (l / m) = c ^ q * ((k : ℚ) ^ (l / n)) ^ i :=
      (depends_cyclotomic_iff hq hqodd hql hlpos hkne h2ne).mp hdep
    exact dvd_of_depends_two_k hq hqodd hk hr (by simpa [pow_mul] using hdepℚ)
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
  have hl_m : l / m ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hlpos (Nat.dvd_lcm_left m n))
      (Nat.pos_of_ne_zero hm)).ne'
  have hl_n : l / n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hlpos (Nat.dvd_lcm_right m n))
      (Nat.pos_of_ne_zero hn)).ne'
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
      have ho1' : Module.finrank (Fcyc2 m n k)
          (IntermediateField.adjoin (Fcyc2 m n k) {twoK m n k ^ (l / q)}) = q := by
        rw [finrank_adjoin_prime_pow_order hq
          ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h2ne)
          ((⟨zeta2K m n k, IntermediateField.subset_adjoin ℚ _
            (Set.mem_singleton _)⟩ : Fcyc2 m n k) ^ (l / q)) hζ
          hαint' hαpow, if_neg (fun h => hnot1 (hA1.mp h))]
      have hdeg' : (minpoly (Fcyc2 m n k) (twoK m n k ^ (l / q))).natDegree = q := by
        rw [← IntermediateField.adjoin.finrank hαint']
        exact ho1'
      exact finrank_adjoin_pair_prime_eq_sq hq
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h2ne)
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
      have hA2' : ∃ x : Fcyc2 m n k, x ^ q =
          algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n)) := hA2.mpr hdvd2
      have hnot1 : ¬ q ∣ l / m := by
        rw [hqdvd_iff _ hl_m, hdivm, hfactl, hfm]
        simp
      obtain ⟨z, hz⟩ := hA2'
      obtain ⟨y, hy⟩ := exists_algebraMap_eq_pow_of_exists_pow hβpow hkne' hq.pos
        ((⟨zeta2K m n k, IntermediateField.subset_adjoin ℚ _
          (Set.mem_singleton _)⟩ : Fcyc2 m n k) ^ (l / q)) hζ
        (t := 1) ⟨z, by simpa using hz⟩
      have hadj_eq : IntermediateField.adjoin (Fcyc2 m n k)
          {twoK m n k ^ (l / q), kK m n k ^ (l / q)} =
          IntermediateField.adjoin (Fcyc2 m n k) {twoK m n k ^ (l / q)} := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
          · rw [hw]
            have hβeq : kK m n k ^ (l / q) =
                ((algebraMap (Fcyc2 m n k)
                  (IntermediateField.adjoin (Fcyc2 m n k)
                    {twoK m n k ^ (l / q)}) y :
                    IntermediateField.adjoin (Fcyc2 m n k)
                      {twoK m n k ^ (l / q)}) : K2MN m n k) := by
              rw [IntermediateField.coe_algebraMap_apply, hy, pow_one]
            rw [hβeq]
            exact (algebraMap (Fcyc2 m n k)
              (IntermediateField.adjoin (Fcyc2 m n k)
                {twoK m n k ^ (l / q)}) y).2
        · exact IntermediateField.adjoin.mono (Fcyc2 m n k) _ _ (by
            intro w hw
            simp only [Set.mem_singleton_iff] at hw
            rw [hw]
            simp)
      rw [hadj_eq]
      have ho1' : Module.finrank (Fcyc2 m n k)
          (IntermediateField.adjoin (Fcyc2 m n k) {twoK m n k ^ (l / q)}) = q := by
        rw [finrank_adjoin_prime_pow_order hq
          ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h2ne)
          ((⟨zeta2K m n k, IntermediateField.subset_adjoin ℚ _
            (Set.mem_singleton _)⟩ : Fcyc2 m n k) ^ (l / q)) hζ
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
    have hA1' : ∃ x : Fcyc2 m n k, x ^ q =
        algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (l / m)) := hA1.mpr hdvd1
    have hnot2 : ¬ q ∣ l / n := by
      rw [hqdvd_iff _ hl_n, hdivn, hfactl, hfn]
      simp
    obtain ⟨z, hz⟩ := hA1'
    obtain ⟨y, hy⟩ := exists_algebraMap_eq_pow_of_exists_pow hαpow h2ne' hq.pos
      ((⟨zeta2K m n k, IntermediateField.subset_adjoin ℚ _
        (Set.mem_singleton _)⟩ : Fcyc2 m n k) ^ (l / q)) hζ
      (t := 1) ⟨z, by simpa using hz⟩
    have hadj_eq : IntermediateField.adjoin (Fcyc2 m n k)
        {twoK m n k ^ (l / q), kK m n k ^ (l / q)} =
        IntermediateField.adjoin (Fcyc2 m n k) {kK m n k ^ (l / q)} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with hw | hw
        · rw [hw]
          have hαeq : twoK m n k ^ (l / q) =
              ((algebraMap (Fcyc2 m n k)
                (IntermediateField.adjoin (Fcyc2 m n k)
                  {kK m n k ^ (l / q)}) y :
                  IntermediateField.adjoin (Fcyc2 m n k)
                    {kK m n k ^ (l / q)}) : K2MN m n k) := by
            rw [IntermediateField.coe_algebraMap_apply, hy, pow_one]
          rw [hαeq]
          exact (algebraMap (Fcyc2 m n k)
            (IntermediateField.adjoin (Fcyc2 m n k) {kK m n k ^ (l / q)}) y).2
        · rw [hw]
          exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      · exact IntermediateField.adjoin.mono (Fcyc2 m n k) _ _ (by
          intro w hw
          simp only [Set.mem_singleton_iff] at hw
          rw [hw]
          simp)
    rw [hadj_eq]
    have ho2' : Module.finrank (Fcyc2 m n k)
        (IntermediateField.adjoin (Fcyc2 m n k) {kK m n k ^ (l / q)}) = q := by
      rw [finrank_adjoin_prime_pow_order hq
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hkne)
        ((⟨zeta2K m n k, IntermediateField.subset_adjoin ℚ _
          (Set.mem_singleton _)⟩ : Fcyc2 m n k) ^ (l / q)) hζ
        hβint' hβpow, if_neg (fun h => hnot2 (hA2.mp h))]
    exact ho2'.trans (pow_one q).symm

/-! ## 3. Power laws at `l` for the two generators -/

/-- `(2^{1/m})^l = 2^{l/m}` in `K2MN`. -/
theorem twoK_pow_lcm {m n : ℕ} (hm : m ≠ 0) (k : ℤ) :
    twoK m n k ^ (Nat.lcm m n) = (2 : K2MN m n k) ^ (Nat.lcm m n / m) := by
  have hml : m ∣ Nat.lcm m n := Nat.dvd_lcm_left m n
  obtain ⟨u, hu⟩ := hml
  have hu' : Nat.lcm m n / m = u := by
    rw [hu]
    exact Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hm)
  calc twoK m n k ^ (Nat.lcm m n) = twoK m n k ^ (m * u) := by rw [hu]
    _ = (twoK m n k ^ m) ^ u := by rw [pow_mul]
    _ = (2 : K2MN m n k) ^ u := by rw [twoK_pow hm k]
    _ = (2 : K2MN m n k) ^ (Nat.lcm m n / m) := by rw [hu']

/-- `(k^{1/n})^l = k^{l/n}` in `K2MN`. -/
theorem kK_pow_lcm {m n : ℕ} (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    kK m n k ^ (Nat.lcm m n) = ((k : ℤ) : K2MN m n k) ^ (Nat.lcm m n / n) := by
  have hnl : n ∣ Nat.lcm m n := Nat.dvd_lcm_right m n
  obtain ⟨u, hu⟩ := hnl
  have hu' : Nat.lcm m n / n = u := by
    rw [hu]
    exact Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hn)
  calc kK m n k ^ (Nat.lcm m n) = kK m n k ^ (n * u) := by rw [hu]
    _ = (kK m n k ^ n) ^ u := by rw [pow_mul]
    _ = ((k : ℤ) : K2MN m n k) ^ u := by rw [kK_pow hn hk]
    _ = ((k : ℤ) : K2MN m n k) ^ (Nat.lcm m n / n) := by rw [hu']

/-! ## 4. The `2`-step degree divides a power of two -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **2-step divisibility (base 2).** The `2`-step degree
`[Fcyc2⟮2^e₂, k^e₂⟯ : Fcyc2]` divides `2^(2s)`, where
`s = l.factorization 2` and `e₂ = l / 2^s`: each of the two tower
steps has degree dividing `2^s` by the D1 order lemma
(`finrank_adjoin_radical_dvd`). -/
theorem finrank_two_step_dvd_pow_two_two {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc2 m n k)] [NumberField (K2MN m n k)] :
    Module.finrank (Fcyc2 m n k)
        (IntermediateField.adjoin (Fcyc2 m n k)
          {twoK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)),
           kK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))}) ∣
      2 ^ (2 * ((Nat.lcm m n).factorization 2)) := by
  classical
  set l := Nat.lcm m n with hldef
  set s := l.factorization 2 with hsdef
  set e2 := l / 2 ^ s with he2def
  set A : K2MN m n k := twoK m n k ^ e2 with hAdef
  set B : K2MN m n k := kK m n k ^ e2 with hBdef
  set F1 : IntermediateField (Fcyc2 m n k) (K2MN m n k) :=
    IntermediateField.adjoin (Fcyc2 m n k) {A} with hF1def
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have h2pow_dvd : 2 ^ s ∣ l := Nat.ordProj_dvd l 2
  have he2mul : e2 * 2 ^ s = l := Nat.div_mul_cancel h2pow_dvd
  have h2spos : 0 < 2 ^ s := pow_pos (by norm_num) _
  have h2neQ : ((2 : ℚ) ^ (l / m)) ≠ 0 := by positivity
  have hkneQ : ((k : ℚ) ^ (l / n)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hk)
  have h2neF : algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (l / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h2neQ
  have hkneF : algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hkneQ
  -- integrality of the powered generators over Fcyc2
  have hAint : IsIntegral (Fcyc2 m n k) A := by
    have h1 : IsIntegral ℚ A := ((isIntegral_twoK_int hm k).pow e2).tower_top
    exact h1.tower_top
  have hBint : IsIntegral (Fcyc2 m n k) B := by
    have h1 : IsIntegral ℚ B := ((isIntegral_kK_int hn hk).pow e2).tower_top
    exact h1.tower_top
  have hApow : A ^ (2 ^ s) =
      algebraMap (Fcyc2 m n k) (K2MN m n k)
        (algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (l / m))) := by
    calc A ^ (2 ^ s) = twoK m n k ^ l := by rw [hAdef, ← pow_mul, he2mul]
      _ = (2 : K2MN m n k) ^ (l / m) := twoK_pow_lcm hm k
      _ = algebraMap (Fcyc2 m n k) (K2MN m n k)
            (algebraMap ℚ (Fcyc2 m n k) ((2 : ℚ) ^ (l / m))) := by
          simp only [map_pow, map_ofNat]
  have hBpow : B ^ (2 ^ s) =
      algebraMap (Fcyc2 m n k) (K2MN m n k)
        (algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n))) := by
    calc B ^ (2 ^ s) = kK m n k ^ l := by rw [hBdef, ← pow_mul, he2mul]
      _ = ((k : ℤ) : K2MN m n k) ^ (l / n) := kK_pow_lcm hn hk
      _ = algebraMap (Fcyc2 m n k) (K2MN m n k)
            (algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n))) := by
          simp only [map_pow, map_intCast]
  -- primitive `2^s`-th root in Fcyc2: `ζ^(e₂)`
  set ζF : Fcyc2 m n k :=
    ⟨zeta2K m n k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ with hζFdef
  have hζprim : IsPrimitiveRoot ζF l := by
    constructor
    · apply Subtype.ext
      show (zeta2K m n k) ^ l = 1
      exact (zeta2K_prim hm hn k).pow_eq_one
    · intro t ht
      apply (zeta2K_prim hm hn k).dvd_of_pow_eq_one
      have h2 := congrArg Subtype.val ht
      simpa using h2
  have hη : IsPrimitiveRoot (ζF ^ e2) (2 ^ s) :=
    hζprim.pow (by positivity) he2mul.symm
  -- first step degree divides `2^s`
  have hdvd1 : Module.finrank (Fcyc2 m n k) F1 ∣ 2 ^ s :=
    finrank_adjoin_radical_dvd hAint hApow h2spos h2neF (ζF ^ e2) hη
  -- second step over `F1`, inlined (Phase 65/68 pattern)
  have hle : F1 ≤ IntermediateField.adjoin (Fcyc2 m n k) {A, B} :=
    IntermediateField.adjoin.mono (Fcyc2 m n k) _ _ (by
      intro w hw
      simp only [Set.mem_singleton_iff] at hw
      rw [hw]
      simp)
  letI : Algebra F1 (IntermediateField.adjoin (Fcyc2 m n k) {A, B}) :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower (Fcyc2 m n k) F1
      (IntermediateField.adjoin (Fcyc2 m n k) {A, B}) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro y
      apply Subtype.ext
      show algebraMap (Fcyc2 m n k) (K2MN m n k) y =
        algebraMap F1 (K2MN m n k) (algebraMap (Fcyc2 m n k) F1 y)
      exact IsScalarTower.algebraMap_apply (Fcyc2 m n k) F1 (K2MN m n k) y)
  let B' : IntermediateField.adjoin (Fcyc2 m n k) {A, B} :=
    ⟨B, IntermediateField.subset_adjoin (Fcyc2 m n k) _ (by simp)⟩
  have hB'pow : B' ^ (2 ^ s) =
      algebraMap F1 (IntermediateField.adjoin (Fcyc2 m n k) {A, B})
        (algebraMap (Fcyc2 m n k) F1
          (algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n)))) := by
    apply Subtype.ext
    show B ^ (2 ^ s) = algebraMap (Fcyc2 m n k) (K2MN m n k)
      (algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n)))
    exact hBpow
  have hB'int : IsIntegral F1 B' := by
    refine ⟨X ^ (2 ^ s) - C (algebraMap (Fcyc2 m n k) F1
        (algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n)))),
      Polynomial.monic_X_pow_sub_C _ h2spos.ne', ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hB'pow, sub_self]
  have hadjtop : IntermediateField.adjoin F1 {B'} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : (z : K2MN m n k) ∈ Algebra.adjoin (Fcyc2 m n k) {A, B} := by
      have h2 : (z : K2MN m n k) ∈
          (IntermediateField.adjoin (Fcyc2 m n k) {A, B}).toSubalgebra :=
        (IntermediateField.mem_toSubalgebra _ _).mpr z.2
      rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun w hw => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            exact hAint.isAlgebraic
          · rw [hw]
            exact hBint.isAlgebraic)] at h2
    have key : ∀ w ∈ Algebra.adjoin (Fcyc2 m n k) {A, B},
        ∃ v ∈ Algebra.adjoin F1 {B'}, (v : K2MN m n k) = w := by
      intro w hw
      induction hw using Algebra.adjoin_induction with
      | mem w hw =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with hw | hw
        · rw [hw]
          exact ⟨algebraMap F1 (IntermediateField.adjoin (Fcyc2 m n k) {A, B})
              ⟨A, IntermediateField.subset_adjoin (Fcyc2 m n k) _
                (Set.mem_singleton A)⟩,
              Subalgebra.algebraMap_mem _ _, by
              show (A : K2MN m n k) = A
              rfl⟩
        · rw [hw]
          exact ⟨B', Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩
      | algebraMap r =>
        exact ⟨algebraMap F1 (IntermediateField.adjoin (Fcyc2 m n k) {A, B})
            (algebraMap (Fcyc2 m n k) F1 r),
          Subalgebra.algebraMap_mem _ _, by
          show algebraMap F1 (K2MN m n k) (algebraMap (Fcyc2 m n k) F1 r) =
            algebraMap (Fcyc2 m n k) (K2MN m n k) r
          exact (IsScalarTower.algebraMap_apply (Fcyc2 m n k) F1 (K2MN m n k) r).symm⟩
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
    show v ∈ (IntermediateField.adjoin F1 {B'}).toSubalgebra
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun w hw => by
      rw [Set.mem_singleton_iff] at hw
      rw [hw]
      exact hB'int.isAlgebraic)]
    exact hv
  have hdvd2 : Module.finrank F1
      (IntermediateField.adjoin (Fcyc2 m n k) {A, B}) ∣ 2 ^ s := by
    have hord := finrank_adjoin_radical_dvd (F := F1)
      (E := IntermediateField.adjoin (Fcyc2 m n k) {A, B})
      hB'int hB'pow h2spos
      (a := algebraMap (Fcyc2 m n k) F1
        (algebraMap ℚ (Fcyc2 m n k) ((k : ℚ) ^ (l / n))))
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Fcyc2 m n k) F1)).mpr hkneF)
      (algebraMap (Fcyc2 m n k) F1 (ζF ^ e2))
      (hη.map_of_injective (FaithfulSMul.algebraMap_injective (Fcyc2 m n k) F1))
    rw [hadjtop, IntermediateField.finrank_top'] at hord
    exact hord
  have htower : Module.finrank (Fcyc2 m n k)
        (IntermediateField.adjoin (Fcyc2 m n k) {A, B}) =
      Module.finrank (Fcyc2 m n k) F1 *
        Module.finrank F1 (IntermediateField.adjoin (Fcyc2 m n k) {A, B}) :=
    (Module.finrank_mul_finrank (Fcyc2 m n k) F1 _).symm
  have hdvd_mul : Module.finrank (Fcyc2 m n k)
        (IntermediateField.adjoin (Fcyc2 m n k) {A, B}) ∣ 2 ^ s * 2 ^ s := by
    rw [htower]
    exact Nat.mul_dvd_mul hdvd1 hdvd2
  have hpow_eq : 2 ^ s * 2 ^ s = 2 ^ (2 * s) := by
    rw [← pow_add]
    congr 1
    ring
  rwa [hpow_eq] at hdvd_mul

/-! ## 5. Bézout: the exponents at the primes of `l` have gcd `1` -/

/-- The exponents at the prime divisors of `l` (with the `2`-part
exponent `e₂ = l / 2^s`) have gcd `1`, for squarefree `m, n`.  Here the
index set is `insert 2 l.primeFactors` so the `2`-part is always
included (unlike the base-4 `2l` where `2` is automatic). -/
theorem gcd_lcm_exponents_eq_one {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) :
    (insert 2 (Nat.lcm m n).primeFactors).gcd
        (fun q => if q = 2 then
          Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)
        else Nat.lcm m n / q) = 1 := by
  classical
  set l := Nat.lcm m n with hldef
  set s := l.factorization 2 with hsdef
  set e2 := l / 2 ^ s with he2def
  set S := insert 2 l.primeFactors with hSdef
  set e : ℕ → ℕ := fun q => if q = 2 then e2 else l / q with hedef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl_ne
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
  have hl_le : ∀ p : ℕ, l.factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one hl_ne).mp hl_sq
  have h2pow_dvd : 2 ^ s ∣ l := Nat.ordProj_dvd l 2
  have he2_ne : e2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hlpos h2pow_dvd) (pow_pos (by norm_num) _)).ne'
  have he2_dvd : e2 ∣ l := Nat.div_dvd_of_dvd h2pow_dvd
  have he2val : e 2 = e2 := by simp [hedef]
  have heodd : ∀ {q : ℕ}, q ≠ 2 → e q = l / q := by
    intro q hq
    simp [hedef, hq]
  have hfact_e2 : e2.factorization 2 = 0 := by
    rw [he2def, Nat.factorization_div h2pow_dvd, Finsupp.tsub_apply,
      Nat.factorization_pow_self Nat.prime_two, hsdef, Nat.sub_self]
  have h2_not_dvd_e2 : ¬ (2 : ℕ) ∣ e2 := by
    intro hdvd
    have hpos := Nat.prime_two.factorization_pos_of_dvd he2_ne hdvd
    rw [hfact_e2] at hpos
    exact lt_irrefl 0 hpos
  have h2mem : 2 ∈ S := by simp [hSdef]
  have hp_not_dvd_div : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ∣ l → ¬ p ∣ (l / p) := by
    intro p hp hp2 hpl hdvd
    have hdiv_ne : l / p ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hlpos hpl) hp.pos).ne'
    have hpos : 0 < (l / p).factorization p :=
      hp.factorization_pos_of_dvd hdiv_ne hdvd
    have hfact0 : (l / p).factorization p = 0 := by
      rw [Nat.factorization_div hpl, Finsupp.tsub_apply, Nat.Prime.factorization_self hp]
      have h1 : 0 < l.factorization p := hp.factorization_pos_of_dvd hl_ne hpl
      have h2 := hl_le p
      omega
    rw [hfact0] at hpos
    exact lt_irrefl 0 hpos
  by_contra hne
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpe2 : p ∣ e2 := by
    have h := dvd_trans hpdvd (Finset.gcd_dvd h2mem)
    rwa [he2val] at h
  by_cases hp2 : p = 2
  · subst hp2
    exact h2_not_dvd_e2 hpe2
  · have hpl : p ∣ l := dvd_trans hpe2 he2_dvd
    have hpmem : p ∈ S := by
      rw [hSdef]
      exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hpprime, hpl, hl_ne⟩)
    have hpep : p ∣ e p := dvd_trans hpdvd (Finset.gcd_dvd hpmem)
    rw [heodd hp2] at hpep
    exact hp_not_dvd_div hpprime hp2 hpl hpep

/-! ## 6. The generators generate the top field -/

/-- **Generation (combined, base 2).** `Fcyc2⟮2^{1/m}, k^{1/n}⟯ = K2MN`:
restrict scalars (Phase 240 β-step generation) along `Fcyc2⟮2^{1/m}⟯ = Fα₂`. -/
theorem adjoin_fcyc2_twoK_kK_eq_top {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hk : k ≠ 0) :
    IntermediateField.adjoin (Fcyc2 m n k) {twoK m n k, kK m n k} = ⊤ := by
  classical
  have htop := adjoin_kK_eq_top hm hn hk
  have h2 : (IntermediateField.adjoin (Falpha2 m n k) {kK m n k}).restrictScalars
        (Fcyc2 m n k) = ⊤ := by
    rw [htop]
    simp
  unfold Falpha2 at h2
  rw [IntermediateField.adjoin_simple_adjoin_simple] at h2
  exact h2

/-! ## 7. Odd product assembly at base 2 -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Odd product assembly (base 2).** For squarefree `m, n ≠ 0` and
`k ≠ 0` with the odd-prime valuation hypothesis `hr`, the degree
`[K2MN : Fcyc2]` is the `2`-step degree `d₂` (stated as the finrank
over `Fcyc2⟮2^e₂, k^e₂⟯`, `e₂ = l / 2^s`, `s = l.factorization 2`; no
closed form for `d₂` is claimed) times the odd prime product
`∏ q^(1 + [q ∣ gcd(m,n)])`. -/
theorem finrank_fcyc2_K2MN_eq_d2_mul_odd_prod240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc2 m n k)] [NumberField (K2MN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank (Fcyc2 m n k) (K2MN m n k) =
      Module.finrank (Fcyc2 m n k)
          (IntermediateField.adjoin (Fcyc2 m n k)
            {twoK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)),
             kK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))}) *
        ∏ q ∈ ((Nat.lcm m n).primeFactors.erase 2),
          q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) := by
  classical
  set l := Nat.lcm m n with hldef
  set s := l.factorization 2 with hsdef
  set e2 := l / 2 ^ s with he2def
  set S := insert 2 l.primeFactors with hSdef
  set e : ℕ → ℕ := fun q => if q = 2 then e2 else l / q with hedef
  set d : ℕ → ℕ := fun q => if q = 2 then
      Module.finrank (Fcyc2 m n k)
        (IntermediateField.adjoin (Fcyc2 m n k) {twoK m n k ^ e2, kK m n k ^ e2})
    else q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) with hddef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have h2mem : 2 ∈ S := by simp [hSdef]
  have hprime_of_mem : ∀ {q : ℕ}, q ∈ S → q.Prime := by
    intro q hq
    rw [hSdef] at hq
    rcases Finset.mem_insert.mp hq with h | h
    · rw [h]
      exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors h
  have hdvd_l_of_mem : ∀ {q : ℕ}, q ∈ S → q ≠ 2 → q ∣ l := by
    intro q hq hq2
    rw [hSdef] at hq
    rcases Finset.mem_insert.mp hq with h | h
    · exact absurd h hq2
    · exact Nat.dvd_of_mem_primeFactors h
  have he2val : e 2 = e2 := by simp [hedef]
  have heodd : ∀ {q : ℕ}, q ≠ 2 → e q = l / q := by
    intro q hq
    simp [hedef, hq]
  have hd2val : d 2 = Module.finrank (Fcyc2 m n k)
      (IntermediateField.adjoin (Fcyc2 m n k)
        {twoK m n k ^ e2, kK m n k ^ e2}) := by
    simp [hddef]
  have hdodd : ∀ {q : ℕ}, q ≠ 2 →
      d q = q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) := by
    intro q hq
    simp [hddef, hq]
  -- generators are nonzero
  have htwo0 : twoK m n k ≠ 0 := by
    intro h0
    have hpow : twoK m n k ^ m = 2 := twoK_pow hm k
    rw [h0, zero_pow hm] at hpow
    norm_num at hpow
  have hk0 : kK m n k ≠ 0 := by
    intro h0
    have hpow : kK m n k ^ n = ((k : ℤ) : K2MN m n k) := kK_pow hn hk
    rw [h0, zero_pow hn] at hpow
    have hkKMN : ((k : ℤ) : K2MN m n k) ≠ 0 := by exact_mod_cast hk
    exact hkKMN hpow.symm
  -- Bézout combination of the exponents
  have hgcd_e : S.gcd e = 1 := gcd_lcm_exponents_eq_one hm hn hm_sq hn_sq
  have hbez : ∃ u : ℕ → ℤ, ∑ i ∈ S, u i * (e i : ℤ) = 1 := by
    obtain ⟨u, hu⟩ := exists_sum_mul_eq_gcd S e
    rw [hgcd_e] at hu
    exact ⟨u, by simpa using hu⟩
  -- step degrees
  have hd_step : ∀ i ∈ S,
      Module.finrank (Fcyc2 m n k)
          (IntermediateField.adjoin (Fcyc2 m n k)
            {twoK m n k ^ (e i), kK m n k ^ (e i)}) = d i := by
    intro i hi
    have hiprime : i.Prime := hprime_of_mem hi
    by_cases hi2 : i = 2
    · subst hi2
      rw [he2val, hd2val]
    · have hql : i ∣ l := hdvd_l_of_mem hi hi2
      rw [heodd hi2, hdodd hi2]
      exact finrank_step_odd_prime_two hm hn hm_sq hn_sq hk hiprime hi2 hql
        (hr i hiprime hi2 hql)
  -- coprimality of `d 2` with odd primes
  have hdvd2 : Module.finrank (Fcyc2 m n k)
        (IntermediateField.adjoin (Fcyc2 m n k) {twoK m n k ^ e2, kK m n k ^ e2}) ∣
      2 ^ (2 * s) :=
    finrank_two_step_dvd_pow_two_two hm hn hk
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
  -- pairwise coprimality of step degrees
  have hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (d i) (d j) := by
    intro i hi j hj hij
    have hiprime : i.Prime := hprime_of_mem hi
    have hjprime : j.Prime := hprime_of_mem hj
    by_cases hi2 : i = 2
    · subst hi2
      have hj2 : j ≠ 2 := Ne.symm hij
      rw [hdodd hj2, Nat.coprime_pow_right_iff (by positivity)]
      exact hd2_coprime hjprime hj2
    · by_cases hj2 : j = 2
      · subst hj2
        rw [hdodd hi2, Nat.coprime_pow_left_iff (by positivity)]
        exact (hd2_coprime hiprime hi2).symm
      · rw [hdodd hi2, hdodd hj2]
        exact Nat.coprime_pow_primes _ _ hiprime hjprime hij
  -- product formula over the adjoin, then transport to K2MN
  have hpair := finrank_adjoin_pair_eq_prod htwo0 hk0 hbez hd_step hcop
  have hadjtopK2MN := adjoin_fcyc2_twoK_kK_eq_top hm hn hk
  rw [hadjtopK2MN, IntermediateField.finrank_top'] at hpair
  have hS_erase : S.erase 2 = l.primeFactors.erase 2 := by
    rw [hSdef]
    ext q
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Or.inr h2⟩
  have hprod_split : (∏ i ∈ S, d i) =
      Module.finrank (Fcyc2 m n k)
          (IntermediateField.adjoin (Fcyc2 m n k)
            {twoK m n k ^ e2, kK m n k ^ e2}) *
        ∏ q ∈ (l.primeFactors.erase 2),
          q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) := by
    calc (∏ i ∈ S, d i) = d 2 * ∏ i ∈ S.erase 2, d i :=
          (Finset.mul_prod_erase S d h2mem).symm
      _ = Module.finrank (Fcyc2 m n k)
              (IntermediateField.adjoin (Fcyc2 m n k)
                {twoK m n k ^ e2, kK m n k ^ e2}) *
            ∏ i ∈ S.erase 2, i ^ (1 + if i ∣ Nat.gcd m n then 1 else 0) := by
          rw [hd2val]
          congr 1
          apply Finset.prod_congr rfl
          intro i hi
          have hi2 : i ≠ 2 := (Finset.mem_erase.mp hi).1
          rw [hdodd hi2]
      _ = Module.finrank (Fcyc2 m n k)
              (IntermediateField.adjoin (Fcyc2 m n k)
                {twoK m n k ^ e2, kK m n k ^ e2}) *
            ∏ q ∈ (l.primeFactors.erase 2),
              q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) := by
          rw [hS_erase]
  rw [hpair, hprod_split]

/-- Odd-part form of `finrank_fcyc2_K2MN_eq_d2_mul_odd_prod240`: the odd
prime product is `oddPart l · oddPart g`
(`prod_odd_primeFactors_erase_two_eq`). -/
theorem finrank_fcyc2_K2MN_eq_d2_mul_oddPart240 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc2 m n k)] [NumberField (K2MN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank (Fcyc2 m n k) (K2MN m n k) =
      Module.finrank (Fcyc2 m n k)
          (IntermediateField.adjoin (Fcyc2 m n k)
            {twoK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)),
             kK m n k ^ (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2))}) *
        oddPart (Nat.lcm m n) * oddPart (Nat.gcd m n) := by
  rw [finrank_fcyc2_K2MN_eq_d2_mul_odd_prod240 hm hn hm_sq hn_sq hk hr,
    prod_odd_primeFactors_erase_two_eq hm hn hm_sq hn_sq]
  simp only [oddPart]
  ring

end ProofGen.Erdos479

