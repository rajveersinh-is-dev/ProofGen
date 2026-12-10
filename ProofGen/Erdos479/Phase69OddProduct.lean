module

public import ProofGen.Erdos479.Phase68OddStep

/-!
# Erdős Problem 479: Phase 69 — Odd Product Assembly

`[K_{m,n} : Fcyc] = d₂ · l_odd · gcd(m,n)_odd` for squarefree
`m, n` (Phase 43 §3.3/3.5): Bézout compositum over all prime
powers dividing `2l` (Phase 63), per-odd-prime step degrees
(Phase 68), coprimality of the `2`-part step degree (a power of
`2`, via the generalized `sInf ∣ N` order lemma), and the product
identification `∏ q^(1+[q∣gcd]) = l_odd·gcd_odd`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- Generalized order divisibility: the D1 `sInf` divides `N`. -/
theorem finrank_adjoin_radical_dvd {F E : Type*} [Field F] [Field E] [Algebra F E]
    {α : E} (hαint : IsIntegral F α) {N : ℕ} {a : F}
    (hαN : α ^ N = algebraMap F E a) (hN : 0 < N) (ha : a ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η N) :
    Module.finrank F (IntermediateField.adjoin F {α}) ∣ N := by
  classical
  rw [finrank_adjoin_radical hαint hαN hN ha η hη]
  set d := sInf {t : ℕ | 0 < t ∧ ∃ x : F, x ^ N = a ^ t} with hddef
  have hNmem : N ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ N = a ^ t} := ⟨hN, a, rfl⟩
  have hdmem : d ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ N = a ^ t} :=
    Nat.sInf_mem ⟨N, hNmem⟩
  obtain ⟨hdpos, b, hb⟩ := hdmem
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow hN.ne'] at hb
    exact pow_ne_zero d ha hb.symm
  by_contra hdvdq
  have hrpos : 0 < N % d := by
    by_contra hcon
    have hzz : N % d = 0 := by omega
    exact hdvdq (Nat.dvd_of_mod_eq_zero hzz)
  have hpow : (a / b ^ (N / d)) ^ N = a ^ (N % d) := by
    have hdecomp : N = d * (N / d) + N % d := (Nat.div_add_mod N d).symm
    calc (a / b ^ (N / d)) ^ N = a ^ N / (b ^ N) ^ (N / d) := by
          rw [div_pow, ← pow_mul, mul_comm (N / d) N, pow_mul]
      _ = a ^ (N % d) := by
          rw [hb, ← pow_mul, div_eq_mul_inv, ← pow_sub₀ a ha (by omega)]
          congr 1
          omega
  have hmem : N % d ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ N = a ^ t} :=
    ⟨hrpos, a / b ^ (N / d), hpow⟩
  exact absurd (Nat.sInf_le hmem) (not_le.mpr (Nat.mod_lt N hdpos))

/-- Bézout for a finite family of naturals (Finset induction). -/
theorem exists_sum_mul_eq_gcd {ι : Type*} (s : Finset ι) (e : ι → ℕ) :
    ∃ u : ι → ℤ, ∑ i ∈ s, u i * (e i : ℤ) = ((s.gcd e : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s has ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨Function.update (fun i => Nat.gcdB (e a) (s.gcd e) * u i) a
      (Nat.gcdA (e a) (s.gcd e)), ?_⟩
    rw [Finset.sum_insert has, Finset.gcd_insert, Function.update_self]
    have h1 : ∀ i ∈ s, Function.update (fun i => Nat.gcdB (e a) (s.gcd e) * u i) a
        (Nat.gcdA (e a) (s.gcd e)) i * (e i : ℤ) =
        Nat.gcdB (e a) (s.gcd e) * (u i * (e i : ℤ)) := by
      intro i hi
      rw [Function.update_of_ne (show i ≠ a from fun h => has (h ▸ hi))]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hu]
    show Nat.gcdA (e a) (s.gcd e) * (e a : ℤ) +
        Nat.gcdB (e a) (s.gcd e) * ((s.gcd e : ℕ) : ℤ) =
      ((Nat.gcd (e a) (s.gcd e) : ℕ) : ℤ)
    rw [Nat.gcd_eq_gcd_ab]
    ring

/-- **Arithmetic identity (odd parts).** For squarefree `m, n ≠ 0`,
`∏_{q odd prime dividing l} q^(1+[q∣gcd(m,n)])` equals the product
of the odd parts of `l` and `gcd(m,n)`. -/
theorem prod_odd_primeFactors_erase_two_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) :
    (∏ q ∈ ((Nat.lcm m n).primeFactors.erase 2),
        q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0)) =
      (Nat.lcm m n / 2 ^ ((Nat.lcm m n).factorization 2)) *
        (Nat.gcd m n / 2 ^ ((Nat.gcd m n).factorization 2)) := by
  classical
  set l := Nat.lcm m n with hldef
  set g := Nat.gcd m n with hgdef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hg_ne : g ≠ 0 := by simp [hgdef, Nat.gcd_eq_zero_iff, hm, hn]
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
  have hg_le : ∀ p : ℕ, g.factorization p ≤ 1 := by
    intro p
    have h1 := (Nat.squarefree_iff_factorization_le_one hm).mp hm_sq p
    have hmin : g.factorization p = min (m.factorization p) (n.factorization p) := by
      have h := Nat.factorization_gcd hm hn
      rw [← hgdef] at h
      rw [h]
      simp [Finsupp.inf_apply]
    rw [hmin]
    omega
  have hg_dvd_l : g ∣ l :=
    dvd_trans (Nat.gcd_dvd_left m n) (Nat.dvd_lcm_left m n)
  have hglel : g.factorization ≤ l.factorization :=
    (Nat.factorization_le_iff_dvd hg_ne hl_ne).mpr hg_dvd_l
  -- factorization at a prime of a squarefree number is `[p ∣ a]`
  have hfact_of_prime : ∀ {a p : ℕ}, a ≠ 0 → (∀ q : ℕ, a.factorization q ≤ 1) →
      p.Prime → a.factorization p = (if p ∣ a then 1 else 0) := by
    intro a p ha0 hale hp
    by_cases hdvd : p ∣ a
    · rw [ite_eq_left hdvd]
      have h1 : 0 < a.factorization p := hp.factorization_pos_of_dvd ha0 hdvd
      have h2 := hale p
      omega
    · rw [ite_eq_right hdvd]
      exact Nat.factorization_eq_zero_of_not_dvd hdvd
  -- prime membership helpers
  have hprime_of_mem : ∀ {q : ℕ}, q ∈ l.primeFactors.erase 2 → q.Prime := by
    intro q hq
    have hq' := (Finset.mem_erase.mp hq).2
    exact (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hq')).1
  have hdvd_of_mem : ∀ {q : ℕ}, q ∈ l.primeFactors.erase 2 → q ∣ l := by
    intro q hq
    have hq' := (Finset.mem_erase.mp hq).2
    exact (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hq')).2.1
  -- LHS factorization
  have hterm_zero : ∀ {q p : ℕ}, q.Prime → q ≠ p →
      (q ^ (1 + if q ∣ g then 1 else 0)).factorization p = 0 := by
    intro q p hq hne
    rw [Nat.Prime.factorization_pow hq]
    simp [Ne.symm hne]
  have hLHS : ∀ p : ℕ,
      (∏ q ∈ l.primeFactors.erase 2,
          q ^ (1 + if q ∣ g then 1 else 0)).factorization p =
        (if p ∈ l.primeFactors.erase 2 then (1 + if p ∣ g then 1 else 0) else 0) := by
    intro p
    have hne : ∀ q ∈ l.primeFactors.erase 2,
        q ^ (1 + if q ∣ g then 1 else 0) ≠ 0 :=
      fun q hq => pow_ne_zero _ (hprime_of_mem hq).pos.ne'
    rw [Nat.factorization_prod_apply hne]
    by_cases hpmem : p ∈ l.primeFactors.erase 2
    · rw [ite_eq_left hpmem]
      have htermp : (p ^ (1 + if p ∣ g then 1 else 0)).factorization p =
          1 + if p ∣ g then 1 else 0 := by
        rw [Nat.Prime.factorization_pow (hprime_of_mem hpmem)]
        simp
      rw [← htermp]
      apply Finset.sum_eq_single p
      · intro q hq hqp
        exact hterm_zero (hprime_of_mem hq) hqp
      · intro hcon
        exact absurd hpmem hcon
    · rw [ite_eq_right hpmem]
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := fun h => hpmem (h ▸ hq)
      exact hterm_zero (hprime_of_mem hq) hqp
  -- RHS factorization
  have hdivl_ne : l / 2 ^ l.factorization 2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl_ne) (Nat.ordProj_dvd l 2))
      (pow_pos (by norm_num) _)).ne'
  have hdivg_ne : g / 2 ^ g.factorization 2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne) (Nat.ordProj_dvd g 2))
      (pow_pos (by norm_num) _)).ne'
  have hRHS : ∀ p : ℕ,
      ((l / 2 ^ l.factorization 2) * (g / 2 ^ g.factorization 2)).factorization p =
        (l.factorization p - (2 ^ l.factorization 2).factorization p) +
          (g.factorization p - (2 ^ g.factorization 2).factorization p) := by
    intro p
    rw [Nat.factorization_mul hdivl_ne hdivg_ne]
    simp only [Finsupp.add_apply]
    congr 1
    · rw [Nat.factorization_div (Nat.ordProj_dvd l 2)]
      simp
    · rw [Nat.factorization_div (Nat.ordProj_dvd g 2)]
      simp
  have hLHS_ne : (∏ q ∈ l.primeFactors.erase 2,
      q ^ (1 + if q ∣ g then 1 else 0)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hprime_of_mem hq).pos.ne')
  have hRHS_ne : (l / 2 ^ l.factorization 2) *
      (g / 2 ^ g.factorization 2) ≠ 0 := mul_ne_zero hdivl_ne hdivg_ne
  apply Nat.eq_of_factorization_eq hLHS_ne hRHS_ne
  intro p
  rw [hLHS p, hRHS p]
  by_cases hp2 : p = 2
  · subst hp2
    have hnotmem : (2 : ℕ) ∉ l.primeFactors.erase 2 := by
      simp
    rw [ite_eq_right hnotmem]
    rw [Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_two]
    simp
  · have hpowl : (2 ^ l.factorization 2).factorization p = 0 := by
      rw [Nat.Prime.factorization_pow Nat.prime_two]
      simp [hp2]
    have hpowg : (2 ^ g.factorization 2).factorization p = 0 := by
      rw [Nat.Prime.factorization_pow Nat.prime_two]
      simp [hp2]
    rw [hpowl, hpowg, Nat.sub_zero, Nat.sub_zero]
    by_cases hpmem : p ∈ l.primeFactors.erase 2
    · rw [ite_eq_left hpmem]
      have hpprime : p.Prime := hprime_of_mem hpmem
      have hpdvd : p ∣ l := hdvd_of_mem hpmem
      rw [hfact_of_prime hl_ne hl_le hpprime, ite_eq_left hpdvd,
        hfact_of_prime hg_ne hg_le hpprime]
    · rw [ite_eq_right hpmem]
      have hlfact0 : l.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        intro hmem
        exact hpmem (Finset.mem_erase.mpr ⟨hp2, hmem⟩)
      have hgfact0 : g.factorization p = 0 := by
        have hle := hglel p
        rw [hlfact0] at hle
        omega
      rw [hlfact0, hgfact0]

/-- The exponents at the prime divisors of `2l` (with the `2`-part
exponent `e₂ = 2l / 2^s`) have gcd `1`, for squarefree `m, n`. -/
theorem gcd_two_mul_lcm_exponents_eq_one {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) :
    (2 * Nat.lcm m n).primeFactors.gcd
        (fun q => if q = 2 then
          2 * Nat.lcm m n / 2 ^ ((2 * Nat.lcm m n).factorization 2)
        else 2 * Nat.lcm m n / q) = 1 := by
  classical
  set l := Nat.lcm m n with hldef
  set s := (2 * l).factorization 2 with hsdef
  set e2 := 2 * l / 2 ^ s with he2def
  set S := (2 * l).primeFactors with hSdef
  set e : ℕ → ℕ := fun q => if q = 2 then e2 else 2 * l / q with hedef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl_ne
  have hN_ne : 2 * l ≠ 0 := by positivity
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
  have h2pow_dvd : 2 ^ s ∣ 2 * l := Nat.ordProj_dvd (2 * l) 2
  have he2_ne : e2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (by positivity) h2pow_dvd) (pow_pos (by norm_num) _)).ne'
  have he2_dvd : e2 ∣ 2 * l := Nat.div_dvd_of_dvd h2pow_dvd
  have he2val : e 2 = e2 := by simp [hedef]
  have heodd : ∀ {q : ℕ}, q ≠ 2 → e q = 2 * l / q := by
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
  have hNfact_odd : ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      (2 * l).factorization p = l.factorization p := by
    intro p hp hp2
    have h2fact : (2 : ℕ).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    rw [Nat.factorization_mul (by norm_num) hl_ne]
    simp [h2fact]
  have hfact_one : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ∣ l →
      (2 * l).factorization p = 1 := by
    intro p hp hp2 hpl
    rw [hNfact_odd hp hp2]
    have h1 : 0 < l.factorization p := hp.factorization_pos_of_dvd hl_ne hpl
    have h2 := hl_le p
    omega
  have hp_not_dvd_div : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ∣ l →
      ¬ p ∣ (2 * l / p) := by
    intro p hp hp2 hpl hdvd
    have hplN : p ∣ 2 * l := dvd_mul_of_dvd_right hpl 2
    have hdiv_ne : 2 * l / p ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (by positivity) hplN) hp.pos).ne'
    have hpos : 0 < (2 * l / p).factorization p :=
      hp.factorization_pos_of_dvd hdiv_ne hdvd
    have hfact0 : (2 * l / p).factorization p = 0 := by
      rw [Nat.factorization_div hplN, Finsupp.tsub_apply,
        Nat.Prime.factorization_self hp, hfact_one hp hp2 hpl]
    rw [hfact0] at hpos
    exact lt_irrefl 0 hpos
  have h2mem : 2 ∈ S :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 l, hN_ne⟩
  by_contra hne
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpe2 : p ∣ e2 := by
    have h := dvd_trans hpdvd (Finset.gcd_dvd h2mem)
    rwa [he2val] at h
  by_cases hp2 : p = 2
  · subst hp2
    exact h2_not_dvd_e2 hpe2
  · have hpl : p ∣ l := by
      have hpN : p ∣ 2 * l := dvd_trans hpe2 he2_dvd
      rcases (hpprime.dvd_mul.mp hpN) with h | h
      · exfalso
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_two).mp h)
      · exact h
    have hpmem : p ∈ S :=
      Nat.mem_primeFactors.mpr ⟨hpprime, dvd_mul_of_dvd_right hpl 2, hN_ne⟩
    have hpep : p ∣ e p := dvd_trans hpdvd (Finset.gcd_dvd hpmem)
    rw [heodd hp2] at hpep
    exact hp_not_dvd_div hpprime hp2 hpl hpep

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **2-step divisibility.** The `2`-step degree
`[Fcyc⟮α^e₂, β^e₂⟯ : Fcyc]` divides `2^(2s)`, where
`s = (2l).factorization 2` and `e₂ = 2l / 2^s`: each of the two
tower steps has degree dividing `2^s` by the D1 order lemma. -/
theorem finrank_two_step_dvd_pow_two {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)] :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2)),
           betaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2))}) ∣
      2 ^ (2 * ((2 * Nat.lcm m n).factorization 2)) := by
  classical
  set l := Nat.lcm m n with hldef
  set s := (2 * l).factorization 2 with hsdef
  set e2 := 2 * l / 2 ^ s with he2def
  set A : KMN m n k := alphaK m n k ^ e2 with hAdef
  set B : KMN m n k := betaK m n k ^ e2 with hBdef
  set F1 : IntermediateField (Fcyc m n k) (KMN m n k) :=
    IntermediateField.adjoin (Fcyc m n k) {A} with hF1def
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hN_ne : 2 * l ≠ 0 := by positivity
  have h2pow_dvd : 2 ^ s ∣ 2 * l := Nat.ordProj_dvd (2 * l) 2
  have he2mul : e2 * 2 ^ s = 2 * l := Nat.div_mul_cancel h2pow_dvd
  have h2spos : 0 < 2 ^ s := pow_pos (by norm_num) _
  have h4neQ : ((4 : ℚ) ^ (l / m)) ≠ 0 := by positivity
  have hkneQ : ((k : ℚ) ^ (l / n)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hk)
  have h4neF : algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (l / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4neQ
  have hkneF : algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hkneQ
  -- integrality of the powered generators over Fcyc
  have hAint : IsIntegral (Fcyc m n k) A := by
    have h1 : IsIntegral ℚ A := ((isIntegral_alphaK_int hm k).pow e2).tower_top
    exact h1.tower_top
  have hBint : IsIntegral (Fcyc m n k) B := by
    have h1 : IsIntegral ℚ B := ((isIntegral_betaK_int hn hk).pow e2).tower_top
    exact h1.tower_top
  -- power law at `2l` for `α`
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
  -- power law at `2l` for `β`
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
  -- primitive `2^s`-th root in Fcyc: `ζ^(e₂)`
  set ζF : Fcyc m n k :=
    ⟨zetaK m n k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ with hζFdef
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
  -- first step degree divides `2^s`
  have hdvd1 : Module.finrank (Fcyc m n k) F1 ∣ 2 ^ s :=
    finrank_adjoin_radical_dvd hAint hApow h2spos h4neF (ζF ^ e2) hη
  -- second step over `F1`, inlined (Phase 65/68 pattern)
  have hle : F1 ≤ IntermediateField.adjoin (Fcyc m n k) {A, B} :=
    IntermediateField.adjoin.mono (Fcyc m n k) _ _ (by
      intro w hw
      simp only [Set.mem_singleton_iff] at hw
      rw [hw]
      simp)
  letI : Algebra F1 (IntermediateField.adjoin (Fcyc m n k) {A, B}) :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower (Fcyc m n k) F1
      (IntermediateField.adjoin (Fcyc m n k) {A, B}) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro y
      apply Subtype.ext
      show algebraMap (Fcyc m n k) (KMN m n k) y =
        algebraMap F1 (KMN m n k) (algebraMap (Fcyc m n k) F1 y)
      exact IsScalarTower.algebraMap_apply (Fcyc m n k) F1 (KMN m n k) y)
  let B' : IntermediateField.adjoin (Fcyc m n k) {A, B} :=
    ⟨B, IntermediateField.subset_adjoin (Fcyc m n k) _ (by simp)⟩
  have hB'pow : B' ^ (2 ^ s) =
      algebraMap F1 (IntermediateField.adjoin (Fcyc m n k) {A, B})
        (algebraMap (Fcyc m n k) F1
          (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)))) := by
    apply Subtype.ext
    show B ^ (2 ^ s) = algebraMap (Fcyc m n k) (KMN m n k)
      (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)))
    exact hBpow
  have hB'int : IsIntegral F1 B' := by
    refine ⟨X ^ (2 ^ s) - C (algebraMap (Fcyc m n k) F1
        (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n)))),
      Polynomial.monic_X_pow_sub_C _ h2spos.ne', ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hB'pow, sub_self]
  have hadjtop : IntermediateField.adjoin F1 {B'} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : (z : KMN m n k) ∈ Algebra.adjoin (Fcyc m n k) {A, B} := by
      have h2 : (z : KMN m n k) ∈
          (IntermediateField.adjoin (Fcyc m n k) {A, B}).toSubalgebra :=
        (IntermediateField.mem_toSubalgebra _ _).mpr z.2
      rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun w hw => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            exact hAint.isAlgebraic
          · rw [hw]
            exact hBint.isAlgebraic)] at h2
    have key : ∀ w ∈ Algebra.adjoin (Fcyc m n k) {A, B},
        ∃ v ∈ Algebra.adjoin F1 {B'}, (v : KMN m n k) = w := by
      intro w hw
      induction hw using Algebra.adjoin_induction with
      | mem w hw =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with hw | hw
        · rw [hw]
          exact ⟨algebraMap F1 (IntermediateField.adjoin (Fcyc m n k) {A, B})
              ⟨A, IntermediateField.subset_adjoin (Fcyc m n k) _
                (Set.mem_singleton A)⟩,
              Subalgebra.algebraMap_mem _ _, by
              show (A : KMN m n k) = A
              rfl⟩
        · rw [hw]
          exact ⟨B', Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩
      | algebraMap r =>
        exact ⟨algebraMap F1 (IntermediateField.adjoin (Fcyc m n k) {A, B})
            (algebraMap (Fcyc m n k) F1 r),
          Subalgebra.algebraMap_mem _ _, by
          show algebraMap F1 (KMN m n k) (algebraMap (Fcyc m n k) F1 r) =
            algebraMap (Fcyc m n k) (KMN m n k) r
          exact (IsScalarTower.algebraMap_apply (Fcyc m n k) F1 (KMN m n k) r).symm⟩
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
      (IntermediateField.adjoin (Fcyc m n k) {A, B}) ∣ 2 ^ s := by
    have hord := finrank_adjoin_radical_dvd (F := F1)
      (E := IntermediateField.adjoin (Fcyc m n k) {A, B})
      hB'int hB'pow h2spos
      (a := algebraMap (Fcyc m n k) F1
        (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (l / n))))
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Fcyc m n k) F1)).mpr hkneF)
      (algebraMap (Fcyc m n k) F1 (ζF ^ e2))
      (hη.map_of_injective (FaithfulSMul.algebraMap_injective (Fcyc m n k) F1))
    rw [hadjtop, IntermediateField.finrank_top'] at hord
    exact hord
  have htower : Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k) {A, B}) =
      Module.finrank (Fcyc m n k) F1 *
        Module.finrank F1 (IntermediateField.adjoin (Fcyc m n k) {A, B}) :=
    (Module.finrank_mul_finrank (Fcyc m n k) F1 _).symm
  have hdvd_mul : Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k) {A, B}) ∣ 2 ^ s * 2 ^ s := by
    rw [htower]
    exact Nat.mul_dvd_mul hdvd1 hdvd2
  have hpow_eq : 2 ^ s * 2 ^ s = 2 ^ (2 * s) := by
    rw [← pow_add]
    congr 1
    ring
  rwa [hpow_eq] at hdvd_mul

/-- **Generation (combined).** `Fcyc⟮α, β⟯ = K_{m,n}`: restrict
scalars (Phase 58 β-step generation) along `Fcyc⟮α⟯ = Falpha`. -/
theorem adjoin_fcyc_alphaK_betaK_eq_top {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) :
    IntermediateField.adjoin (Fcyc m n k) {alphaK m n k, betaK m n k} = ⊤ := by
  classical
  have htop := adjoin_betaK_eq_top hm hn hk
  have h2 : (IntermediateField.adjoin (Falpha m n k) {betaK m n k}).restrictScalars
        (Fcyc m n k) = ⊤ := by
    rw [htop]
    simp
  unfold Falpha at h2
  rw [IntermediateField.adjoin_simple_adjoin_simple] at h2
  exact h2

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Odd product assembly.** For squarefree `m, n ≠ 0` and `k ≠ 0`
with the odd-prime valuation hypothesis `hr`, the degree
`[K_{m,n} : Fcyc]` is the `2`-step degree `d₂` (stated as the
finrank over `Fcyc⟮α^e₂, β^e₂⟯`, `e₂ = 2l / 2^s`,
`s = (2l).factorization 2`; no closed form for `d₂` is claimed)
times the odd prime product `∏ q^(1 + [q ∣ gcd(m,n)])`. -/
theorem finrank_fcyc_KMN_eq_d2_mul_odd_prod {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) {k : ℤ} (hk : k ≠ 0)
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
        ∏ q ∈ ((Nat.lcm m n).primeFactors.erase 2),
          q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) := by
  classical
  set l := Nat.lcm m n with hldef
  set s := (2 * l).factorization 2 with hsdef
  set e2 := 2 * l / 2 ^ s with he2def
  set S := (2 * l).primeFactors with hSdef
  set e : ℕ → ℕ := fun q => if q = 2 then e2 else 2 * l / q with hedef
  set d : ℕ → ℕ := fun q => if q = 2 then
      Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ e2, betaK m n k ^ e2})
    else q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) with hddef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hN_ne : 2 * l ≠ 0 := by positivity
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
  have he2val : e 2 = e2 := by simp [hedef]
  have heodd : ∀ {q : ℕ}, q ≠ 2 → e q = 2 * l / q := by
    intro q hq
    simp [hedef, hq]
  have hd2val : d 2 = Module.finrank (Fcyc m n k)
      (IntermediateField.adjoin (Fcyc m n k)
        {alphaK m n k ^ e2, betaK m n k ^ e2}) := by
    simp [hddef]
  have hdodd : ∀ {q : ℕ}, q ≠ 2 →
      d q = q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) := by
    intro q hq
    simp [hddef, hq]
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
  have hgcd_e : S.gcd e = 1 := gcd_two_mul_lcm_exponents_eq_one hm hn hm_sq hn_sq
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
      rw [heodd hi2, hdodd hi2]
      exact finrank_step_odd_prime hm hn hm_sq hn_sq hk hiprime hi2 hql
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
          q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) := by
    calc (∏ i ∈ S, d i) = d 2 * ∏ i ∈ S.erase 2, d i :=
          (Finset.mul_prod_erase S d h2mem).symm
      _ = Module.finrank (Fcyc m n k)
              (IntermediateField.adjoin (Fcyc m n k)
                {alphaK m n k ^ e2, betaK m n k ^ e2}) *
            ∏ i ∈ S.erase 2, i ^ (1 + if i ∣ Nat.gcd m n then 1 else 0) := by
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
              q ^ (1 + if q ∣ Nat.gcd m n then 1 else 0) := by
          rw [hS_erase]
  rw [hpair, hprod_split]

end ProofGen.Erdos479
