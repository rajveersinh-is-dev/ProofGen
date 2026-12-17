module

public import ProofGen.Erdos479.Phase59Cyclotomic

/-!
# Erdős Problem 479: Phase 60 — Splitting Assembly

`splitCompletely (K_{m,n}) p ↔ Level_{m,n,k}(p)` outside finitely
many exceptional primes (Phase 46 audit §3.1/3.5): two Lemma R
applications (α-step `a=4, N=2m`; β-step `a=k, N=2n`) matched
through the tower `ℚ ⊆ Fcyc ⊆ Fα ⊆ K_{m,n}`, with cyclotomic step
(Phase 59), conductor bounds (Phase 57), residue glue (Phase 55),
and discriminant control in the reverse direction. The exceptional
set is bounded by the two conductor norms and the discriminant —
finite; densities downstream are unchanged (audit §3.6).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- The per-prime level predicate (filter condition of
`levelCountFour`, Phase 41). -/
def levelPred (m n : ℕ) (k : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
    (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
    (k : ZMod p) ^ (((p - 1) / 2) / n) = 1

/-- An integer not divisible by `p` does not land in a prime over `p`. -/
theorem intCast_not_mem_of_not_dvd {F : Type*} [Field F] [NumberField F]
    {p : ℕ} {a : ℤ} (ha : ¬ p ∣ a.natAbs) {P : Ideal (𝓞 F)} [P.IsPrime]
    (hP : P.LiesOver (Ideal.span {(p : ℤ)})) : ((a : 𝓞 F)) ∉ P := by
  intro hmem
  have hmemZ : a ∈ P.under ℤ := by
    show algebraMap ℤ (𝓞 F) a ∈ P
    exact_mod_cast hmem
  rw [← hP.over, Ideal.mem_span_singleton] at hmemZ
  exact ha (by simpa using Int.natAbs_dvd_natAbs.mpr hmemZ)

/-- Root transport along a ring equiv (target to source). -/
theorem exists_pow_of_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {N : ℕ} {a : A} {b : B} (he : e a = b)
    (hroot : ∃ r : B, r ^ N = b) : ∃ r : A, r ^ N = a := by
  obtain ⟨r, hr⟩ := hroot
  refine ⟨e.symm r, e.injective ?_⟩
  simp [hr, he]

/-- Root transport along a ring equiv (source to target). -/
theorem exists_pow_of_equiv' {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {N : ℕ} {a : A} {b : B} (he : e a = b)
    (hroot : ∃ r : A, r ^ N = a) : ∃ r : B, r ^ N = b := by
  obtain ⟨r, hr⟩ := hroot
  exact ⟨e r, by rw [← map_pow, hr, he]⟩

/-- Tower chain (`f`): total inertia degree `1` at `𝔭` forces `1`
at every step of `ℚ ⊆ Fcyc ⊆ Fα ⊆ K_{m,n}`. -/
theorem tower_inertiaDeg_eq_one {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hk : k ≠ 0) [NumberField (Fcyc m n k)] [NumberField (Falpha m n k)]
    [NumberField (KMN m n k)] {p : ℕ}
    (𝔭 : Ideal (𝓞 (KMN m n k))) [𝔭.IsPrime]
    [𝔭.LiesOver (Ideal.span {(p : ℤ)})] (hf : 𝔭.inertiaDeg ℤ = 1) :
    (𝔭.under (𝓞 (Fcyc m n k))).inertiaDeg ℤ = 1 ∧
      (𝔭.under (𝓞 (Falpha m n k))).inertiaDeg ℤ = 1 ∧
      (𝔭.under (𝓞 (Falpha m n k))).inertiaDeg (𝓞 (Fcyc m n k)) = 1 ∧
      𝔭.inertiaDeg (𝓞 (Falpha m n k)) = 1 ∧
      𝔭.inertiaDeg (𝓞 (Fcyc m n k)) = 1 := by
  haveI := numberField_fcyc hm hn k
  haveI := numberField_falpha hm hn hk
  haveI := numberField_KMN hm hn hk
  haveI : (𝔭.under (𝓞 (Falpha m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff, Ideal.under_under]
    exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (KMN m n k)) (P := 𝔭)
      (p := Ideal.span {(p : ℤ)})
  obtain ⟨h1, h2⟩ :=
    inertiaDeg_eq_one_and_eq_one_of_tower (F := Falpha m n k) (E := KMN m n k) (p := p) 𝔭 hf
  obtain ⟨h3, h4⟩ :=
    inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc m n k) (E := Falpha m n k) (p := p)
      (𝔭.under (𝓞 (Falpha m n k))) h1
  rw [Ideal.under_under] at h3
  have ht : 𝔭.inertiaDeg ℤ =
      (𝔭.under (𝓞 (Fcyc m n k))).inertiaDeg ℤ * 𝔭.inertiaDeg (𝓞 (Fcyc m n k)) :=
    Ideal.inertiaDeg_tower (𝔭.under (𝓞 (Fcyc m n k))) 𝔭
  rw [hf, h3, one_mul] at ht
  exact ⟨h3, h1, h4, h2, ht.symm⟩

/-- Tower chain (`e`): total ramification index `1` at `𝔭` forces
`1` at every step. -/
theorem tower_ramificationIdx_eq_one {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hk : k ≠ 0) [NumberField (Fcyc m n k)] [NumberField (Falpha m n k)]
    [NumberField (KMN m n k)] {p : ℕ}
    (𝔭 : Ideal (𝓞 (KMN m n k))) [𝔭.IsPrime]
    [𝔭.LiesOver (Ideal.span {(p : ℤ)})] (he : 𝔭.ramificationIdx ℤ = 1) :
    (𝔭.under (𝓞 (Fcyc m n k))).ramificationIdx ℤ = 1 ∧
      (𝔭.under (𝓞 (Falpha m n k))).ramificationIdx ℤ = 1 ∧
      (𝔭.under (𝓞 (Falpha m n k))).ramificationIdx (𝓞 (Fcyc m n k)) = 1 ∧
      𝔭.ramificationIdx (𝓞 (Falpha m n k)) = 1 ∧
      𝔭.ramificationIdx (𝓞 (Fcyc m n k)) = 1 := by
  haveI := numberField_fcyc hm hn k
  haveI := numberField_falpha hm hn hk
  haveI := numberField_KMN hm hn hk
  haveI : (𝔭.under (𝓞 (Falpha m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff, Ideal.under_under]
    exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (KMN m n k)) (P := 𝔭)
      (p := Ideal.span {(p : ℤ)})
  obtain ⟨h1, h2⟩ :=
    ramificationIdx_eq_one_and_eq_one_of_tower (F := Falpha m n k) (E := KMN m n k) (p := p) 𝔭 he
  obtain ⟨h3, h4⟩ :=
    ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc m n k) (E := Falpha m n k) (p := p)
      (𝔭.under (𝓞 (Falpha m n k))) h1
  rw [Ideal.under_under] at h3
  exact ⟨h3, h1, h4, h2, by
    have ht : 𝔭.ramificationIdx ℤ =
        (𝔭.under (𝓞 (Fcyc m n k))).ramificationIdx ℤ *
          𝔭.ramificationIdx (𝓞 (Fcyc m n k)) :=
      Ideal.ramificationIdx_tower (𝔭.under (𝓞 (Fcyc m n k))) 𝔭
    rw [he, h3, one_mul] at ht
    exact ht.symm⟩

/-- **Splitting assembly.** Up to the finitely many exceptional
primes dividing the two conductor norms (and the discriminant),
`K_{m,n}` splits completely at `p` iff the level conditions hold. -/
theorem splitCompletely_KMN_iff_level {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) [NumberField (Fcyc m n k)] [NumberField (Falpha m n k)]
    [NumberField (KMN m n k)] :
    ∃ dα : 𝓞 (Fcyc m n k), ∃ dβ : 𝓞 (Falpha m n k), dα ≠ 0 ∧ dβ ≠ 0 ∧
      ∀ {p : ℕ} (hp : p.Prime), ¬ p ∣ 2 * Nat.lcm m n → ¬ p ∣ k.natAbs →
        ¬ p ∣ (Algebra.norm ℤ dα).natAbs → ¬ p ∣ (Algebra.norm ℤ dβ).natAbs →
        ¬ (p : ℤ) ∣ NumberField.discr (KMN m n k) →
        (splitCompletely (KMN m n k) p ↔ levelPred m n k p) := by
  classical
  obtain ⟨dα, hdα0, hdαbound⟩ := exists_conductor_bound (F := Fcyc m n k)
    (E := Falpha m n k) (x := alphaO m n k hm) (adjoin_alphaFa_eq_top m n hm k)
  obtain ⟨dβ, hdβ0, hdβbound⟩ := exists_conductor_bound (F := Falpha m n k)
    (E := KMN m n k) (x := betaO m n k hn hk) (adjoin_betaK_eq_top hm hn hk)
  refine ⟨dα, dβ, hdα0, hdβ0, ?_⟩
  intro p hp hp2l hpk hdαp hdβp hdiscr
  haveI : Fact p.Prime := ⟨hp⟩
  haveI hspanmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hp2ne : p ≠ 2 := by
    intro h
    apply hp2l
    rw [h]
    exact dvd_mul_right 2 _
  have hp4 : ¬ p ∣ 4 := by
    intro hdvd
    apply hp2l
    have hp2 : p = 2 := by
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have hge := hp.two_le
      interval_cases p
      · rfl
      · norm_num at hdvd
      · norm_num at hp
    rw [hp2]
    exact dvd_mul_right 2 _
  have h4ne : (4 : ZMod p) ≠ 0 :=
    fun h0 => hp4 ((ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0))
  have hkne : ((k : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp (by simpa using h0)
    exact hpk (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd)
  have h2dvdp1 : 2 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2ne
    exact ⟨c, by omega⟩
  have ht_eq : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2dvdp1
  constructor
  · -- Forward: splitting ⟹ level.
    intro hsplit
    have hsplitAll : ∀ (Q : Ideal (𝓞 (KMN m n k))), Q.IsPrime →
        ((p : 𝓞 (KMN m n k))) ∈ Q →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := hsplit.2
    have hsplit_ef : ∀ (Q : Ideal (𝓞 (KMN m n k))), Q.IsPrime →
        Q.LiesOver (Ideal.span {(p : ℤ)}) →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := fun Q hQ hQL =>
      hsplitAll Q hQ ((mem_liesOver_span_iff (KMN m n k) hp hQ).mp hQL)
    -- Cyclotomic step (all primes over `p` in `Fcyc`).
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc m n k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have h𝔓ne : 𝔓 ≠ ⊥ := by
        have hmem_p : ((p : ℕ) : 𝓞 (Fcyc m n k)) ∈ 𝔓 :=
          (mem_liesOver_span_iff (Fcyc m n k) hp hprime).mp hlie
        intro hb
        rw [hb] at hmem_p
        exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
      haveI : 𝔓.IsMaximal := hprime.isMaximal h𝔓ne
      obtain ⟨Q, hQmax, hQlie⟩ :=
        Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (KMN m n k)) 𝔓
      haveI := hQmax
      haveI := hQlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc m n k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc m n k)) (B := 𝓞 (KMN m n k)) (P := Q)
            (p := 𝔓),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Fcyc m n k)) (P := 𝔓)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hQmax.isPrime hQspan
      have hfchain := tower_inertiaDeg_eq_one hm hn hk (p := p) Q hfQ
      have hechain := tower_ramificationIdx_eq_one hm hn hk (p := p) Q heQ
      have hunder : Q.under (𝓞 (Fcyc m n k)) = 𝔓 :=
        (Ideal.LiesOver.over (A := 𝓞 (Fcyc m n k)) (B := 𝓞 (KMN m n k)) (P := Q)
          (p := 𝔓)).symm
      rw [hunder] at hfchain hechain
      exact ⟨hechain.1, hfchain.1⟩
    have h2l : 2 * Nat.lcm m n ∣ p - 1 :=
      (forall_ramificationInertia_fcyc_iff hm hn k hp hp2l).mp hcyc
    -- A fixed prime `Q₀` over `p` and its steps `𝔓₀`, `𝔓₂₀`.
    obtain ⟨Q₀, hQ₀max, hQ₀lie⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (KMN m n k))
        (Ideal.span {(p : ℤ)})
    haveI := hQ₀max
    haveI := hQ₀lie
    obtain ⟨heQ₀, hfQ₀⟩ := hsplit_ef Q₀ hQ₀max.isPrime hQ₀lie
    have hfchain0 := tower_inertiaDeg_eq_one hm hn hk (p := p) Q₀ hfQ₀
    have hechain0 := tower_ramificationIdx_eq_one hm hn hk (p := p) Q₀ heQ₀
    haveI h𝔓₀lie : (Q₀.under (𝓞 (Fcyc m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (KMN m n k)) (P := Q₀)
        (p := Ideal.span {(p : ℤ)})
    haveI h𝔓₂₀lie : (Q₀.under (𝓞 (Falpha m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (KMN m n k)) (P := Q₀)
        (p := Ideal.span {(p : ℤ)})
    -- α-step over `𝔓₀`.
    have hαstep : ∀ 𝔭α : Ideal (𝓞 (Falpha m n k)), 𝔭α.IsPrime →
        𝔭α.LiesOver (Q₀.under (𝓞 (Fcyc m n k))) →
        𝔭α.ramificationIdx (𝓞 (Fcyc m n k)) = 1 ∧
          𝔭α.inertiaDeg (𝓞 (Fcyc m n k)) = 1 := by
      intro 𝔭α hprime hlie
      haveI := hprime
      haveI := hlie
      have hne : 𝔭α ≠ ⊥ := by
        intro hb
        have h2 : 𝔭α.under (𝓞 (Fcyc m n k)) = ⊥ := by simp [hb]
        rw [← Ideal.LiesOver.over (A := 𝓞 (Fcyc m n k)) (B := 𝓞 (Falpha m n k))
          (P := 𝔭α) (p := Q₀.under (𝓞 (Fcyc m n k)))] at h2
        have hmem_p : ((p : ℕ) : 𝓞 (Fcyc m n k)) ∈ Q₀.under (𝓞 (Fcyc m n k)) :=
          (mem_liesOver_span_iff (Fcyc m n k) hp inferInstance).mp h𝔓₀lie
        rw [h2] at hmem_p
        exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
      haveI : 𝔭α.IsMaximal := hprime.isMaximal hne
      obtain ⟨Q, hQmax, hQlie⟩ :=
        Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (KMN m n k)) 𝔭α
      haveI := hQmax
      haveI := hQlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Falpha m n k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Falpha m n k)) (B := 𝓞 (KMN m n k)) (P := Q)
            (p := 𝔭α),
          ← Ideal.under_under (B := 𝓞 (Fcyc m n k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc m n k)) (B := 𝓞 (Falpha m n k))
            (P := 𝔭α) (p := Q₀.under (𝓞 (Fcyc m n k))),
          Ideal.under_under (B := 𝓞 (Fcyc m n k)),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (KMN m n k)) (P := Q₀)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hQmax.isPrime hQspan
      have hfchain := tower_inertiaDeg_eq_one hm hn hk (p := p) Q hfQ
      have hechain := tower_ramificationIdx_eq_one hm hn hk (p := p) Q heQ
      have hunder : Q.under (𝓞 (Falpha m n k)) = 𝔭α :=
        (Ideal.LiesOver.over (A := 𝓞 (Falpha m n k)) (B := 𝓞 (KMN m n k)) (P := Q)
          (p := 𝔭α)).symm
      rw [hunder] at hfchain hechain
      exact ⟨hechain.2.2.1, hfchain.2.2.1⟩
    have h2m_dvd : 2 * m ∣ p - 1 :=
      dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_left m n)) h2l
    have h2n_dvd : 2 * n ∣ p - 1 :=
      dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_right m n)) h2l
    have hrootα : ∃ r : 𝓞 (Fcyc m n k) ⧸ (Q₀.under (𝓞 (Fcyc m n k))),
        r ^ (2 * m) = Ideal.Quotient.mk (Q₀.under (𝓞 (Fcyc m n k)))
          (4 : 𝓞 (Fcyc m n k)) := by
      haveI : (Q₀.under (𝓞 (Fcyc m n k))).IsPrime := inferInstance
      have hcond := hdαbound hp h𝔓₀lie hdαp
      have ha4 : ((4 : ℤ) : 𝓞 (Fcyc m n k)) ∉ Q₀.under (𝓞 (Fcyc m n k)) :=
        intCast_not_mem_of_not_dvd (by simpa using hp4) h𝔓₀lie
      have ha4' : (4 : 𝓞 (Fcyc m n k)) ∉ Q₀.under (𝓞 (Fcyc m n k)) := by
        simpa using ha4
      exact (lemmaR hp (alphaO_pow hm hn k) (by positivity)
        (fun h => hp2l (dvd_trans h (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_left m n))))
        h2m_dvd h𝔓₀lie hfchain0.1 hcond ha4').mp hαstep
    obtain ⟨eα⟩ := quotientEquivZModOfInertiaDegEqOne hp h𝔓₀lie hfchain0.1
    have hrootαZ : ∃ r : ZMod p, r ^ (2 * m) = (4 : ZMod p) :=
      exists_pow_of_equiv' eα (by simp only [map_ofNat]) hrootα
    have hpow4 : (4 : ZMod p) ^ ((p - 1) / (2 * m)) = 1 :=
      (exists_pow_zmod_iff hp (by positivity) h2m_dvd h4ne).mp hrootαZ
    -- β-step over `𝔓₂₀`.
    have hβstep : ∀ Q : Ideal (𝓞 (KMN m n k)), Q.IsPrime →
        Q.LiesOver (Q₀.under (𝓞 (Falpha m n k))) →
        Q.ramificationIdx (𝓞 (Falpha m n k)) = 1 ∧
          Q.inertiaDeg (𝓞 (Falpha m n k)) = 1 := by
      intro Q hprime hlie
      haveI := hprime
      haveI := hlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Falpha m n k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Falpha m n k)) (B := 𝓞 (KMN m n k)) (P := Q)
            (p := Q₀.under (𝓞 (Falpha m n k))),
          Ideal.under_under (B := 𝓞 (Falpha m n k)),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (KMN m n k)) (P := Q₀)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hprime hQspan
      have hfchain := tower_inertiaDeg_eq_one hm hn hk (p := p) Q hfQ
      have hechain := tower_ramificationIdx_eq_one hm hn hk (p := p) Q heQ
      exact ⟨hechain.2.2.2.1, hfchain.2.2.2.1⟩
    have hrootβ : ∃ r : 𝓞 (Falpha m n k) ⧸ (Q₀.under (𝓞 (Falpha m n k))),
        r ^ (2 * n) = Ideal.Quotient.mk (Q₀.under (𝓞 (Falpha m n k)))
          (k : 𝓞 (Falpha m n k)) := by
      haveI : (Q₀.under (𝓞 (Falpha m n k))).IsPrime := inferInstance
      have hcond := hdβbound hp h𝔓₂₀lie hdβp
      have hak : (k : 𝓞 (Falpha m n k)) ∉ Q₀.under (𝓞 (Falpha m n k)) :=
        intCast_not_mem_of_not_dvd hpk h𝔓₂₀lie
      exact (lemmaR hp (betaO_pow hm hn hk) (by positivity)
        (fun h => hp2l (dvd_trans h (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_right m n))))
        h2n_dvd h𝔓₂₀lie hfchain0.2.1 hcond hak).mp hβstep
    obtain ⟨eβ⟩ := quotientEquivZModOfInertiaDegEqOne hp h𝔓₂₀lie hfchain0.2.1
    have hrootβZ : ∃ r : ZMod p, r ^ (2 * n) = ((k : ℤ) : ZMod p) :=
      exists_pow_of_equiv' eβ (by simp only [map_intCast]) hrootβ
    have hpowk : ((k : ℤ) : ZMod p) ^ ((p - 1) / (2 * n)) = 1 :=
      (exists_pow_zmod_iff hp (by positivity) h2n_dvd hkne).mp hrootβZ
    have hlt : Nat.lcm m n ∣ (p - 1) / 2 := by
      obtain ⟨c, hc⟩ := h2l
      refine ⟨c, ?_⟩
      have hcc : 2 * ((p - 1) / 2) = 2 * (Nat.lcm m n * c) := by
        rw [ht_eq, hc]
        ring
      exact Nat.mul_left_cancel (by norm_num) hcc
    refine ⟨hp, dvd_trans (Nat.dvd_lcm_left m n) hlt,
      dvd_trans (Nat.dvd_lcm_right m n) hlt, ?_, ?_⟩
    · rw [Nat.div_div_eq_div_mul]
      exact hpow4
    · rw [Nat.div_div_eq_div_mul]
      exact hpowk
  · -- Reverse: level ⟹ splitting.
    intro hlevel
    obtain ⟨-, hmt, hnt, hpow4, hpowk⟩ := hlevel
    rw [Nat.div_div_eq_div_mul] at hpow4 hpowk
    have hlt : Nat.lcm m n ∣ (p - 1) / 2 := Nat.lcm_dvd hmt hnt
    have h2l : 2 * Nat.lcm m n ∣ p - 1 := by
      have h := Nat.mul_dvd_mul_left 2 hlt
      rwa [ht_eq] at h
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc m n k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
      (forall_ramificationInertia_fcyc_iff hm hn k hp hp2l).mpr h2l
    have h2m_dvd : 2 * m ∣ p - 1 :=
      dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_left m n)) h2l
    have h2n_dvd : 2 * n ∣ p - 1 :=
      dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_right m n)) h2l
    have hαall : ∀ (𝔓 : Ideal (𝓞 (Fcyc m n k))), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ 𝔭α : Ideal (𝓞 (Falpha m n k)), 𝔭α.IsPrime →
          𝔭α.LiesOver 𝔓 →
          𝔭α.ramificationIdx (𝓞 (Fcyc m n k)) = 1 ∧
            𝔭α.inertiaDeg (𝓞 (Fcyc m n k)) = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have hf𝔓 : 𝔓.inertiaDeg ℤ = 1 := (hcyc 𝔓 hprime hlie).2
      have hcond := hdαbound hp hlie hdαp
      have ha4 : ((4 : ℤ) : 𝓞 (Fcyc m n k)) ∉ 𝔓 :=
        intCast_not_mem_of_not_dvd (by simpa using hp4) hlie
      have ha4' : (4 : 𝓞 (Fcyc m n k)) ∉ 𝔓 := by simpa using ha4
      have hrootαZ : ∃ r : ZMod p, r ^ (2 * m) = (4 : ZMod p) :=
        (exists_pow_zmod_iff hp (by positivity) h2m_dvd h4ne).mpr hpow4
      obtain ⟨eα⟩ := quotientEquivZModOfInertiaDegEqOne hp hlie hf𝔓
      have hrootα : ∃ r : 𝓞 (Fcyc m n k) ⧸ 𝔓,
          r ^ (2 * m) = Ideal.Quotient.mk 𝔓 (4 : 𝓞 (Fcyc m n k)) :=
        exists_pow_of_equiv eα (by simp only [map_ofNat]) hrootαZ
      exact (lemmaR hp (alphaO_pow hm hn k) (by positivity)
        (fun h => hp2l (dvd_trans h (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_left m n))))
        h2m_dvd hlie hf𝔓 hcond ha4').mpr hrootα
    have hf₂ : ∀ (𝔓₂ : Ideal (𝓞 (Falpha m n k))), 𝔓₂.IsPrime →
        𝔓₂.LiesOver (Ideal.span {(p : ℤ)}) → 𝔓₂.inertiaDeg ℤ = 1 := by
      intro 𝔓₂ hprime hlie
      haveI := hprime
      haveI := hlie
      haveI h𝔓lie : (𝔓₂.under (𝓞 (Fcyc m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, Ideal.under_under]
        exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Falpha m n k)) (P := 𝔓₂)
          (p := Ideal.span {(p : ℤ)})
      have ht : 𝔓₂.inertiaDeg ℤ =
          (𝔓₂.under (𝓞 (Fcyc m n k))).inertiaDeg ℤ *
            𝔓₂.inertiaDeg (𝓞 (Fcyc m n k)) :=
        Ideal.inertiaDeg_tower (𝔓₂.under (𝓞 (Fcyc m n k))) 𝔓₂
      rw [(hcyc _ inferInstance h𝔓lie).2,
        (hαall _ inferInstance h𝔓lie 𝔓₂ hprime inferInstance).2, mul_one] at ht
      exact ht
    have hβall : ∀ (𝔓₂ : Ideal (𝓞 (Falpha m n k))), 𝔓₂.IsPrime →
        𝔓₂.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ Q : Ideal (𝓞 (KMN m n k)), Q.IsPrime →
          Q.LiesOver 𝔓₂ →
          Q.ramificationIdx (𝓞 (Falpha m n k)) = 1 ∧
            Q.inertiaDeg (𝓞 (Falpha m n k)) = 1 := by
      intro 𝔓₂ hprime hlie
      haveI := hprime
      haveI := hlie
      have hf𝔓₂ : 𝔓₂.inertiaDeg ℤ = 1 := hf₂ 𝔓₂ hprime hlie
      have hcond := hdβbound hp hlie hdβp
      have hak : (k : 𝓞 (Falpha m n k)) ∉ 𝔓₂ :=
        intCast_not_mem_of_not_dvd hpk hlie
      have hrootβZ : ∃ r : ZMod p, r ^ (2 * n) = ((k : ℤ) : ZMod p) :=
        (exists_pow_zmod_iff hp (by positivity) h2n_dvd hkne).mpr hpowk
      obtain ⟨eβ⟩ := quotientEquivZModOfInertiaDegEqOne hp hlie hf𝔓₂
      have hrootβ : ∃ r : 𝓞 (Falpha m n k) ⧸ 𝔓₂,
          r ^ (2 * n) = Ideal.Quotient.mk 𝔓₂ (k : 𝓞 (Falpha m n k)) :=
        exists_pow_of_equiv eβ (by simp only [map_intCast]) hrootβZ
      exact (lemmaR hp (betaO_pow hm hn hk) (by positivity)
        (fun h => hp2l (dvd_trans h (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_right m n))))
        h2n_dvd hlie hf𝔓₂ hcond hak).mpr hrootβ
    refine ⟨hp, fun Q hprime hmem => ?_⟩
    haveI := hprime
    have hQlie : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
      (mem_liesOver_span_iff (KMN m n k) hp hprime).mpr hmem
    haveI := hQlie
    haveI h𝔓₂₀lie : (Q.under (𝓞 (Falpha m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (KMN m n k)) (P := Q)
        (p := Ideal.span {(p : ℤ)})
    have hfQ : Q.inertiaDeg ℤ = 1 := by
      have ht : Q.inertiaDeg ℤ =
          (Q.under (𝓞 (Falpha m n k))).inertiaDeg ℤ *
            Q.inertiaDeg (𝓞 (Falpha m n k)) :=
        Ideal.inertiaDeg_tower (Q.under (𝓞 (Falpha m n k))) Q
      rw [hf₂ _ inferInstance h𝔓₂₀lie,
        (hβall _ inferInstance h𝔓₂₀lie Q hprime inferInstance).2, mul_one] at ht
      exact ht
    have hne : Q ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hmem
      exact (Nat.cast_ne_zero.mpr hp.pos.ne') hmem
    haveI : NeZero Q := ⟨hne⟩
    have hepos : 0 < Q.ramificationIdx ℤ := Q.ramificationIdx_pos ℤ
    have hnotge : ¬ 2 ≤ Q.ramificationIdx ℤ := fun hge =>
      hdiscr (dvd_discr_of_two_le_ramificationIdx (KMN m n k) hp hprime hmem hge)
    exact ⟨by omega, hfQ⟩

end ProofGen.Erdos479
