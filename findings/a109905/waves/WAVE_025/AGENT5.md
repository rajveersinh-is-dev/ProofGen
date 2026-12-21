### 1. Divisor bounds

Let `survLocal` be the prime-local factor in the product formula for `survFactor`; isolating any prime divisor `q` gives one generic bound, with local equalities `2*2^(v₂-1)=2^v₂` and `3*(3^(v₃-1)*1)=3^v₃`.

```lean
def survLocal(p v:ℕ):ℕ:=if p=2 then 2^(v-1) else p^(v-1)*(p-2)

theorem mul_survFactor_le_of_mem_primeFactors{n q:ℕ}(hn:n≠0)(hq:q∈n.primeFactors)
    (hqf:q*survLocal q(n.factorization q)=q^(n.factorization q)):q*survFactor n≤n:=by
  have hle:∀p∈n.primeFactors,survLocal p(n.factorization p)≤p^(n.factorization p):=by
    intro p hp
    have hv:0<n.factorization p:=Nat.factorization_pos.mpr
      ⟨(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1,hn⟩
    by_cases hp2:p=2
    · subst hp2; simp only[survLocal,↓reduceIte]
      exact Nat.pow_le_pow_right(by norm_num)(Nat.sub_le _ _)
    · simp only[survLocal,hp2,↓reduceIte]
      nth_rewrite 2 [←Nat.sub_add_cancel hv]; rw[pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  calc q*survFactor n=q^(n.factorization q)*
        ∏p∈n.primeFactors.erase q,survLocal p(n.factorization p):=by
        rw[survFactor_prod_formula hn,←Finset.mul_prod_erase _ _ hq,hqf]
    _≤∏p∈n.primeFactors,p^(n.factorization p):=by
        rw[←Finset.mul_prod_erase _ _ hq]
        exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun p hp=>hle p(Finset.mem_erase.mp hp).2)
    _=n:=by simpa[Finsupp.prod,Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hn

theorem survFactor_le_half_of_even{n:ℕ}(hn:2≤n)(he:Even n):survFactor n≤n/2:=by
  have hn0:n≠0:=by omega
  have hq:2∈n.primeFactors:=Nat.mem_primeFactors.mpr⟨Nat.prime_two,he.two_dvd,hn0⟩
  have hv:0<n.factorization 2:=Nat.factorization_pos.mpr⟨Nat.prime_two,he.two_dvd,hn0⟩
  have hle:=mul_survFactor_le_of_mem_primeFactors hn0 hq(by
    simp only[survLocal,↓reduceIte]; rw[←pow_succ']; congr 1; omega)
  omega

theorem survFactor_le_third_of_three_dvd{n:ℕ}(hn:1≤n)(h3:3∣n):survFactor n≤n/3:=by
  have hn0:n≠0:=by omega
  have hq:3∈n.primeFactors:=Nat.mem_primeFactors.mpr⟨Nat.prime_three,h3,hn0⟩
  have hv:0<n.factorization 3:=Nat.factorization_pos.mpr⟨Nat.prime_three,h3,hn0⟩
  have hne3:(3:ℕ)≠2:=by norm_num
  have hle:=mul_survFactor_le_of_mem_primeFactors hn0 hq(by
    simp only[survLocal,hne3,↓reduceIte]
    rw[show (3:ℕ)-2=1 from rfl,mul_one,←pow_succ']; congr 1; omega)
  omega
```

### 2. Lower bound for zeros

Contrapositively, `23<survFactor n`; primality is excluded separately. If `n<49`, the `3∣n` case is immediate, and even/not-divisible-by-3 forces `n=48`, hence divisible by `3`. Thus all prime divisors are at least `5`, and the Ω-split completes the proof without enumerating `n`.

```lean
theorem no_zero_ge_fortynine{n:ℕ}(hn:0<n)(ha:a n=0)
    (hnex:n∉({1,6,30,54}:Finset ℕ)):49≤n∧¬n.Prime:=by
  have hsurv:23<survFactor n:=by
    by_contra h; push_neg at h
    exact no_zero_with_survFactor_le_twentythree hn h hnex ha
  have hnotp:¬n.Prime:=fun hp=>no_zero_of_prime hp ha
  refine⟨?_,hnotp⟩
  by_contra hlt; push_neg at hlt
  by_cases h3:3∣n
  · have hle:=survFactor_le_third_of_three_dvd hn h3; omega
  by_cases hev:Even n
  · have hle:=survFactor_le_half_of_even(by omega)hev; omega
  have h5:∀p:ℕ,p.Prime→p∣n→5≤p:=by
    intro p hp hdvd
    have hne2:p≠2:=by rintro rfl; exact hev(even_iff_two_dvd.mpr hdvd)
    have hne3:p≠3:=by rintro rfl; exact h3 hdvd
    have hodd:=hp.eq_two_or_odd.resolve_left hne2
    have hp2:=hp.two_le; omega
  set Ωn:=Nat.cardFactors n with hΩdef
  have hΩ:Ωn=0∨Ωn=1∨Ωn=2∨3≤Ωn:=by omega
  rcases hΩ with h0|h1|h2|hge
  · have e:=eq_one_of_cardFactors_eq_zero hn h0; simp[e] at hnex
  · exact hnotp(prime_of_cardFactors_eq_one hn h1)
  · obtain⟨p,q,hp,hq,hpq⟩:=exists_prime_mul_of_cardFactors_eq_two hn h2
    have hpdvd:p∣n:=by rw[hpq]; exact dvd_mul_right p q
    have hqdvd:q∣n:=by rw[hpq]; exact dvd_mul_left q p
    have hp5:=h5 p hp hpdvd
    have hq5:=h5 q hq hqdvd
    have hle:survFactor n≤23:=by
      by_cases hpp:p=q
      · subst hpp
        have hp6:p≤6:=by
          by_contra hc; push_neg at hc
          have h49:49≤p*p:=Nat.mul_le_mul hc hc
          omega
        have hseq:survFactor n=p*(p-2):=by
          simp[hpq,survFactor_prod_formula,survLocal,hp.factorization,hp.ne_zero]
        rw[hseq]; interval_cases p<;>norm_num at hp⊢
      · have hpne2:p≠2:=by omega
        have hqne2:q≠2:=by omega
        have hseq:survFactor n=(p-2)*(q-2):=by
          simp[hpq,survFactor_prod_formula,survLocal,hp.factorization,hq.factorization,
            hp.ne_zero,hq.ne_zero,hpp,hpne2,hqne2]
        have hp9:p≤9:=by
          by_contra hc; push_neg at hc
          have h50:50≤p*q:=Nat.mul_le_mul hc hq5
          omega
        have hq9:q≤9:=by
          by_contra hc; push_neg at hc
          have h50:50≤p*q:=Nat.mul_le_mul hp5 hc
          omega
        rw[hseq]; interval_cases p<;>interval_cases q<;>norm_num at hp hq hpp⊢
    omega
  · have h125:125≤n:=by
      have hpow:(5:ℕ)^Ωn≤n:=by
        have hfac:=Nat.factorization_prod_pow_eq_self(show n≠0 by omega)
        rw[←hfac]
        simp only[hΩdef,Nat.cardFactors,Finsupp.sum,Finsupp.prod,
          Nat.support_factorization,Finset.pow_sum]
        apply Finset.prod_le_prod'
        intro p hp
        exact Nat.pow_le_pow_left (h5 p(Nat.mem_primeFactors.mp hp).1
          (Nat.mem_primeFactors.mp hp).2.1) _
      have hge3:(5:ℕ)^3≤5^Ωn:=Nat.pow_le_pow_right(by norm_num)hge
      norm_num at hge3; omega
    omega
```

### 3. Numeric Brun check

Only the quadratic Taylor bound for `exp` on nonnegative reals is used. Splitting `2409/1000=12/5+9/1000=20*(3/25)+9/1000` gives the logarithm bound; splitting `1/4=4*(1/16)` gives the bound needed for `s₀⁺`.

```lean
theorem brun_p6_saving_check:
    2*(Real.log(11.0416:ℝ)-1+2/22.083)<3∧4+2/(Real.exp(1/4)-1)<11.05:=by
  have hquad:∀x:ℝ,0≤x→1+x+x^2/2≤Real.exp x:=
    fun x hx=>Real.quadratic_le_exp_of_nonneg hx
  have hexp24:(1409/1250:ℝ)^20≤Real.exp(12/5):=by
    have h1:(1409/1250:ℝ)≤Real.exp(3/25):=by
      have h:=hquad(3/25)(by norm_num); norm_num at h; exact h
    have he:Real.exp(12/5)=Real.exp(3/25)^20:=by
      rw[←Real.exp_nat_mul]; congr 1; norm_num
    rw[he]; exact pow_le_pow_left₀(by norm_num)h1 20
  have hexp2409:(11.0416:ℝ)<Real.exp(2409/1000):=by
    have h9:(1009/1000:ℝ)≤Real.exp(9/1000):=by
      have h:=hquad(9/1000)(by norm_num); norm_num at h; exact h
    have he:Real.exp(2409/1000)=Real.exp(12/5)*Real.exp(9/1000):=by
      rw[←Real.exp_add]; congr 1; norm_num
    rw[he]
    calc (11.0416:ℝ)<(1409/1250:ℝ)^20*(1009/1000):=by norm_num
      _≤Real.exp(12/5)*Real.exp(9/1000):=
          mul_le_mul hexp24 h9(by norm_num)(Real.exp_nonneg _)
  have hlog:Real.log(11.0416:ℝ)<2409/1000:=by
    rw[Real.log_lt_iff(by norm_num)]; exact hexp2409
  have hexp14:(181/141:ℝ)<Real.exp(1/4):=by
    have h1:(545/512:ℝ)≤Real.exp(1/16):=by
      have h:=hquad(1/16)(by norm_num); norm_num at h; exact h
    have he:Real.exp(1/4)=Real.exp(1/16)^4:=by
      rw[←Real.exp_nat_mul]; congr 1; norm_num
    rw[he]
    calc (181/141:ℝ)<(545/512:ℝ)^4:=by norm_num
      _≤Real.exp(1/16)^4:=pow_le_pow_left₀(by norm_num)h1 4
  refine⟨?_,?_⟩
  · have hnum:(2:ℝ)*(2409/1000-1+2/22.083)<3:=by norm_num; linarith
  · have hpos:(0:ℝ)<Real.exp(1/4)-1:=by linarith
    have hlt:2/(Real.exp(1/4)-1)<141/20:=by rw[div_lt_iff₀ hpos]; linarith
    linarith
```

### 4. Baseline structure

No structural cleanup is needed: keep the 184-theorem baseline untouched, append only `survLocal`/product-formula interface if not already explicit, the generic prime-factor bound, `survFactor_le_half_of_even`, `survFactor_le_third_of_three_dvd`, `no_zero_ge_fortynine`, and `brun_p6_saving_check`; rename nothing, then append these names to the audit list and rerun full build, axiom audit, and marker scan.

- §1 isolates one prime factor to obtain both divisor bounds.
- §2 combines them with the Ω-split to force `49≤n` and non-primeness without enumerating `n`.
- §3 verifies both numeric inequalities, and §4 requires no baseline restructuring.