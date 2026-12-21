For OEIS A109905 (Mathlib v4.36.0), let `P m n := n*(m-n)+1` in ℕ for `n≤m`. Lemma `P_cast {m n:ℕ}(h:n≤m):((P m n:ℕ):ℤ)=(n:ℤ)*((m:ℤ)-(n:ℤ))+1` is proved by `simp[P,Nat.cast_sub h]`; henceforth cast P-values are expanded this way.

1. **`cyclotomic_two_mul_odd_eq`:** classify divisors before multiplying. If d∣4m, either 4∣d, in which case cancel 4; or 2∤d, in which case Coprime d 4 cancels 4; or d=2d′ with ¬2∣d′, in which case Coprime d′ 2 cancels 2. Thus d∣2m or d=4e, e∣m. Conversely 4e∤2m for e∣m, m odd. These are `hclass` and `hdisj` below.
```lean
theorem cyclotomic_two_mul_odd_eq {m:ℕ}(hm:Odd m):
 Polynomial.X^(2*m)+1=∏d∈m.divisors,Polynomial.cyclotomic(4*d)ℤ:=by
 have hm0:m≠0:=by rcases hm with ⟨k,rfl⟩;omega
 have h4:=Polynomial.X_pow_sub_one_eq_prod_cyclotomic(R:=ℤ)(4*m)
 have h2:=Polynomial.X_pow_sub_one_eq_prod_cyclotomic(R:=ℤ)(2*m)
 have hfac:(Polynomial.X:ℤ[X])^(4*m)-1=((Polynomial.X:ℤ[X])^(2*m)-1)*((Polynomial.X:ℤ[X])^(2*m)+1):=by
  rw[show 4*m=2*m*2 by ring,pow_mul _ (2*m) 2];ring
 have hclass:∀d:ℕ,d∣4*m→d∣2*m∨∃e,e∣m∧d=4*e:=by
  intro d hd;by_cases h4d:4∣d
  ·obtain⟨e,rfl⟩:=h4d;exact Or.inr⟨e,(mul_dvd_mul_iff_left(by norm_num)).mp hd,rfl⟩
  ·by_cases h2d:2∣d
   ·obtain⟨d',rfl⟩:=h2d
    have hodd:¬2∣d':=by rintro⟨k,rfl⟩;exact h4d⟨k,by ring⟩
    have hc2:Nat.Coprime d' 2:=((Nat.prime_two.coprime_iff_not_dvd).mpr hodd).symm
    have hd'm:d'∣m:=hc2.dvd_of_dvd_mul_left((mul_dvd_mul_iff_left(by norm_num:(2:ℕ)≠0)).mp(show 2*d'∣2*(2*m)by rw[show 2*(2*m)=4*m by ring];exact hd))
    exact Or.inl(mul_dvd_mul_left 2 hd'm)
   ·have hc4:Nat.Coprime d 4:=by
      have hc2:Nat.Coprime d 2:=((Nat.prime_two.coprime_iff_not_dvd).mpr h2d).symm
      simpa using hc2.pow_right 2
     exact Or.inl((hc4.dvd_of_dvd_mul_right hd).trans⟨2,by ring⟩)
 have hpart:(4*m).divisors=(2*m).divisors∪m.divisors.image(4*·):=by
  ext d;simp only[Nat.mem_divisors,Finset.mem_union,Finset.mem_image]
  constructor
  ·rintro⟨hd,-⟩;rcases hclass d hd with h|⟨e,he,rfl⟩
   ·exact Or.inl⟨h,by simp[hm0]⟩
   ·exact Or.inr⟨e,⟨he,hm0⟩,rfl⟩
  ·rintro(⟨h,-⟩|⟨e,⟨he,-⟩,rfl⟩)
   ·exact⟨h.trans⟨2,by ring⟩,by simp[hm0]⟩
   ·exact⟨mul_dvd_mul_left 4 he,by simp[hm0]⟩
 have hdisj:Disjoint(2*m).divisors(m.divisors.image(4*·)):=by
  rw[Finset.disjoint_left];rintro d hd⟨e,⟨he,-⟩,rfl⟩
  obtain⟨t,ht⟩:=he;obtain⟨s,hs⟩:=(Nat.mem_divisors.mp hd).1
  have hepos:0<e:=Nat.pos_of_dvd_of_pos he(Nat.pos_of_ne_zero hm0)
  have hts:t=2*s:=by
   apply Nat.mul_left_cancel hepos
   apply Nat.mul_left_cancel(by norm_num:(0:ℕ)<2)
   rw[ht]at hs
   calc 2*(e*t)=2*m:=by rw[ht]
    _=4*e*s:=hs
    _=2*(e*(2*s)):=by ring
  have htodd:Odd t:=by
   have h:=hm;rw[ht]at h;exact(Nat.odd_mul.mp h).2
  obtain⟨u,hu⟩:=htodd;omega
 have hne:(Polynomial.X:ℤ[X])^(2*m)-1≠0:=by
  intro h0;have hc:=congrArg(fun p=>p.coeff 0)h0
  simp[show 2*m≠0 by omega]at hc
 have key:((Polynomial.X:ℤ[X])^(2*m)-1)*((Polynomial.X:ℤ[X])^(2*m)+1)=((Polynomial.X:ℤ[X])^(2*m)-1)*∏d∈m.divisors,Polynomial.cyclotomic(4*d)ℤ:=by
  calc ((Polynomial.X:ℤ[X])^(2*m)-1)*((Polynomial.X:ℤ[X])^(2*m)+1)=(Polynomial.X:ℤ[X])^(4*m)-1:=hfac.symm
   _=∏d∈(4*m).divisors,Polynomial.cyclotomic d ℤ:=h4
   _=(∏d∈(2*m).divisors,Polynomial.cyclotomic d ℤ)*(∏d∈m.divisors.image(4*·),Polynomial.cyclotomic d ℤ):=by rw[hpart];exact Finset.prod_union hdisj
   _=((Polynomial.X:ℤ[X])^(2*m)-1)*∏d∈m.divisors,Polynomial.cyclotomic(4*d)ℤ:=by
      rw[←h2];congr 1
      exact Finset.prod_image(by intro a _ b _ hab;exact Nat.mul_left_cancel(by norm_num)hab)
 exact mul_left_cancel₀ hne key
```

2. **`P_six_mul_mid_eq_right`:** the inner subtraction is `6*t`; then `9*(2*t+1)^2=6*(t+1)*(6*t)+9`, so `omega` finishes after unfolding `P`.
```lean
theorem P_six_mul_mid_eq_right {t:ℕ}(ht:1≤t):
 P(6*(2*t+1))(6*(t+1))=9*(2*t+1)^2-8:=by
 have hsub:6*(2*t+1)-6*(t+1)=6*t:=by omega
 have hexp:9*(2*t+1)^2=6*(t+1)*(6*t)+9:=by ring
 simp only[P,hsub];omega
```

3. **`P_six_mul_diff_eq`:** both arguments are ≤ `6*t`, so `P_cast` applies to both; casts push through and `ring` gives the claimed difference.
```lean
theorem P_six_mul_diff_eq {t j r:ℕ}(h:j+r≤t):
 ((P(6*t)(6*(j+r)):ℕ):ℤ)-((P(6*t)(6*j):ℕ):ℤ)=36*(r:ℤ)*((t:ℤ)-2*(j:ℤ)-(r:ℤ)):=by
 have h1:6*j≤6*t:=by omega
 have h2:6*(j+r)≤6*t:=by omega
 rw[P_cast h2,P_cast h1];push_cast;ring
```

4. **`gcd_P_six_mul_r_dvd_of_coprime`:** set d=gcd(...), s=t-2j-r. Theorem3 gives d∣36rs. Since d∣P(6t,6j), coprimality transfers to d and 6t, hence to 36 and 4; with Coprime d r, cancel 36r in d∣36rs to get d∣s. The identity `4*(9t^2+1-9r^2)=4*P(6t,6j)+36*s*(2r+s)` then gives d∣4*(...), and cancelling 4 finishes.
```lean
theorem gcd_P_six_mul_r_dvd_of_coprime {t j r:ℕ}(h:j+r≤t)
 (hA:Nat.Coprime(P(6*t)(6*j))(6*t))
 (hg:Nat.Coprime(Nat.gcd(P(6*t)(6*j))(P(6*t)(6*(j+r))))r):
 ((Nat.gcd(P(6*t)(6*j))(P(6*t)(6*(j+r))):ℕ):ℤ)∣9*(t:ℤ)^2+1-9*(r:ℤ)^2:=by
 set d:=Nat.gcd(P(6*t)(6*j))(P(6*t)(6*(j+r)))with hd
 set s:ℤ:=(t:ℤ)-2*(j:ℤ)-(r:ℤ)with hs
 have hdA:d∣P(6*t)(6*j):=Nat.gcd_dvd_left _ _
 have hdB:d∣P(6*t)(6*(j+r)):=Nat.gcd_dvd_right _ _
 have hdt:Nat.Coprime d(6*t):=Nat.Coprime.coprime_dvd_left hdA hA
 have hd6:Nat.Coprime d 6:=(Nat.coprime_mul_iff_right.mp hdt).1
 have hd36:Nat.Coprime d 36:=by simpa using hd6.pow_right 2
 have hd4:Nat.Coprime d 4:=by
  have hd2:Nat.Coprime d 2:=hd6.coprime_dvd_right(by norm_num:2∣6)
  simpa using hd2.pow_right 2
 have hcop:IsCoprime(d:ℤ)(36*(r:ℤ)):=by
  have hnat:Nat.Coprime d(36*r):=Nat.coprime_mul_iff_right.mpr⟨hd36,hg⟩
  exact_mod_cast hnat
 have hdiff:(d:ℤ)∣36*(r:ℤ)*s:=by
  have hsub:(d:ℤ)∣((P(6*t)(6*(j+r)):ℕ):ℤ)-((P(6*t)(6*j):ℕ):ℤ):=dvd_sub(by exact_mod_cast hdB)(by exact_mod_cast hdA)
  rwa[P_six_mul_diff_eq h]at hsub
 have hds:(d:ℤ)∣s:=hcop.dvd_of_dvd_mul_left hdiff
 have hAint:((P(6*t)(6*j):ℕ):ℤ)=36*(j:ℤ)*((t:ℤ)-(j:ℤ))+1:=by
  rw[P_cast(by omega)];push_cast;ring
 have h4:(d:ℤ)∣4*(9*(t:ℤ)^2+1-9*(r:ℤ)^2):=by
  have hid:4*(9*(t:ℤ)^2+1-9*(r:ℤ)^2)=4*((P(6*t)(6*j):ℕ):ℤ)+36*s*(2*(r:ℤ)+s):=by rw[hAint,hs];ring
  rw[hid];exact dvd_add(dvd_mul_of_dvd_right(by exact_mod_cast hdA)4)(dvd_mul_of_dvd_right(dvd_mul_of_dvd_left hds 36)_)
 have hcop4:IsCoprime(d:ℤ)(4:ℤ):=by exact_mod_cast hd4
 exact hcop4.dvd_of_dvd_mul_left h4
```

Wave 29 adds four audited A109905 results: the odd cyclotomic factorisation, the midpoint value, the sixfold difference formula, and the coprime-controlled gcd divisibility.
Together they turn the divisor split at 4m, elementary P-algebra at multiples of six, and coprime cancellation into reusable Mathlib lemmas.
All statements keep their hypotheses visible, with no incomplete-proof or decision escapes in the blueprints.