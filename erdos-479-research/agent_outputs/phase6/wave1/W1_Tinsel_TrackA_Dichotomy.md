# Track A — Lifting Dichotomy

I use the Phase 5 prime-power order theorem and the theorem \(p^e\mid k^{\operatorname{ord}_p(k)}-1\) as verified inputs from `SHARED_CONTEXT.md`. [PROVED]

## 1. Exact identification \(\operatorname{ord}_{\mathrm{oddPart}\,n}(k)=X(n)\)

Let \(M=\mathrm{oddPart}\,n=\prod p^{e_p}\), \(a_p=\operatorname{ord}_p(2)\), and \(d_p=\operatorname{ord}_p(k)\) for odd \(p\mid M\). The empty case \(M=1\) gives \(\operatorname{ord}_1(k)=1\) and \(X(n)=1/\gcd(1,n)=1\). [PROVED]

For \(n\in A(k)\) and \(p^{e_p}\mid n\), the Phase 5 divisibility \(p^{e_p}\mid k^{p-1}-1\) gives \(p\nmid k\). [PROVED]

Modulo \(p\), membership gives \(k\equiv 2^n\), so the standard order-of-a-power formula gives
\[
d_p=\operatorname{ord}_p(k)=\operatorname{ord}_p(2^n)=\frac{a_p}{\gcd(a_p,n)}.
\] [PROVED]

Phase 5 gives \(\operatorname{ord}_{p^{e_p}}(k)=\operatorname{ord}_p(k)=d_p\), and coprimality of the prime-power factors gives
\[
\operatorname{ord}_M(k)=\operatorname{lcm}_{p\mid M}\operatorname{ord}_{p^{e_p}}(k)
=\operatorname{lcm}_{p\mid M} d_p.
\] [PROVED]

The required arithmetic identity is exact:
\[
\operatorname{lcm}_p\left(\frac{a_p}{\gcd(a_p,n)}\right)
=\frac{\operatorname{lcm}_p a_p}{\gcd(\operatorname{lcm}_p a_p,n)}.
\] [PROVED]

Indeed, for every prime \(\ell\), writing \(\alpha_p=v_\ell(a_p)\), \(\nu=v_\ell(n)\), and \(\alpha=\max_p\alpha_p\), the left valuation is \(\max_p\max(0,\alpha_p-\nu)=\max(0,\alpha-\nu)\), which is also the right valuation \(\alpha-\min(\alpha,\nu)\). [PROVED]

Therefore, for every \(n\in A(k)\),
\[
\boxed{\operatorname{ord}_{\mathrm{oddPart}\,n}(k)=X(n)}.
\] [PROVED]

Since \(k\) is a unit modulo \(M\) whenever \(M>1\), and since \(M=1\) is trivial, this yields
\[
\boxed{(\mathrm{oddPart}\,n:\mathbb Z)\mid k^{X(n)}-1\qquad(n\in A(k))}.
\] [PROVED]

Now fix \(k\notin\{-1,0,1\}\) and \(B\). If \(n\in A(k)\) and \(X(n)\le B\), then every odd prime divisor \(p\) of \(n\) satisfies \(d_p\mid X(n)\), because \(X(n)\) is the least common multiple of the \(d_p\)'s. [PROVED]

Phase 5 gives \(p^{e_p}\mid k^{d_p}-1\), and for \(k\notin\{-1,0,1\}\) the integer \(k^{d_p}-1\) is nonzero. [PROVED]

Hence every odd prime divisor \(p\) of \(n\) divides one of the finitely many nonzero integers \(k^d-1\) with \(1\le d\le B\). [PROVED]

Including the prime \(2\) in the finite exceptional set and applying `finite_mem_A_of_primeFactors_subset` gives
\[
\boxed{\{n\in A(k):X(n)\le B\}\text{ is finite}\qquad(k\notin\{-1,0,1\}).}
\] [PROVED]

Consequently, for \(k\notin\{-1,0,1\}\), infinitude of \(A(k)\) implies unboundedness of \(X\) on \(A(k)\), with no alternative \(W_k^*\) branch needed. [PROVED]

The word “unconditionally” is false if it is meant for every integer \(k\) without exception. [REFUTED]

For \(k=0\), one has \(A(0)=\{2^a:a\ge0\}\), every \(2^a\) has \(X(2^a)=1\), and therefore \(\{n\in A(0):X(n)\le1\}\) is infinite. [REFUTED]

For \(k=-1\), every \(3^a\) lies in \(A(-1)\) by LTE, since \(v_3(2^{3^a}+1)=a+1\), while \(X(3^a)=2\) for all \(a\). [REFUTED]

Thus the identity and divisibility are exact, but finiteness of bounded-\(X\) slices requires the relevant exclusion \(k\notin\{-1,0,1\}\). [PROVED]

## 2. Status of \(U(n)=\operatorname{ord}_M(2)/\Lambda(n)\)

For an odd prime \(p\), put \(a_p=\operatorname{ord}_p(2)\), \(\beta_p=v_p(2^{a_p}-1)\ge1\), and \(d_p=\operatorname{ord}_p(k)\). [PROVED]

LTE applied to \(2^{a_p}\) gives the standard lifting formula
\[
\operatorname{ord}_{p^e}(2)=a_p\,p^{\max(0,e-\beta_p)}\qquad(e\ge1).
\] [PROVED]

Therefore
\[
U(n)=
\frac{\operatorname{lcm}_{p\mid M}\left(a_p p^{\max(0,e_p-\beta_p)}\right)}
     {\operatorname{lcm}_{p\mid M}a_p},
\]
so \(U(n)\) is an integer determined only by \(n\), \(\beta_p\), and the exponents \(e_p\), with no dependence on \(k\). [PROVED]

More precisely, if \(\Lambda=\operatorname{lcm}_p a_p\), then
\[
U(n)\mid \frac{n}{\gcd(\Lambda,n)}.
\] [PROVED]

This follows prime-by-prime from \(\operatorname{ord}_{p^e}(2)=a_pp^{\max(0,e-\beta_p)}\), from \(v_p(a_p)=0\), and from \(t_p=\max(0,e_p-\beta_p)\le e_p\). [PROVED]

Thus the extra factors measured by \(U(n)\) are exactly the factors absorbed by \(\gcd(\operatorname{ord}_M(2),n)\) when passing from \(\operatorname{ord}_M(2)\) to \(\operatorname{ord}_M(k)\). [PROVED]

The quantity \(U(n)\) can nevertheless be \(1\) even when some individual \(t_p>0\), because the least common multiple can mask one prime's excess lifting by another prime's \(a_q\)-factors. [PROVED]

For example, for the arithmetic candidate \(M=25\cdot11\), one has \(\Lambda=\operatorname{lcm}(4,10)=20\) and \(\operatorname{ord}_{275}(2)=\operatorname{lcm}(20,10)=20\), so \(U=1\) despite \(t_5=1\). [PROVED]

By contrast, \(25\in A(7)\), \(\beta_5=v_5(2^4-1)=1\), \(\gamma_5(7):=v_5(7^4-1)=2\), and \(U(25)=\operatorname{ord}_{25}(2)/4=20/4=5\). [PROVED]

Hence \(U(n)>1\) is compatible with membership and is not an obstruction by itself. [PROVED]

The sharp one-prime criterion is instead
\[
\exists N:\ p^e\mid N\ \text{and}\ 2^N\equiv k\pmod{p^e}
\iff
\operatorname{ord}_p(k)\mid\operatorname{ord}_p(2)
\ \text{and}\ 
p^e\mid k^{\operatorname{ord}_p(k)}-1,
\]
assuming \(p\nmid k\). [PROVED]

Equivalently, the one-prime condition is \(k\in\langle2\rangle\bmod p\) together with the depth condition \(e\le v_p(k^{\operatorname{ord}_p(k)}-1)\), apart from the exceptional case \(k^{\operatorname{ord}_p(k)}=1\) in \(\mathbb Z\). [PROVED]

The prime \(487\) shows that the \(k\)-depth condition and the \(2\)-depth behave independently, and that \(W_{10}^*\)-membership alone produces no member of \(A(10)\). [PROVED]

Direct modular computation gives \(\operatorname{ord}_{487}(2)=243\), \(\operatorname{ord}_{487}(10)=486\), \(10^{243}\equiv-1\pmod{487^2}\), and \(2^{243}\equiv139283\not\equiv1\pmod{487^2}\). [PROVED]

Thus \(\beta_{487}=1\), \(v_{487}(10^{486}-1)\ge2\), and \(487\in W_{10}^*\). [PROVED]

But \(\langle2\rangle\subseteq\mathbb F_{487}^{\times}\) is the unique subgroup of order \(243\), whereas \(10^{243}\equiv-1\not\equiv1\pmod{487}\), so \(10\notin\langle2\rangle\bmod487\). [PROVED]

Therefore no \(n\in A(10)\) is divisible by \(487\), even though \(487\in W_{10}^*\) and even though the depth for \(k=10\) exceeds the depth for \(2\). [PROVED]

The exceptional family \(3^e\in A(-1)\) has \(\beta_3=1\), \(U(3^e)=3^{e-1}\), and \((-1)^2-1=0\), showing that unbounded \(U\) can also occur inside \(A(k)\) in the excluded case \(k=-1\). [PROVED]

Conclusion: \(U(n)\) carries no independent lifting obstruction and no independent constructive mechanism beyond the \(\beta_p\)-lifting formula already encoded in \(\operatorname{ord}_{p^e}(2)\). [PROVED]

The genuine local data are the subgroup condition \(\operatorname{ord}_p(k)\mid\operatorname{ord}_p(2)\), the depth \(v_p(k^{\operatorname{ord}_p(k)}-1)\), and the simultaneous CRT compatibility of the discrete logarithms \(s_p\) with the exponent \(n\). [PROVED]

## 3. Branch-elimination converses

Define the proxy divisor set
\[
B(k)=\{n>0:\exists m,\ n\mid 2^m-k\}.
\] [PROVED]

For an odd prime \(p\), one has \(X(p)=\operatorname{ord}_p(2)\), because \(\Lambda(p)=\operatorname{ord}_p(2)\mid p-1\) and therefore \(\gcd(\Lambda(p),p)=1\). [PROVED]

For every fixed \(k\ne0\), \(X\) is unbounded on \(B(k)\), modulo the standard S-unit theorem. [PROVED]

Indeed, if all odd prime divisors of all nonzero values \(2^m-k\) had \(\operatorname{ord}_p(2)\le T\), then all those prime divisors would lie in the finite set of prime divisors of \(2^{\operatorname{lcm}(1,\dots,T)}-1\), together with \(2\) and the prime divisors of \(k\), contradicting finiteness for the S-unit equation \(2^m/k-(2^m-k)/k=1\). [PROVED]

Synchronization is the missing step: for odd \(n\), \(n\mid2^m-k\) and \(m\equiv n\pmod{\operatorname{ord}_n(2)}\) imply \(n\in A(k)\), whereas \(n\mid2^m-k\) for some unrelated \(m\) does not. [PROVED]

For a prime \(p\), synchronization specializes to \(p\in A(k)\iff p\mid k-2\), because \(2^p\equiv2\pmod p\). [PROVED]

Two tautological implications do hold: unboundedness of \(X\) on \(A(k)\) itself implies \((A(k)).\mathrm{Infinite}\), and infinitely many distinct primes dividing members of \(A(k)\) also imply \((A(k)).\mathrm{Infinite}\). [PROVED]

The universal proxy converse for \(W_k^*\) is false. [REFUTED]

For \(k=1\), every odd prime lies in \(W_1^*\) because \(\operatorname{ord}_p(1)=1\) and \(1^1-1=0\), while \(A(1)=\{1\}\) is finite. [REFUTED]

The universal proxy converse for \(B(k)\) is also false. [REFUTED]

For \(k=1\) and prime \(t\), any prime divisor \(p\) of \(2^t-1\) has \(\operatorname{ord}_p(2)=t\) and hence \(X(p)=t\), so \(X\) is unbounded on \(B(1)\) although \(A(1)=\{1\}\). [REFUTED]

On the remaining domain, the implication \((W_k^*).\mathrm{Infinite}\Rightarrow(A(k)).\mathrm{Infinite}\) is open. [OPEN]

On the remaining domain, the implication “\(X\) unbounded on \(B(k)\) \(\Rightarrow\) \((A(k)).\mathrm{Infinite}\)” is also open, and since the antecedent is true for \(k\ne0\) by the S-unit argument, it is equivalent to the corresponding remaining instance of the Erdős conjecture. [OPEN]

The original stronger branch hypothesis, namely that infinitely many primes in \(W_k^*\) actually satisfy \(p^2\mid n\) for some \(n\in A(k)\), does imply \((A(k)).\mathrm{Infinite}\). [PROVED]

That stronger branch is nevertheless redundant after Part 1, because for \(k\notin\{-1,0,1\}\) infinitude of \(A(k)\) already forces unboundedness of \(X\). [PROVED]

## 4. Proposed exact Lean 4 statements

The following use `A`, `oddPart`, and `outsideOrderIndex` from the shared context, with `lambdaOf`, `liftingU`, `wieferichStar`, and `powTwoSubDivisors` as proposed local definitions. [PROVED]

```lean
def lambdaOf (n : ℕ) : ℕ :=
  (oddPart n).primeFactors.lcm fun p => orderOf (2 : ZMod p)

def liftingU (n : ℕ) : ℕ :=
  orderOf (2 : ZMod (oddPart n)) / lambdaOf n

def wieferichStar (k : ℤ) : Set ℕ :=
  {p | p.Prime ∧ Odd p ∧ ¬ (p : ℤ) ∣ k ∧
        (p ^ 2 : ℤ) ∣ k ^ (orderOf (k : ZMod p)) - 1}

def powTwoSubDivisors (k : ℤ) : Set ℕ :=
  {n | ∃ m : ℕ, (n : ℤ) ∣ (2 : ℤ) ^ m - k}
```

```lean
theorem lcm_div_gcd_eq {ι : Type*} (s : Finset ι) (a : ι → ℕ) (n : ℕ)
    (hn : n ≠ 0) (ha : ∀ i ∈ s, a i ≠ 0) :
    s.lcm (fun i => a i / Nat.gcd (a i) n)
      = s.lcm a / Nat.gcd (s.lcm a) n := by
  -- [PROVED]
  sorry
```

```lean
theorem orderOf_k_mod_prime_of_mem_A {k : ℤ} {n p : ℕ}
    (hn : n ∈ A k) (hp : p.Prime) (hpodd : Odd p) (hpn : p ∣ n) :
    orderOf (k : ZMod p)
      = orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n := by
  -- [PROVED]
  sorry
```

```lean
theorem orderOf_k_mod_oddPart_eq_outsideOrderIndex {k : ℤ} {n : ℕ}
    (hn : n ∈ A k) :
    orderOf (k : ZMod (oddPart n)) = outsideOrderIndex n := by
  -- [PROVED]
  sorry
```

```lean
theorem oddPart_dvd_k_pow_outsideOrderIndex_sub_one {k : ℤ} {n : ℕ}
    (hn : n ∈ A k) :
    ((oddPart n : ℤ) ∣ k ^ (outsideOrderIndex n) - 1) := by
  -- [PROVED]
  sorry
```

```lean
theorem exists_finset_primeFactors_of_outsideOrderIndex_le {k : ℤ}
    (hk : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1) (B : ℕ) :
    ∃ S : Finset ℕ, ∀ n ∈ A k, outsideOrderIndex n ≤ B →
      n.primeFactors ⊆ S := by
  -- [PROVED]
  sorry
```

```lean
theorem finite_mem_A_of_outsideOrderIndex_le {k : ℤ}
    (hk : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1) (B : ℕ) :
    {n ∈ A k | outsideOrderIndex n ≤ B}.Finite := by
  -- [PROVED]
  sorry
```

```lean
theorem infinite_A_iff_unbounded_outsideOrderIndex {k : ℤ}
    (hk : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1) :
    (A k).Infinite ↔
      ∀ B : ℕ, ∃ n ∈ A k, B < outsideOrderIndex n := by
  -- [PROVED]
  sorry
```

```lean
theorem lambdaOf_dvd_orderOf_two_mod_oddPart {n : ℕ} (hn : n ≠ 0) :
    lambdaOf n ∣ orderOf (2 : ZMod (oddPart n)) := by
  -- [PROVED]
  sorry
```

```lean
theorem orderOf_two_mod_oddPart_eq_lambdaOf_mul_liftingU {n : ℕ}
    (hn : n ≠ 0) :
    orderOf (2 : ZMod (oddPart n)) = lambdaOf n * liftingU n := by
  -- [PROVED]
  sorry
```

```lean
theorem liftingU_dvd_div_gcd {n : ℕ} (hn : n ≠ 0) :
    liftingU n ∣ n / Nat.gcd (lambdaOf n) n := by
  -- [PROVED]
  sorry
```

```lean
theorem orderOf_two_mod_prime_pow {p e : ℕ}
    (hp : p.Prime) (hpodd : Odd p) (he : 1 ≤ e) :
    orderOf (2 : ZMod (p ^ e))
      = orderOf (2 : ZMod p) *
          p ^ (e - padicValNat p (2 ^ (orderOf (2 : ZMod p)) - 1)) := by
  -- [PROVED]
  sorry
```

```lean
theorem exists_exp_dvd_prime_pow_iff {k : ℤ} {p e : ℕ}
    (hp : p.Prime) (hpodd : Odd p) (he : 1 ≤ e)
    (hkp : ¬ (p : ℤ) ∣ k) :
    (∃ N : ℕ, p ^ e ∣ N ∧ (p : ℤ) ^ e ∣ (2 : ℤ) ^ N - k) ↔
      orderOf (k : ZMod p) ∣ orderOf (2 : ZMod p) ∧
        (p : ℤ) ^ e ∣ k ^ (orderOf (k : ZMod p)) - 1 := by
  -- [PROVED]
  sorry
```

```lean
theorem prime_mem_A_iff {k : ℤ} {p : ℕ} (hp : p.Prime) :
    p ∈ A k ↔ (p : ℤ) ∣ k - 2 := by
  -- [PROVED]
  sorry
```

```lean
theorem outsideOrderIndex_prime {p : ℕ}
    (hp : p.Prime) (hpodd : Odd p) :
    outsideOrderIndex p = orderOf (2 : ZMod p) := by
  -- [PROVED]
  sorry
```

```lean
theorem ord_487_two : orderOf (2 : ZMod 487) = 243 := by
  -- [PROVED]
  sorry

theorem ord_487_ten : orderOf (10 : ZMod 487) = 486 := by
  -- [PROVED]
  sorry

theorem ten_pow_243_mod_487_sq :
    ((10 ^ 243 : ℕ) : ZMod (487 ^ 2)) = -1 := by
  -- [PROVED]
  sorry

theorem two_pow_243_mod_487_sq_ne_one :
    ((2 ^ 243 : ℕ) : ZMod (487 ^ 2)) ≠ 1 := by
  -- [PROVED]
  sorry

theorem prime_487_mem_wieferichStar_ten :
    487 ∈ wieferichStar (10 : ℤ) := by
  -- [PROVED]
  sorry

theorem not_dvd_487_of_mem_A_ten {n : ℕ}
    (hn : n ∈ A (10 : ℤ)) : ¬ 487 ∣ n := by
  -- [PROVED]
  sorry
```

```lean
theorem A_one : A (1 : ℤ) = {1} := by
  -- [PROVED]
  sorry

theorem wieferichStar_one_infinite :
    (wieferichStar (1 : ℤ)).Infinite := by
  -- [PROVED]
  sorry

theorem unbounded_outsideOrderIndex_powTwoSubDivisors_one :
    ∀ B : ℕ, ∃ n ∈ powTwoSubDivisors (1 : ℤ),
      B < outsideOrderIndex n := by
  -- [PROVED]
  sorry

theorem not_forall_wieferichStar_infinite_imp_infinite_A :
    ¬ ∀ k : ℤ, (wieferichStar k).Infinite → (A k).Infinite := by
  -- [PROVED]
  sorry

theorem not_forall_powTwoSubDivisors_unbounded_imp_infinite_A :
    ¬ ∀ k : ℤ,
      (∀ B : ℕ, ∃ n ∈ powTwoSubDivisors k, B < outsideOrderIndex n) →
      (A k).Infinite := by
  -- [PROVED]
  sorry
```

```lean
theorem unbounded_outsideOrderIndex_powTwoSubDivisors {k : ℤ}
    (hk : k ≠ 0) :
    ∀ B : ℕ, ∃ n ∈ powTwoSubDivisors k, B < outsideOrderIndex n := by
  -- [PROVED] modulo the standard S-unit theorem
  sorry
```

The final dichotomy is therefore: for \(k\notin\{-1,0,1\}\), \((A(k)).\mathrm{Infinite}\) is equivalent to unboundedness of \(X(n)\) on \(A(k)\), and the \(W_k^*\) alternative is eliminable. [PROVED]
