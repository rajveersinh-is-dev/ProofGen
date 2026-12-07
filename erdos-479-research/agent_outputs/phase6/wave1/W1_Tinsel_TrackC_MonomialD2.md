## 1. The set with \(d=2\), without \(\omega_o(n)\le R\)

Fix \(k\notin\{-1,0,1\}\) and \(C\ge 1\) below, matching the verified context theorems. [PROVED (shared context)]

The exclusions matter: for \(k=0\), every \(n=2^a\) lies in \(A(0)\), has odd part \(1\), and satisfies \(\operatorname{ord}_1(2)\mid Cn^2\), so the corresponding set is infinite already from the \(2\)-part. [PROVED]

For an odd prime \(p\), write \(o_p=\operatorname{ord}_p(2)\) and \(e_p=v_p(n)\). [PROVED] If \(p\mid n\in A(k)\), then \(2^n\equiv k\pmod p\), \(p\nmid k\), and
\[
\operatorname{ord}_p(k)=\frac{o_p}{\gcd(o_p,n)}.
\]
[PROVED]

Also \(o_p\mid \operatorname{ord}_{p^{e_p}}(2)\mid \operatorname{ord}_{\mathrm{oddPart}\,n}(2)\), by reduction modulo \(p\) and the CRT/lcm description of order modulo a composite odd number. [PROVED] Hence
\[
\operatorname{ord}_{\mathrm{oddPart}\,n}(2)\mid Cn^2
\quad\Longrightarrow\quad
o_p\mid Cn^2\ \text{for every odd }p\mid n.
\]
[PROVED]

The key primewise identity is the following. [PROVED] For a prime \(\ell\), put \(\alpha_\ell=v_\ell(o_p)\), \(\beta_\ell=v_\ell(n)\), and \(\gamma_\ell=v_\ell(C)\). [PROVED] From \(o_p\mid Cn^2\), \(\alpha_\ell\le \gamma_\ell+2\beta_\ell\). [PROVED] Moreover
\[
v_\ell(\operatorname{ord}_p(k))
=\alpha_\ell-\min(\alpha_\ell,\beta_\ell)
\le \gamma_\ell+\beta_\ell.
\]
[PROVED] Thus \(\operatorname{ord}_p(k)\mid Cn\), whereas for \(d=1\) the same computation gives \(\operatorname{ord}_p(k)\mid C\). [PROVED] This loss of exactly one copy of \(n\) is the whole \(d=1\) versus \(d=2\) distinction at this step. [PROVED]

Similarly, with \(\Lambda(n)=\operatorname{lcm}_{p\mid\mathrm{oddPart}\,n}o_p\) and \(X(n)=\Lambda(n)/\gcd(\Lambda(n),n)\), the hypothesis \(\operatorname{ord}_{\mathrm{oddPart}\,n}(2)\mid Cn^2\) implies \(\Lambda(n)\mid Cn^2\) and \(X(n)\mid Cn\). [PROVED] By the shared context, \(\{n\in A(k):X(n)\le B\}\) is finite for each fixed \(B\). [PROVED (shared context)] But \(X(n)\mid Cn\) gives no uniform \(B\), because \(Cn\) is allowed to grow. [PROVED]

The sorted-prime induction explains where \(\omega_o(n)\le R\) is used. [PROVED] Let \(p_0\) be the smallest odd prime divisor of \(n\). [PROVED] Every odd prime \(\ell\mid o_{p_0}\) satisfies \(\ell\mid p_0-1\), hence \(\ell<p_0\) and \(\ell\nmid n\). [PROVED] Therefore \(v_\ell(o_{p_0})\le \gamma_\ell\) for odd \(\ell\), while the \(2\)-part is bounded using \(v_2(n)\le v_2(|k|)\) for \(k\ne0\). [PROVED] So \(o_{p_0}\) is bounded in terms of \(C,k\), hence \(p_0\) lies among the finitely many prime divisors of numbers \(2^m-1\) with \(m\) bounded. [PROVED] The verified theorem \(p^e\mid k^{\operatorname{ord}_p(k)}-1\) then bounds \(e_{p_0}\). [PROVED (shared context)]

Inductively, after the first \(s\) odd prime divisors and their exponents have been bounded, the next prime \(p_{s+1}\) has \(o_{p_{s+1}}\mid Cn^2\) with all possible odd prime factors of \(o_{p_{s+1}}\) among earlier primes or primes dividing \(C\). [PROVED] Hence \(o_{p_{s+1}}\) is bounded in terms of the earlier data, and then \(p_{s+1}\) and \(e_{p_{s+1}}\) are likewise bounded in terms of the earlier data. [PROVED] With \(\omega_o(n)\le R\), this finite-depth induction stops after \(R\) steps, giving the verified finiteness theorem. [PROVED (shared context)] Without \(R\), the bound at stage \(s+1\) may depend on stage \(s\), and no uniform bound is obtained. [PROVED]

Consequently, the bounded-\(\omega_o\) slices are finite, but finiteness of the full \(d=2\) set in \(A(k)\) is not settled by the context. [OPEN]

## 2. The square chain mechanism

Let \(p=p_i<q=p_{i+1}\), with \(v_p(n)=1\) and \(p^2\mid o_q\). [PROVED] Literally at the prime \(p\),
\[
\operatorname{ord}_p(k)=\frac{o_p}{\gcd(o_p,n)},
\qquad o_p\mid p-1.
\]
[PROVED]

Since \(p\nmid k\), the statement \(p\mid k^{\operatorname{ord}_p(k)}-1\) is just the definition of multiplicative order modulo \(p\). [PROVED] The verified \(A(k)\)-strengthening \(p^{v_p(n)}\mid k^{\operatorname{ord}_p(k)}-1\) is identical when \(v_p(n)=1\). [PROVED (shared context)] Thus this statement contains no information about \(o_q\). [PROVED]

Also \(\operatorname{ord}_p(k)\mid p-1\), so it is coprime to \(p\), and since \(q>p>o_p\), it is also coprime to \(q\). [PROVED] In particular, \(p\) and \(q\) never cancel in \(\gcd(o_p,n)\). [PROVED]

The nontrivial residue is at \(q\), not at \(p\). [PROVED] Indeed,
\[
v_p(\operatorname{ord}_q(k))
=v_p(o_q)-\min(v_p(o_q),1)=v_p(o_q)-1\ge1,
\]
because \(v_p(o_q)\ge2\) and \(v_p(n)=1\). [PROVED] So \(p\) remains in the exponent of the \(k\)-order modulo \(q\). [PROVED] The corrected statement \(q\mid k^{\operatorname{ord}_q(k)}-1\) is again tautological once \(q\nmid k\). [PROVED] Therefore the alleged contradiction from \(p_i\mid k^{\operatorname{ord}_{p_i}(k)}-1\) is REFUTED: neither the literal statement modulo \(p_i\) nor the corrected statement modulo \(p_{i+1}\) contradicts the chain. [REFUTED]

At the purely order-divisibility level, arbitrarily long square chains do exist. [PROVED modulo Zsigmondy] Start with \(p_1=7\), so \(o_{p_1}=3\). [PROVED] Recursively choose \(p_{r+1}\) to be a primitive prime divisor of \(2^{m_{r+1}}-1\), where \(m_{r+1}=(\prod_{i\le r}p_i)^2\). [PROVED modulo Zsigmondy] Then \(o_{p_{r+1}}=m_{r+1}\), \(p_{r+1}>p_r\), and \(p_i^2\mid o_{p_{i+1}}\) for every \(i<r\). [PROVED] For \(N_r=\prod_{i\le r}p_i\), one has \(\operatorname{ord}_{N_r}(2)\mid N_r^2\), hence \(\operatorname{ord}_{N_r}(2)\mid CN_r^2\) for every \(C\ge1\), while \(\omega_o(N_r)=r\). [PROVED]

This does **not** construct an infinite tower inside \(A(k)\) for fixed \(k\). [PROVED] Membership in \(A(k)\) would require the simultaneous discrete-log congruences \(2^n\equiv k\pmod{p_i}\), not merely the displayed order divisibilities. [PROVED] For the specific Zsigmondy template above, if \(N_r\in A(k)\) and \(A_j=\prod_{i<j}p_i\), then \(N_r\equiv A_j\pmod{o_{p_j}}\), so necessarily \(p_j\mid 2^{A_j}-k\) and \(\operatorname{ord}_{p_j}(k)=A_j\) for \(j\ge2\). [PROVED] Whether such primes can be chosen indefinitely for a fixed \(k\) is OPEN. [OPEN]

## 3(a). A weaker theorem: replace \(\omega_o\le R\) by bounded excess depth

Call \(q\to p\) an **excess edge** for \(n\) if \(q,p\) are odd prime divisors of \(n\) and
\[
v_q(o_p)>v_q(C)+v_q(n).
\]
[PROVED] If \(q\to p\) is an excess edge, then \(q<p\). [PROVED] Also \(v_q(n)\ge1\), because \(o_p\mid Cn^2\) forbids excess when \(v_q(n)=0\). [PROVED] Let \(\mathrm{ht}_n(p)\) be the maximum number of vertices in an excess chain ending at \(p\). [PROVED] A square step \(p_i^2\mid o_{p_{i+1}}\) with \(v_{p_i}(n)=1\) and \(p_i\nmid C\) is an excess edge \(p_i\to p_{i+1}\). [PROVED] If \(p_i\mid C\), the same square divisibility need not be excess, because the term \(v_{p_i}(C)\) already absorbs one copy. [PROVED]

**Theorem.** Fix \(k\notin\{-1,0,1\}\), \(C\ge1\), and \(H\). [PROVED] Then
\[
\{n\in A(k):\operatorname{ord}_{\mathrm{oddPart}\,n}(2)\mid Cn^2,\ \mathrm{ht}_n(p)\le H\text{ for all }p\mid n\}
\]
is finite. [PROVED]

The proof is by induction on excess height. [PROVED] Claim: for each \(h\), there are a finite set \(P_h\) of odd primes and a bound \(E_h\) such that every such \(n\) and every \(p\mid n\) with \(\mathrm{ht}_n(p)\le h\) satisfy \(p\in P_h\) and \(v_p(n)\le E_h\). [PROVED] For \(h=1\), there is no excess edge into \(p\), so \(v_\ell(o_p)\le v_\ell(C)+v_\ell(n)\) for all \(\ell\), hence \(\operatorname{ord}_p(k)\mid C\). [PROVED] The verified divisibility \(p^{v_p(n)}\mid k^{\operatorname{ord}_p(k)}-1\) then gives \(p^{v_p(n)}\mid k^C-1\), a fixed nonzero integer. [PROVED]

For the step, if \(q\to p\) is excess and \(\mathrm{ht}_n(p)\le h+1\), then \(\mathrm{ht}_n(q)\le h\), so \(q\in P_h\) and \(v_q(n)\le E_h\) by induction. [PROVED] For nonexcess odd \(\ell\), the \(\ell\)-exponent in \(\operatorname{ord}_p(k)\) is at most \(v_\ell(C)\). [PROVED] For excess \(\ell=q\), it is at most \(v_q(C)+v_q(n)\le v_q(C)+E_h\). [PROVED] The \(2\)-exponent is bounded using \(v_2(n)\le v_2(|k|)\). [PROVED] Hence \(\operatorname{ord}_p(k)\) divides a fixed integer \(B_{h+1}\) depending only on \(C,k,h\). [PROVED] Therefore \(p^{v_p(n)}\mid k^{B_{h+1}}-1\), so \(p\) ranges over finitely many primes and \(v_p(n)\) is bounded. [PROVED] Taking \(h=H\) bounds all odd prime divisors and exponents, and the \(2\)-part is bounded by \(k\ne0\); hence the set is finite. [PROVED]

A useful corollary is the fixed-exceptional-set version: if all excess sources lie in one fixed finite set \(S\) of odd primes, independent of \(n\), then excess chains have length at most \(|S|+1\), so the theorem applies. [PROVED]

## 3(b). Precise obstruction for elementary order-divisibility alone

Consider only the following premises: \(N\) is odd squarefree; \(o_p\mid p-1\) for \(p\mid N\); \(\operatorname{ord}_N(2)\mid N^2\); consecutive prime factors satisfy \(p_i^2\mid o_{p_{i+1}}\); and for \(k=2\), \(p\mid k^{\operatorname{ord}_p(k)}-1\) tautologically. [PROVED] The Zsigmondy family \(N_r\) above satisfies all these premises with \(\omega_o(N_r)=r\) and excess height \(r\). [PROVED modulo Zsigmondy] Therefore those premises cannot imply a bound on \(\omega_o\), a bound on excess height, or finiteness. [REFUTED]

Equivalently, any proof of finiteness for the \(A(k)\) set must use some input beyond those order-divisibility premises, canonically the simultaneous congruences \(2^n\equiv k\pmod{p^e}\). [PROVED] Whether the weaker extra input consisting only of \(\operatorname{ord}_p(k)=o_p/\gcd(o_p,n)\) and \(p^{v_p(n)}\mid k^{\operatorname{ord}_p(k)}-1\) already closes the \(d=2\) case without an omega or excess-depth bound is OPEN. [OPEN]

## 4. Proposed Lean 4 statements

In the code below, `A`, `oddPart`, and `omegaO` are used with the meanings from the shared context. [OPEN: namespace placement still to be fixed in the project]

```lean
namespace TrackC

-- [PROVED mathematically; Lean proof OPEN]
def ExcessEdge (C n q p : ℕ) : Prop :=
  q.Prime ∧ p.Prime ∧ q ∣ n ∧ p ∣ n ∧
    C.factorization q + n.factorization q <
      (orderOf (2 : ZMod p)).factorization q

-- [PROVED mathematically; Lean proof OPEN]
def ExcessChainBound (C n H : ℕ) : Prop :=
  ∀ l : List ℕ,
    l.Chain' (ExcessEdge C n) →
    (∀ p ∈ l, p ∣ n) →
    l.length ≤ H

-- [PROVED mathematically from the order of a power; Lean proof OPEN]
theorem orderOf_k_eq_orderOf_two_div_gcd_prime
    {k : ℤ} {n p : ℕ}
    (hn : n ∈ A k) (hp : p.Prime) (hpodd : Odd p) (hpn : p ∣ n) :
    orderOf (k : ZMod p) =
      orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n

-- [PROVED mathematically; Lean proof OPEN]
theorem one_le_factorization_orderOf_k_of_sq_dvd_orderOf_two
    {k : ℤ} {n p q : ℕ}
    (hn : n ∈ A k)
    (hp : p.Prime) (hq : q.Prime) (hqodd : Odd q)
    (hqn : q ∣ n)
    (hchain : 2 ≤ (orderOf (2 : ZMod q)).factorization p)
    (hvp : n.factorization p = 1) :
    1 ≤ (orderOf (k : ZMod q)).factorization p

-- [PROVED mathematically; this is tautological and gives no contradiction]
theorem prime_dvd_k_pow_orderOf_sub_one
    {k : ℤ} {p : ℕ} (hp : p.Prime) (hpk : (k : ZMod p) ≠ 0) :
    (p : ℤ) ∣ k ^ (orderOf (k : ZMod p)) - 1

-- [PROVED mathematically from odd_prime_pow_dvd_k_pow_orderOf_sub_one; Lean proof OPEN]
theorem exists_factorization_le_of_mem_A_of_odd_prime
    {k : ℤ} (hk : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1)
    {q : ℕ} (hq : q.Prime) (hqodd : Odd q) :
    ∃ B : ℕ, ∀ n ∈ A k, n.factorization q ≤ B

-- [PROVED mathematically by the excess-height induction above; Lean proof OPEN]
theorem finite_mem_A_of_orderOf_two_dvd_mul_sq_of_excessChainBound_le
    {k : ℤ} {C H : ℕ}
    (hk : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1) (hC : 1 ≤ C) :
    {n ∈ A k |
      orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ 2 ∧
      ExcessChainBound C n H}.Finite

-- [PROVED mathematically as a corollary via height ≤ |S| + 1; Lean proof OPEN]
theorem finite_mem_A_of_orderOf_two_dvd_mul_sq_of_excess_subset_finite
    {k : ℤ} {C : ℕ} {S : Finset ℕ}
    (hk : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1) (hC : 1 ≤ C)
    (hS : ∀ q ∈ S, q.Prime ∧ Odd q) :
    {n ∈ A k |
      orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ 2 ∧
      ∀ p ∈ (oddPart n).primeFactors,
      ∀ q : ℕ, q.Prime → q ∉ S →
        (orderOf (2 : ZMod p)).factorization q ≤
          C.factorization q + n.factorization q}.Finite

-- [PROVED mathematically modulo Zsigmondy; Lean proof OPEN]
theorem exists_infinite_square_order_chain :
    ∃ p : ℕ → ℕ,
      (∀ i, (p i).Prime) ∧ StrictMono p ∧
      orderOf (2 : ZMod (p 0)) = 3 ∧
      ∀ i,
        orderOf (2 : ZMod (p (i + 1))) =
          (∏ j ∈ Finset.range (i + 1), p j) ^ 2

-- [PROVED mathematically modulo Zsigmondy; Lean proof OPEN]
-- This refutes boundedness of omega from order-divisibility alone.
theorem forall_exists_omegaO_gt_of_order_dvd_sq :
    ∀ R : ℕ, ∃ N : ℕ,
      1 < N ∧ Odd N ∧ Squarefree N ∧
      orderOf (2 : ZMod N) ∣ N ^ 2 ∧
      R < omegaO N

-- [OPEN] The unrestricted d = 2 finiteness statement for fixed k.
def D2Finite (k : ℤ) (C : ℕ) : Prop :=
  {n ∈ A k | orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ 2}.Finite

end TrackC
```
