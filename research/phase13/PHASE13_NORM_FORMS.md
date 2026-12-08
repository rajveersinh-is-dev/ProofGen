# Phase 13 --- Norm Forms and Fixed-Character Constraints (Agent S3)

**Status.** Research note, not a proof. Nothing here proves Erdős 479, `ReciprocalFourPrimeSupply k`, or `(A k).Infinite` for any \(k\in K_{\rm remaining}\). Labels: **[PROVED]** (mathematical proof; formalization status noted separately), **[CONDITIONAL]**, **[COMPUTED]**, **[HEURISTIC]**, **[REFUTED]**, **[OPEN]**. No Lean file was edited in this task; the Lean names in §5 are proposals.

## 0. Conventions

\(A(k)=\{n\ge1:n\mid2^n-k\}\) and \(K_{\rm remaining}=\mathbb Z\setminus(\{0,-1,1\}\cup\{\pm2^i:i\ge1\})\). For \(p\in P_k=\{p>2\text{ prime}:p\nmid k,\ \operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}\),
\[
  d_p=\operatorname{ord}_p(4)=\operatorname{ord}_p(k),\qquad a_p\in[0,d_p),\quad 4^{a_p}\equiv k\pmod p,\qquad \gcd(a_p,d_p)=1,
\]
and \(d_p\mid(p-1)/2\) (F1--F3 of `PHASE11_AVERAGE_SUPPLY.md`). Lemma U (F4) is `admissibleFourPrimes_discreteLog_endpoint_finite`: for fixed \(A\), only finitely many \(p\in P_k\) have \(a_p\le A\) or \(d_p-a_p\le A\) **[PROVED, formalized]**.

**Base convention.** The brief defines \(d_p,a_p\) with base \(4\). For odd \(k\) the project's main development uses base \(2\) (`PHASE12_SPECTRUM_SUBGROUP.md`). All divisor-side statements below (about primes \(q\mid4^p-k\)) are independent of that choice; the \(a_p\)-side statements use the base-\(4\) convention exactly as specified. The base matters: for \(k=-3\) in base \(2\), \(5\mid2^5+3\) and \(5\equiv2\pmod3\), so the mod-\(3\) conclusion of §1 is genuinely a base-\(4\) (even-exponent) phenomenon.

## 1. \(k=-3\): the norm form \(x^2+3y^2\)

For every \(p\ge1\), \(4^p+3=(2^p)^2+3\cdot1^2=x^2+3y^2\) with \(x=2^p\), \(y=1\), \(\gcd(x,y)=1\), \(3\nmid x\), \(N_p:=4^p+3\) odd and \(N_p\equiv1\pmod3\).

**Theorem 1.1 (primes dividing \(x^2+3y^2\)) [PROVED].** Let \(x,y\in\mathbb Z\), \(\gcd(x,y)=1\), and let \(q\) be an odd prime with \(q\mid x^2+3y^2\). Then \(q=3\) or \(q\equiv1\pmod3\); moreover \(q=3\) occurs iff \(3\mid x\).

*Proof.* If \(q=3\), then \(x^2+3y^2\equiv x^2\pmod3\), so \(3\mid x^2+3y^2\iff3\mid x\). If \(q\ne3\), then \(q\nmid y\) (else \(q\mid x\)), so \(s:=x\,y^{-1}\bmod q\) satisfies \(s^2\equiv-3\pmod q\), i.e. \(-3\) is a quadratic residue mod \(q\). For odd \(q\ne3\),
\[
  \left(\frac{-3}{q}\right)=\left(\frac{-1}{q}\right)\left(\frac{3}{q}\right)=(-1)^{\frac{q-1}{2}}\cdot\left(\frac{q}{3}\right)(-1)^{\frac{q-1}{2}}=\left(\frac{q}{3}\right),
\]
using quadratic reciprocity for \(3\) and \((-1/q)=(-1)^{(q-1)/2}\). Squares mod \(3\) are \(0,1\), and \(3\nmid q\), so \((q/3)=1\iff q\equiv1\pmod3\). \(\square\)

**Corollary 1.2 [PROVED].** For every \(p\ge1\) and every prime \(q\mid4^p+3\), \(q\equiv1\pmod3\). Hence the requested statement "every odd prime \(q\mid4^p+3\) satisfies \(q=3\) or \(q\equiv1\pmod3\)" is true, but the first alternative never occurs. *Proof.* \(N_p\) is odd, so \(q\ne2\); \(N_p\equiv1\pmod3\), so \(q\ne3\); \(3\nmid2^p\); apply Theorem 1.1. \(\square\)

**Remark 1.3 (Eisenstein form) [PROVED].** In \(\mathbb Z[\omega]\), \(x^2+3y^2=\operatorname{Norm}(x+y+2y\omega)\), and with \(x=2^p\), \(y=1\), \(4^p+3=\operatorname{Norm}((2^p+1)+2\omega)\). So §1 is already an Eisenstein-norm analysis, in the conductor-\(2\) order \(\mathbb Z[\sqrt{-3}]\).

**Edge cases.** \(q=3\) never divides \(4^p+3\) **[PROVED]** since \(4^p+3\equiv1\pmod3\); \(q=2\) never does **[PROVED]** since \(N_p\) is odd. \(p=1\): \(N_1=7\equiv1\pmod3\); \(p=2\): \(N_2=19\). \(\gcd(2^p,3)=1\) for all \(p\), so the degenerate \(q=3\) case of Theorem 1.1 (\(3\mid x\)) cannot arise. \(q=p\) is allowed: \(p=7\) gives \(7\mid4^7+3=16387=7\cdot2341\).

**Consequence for \(a_p\bmod3\) and \(\bmod\gcd(3,d_p)\).** Fix \(p\in P_{-3}\) (base \(4\)). Every divisor \(M>0\) of \(N_p\) is a product of prime divisors, hence \(M\equiv1\pmod3\) **[PROVED]** (Corollary 1.2). Therefore:

- **[PROVED]** If \(M>0\), \(M\mid N_p\) and \(M\equiv a_p\pmod{d_p}\), then \(a_p\equiv1\pmod{\gcd(3,d_p)}\); in particular if \(3\mid d_p\) then \(a_p\equiv1\pmod3\).
- **[PROVED]** If \(3\mid d_p\), then \(a_p\not\equiv0\pmod3\) (as \(\gcd(a_p,d_p)=1\)), so the cases are \(a_p\equiv1\) (compatible) and \(a_p\equiv2\) (impossible). If \(a_p\equiv2\pmod3\), then *no* divisor of \(N_p\) (prime or composite) lies in the target class, i.e. \(\nu(p)=0\).
- **[PROVED]** If \(3\nmid d_p\), then by CRT there is no constraint on \(a_p\bmod d_p\) from \(q\equiv1\pmod3\).
- **Semigroup form [PROVED].** When \(3\mid d_p\), every generator \(q\bmod d_p\) lies in the kernel of \(\chi_3:({\mathbb Z}/d_p)^\times\to({\mathbb Z}/3)^\times\), an index-\(2\) subgroup. Hence \(H_p:=\langle q\bmod d_p:q\text{ prime},q\mid N_p\rangle\subseteq\ker\chi_3\), and the bounded semigroup \(S_p=\{\prod q^{e_q}:0\le e_q\le v_q(N_p)\}\subseteq H_p\). The condition \(a_p\equiv1\pmod3\) is necessary but says nothing about membership in \(H_p\) or \(S_p\).

**Data [COMPUTED].** Direct enumeration (base \(4\), primes \(p<5000\), \(p\nmid k\), \(k\in\langle4\rangle\bmod p\), \(\gcd(a_p,d_p)=1\)):

| \(k\) | \(m\) | \(p<5000\) | \(m\mid d_p\) | compatible (\(a_p\equiv1\)) | excluded (\(a_p\not\equiv1\)) |
|------:|------:|-----------:|--------------:|---------------------------:|-----------------------------:|
| \(-3\) | \(3\) | 102 | 88 | 48 | 40 |
| \(5\) | \(5\) | 140 | 54 | 30 | 24 |
| \(125\) | \(5\) | 116 | 43 | 21 | 22 |

The exclusion is substantial and both classes occur, e.g. for \(k=-3\): \(p=13\) has \(d_p=6\), \(a_p=5\equiv2\), and \(4^{13}+3=7\cdot9586981\) with both factors \(\equiv1\pmod3\); \(p=19\) has \(d_p=9\), \(a_p=2\equiv2\), \(4^{19}+3=7^2\cdot5609753203\), all factors \(\equiv1\pmod3\); whereas \(p=7\) has \(d_p=3\), \(a_p=1\), \(4^7+3=7\cdot2341\).

## 2. \(k=5\): the norm form in \(\mathbb Q(\sqrt5)\)

\(4^p-5=(2^p)^2-5=\operatorname{Norm}_{\mathbb Q(\sqrt5)/\mathbb Q}(2^p+\sqrt5)\). In \(\mathbb Z[\varphi]\), \(2^p+\sqrt5=(2^p-1)+2\varphi\) and \(N(a+b\varphi)=a^2+ab-b^2\) gives \(4^p-5\).

**Theorem 2.1 [PROVED].** Let \(p\ge1\), \(q\) prime, \(q\mid4^p-5\). Then \(q\ne2,5\) and \(q\equiv\pm1\pmod5\). *Proof.* \(4^p-5\) is odd, and \(4^p-5\equiv4^p\not\equiv0\pmod5\), so \(q\ne2,5\). Then \(5\equiv(2^p)^2\pmod q\), so \((5/q)=1\). Since \(5\equiv1\pmod4\), \((5/q)=(q/5)\), and \((q/5)=1\iff q\equiv\pm1\pmod5\) (squares mod \(5\) are \(0,1,4\)). \(\square\)

**Edge cases and both signs.** \(p=1\): \(4-5=-1\) has no prime divisors (vacuous); \(p=2\): \(11\equiv1\pmod5\); \(p=3\): \(59\equiv-1\pmod5\); \(p=5\): \(1019\equiv-1\pmod5\). Both signs occur **[COMPUTED]**: at \(p=11\), \(4^{11}-5=29\cdot61\cdot2371\) with \(29\equiv-1\), \(61\equiv1\), \(2371\equiv1\pmod5\). So the quadratic norm form gives no refinement to a single sign.

**Consequence for \(a_p\bmod5\) and the semigroup.**

- **[PROVED]** If \(5\mid d_p\), then any divisor \(M\equiv a_p\pmod{d_p}\) satisfies \(a_p\equiv\pm1\pmod5\). Since \(\gcd(a_p,d_p)=1\), \(a_p\bmod5\in\{1,2,3,4\}\); the excluded classes are \(a_p\equiv\pm2\pmod5\). If \(a_p\equiv\pm2\), then \(\nu(p)=0\).
- **[PROVED]** If \(5\nmid d_p\), there is no constraint. When \(5\mid d_p\), \(H_p\subseteq\{\pm1\bmod5\}\), the index-\(2\) subgroup of squares; but \(H_p\) can be a proper subgroup and equality is not implied.
- **[COMPUTED]** For \(p=11\) (base \(4\)): \(d_p=5\), \(a_p=2\), so the class is excluded, and indeed \(4^{11}-5=29\cdot61\cdot2371\) has all prime factors \(\equiv\pm1\pmod5\).

## 3. \(k=125=5^3\): quadratic and Eisenstein norms

**The quadratic norm form [PROVED].** \(4^p-125=(2^p)^2-5^3=\operatorname{Norm}_{\mathbb Q(\sqrt5)}(2^p+5\sqrt5)\), since \((5\sqrt5)^2=125\). If \(q\) is prime and \(q\mid4^p-125\), then \(q\ne2,5\) and \(5^3\equiv(2^p)^2\pmod q\), so \((5/q)^3=1\); as \((5/q)=\pm1\), \((5/q)=1\), hence \(q\equiv\pm1\pmod5\). This is the same fixed-modulus constraint as for \(k=5\), with the same \(a_p\equiv\pm1\pmod{\gcd(5,d_p)}\) consequence.

**The Eisenstein norm \(X^2+5X+25\): when it applies.** \(X^2+5X+25=\operatorname{Norm}_{\mathbb Z[\omega]}(X-5\omega)\) is the quadratic factor of \(X^3-5^3=(X-5)(X^2+5X+25)\). In the family \(4^p=2^{2p}\) we can write \(4^p=X^3\) only when \(3\mid2p\), i.e. \(p=3\) (as \(p\) is prime). At \(p=3\): \(4^3-125=-61=(4-5)(4^2+5\cdot4+25)=(-1)\cdot61\). So the Eisenstein factor is available only at \(p=3\) in this family, and it yields the single prime \(61\equiv1\pmod3\).

**Lemma 3.2 [PROVED].** Let \(X\in\mathbb Z\), \(5\nmid X\), \(q\) an odd prime with \(q\mid X^2+5X+25\) and \(q\ne3\). Then \(q\equiv1\pmod3\). *Proof.* \((2X+5)^2=4(X^2+5X+25)-75\equiv-3\cdot5^2\pmod q\). Also \(q\ne5\) (else \(5\mid X^2\), so \(5\mid X\)). Hence \(-3\) is a square mod \(q\), and the argument of Theorem 1.1 gives \(q\equiv1\pmod3\). \(\square\) Here \(q=3\) really can occur: \(X=2\) gives \(39=3\cdot13\), and \(3\mid X^2+5X+25\) iff \(X\equiv2\pmod3\).

**Claim 3.3 [REFUTED].** "Every prime \(q\mid4^p-125\) satisfies \(q\equiv1\pmod3\)." At \(p=11\in P_{125}\): \(4^{11}-125=4194179=11\cdot381289\) and \(11\equiv2\pmod3\). (Also at \(p=5\notin P_{125}\): \(899=29\cdot31\), \(29\equiv2\pmod3\).) Hence the Eisenstein norm gives no uniform mod-\(3\) character constraint for \(k=125\); the base-\(2\) factorization used in `PHASE10_INDEPENDENT_APPROACHES.md` does not transplant to \(4^p\).

**Cubic refinement [PROVED].** If \(q\equiv1\pmod3\), \(q\mid4^p-125\), \(q\ne2,5\) and \(p\ne3\), then \((2/q)_3=1\): \(2^{2p}\equiv5^3\), so \((2/q)_3^{2p}=(5/q)_3^3=1\), and \(3\nmid2p\). Equivalently \(q=A^2+27B^2\). This is a Chebotarev condition in the fixed field \(\mathbb Q(\omega,2^{1/3})\) (density \(1/6\)); it is conditional on \(q\equiv1\pmod3\) and adds no information modulo \(d_p\).

**\(a_p\bmod5\) and the relation \(a_p\equiv3b_p\).** **[PROVED]** Let \(p\) be odd, \(b\) with \(4^b\equiv5\pmod p\), \(d=\operatorname{ord}_p(4)\). Then \(a_p\equiv3b\pmod d\) for \(k=125\), since \(125=5^3\). Consequences:

- If \(5\mid d_p\): \(a_p\equiv\pm1\pmod5\iff b_p\equiv\pm2\pmod5\) (as \(b\equiv2a\bmod5\)). For \(k=5\) the condition is \(b_p\equiv\pm1\pmod5\). Hence for \(p\) with \(5\mid d_p\) and \(5\in\langle4\rangle\bmod p\), exactly one of \(k=5\), \(k=125\) passes the mod-\(5\) character filter. Both are still fixed-modulus conditions.
- If \(3\mid d_p\) and \(5\in\langle4\rangle\bmod p\), then \(3\mid a_p\), contradicting \(\gcd(a_p,d_p)=1\). Hence for \(p\in P_{125}\) with \(3\mid d_p\), necessarily \(5\notin\langle4\rangle\bmod p\).
- **[COMPUTED]** \(p=11\): \(d_p=5\), \(b_p=2\), \(a_p=1=3\cdot2\bmod5\), and \(4^{11}-125=11\cdot381289\) with \(11\equiv1\), \(381289\equiv4\pmod5\): both signs occur within one \(N_p\).

## 4. Verdict: help or fixed-modulus dead end?

**What is proved.**

- **[PROVED]** In all three cases the character constraint is a *necessary* condition on \(a_p\) modulo \(\gcd(m,d_p)\), \(m\in\{3,5\}\); it excludes classes (\(a_p\equiv2\bmod3\) for \(k=-3\); \(a_p\equiv\pm2\bmod5\) for \(k=5,125\), when \(m\mid d_p\)).
- **[PROVED]** It supplies no implication \(a_p\in\ker\chi\Rightarrow a_p\in H_p\) (let alone \(S_p\)): the constraint gives only \(H_p\subseteq\ker\chi\), an inclusion of an index-\(2\) subgroup.
- **[PROVED, Lemma U]** The *trivial* divisor \(N_p\) itself satisfies the character constraint for every \(p\), yet \(N_p\equiv4-k\pmod{d_p}\) (since \(4^p\equiv4\bmod d_p\)), and by Lemma U \(a_p\ne4-k\) for all but finitely many \(p\) (\(4-k=7\) for \(k=-3\); \(4-k=-1\) for \(k=5,125\)). Thus for all large \(p\) the divisor \(N_p\) lies in the allowed character class but *not* in the target class \(a_p\bmod d_p\). The character constraint alone can never certify a divisor as a witness.
- **[COMPUTED, base 2]** Even \(a_p\in H_p\) is far from a witness: in `PHASE12_SPECTRUM_SUBGROUP.md` for \(k=-3\), among \(631\) primes with \(\gcd(a,d)=1\), \(343\) have \(a_p\in H_p\) but only \(12\) have \(a_p\) in the bounded semigroup.

**No-go proof sketch.** Let \(m\in\{3,5\}\), \(C\subseteq(\mathbb Z/m)^\times\) the character class (\(C=\{1\}\) for \(m=3\), \(C=\{\pm1\}\) for \(m=5\)), and suppose every prime divisor \(q\mid N_p\) lies in \(C\bmod m\).

1. **[PROVED]** Necessity: \(a_p\in C\bmod\gcd(m,d_p)\). If \(m\nmid d_p\), this is empty by CRT.
2. **[PROVED]** Containment: \(H_p\subseteq\pi^{-1}(C)\), \(\pi:(\mathbb Z/d_p)^\times\to(\mathbb Z/\gcd(m,d_p))^\times\). If \(m\mid d_p\), the target set has \(\varphi(d_p)/2\) classes.
3. **[PROVED]** Vacuity: a congruence mod \(m\) neither bounds \(a_p\) nor \(d_p-a_p\); for every \(A\) and \(d_p>2A+m\) there are allowed classes with \(a_p>A\), \(d_p-a_p>A\). So Lemma U is compatible with the constraint and cannot be sharpened by it.
4. **[PROVED]** Fourier dimension: data modulo \(m\) is pulled back from \((\mathbb Z/\gcd(m,d_p))^\times\), spanning only \(\varphi(\gcd(m,d_p))\le\varphi(m)\) characters, whereas the delta function at \(a_p\) needs all \(\varphi(d_p)\to\infty\) characters. Fixed-modulus information determines \(O(1)\) Fourier coefficients.
5. **[HEURISTIC]** Consequently a proof of \(\nu(p)>0\) from fixed-character data would have to extract moving-modulus information from a fixed-modulus input. No such theorem exists; this is the same gap as in the general "fixed-field Chebotarev" barrier around Lemma U (which is proved only for \(a_p\equiv\pm1\bmod d_p\)). What would break the no-go: a proof that \(H_p\) equals the full kernel for infinitely many \(p\) *and* that \(a_p\) lies in the bounded semigroup.

**Verdict per \(k\).**

| \(k\) | character constraint | excludes | forces membership? | verdict |
|------:|----------------------|----------|--------------------|---------|
| \(-3\) | \(q\equiv1\ (3)\) for all \(q\) | \(a_p\equiv2\ (3)\) when \(3\mid d_p\) | no | real class exclusion; fixed-modulus dead end for supply |
| \(5\) | \(q\equiv\pm1\ (5)\) | \(a_p\equiv\pm2\ (5)\) when \(5\mid d_p\) | no | dead end |
| \(125\) | \(q\equiv\pm1\ (5)\) | \(a_p\equiv\pm2\ (5)\) when \(5\mid d_p\) | no | dead end; Eisenstein norm adds nothing beyond \(p=3\) |

## 5. Lean-formalizable lemmas

No Lean was edited. Proposed names; all are independent of the open problem.

| # | Statement | Proof sketch | Label / formalization |
|---|-----------|--------------|-----------------------|
| L1 | `three_not_dvd_four_pow_add_three (p : ℕ) : ¬ 3 ∣ 4^p + 3` | \(4^p\equiv1\pmod3\) | [PROVED] easy |
| L2 | `prime_dvd_four_pow_add_three_mod_three {p q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (h : q ∣ 4^p + 3) : q % 3 = 1` | \(s=2^p\in\mathbb Z/q\), \(s^2=-3\); \(\omega=(s-1)/2\), \(\omega^2+\omega+1=0\), \(\omega\ne1\); `orderOf ω = 3`, so \(3\mid q-1\) | [PROVED] medium (ZMod + `orderOf`) |
| L3 | `five_not_dvd_four_pow_sub_five (p : ℕ) : ¬ (5 : ℤ) ∣ 4^p - 5` | \(4^p\equiv\pm1\pmod5\); the \(\mathbb N\) version is false at \(p=1\) | [PROVED] easy |
| L4 | `prime_dvd_four_pow_sub_five_mod_five {p q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (h : (q : ℤ) ∣ 4^p - 5) : q % 5 = 1 ∨ q % 5 = 4` | \(5\) is a square mod \(q\); \((5/q)=(q/5)\) | [PROVED] medium--hard (reciprocity for \(5\)) |
| L5 | `eq_one_mod_three_of_all_prime_dvd {N M : ℕ} (hN : ∀ q, q.Prime → q ∣ N → q % 3 = 1) (hM : M ∣ N) (hM0 : M ≠ 0) : M % 3 = 1` | factor \(M=\prod q^{v_q(M)}\) | [PROVED] easy |
| L6 | `no_witness_of_three_dvd_order_of_two_mod_three` (for \(k=-3\)): \(p\in P_{-3}\), \(3\mid d_p\), \(a_p\equiv2\pmod3\) \(\Rightarrow\) \(\neg\exists M>0,\ M\mid4^p+3,\ M\equiv a_p\pmod{d_p}\) | L2 + L5 | [PROVED] medium (glue) |
| L7 | `eisenstein_norm_prime_dvd_mod_three {X q : ℕ} (hX : ¬ 5 ∣ X) (hq : q.Prime) (hq3 : q ≠ 3) (h : q ∣ X^2 + 5*X + 25) : q % 3 = 1` | discriminant \(-75=-3\cdot5^2\), then L2's argument | [PROVED] easy--medium |
| L8 | `four_pow_five_sub_125_factor : 4^5 - 125 = 29 * 31 ∧ 29 % 3 = 2` | `norm_num` | [COMPUTED] easy |
| L9 | `two_pow_sub_125_factor {m : ℕ} (hm : 3 ∣ m) : 2^m - 125 = (2^(m/3) - 5) * (2^(2*(m/3)) + 5*2^(m/3) + 25)` | \(X^3-5^3\), \(X=2^{m/3}\) | [PROVED] easy (`ring` after `pow_mul`) |
| L10 | `log_125_eq_three_mul_log_five {p d a b : ℕ} (hd : 0 < d) (h4 : orderOf (4 : ZMod p) = d) (hb : 4^b = 5) (ha : 4^a = 125) : a ≡ 3*b [MOD d]` | cube \(hb\), use \(125=5^3\) and `orderOf_dvd_iff_pow_eq_one` | [PROVED] medium |
| L11 | `three_dvd_order_implies_five_not_mem {p d a : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a d) (h4 : orderOf (4 : ZMod p) = d) (ha : 4^a = 125) (h3 : 3 ∣ d) : ¬ ∃ b, 4^b = 5` | L10 gives \(3\mid a\), contradicting \(hcop\) | [PROVED] medium (from L10) |
| L12 | `self_divisor_not_witness_eventually` (for \(k=-3\)): the set \(\{p\in P_{-3} : (4^p+3) \equiv a_p \pmod{d_p}\}\) is finite | \(N_p\equiv4-k\pmod{d_p}\) and Lemma U (`admissibleFourPrimes_discreteLog_endpoint_finite`) | [PROVED] uses formal Lemma U |

## 6. Summary

The norm forms give exactly one clean character constraint per \(k\): \(q\equiv1\pmod3\) for every prime divisor of \(4^p+3\), and \(q\equiv\pm1\pmod5\) for every prime divisor of \(4^p-5\) or \(4^p-125\). They translate into necessary conditions \(a_p\equiv1\pmod{\gcd(3,d_p)}\) and \(a_p\equiv\pm1\pmod{\gcd(5,d_p)}\), excluding half of the unit classes when the modulus divides \(d_p\), but they never force \(a_p\) into the divisor semigroup. The Eisenstein factor \(X^2+5X+25\) does not transplant to \(4^p-125\) beyond \(p=3\). The trivial divisor \(N_p\) satisfies every character constraint while missing the target class for all but finitely many \(p\) (Lemma U), which is the sharpest unconditional statement that the fixed-character route is a dead end.
