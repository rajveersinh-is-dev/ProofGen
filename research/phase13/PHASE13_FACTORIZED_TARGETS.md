# Phase 13, S1 (Factorized-Target Algebraist) — Factorized Targets \(k=c^m\)

**Status:** structural analysis, mathematics only (no Lean edits, no build). Erdős Problem 479
remains **OPEN** on \(K_{\text{remaining}}=\mathbb Z\setminus(\{0,-1,1\}\cup\{\pm2^i:i\ge1\})\).
No new fixed \(k\) is solved here. Content: exact membership criteria for \(k=c^m\) organised by
cyclotomic hosting (§1), the even/odd \(c\) split for squares (§2), exact statements for
\(36,9,49,125\) (§3), the signed-pair reduction with character forcing (§4), and a ranking (§5).

Labels: **[PROVED]** = complete argument or kernel-checked Lean theorem; **[CONDITIONAL]** = reduced to a named open statement; **[COMPUTED]** = finite machine check, nothing about infinitude; **[HEURISTIC]** = judgement; **[OPEN]**.

Notation: \(A(k)=\{n\ge1:n\mid2^n-k\}\), \(v_q(n)\) the \(q\)-adic valuation,
\(\operatorname{ord}_q(x)\) the multiplicative order, \(D_q=\operatorname{ord}_q(2)\),
\(\log_q(x)\) the discrete log base \(2\) of \(x\) modulo \(q\) (when it exists), and
\(\Phi_d(x,y)\) the homogeneous cyclotomic polynomial: \(\Phi_1=x-y\), \(\Phi_2=x+y\),
\(\Phi_3=x^2+xy+y^2\).

## 1. Exact factorizations and membership criteria for \(k=c^m\)

### 1.1 The two exact factorizations
For \(x,y\in\mathbb Z\), \(m\ge1\), \(x^m-y^m=\prod_{d\mid m}\Phi_d(x,y)\). Two specialisations:

* **(F1) \(m\mid n\), \(n=mt\):** \(\displaystyle 2^{mt}-c^m=\prod_{d\mid m}\Phi_d(2^t,c)\).
* **(F2) \(k=c^2\), \(n=2s\):** \(2^{2s}-c^2=(2^s-c)(2^s+c)\).

Every statement below is an exact divisibility statement about these integers.

### 1.2 The five exact criteria
**Theorem 1.1 (\(2\)-adic ceiling) [PROVED].** For \(c\ne0\), \(m\ge1\), \(n\ge1\),
\(\ 2^{v_2(n)}\mid 2^n-c^m \iff v_2(n)\le m\,v_2(c)\).
*Proof.* With \(v=v_2(c)\): \(v_2(2^n-c^m)=mv\) if \(n>mv\), \(=n\) if \(n<mv\), and \(\ge mv\) if
\(n=mv\); so it is \(\ge\min(n,mv)\), and \(v_2(n)\le n\) gives both directions. \(\square\)
For \(m=2\) this is Phase 12, Prop. 2.1.

**Theorem 1.2 (odd primes dividing \(c\)) [PROVED].** If \(q\) is an odd prime, \(q\mid c\) and
\(n\in A(c^m)\), then \(q\nmid n\). (If \(q\mid n\) then \(0\equiv2^n\equiv c^m\pmod q\).)

**Theorem 1.3 (exact local criterion) [PROVED].** Let \(q\) be an odd prime, \(q\nmid c\),
\(e=v_q(n)\ge1\). Then
\(\ q^e\mid2^n-c^m \iff c^m\in\langle2\rangle\subseteq(\mathbb Z/q^e)^\times\)
and \(\ n\equiv\log_{q^e}(c^m)\pmod{\operatorname{ord}_{q^e}(2)}\).
Since \(q\mid n\) gives \(2^n\equiv2^{n/q}\pmod q\), the \(e=1\) case is the self-log condition
\(q\mid2^n-c^m\iff2^{n/q}\equiv c^m\pmod q\).

**Theorem 1.4 (cyclotomic hosting) [PROVED].** Let \(m\mid n\), \(n=mt\), and \(q\nmid2cm\). Then
\(\ q\mid2^n-c^m \iff \operatorname{ord}_q(2^t c^{-1})\mid m\),
and for \(d=\operatorname{ord}_q(2^t c^{-1})\) one has \(q\mid\Phi_d(2^t,c)\) and
\(q\nmid\Phi_{d'}(2^t,c)\) for every other \(d'\mid m\). Thus each prime divisor of \(n\) (prime to
\(2cm\)) has a *unique host factor* \(\Phi_d\), and divides \(2^{mt}-c^m\) exactly when its host
index divides \(m\). (Proof: \((2^t c^{-1})^m=2^n c^{-m}\), and
\(q\mid\Phi_d(x,y)\iff\operatorname{ord}_q(xy^{-1})=d\) for \(q\nmid xy\).)

**Theorem 1.5 (stripping the \(q\)-part of \(m\)) [PROVED].** For odd \(q\nmid c\) and \(m=qm'\),
\(\ q\mid2^{mt}-c^m \iff q\mid2^{m't}-c^{m'}\).
(With \(z=2^t c^{-1}\) in \(\mathbb F_q\), \(z^m=(z^{m'})^q\equiv z^{m'}\).) So \(q\mid m\) hosts
ambiguously in several \(\Phi_d\), and only the \(q\)-free part of \(m\) matters modulo \(q\).

**Theorem 1.6 (exact global criterion) [PROVED].** For \(c\ne0\), \(m\ge1\), \(n\ge1\):
\(n\in A(c^m)\) iff \(v_2(n)\le m\,v_2(c)\) and, for every odd prime \(q\mid n\),
\(q\nmid c\), \(c^m\in\langle2\rangle\pmod{q^{v_q(n)}}\) and
\(n\equiv\log_{q^{v_q(n)}}(c^m)\pmod{\operatorname{ord}_{q^{v_q(n)}}(2)}\)
(CRT over prime powers, using 1.1–1.3).

**Corollary 1.7 [PROVED].** For a prime \(p\): \(p\in A(c^m)\iff p\mid c^m-2\) if \(p\) is odd, and
\(2\in A(c^m)\iff 2\mid c^m\). Hence the prime members of \(A(c^m)\) are exactly the prime
divisors of \(|c^m-2|\) (plus \(2\) when \(c^m\) is even). This unifies the automatic witnesses
\(7\in A(9)\), \(47\in A(49)\), \(3,41\in A(125)\), \(2,17\in A(36)\), \(3\in A(5)\),
\(5\in A(-3)\) **[COMPUTED]**.

## 2. Even \(c\) versus odd \(c\) for \(k=c^2\)

### 2.1 Odd \(c\): the even-\(n\) factorization is not usable
**Proposition 2.1 [PROVED].** Let \(c\) be odd. Then \(2^n-c^2\) is odd for every \(n\ge1\);
hence every \(n\in A(c^2)\) is odd. Consequently:
* \(2s\notin A(c^2)\) for every \(s\), so **(F2) applies to no element of \(A(c^2)\)**: the
  identity \(2^{2s}-c^2=(2^s-c)(2^s+c)\) is not a membership criterion here, it is vacuous.
* No transfer with an even multiplier into \(A(c^2)\) can exist.
* \(\gcd(2^s-c,2^s+c)=\gcd(2^s-c,2c)=1\): the two factors are coprime, so each odd prime is
  hosted by exactly one of them. That structure is used only in the even-\(k\) pair framework
  of §4, whose object is \(4^p-c^2\), not \(A(c^2)\).

(An even \(n\) cannot divide the odd number \(2^n-c^2\); the gcd divides \(2c\) and is odd, hence
divides \(c\) and \(2^s\), hence is \(1\).) The same holds for every \(c^m\) with \(c\) odd.

### 2.2 Even \(c\): both factors are even
**Proposition 2.2 [PROVED].** Let \(c=2^vu\) with \(u\) odd, \(v\ge1\), and \(s>v\). Then
\(v_2(2^s-c)=v_2(2^s+c)=v\) and \(\gcd(2^s-c,2^s+c)=2^v\). Hence for \(n=2s\in A(c^2)\) with
\(s>v\): \(v_2(s)\le2v-1\), and the odd prime powers of \(s\) are distributed between the two
coprime odd parts of the factors. (Both factors are \(2^v\) times an odd number, and the gcd's
odd part divides \(\gcd(u,2^{s-v})=1\).)

### 2.3 Exact split criterion for \(k=36\)
**Proposition 2.3 [PROVED].** For \(s\ge2\),
\(\ 2s\in A(36)\iff v_2(s)\le1\) and every odd \(q^e\parallel s\) satisfies
\(q^e\mid2^{s-1}-3\) or \(q^e\mid2^{s-1}+3\).
*Proof.* \(2^{2s}-36=4(2^{s-1}-3)(2^{s-1}+3)\), and for \(s\ge2\) the two odd factors are coprime
(their gcd divides \(6\), and \(2^{s-1}-3\equiv2^{s-1}\not\equiv0\pmod3\)). The \(2\)-part of the
product is exactly \(4\), so \(v_2(2s)=1+v_2(s)\le2\). \(\square\)

Thus \(2s\in A(36)\) does **not** require \(s\in A(6)\) or \(s\in A(-6)\): the odd prime powers
of \(s\) may split between the two factors.

## 3. The four targets \(36,9,49,125\)

### 3.1 \(k=36=6^2\)
* **Transfer (already kernel-checked, not duplicated):** `even_base_two_pow_transfer_mem_A`
  (Engine E) with \(c=6\), \(r=1\) gives \(t\in A(6)\Rightarrow2t\in A(36)\);
  `even_base_two_pow_transfer_infinite` gives \(A(6)^\infty\Rightarrow A(36)^\infty\). The same
  holds with \(c=-6\). **[PROVED, kernel-checked]**
* \(v_2(n)\le2\) for all \(n\in A(36)\), and \(3\nmid n\) (as \(3\mid6\)) **[PROVED]**.
  Exact even criterion: Prop. 2.3 **[PROVED]**.
* **The transfer is not exhaustive [COMPUTED].** For \(s=869=11\cdot79\): \(11\mid2^{869}-6\),
  \(79\mid2^{869}+6\), so \(1738=2s\in A(36)\) by Prop. 2.3, while \(869\notin A(6)\) and
  \(869\notin A(-6)\). Hence \(2(A(6)\cup A(-6))\subsetneq A(36)\cap2\mathbb N\).
* \(A(36)\cap A(6)\subseteq\{\text{divisors of }30\}\), \(A(36)\cap A(-6)\subseteq\{\text{divisors of }42\}\)
  **[PROVED, Phase 12 Prop. 2.4]**. Kernel witness: `selfLog_witness_thirty_six : 1738 ∈ A 36`.
  No new transfer is claimed: any such claim would duplicate Engine E; the new content is 2.3.

### 3.2 \(k=9=3^2\)
* \(n\) odd and \(3\nmid n\); hence \(n\equiv1\) or \(5\pmod6\) **[PROVED: Prop. 2.1, Thm 1.2]**.
* **Exact obstruction [PROVED].** \(2s\notin A(9)\) for every \(s\), so no transfer with even
  multiplier into \(A(9)\) exists. None of the engines A–E covers "\(c\) odd, \(m=2\)" (Phase 12,
  Prop. 2.8), and \(m=2\) is the only power relation \(9=c^m\) with \(m\ge2\) and
  \(c\in K_{\text{remaining}}\).
* Prime members: only \(7\) **[PROVED]**. Exact criterion: for \(n\) coprime to \(6\),
  \(n\in A(9)\) iff for every \(q^e\parallel n\), \(9\in\langle2\rangle\bmod q^e\) and
  \(n\equiv\log_{q^e}(9)\pmod{\operatorname{ord}_{q^e}(2)}\) **[PROVED, Thm 1.6]**.
* Self-log: \(n=p\,a_p\) with \(a_p=\log_2(9)\) prime; by Phase 12 Lemma 2.9 and Cor. 2.10 every
  self-log hit has \(p\equiv1\) or \(7\pmod8\) (both witnesses have \(p\equiv7\)) **[PROVED]**.
  Witnesses \(2228071=17\cdot131063\) (with \(131063=2^{17}-9\)) and \(16888457=239\cdot70663\) **[COMPUTED]**.

### 3.3 \(k=49=7^2\)
* \(n\) odd and \(7\nmid n\) **[PROVED]**; the **exact obstruction is identical** to 3.2 (no even
  \(n\), no engine for \(m=2\) from \(c=7\)) **[PROVED]**.
* Prime members: only \(47\). Witnesses: \(943=23\cdot41\in A(49)\) with \(23\mid2^{41}-49\),
  \(41\mid2^{23}-49\), and the self-log hit \(1075439=97\cdot11087\) **[COMPUTED]**.

### 3.4 \(k=125=5^3\)
* \(n\) odd and \(5\nmid n\) **[PROVED]**.
* **Existing:** Engine B (`odd_prime_pow_transfer_mem_A`) with \(p=3\), \(r=1\): \(3\mid t\) and
  \(t\in A(5)\) imply \(3t\in A(125)\) **[PROVED, kernel-checked]**.
* **New transfer [PROVED from kernel-checked B and D].** For every \(t\in A(5)\),
  \(3t\in A(125)\). If \(3\mid t\), use B. If \(3\nmid t\), then \(t\) is odd, so
  \(2^t\equiv2\equiv5\pmod3\), i.e. \(3\mid2^t-5\); Engine D
  (`mem_A_prime_mul_of_prime_dvd_two_pow_sub`, \(r=3\)) gives \(3t\in A(5^3)\). Hence
  \(\ A(5)\ \text{infinite}\ \Longrightarrow\ A(125)\ \text{infinite}\).
  This removes the hypothesis \(3\mid t\) from the Phase 12 conditional entry. It is not stated
  in Lean; it is a short composition of existing theorems.
* Exact factorization for \(n=3t\): \(2^{3t}-125=(2^t-5)(2^{2t}+5\cdot2^t+25)\); for \(q\nmid30\),
  \(q\mid2^{3t}-125\iff\operatorname{ord}_q(2^t5^{-1})\mid3\) **[PROVED, Thm 1.4]**.
* Not exhaustive: \(41\in A(125)\) (prime member) is not a multiple of \(3\), and
  \(39=3\cdot13\in A(125)\) with \(13\notin A(5)\) **[COMPUTED]**. Small hits \(<2\cdot10^5\):
  \(3,9,39,41,387,\dots\) **[COMPUTED]**.

## 4. Signed-pair reduction for square targets

### 4.1 The factor split of \(4^p-c^2\)
**Proposition 4.1 [PROVED].** For an odd prime \(p\) and \(c\in\mathbb Z\),
\(4^p-c^2=(2^p-c)(2^p+c)\), and for an odd prime \(q\),
\(\ q\mid4^p-c^2\iff q\mid2^p-c\ \text{or}\ q\mid2^p+c\).
Moreover \(\gcd(2^p-c,2^p+c)=\gcd(2^p-c,2c)\) is a power of \(2\). If \(c\) is odd it is \(1\), and
the two alternatives are exclusive.

### 4.2 Signed reciprocal pair
Let \(c\) be **even** (so \(k=c^2\) is even), \(p\) an odd prime with \(p\nmid c\),
\(d_p=\operatorname{ord}_p(4)\), \(a=a_p=\log_4(c^2)\bmod d_p\), \(0\le a<d_p\) (\(a\ne0\) in the
self-log case). Then \(\ 2^a\equiv\varepsilon\,c\pmod p\ \) for a unique \(\varepsilon\in\{\pm1\}\).
If \(a\) is prime and \(a\mid2^p-\delta c\) for some \(\delta\in\{\pm1\}\), then
\(2pa\in A(c^2)\) **[PROVED, Phase 11 `selfLog_two_mul_mem_A`, kernel-checked]** (for composite
\(a\) the divisor-spectrum criterion `composite_spectrum_mem_A` applies). The pair of signs is
\((\varepsilon,\delta)\): \(p\mid2^{2a}-c^2\) by definition of \(a\), and \(a\mid2^{2p}-c^2\)
follows from \(a\mid2^p-\delta c\).

### 4.3 Sign forcing by quadratic characters
**Theorem 4.2 [PROVED].** In the setting of 4.2,
\[
p\equiv3\!\!\pmod4\ \Longrightarrow\ \varepsilon=\Big(\frac2p\Big)^{a}\Big(\frac cp\Big),
\qquad
a\equiv3\!\!\pmod4\ \Longrightarrow\ \delta=\Big(\frac2a\Big)\Big(\frac ca\Big)=\Big(\frac{2c}{a}\Big).
\]
If \(p\equiv1\pmod4\) the constraint is instead \((2/p)^a=(c/p)\), independent of
\(\varepsilon\); if it fails no sign works and \(p\) is not a self-log base at all. If
\(a\equiv1\pmod4\), characters do not determine \(\delta\).
*Proof.* Take Legendre symbols of \(2^a\equiv\varepsilon c\pmod p\):
\((2/p)^a=(\varepsilon/p)(c/p)\), \((\varepsilon/p)=\varepsilon^{(p-1)/2}\). The second formula is
the same computation modulo \(a\) from \(2^p\equiv\delta c\pmod a\), using
\((\delta/a)=\delta^{(a-1)/2}\) and \((2/a)^p=(2/a)\). \(\square\)

Explicitly, for \(p\bmod8=1,7,3,5\) the constraints are respectively
\((c/p)=1\), \(\varepsilon=(c/p)\), \(\varepsilon=(-1)^a(c/p)\), \((-1)^a=(c/p)\).

### 4.4 The four sign patterns
\((\varepsilon,\delta)\) means \(p\mid2^a-\varepsilon c\) and \(a\mid2^p-\delta c\), i.e. the
pattern \((+,+)\) is \((p\mid2^a-c,\ a\mid2^p-c)\), \((+,-)\) is \((p\mid2^a-c,\ a\mid2^p+c)\),
\((-,+)\) is \((p\mid2^a+c,\ a\mid2^p-c)\), \((-,-)\) is \((p\mid2^a+c,\ a\mid2^p+c)\). A pattern
is character-compatible iff it satisfies the two Legendre conditions of 4.2:
\(\ (2/p)^a=\varepsilon\,(c/p)\) and \((2/a)^p=\delta\,(c/a)\).
When \(p\) and \(a\) are both \(3\bmod4\), exactly one pattern survives each pair of Legendre
values; when \(p\equiv1\pmod4\) or \(a\equiv1\pmod4\) the corresponding sign is free and both
patterns remain possible **[PROVED, Thm 4.2]**.

### 4.5 Palindromic symmetry
**Proposition 4.3 [PROVED].** For the swapped pair \((a,p)\) the signs are
\((\varepsilon',\delta')=(\delta,\varepsilon)\). Hence applying 4.2 modulo \(a\) reproduces
exactly the value of \(\delta\) obtained modulo \(p\): the character formulas are self-consistent.

### 4.6 Example and scope
* \(k=36\), \((p,a)=(79,11)\): \(4^{11}\equiv36\pmod{79}\), \(2^{11}\equiv-6\pmod{79}\)
  (\(\varepsilon=-1\)), \(11\mid2^{79}-6\) (\(\delta=+1\)), and \(1738=2\cdot79\cdot11\in A(36)\).
  Character check: \(p\equiv7\pmod8\Rightarrow\varepsilon=(6/79)=-1\);
  \(a\equiv3\pmod4\Rightarrow\delta=(12/11)=+1\). **[COMPUTED]**
* **Odd \(c\):** for \(k=c^2\) with \(c\) odd every element of \(A(c^2)\) is odd (Prop. 2.1), and
  the base-\(2\) self-log uses \(2^p-c^2\), which does not factor over \(\mathbb Z\). The signed
  reduction \(4^p-c^2\) belongs to the even-\(k\) framework only and yields no membership in
  \(A(c^2)\) for odd \(c\): \((p,a,c)=(13,3,5)\) satisfies \(4^3\equiv25\pmod{13}\),
  \(2^3\equiv-5\pmod{13}\) and \(3\mid2^{13}-5\), yet \(78\notin A(25)\) because \(78\) is even
  **[COMPUTED]**. For odd \(c\) the pair is base-\(2\): \(p\mid2^q-c^2\) and \(q\mid2^p-c^2\), e.g.
  \(23\mid2^{41}-49\), \(41\mid2^{23}-49\) **[COMPUTED]**.

## 5. Ranking of \(36,9,49,125,-3,5\)

Criteria, in decreasing weight: (a) a kernel-checked transfer into the target; (b) a
kernel-checked explicit witness; (c) independent witnesses and self-log structure; (d) size of
the base.

| \(k\) | form | transfer into \(k\) (Lean) | kernel witness | hits \(<2\cdot10^5\) | rank |
|---|---|---|---|---|---|
| \(36\) | \(6^2\) | yes: Engine E, \(A(6)^\infty\Rightarrow A(36)^\infty\) | \(1738\) | 10 | 1 |
| \(125\) | \(5^3\) | yes: \(3A(5)\subseteq A(125)\) (B\(\wedge\)D, new) | \(9\) (via B) | 9 | 2 |
| \(5\) | base | none | \(19147\) | 3 | 3 |
| \(9\) | \(3^2\) | none (obstruction) | none | 2 | 4 |
| \(49\) | \(7^2\) | none (obstruction) | none | 3 | 5 |
| \(-3\) | base | none | none | 5 | 6 |

**[HEURISTIC]** ranking. \(36\) leads because its transfer is already kernel-checked and its
spectrum is the richest. \(125\) is second because this note removes the extra hypothesis of its
transfer, so it is now exactly as hard as the base \(5\); \(5\) is third because it has a
kernel-checked witness and no reduction into it. \(9\) and \(49\) carry the odd-square
obstruction but have self-log witnesses; \(-3\) is last only because no transfer attaches to it
and none of its witnesses is kernel-checked (under a pure witness count it would rank third).

**Single sharpest sub-lemma worth formalizing:**
\(\ \texttt{three\_mul\_mem\_A\_125\_of\_mem\_A\_five}:\ \forall t,\ t\in A(5)\Rightarrow3t\in A(125)\),
hence \(A(5)\) infinite \(\Rightarrow A(125)\) infinite.
*Why this one.* It is the only new infinite transfer in this note, it uses only the
kernel-checked engines B and D plus the oddness of \(A(5)\), it is short to formalize, and it
upgrades a Phase 12 conditional to an unconditional reduction. Runner-up: Theorem 4.2
(character forcing), which prunes sign patterns in every square-target self-log search but
proves no reduction by itself.
