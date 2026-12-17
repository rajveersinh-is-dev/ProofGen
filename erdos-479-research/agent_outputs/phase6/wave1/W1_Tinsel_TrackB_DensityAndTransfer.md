# Track B analysis

Conventions: \(\rho(k)\in\{0,1,2,3,4,5\}\) is the Euclidean residue of \(k\bmod 6\); prime powers have exponent \(\ge1\); “composite \(k\)” means \(|k|\) is composite in \(\mathbb N\); \(\omega(m)\) is the number of distinct prime factors of \(m>0\).  \(A(k)=\{n>0:n\mid 2^n-k\}\). [PROVED]

**Prime-solution lemma.** For prime \(p\), \(p\in A(k)\iff p\mid k-2\), because \(2^p\equiv2\pmod p\). Hence for \(k\ne2\), the prime members of \(A(k)\) are exactly the distinct prime divisors of \(|k-2|\); for \(k=2\), every prime lies in \(A(2)\). [PROVED]

## 1. Exact partition and the Phase-5 gap

The five named classes are not pairwise disjoint: \(6\) is even, \(|6|\) is composite, and \(6=2+2^2\); \(7\) is a prime power and also \(2+5\). [REFUTED]

Instead use the common refinement of three partitions. [PROVED]

1. **Residue partition:** the six fibres of \(\rho(k)\). [PROVED]
2. **Shift-type partition for \(D=|k-2|\):**
   \[
   \begin{aligned}
   &D0:\ k=2,&& D1:\ |k-2|=1,\\
   &Dpp_+:\ k-2=p^a,&&Dpp_-:\ k-2=-p^a,\\
   &Dmulti:\ \omega(|k-2|)\ge2 .
   \end{aligned}
   \]
   On \(\mathbb Z\setminus\{1\}\), \(D1\) contributes only \(k=3\); the five display classes are disjoint and exhaustive by unique prime factorisation. [PROVED]
3. **Absolute-value partition for \(|k|\):**
   \[
   |k|=0,\quad |k|=1,\quad |k|\text{ prime},\quad |k|=p^a\ (a\ge2),\quad \omega(|k|)\ge2,
   \]
   which is disjoint and exhaustive. [PROVED]

The nonempty intersections of these three partitions form an exact partition of \(\mathbb Z\setminus\{1\}\). [PROVED]

In this refinement: \(k=2\pm p^a\) is the union \(Dpp_+\cup Dpp_-\); \(k=\pm p^a\ (a\ge1)\) is the union of the \(|k|\)-prime and \(|k|=p^a,a\ge2\) fibres; even \(k\) is \(\rho\in\{0,2,4\}\); \(k\equiv5\pmod6\) is \(\rho=5\); composite \(k\) is the union of the last two \(|k|\)-fibres. [PROVED]

### Residue table for \(2\pm p^e\)

For \(e\ge1\): \(2^e\bmod6\) is \(2,4\) according as \(e\) is odd/even; \(3^e\equiv3\pmod6\); if \(p\ge5\) is prime then \(p\bmod6\in\{1,5\}\), with \(p^e\bmod6\in\{1,5\}\). [PROVED]

\[
\begin{array}{c|c|c|c}
\text{base }p & e\text{-parity} & 2+p^e\bmod6 & 2-p^e\bmod6\\ \hline
2&\text{odd}&4&0\\
2&\text{even}&0&4\\
3&\text{any}&5&5\\
p\equiv1(6)&\text{any}&3&1\\
p\equiv5(6),\ e\text{ even}&\text{even}&3&1\\
p\equiv5(6),\ e\text{ odd}&\text{odd}&1&3
\end{array}
\]
[PROVED]

**Gap characterisation.** The Phase-5 gap
\[
G:\quad \rho(k)\in\{1,3\}\ \text{and}\ |2-k|\text{ is a prime power}
\]
is exactly
\[
G=\{k:\ |k-2|=p^e\text{ for a prime }p\ge5,\ e\ge1\}.
\]
Indeed, the table gives \(\rho\in\{1,3\}\) for every \(2\pm p^e\) with \(p\ge5\), gives \(\rho\in\{0,4\}\) for \(p=2\), and gives \(\rho=5\) for \(p=3\). [PROVED]

**Why \(2\pm3^e\) is never in the gap.** For \(e\ge1\), \(3^e\equiv3\pmod6\), so \(2+3^e\equiv5\) and \(2-3^e\equiv5\pmod6\), never \(1\) or \(3\). [PROVED] For \(e=0\), \(2+3=3\) has \(|2-3|=1\), not a prime power, and \(2-1=1\) is removed from the domain. [PROVED]

Intersections with the gap are therefore as follows. \(G\cap\{\text{even}\}=\varnothing\) and \(G\cap\{k\equiv5(6)\}=\varnothing\), since \(G\) forces \(\rho\in\{1,3\}\). [PROVED] But \(G\cap\{\pm p^a\}\ne\varnothing\), e.g. \(7=2+5\) and \(25=5^2=2+23\). [PROVED] Also \(G\cap\{\text{composite}\}\ne\varnothing\), e.g. \(9=2+7\) with \(\rho=3\), and \(-15=2-17\) with \(\rho=3\). [PROVED] Neither \(\pm p^a\) nor composite is contained in \(G\): \(4=2+2\) has \(\rho=4\), and \(6\) has \(\rho=0\). [PROVED]

## 2. Strengthening “two solutions” to “three solutions” on a density-\(1\) set

**Yes, unconditionally on a density-\(1\) set.** [PROVED]

Let
\[
S_3=\{k\ne1:\omega(|k-2|)\ge3\}\cup\{2\}.
\]
If \(\omega(|k-2|)\ge3\), choose three distinct prime divisors \(p_1,p_2,p_3\mid k-2\); by the prime-solution lemma all three lie in \(A(k)\) and are \(>1\). [PROVED] The exceptional \(k=2\) also has \(2,3,5\in A(2)\). [PROVED]

The set \(S_3\) has natural density \(1\) in \(\mathbb Z\), and also along positive \(k\). [PROVED] Proof: by the Turán–Kubilius variance estimate
\(\sum_{n\le x}(\omega(n)-\log\log x)^2=O(x\log\log x)\),
Chebyshev gives \(\#\{n\le x:\omega(n)\le2\}=o(x)\), since \(\log\log x\to\infty\). [PROVED] Applying this to \(n=|k-2|\) in symmetric intervals shows the complement of \(S_3\) has density \(0\). [PROVED]

So `density_one_exists_two_gt_one_mem_A` strengthens to at least three distinct solutions \(>1\) on the density-\(1\) set \(S_3\), with no composite construction needed. [PROVED]

### The case \(\omega(|k-2|)=2\)

Two prime solutions \(p,q\) always exist. [PROVED] A third solution is also provable when \(k\) is even or \(k\equiv5\pmod6\). [PROVED]

- **Even \(k\).** If an odd prime \(r\mid4-k\), then \(2r\in A(k)\): modulo \(2\) both terms are even, and modulo \(r\), \(2^{2r}\equiv4\equiv k\). [PROVED] If \(|4-k|=2^s\), then \(s=0,1\) give \(\omega(|k-2|)\ne2\), while \(s\ge2\) gives \(4\mid k\), hence \(4\in A(k)\); in all cases a composite solution distinct from \(p,q\) exists. [PROVED]
- **\(k\equiv5\pmod6\).** Then \(k\equiv2\pmod3\), so \(3\in A(k)\). If an odd prime \(r\ne3\) divides \(8-k\), then \(3r\in A(k)\): modulo \(3\), \(2^{3r}\equiv2\equiv k\), and modulo \(r\), \(2^{3r}\equiv8\equiv k\). [PROVED] Otherwise \(|8-k|\) is \(1\) or \(3^s\); the cases \(|8-k|=1\) and \(|8-k|=3\) give \(\omega(|k-2|)=1\), and if \(|8-k|=3^s\) with \(s\ge2\) then \(9\mid8-k\), so \(9\in A(k)\) because \(512\equiv8\pmod9\). [PROVED]

Thus \(\omega(|k-2|)=2\) and \(\rho(k)\in\{0,2,4,5\}\) imply at least three solutions \(>1\) in \(A(k)\). [PROVED]

For \(\omega(|k-2|)=2\) and \(\rho(k)\in\{1,3\}\), a general third-solution theorem is not supplied by the verified context. [OPEN] The simplest pair construction can fail: for \(k=67\), the prime solutions are \(5,13\), but \(65\notin A(67)\) since \(2^{65}\equiv6\not\equiv2\pmod{13}\). [PROVED] This does not refute existence in that instance, since \(245=5\cdot7^2\in A(67)\): modulo \(5\) the exponent is \(1\bmod4\), and modulo \(49\), \(2^{245}\equiv2^{35}\equiv18\equiv67\). [PROVED] The density-\(1\) strengthening above does not need the \(\omega=2\) cases, since \(\{\omega\le2\}\) has density \(0\). [PROVED]

## 3. Inside the gap: composite families and prime-power criterion

**Pair criterion.** Let \(p,q\) be distinct odd primes and \(k=2+\sigma p^E\), \(\sigma\in\{\pm1\}\), \(E\ge1\). Then \(p\in A(k)\), and
\[
pq\in A(k)\iff
\operatorname{ord}_p(2)\mid pq-1\ \text{ and }\ 
p^E\equiv\sigma(2^p-2)\pmod q .
\]
Modulo \(p\), membership is \(2^{pq}\equiv2\), i.e. \(\operatorname{ord}_p(2)\mid pq-1\). [PROVED] Modulo \(q\), \(2^{pq}=(2^q)^p\equiv2^p\), so membership is \(2^p\equiv2+\sigma p^E\), equivalently the displayed congruence. [PROVED] The sufficient condition \(\operatorname{ord}_p(2)\mid q-1\) implies \(\operatorname{ord}_p(2)\mid pq-1\), because \(\operatorname{ord}_p(2)\mid p-1\) and \(pq-1=p(q-1)+(p-1)\). [PROVED]

### Explicit infinite families in \(k\equiv1\pmod6\)

**Odd exponent, plus sign.** For all \(t\ge0\),
\[
365\in A\!\left(2+5^{\,15+72t}\right).
\]
Here \(E=15+72t\) is odd, \(5^E\equiv5\pmod6\), so \(k\equiv1\pmod6\), and \(p=5\ge5\), so \(k\) is in the gap. [PROVED] Modulo \(5\), \(365\equiv1\pmod4=\operatorname{ord}_5(2)\), so \(2^{365}\equiv2\equiv k\). [PROVED] Modulo \(73\), \(365\equiv5\pmod{72}\), so \(2^{365}\equiv32\); also \(5^{15}\equiv30\pmod{73}\) via \(5^2=25,\ 5^4\equiv41,\ 5^8\equiv2\), hence \(5^E\equiv30\) and \(k\equiv32\pmod{73}\). [PROVED]

**Both parities, minus sign with \(p=7\).** For \(k=2-7^E\),
\[
133\in A(k)\iff E\equiv1\pmod3.
\]
Indeed \(\operatorname{ord}_7(2)=3\mid132\), and modulo \(19\) the required congruence is \(7^E\equiv2-2^7=-126\equiv7\pmod{19}\); since \(\operatorname{ord}_{19}(7)=3\), this is equivalent to \(E\equiv1\pmod3\). [PROVED] Taking \(E=1+6t\) gives odd exponents, and \(E=4+6t\) gives even exponents; in both subfamilies \(7^E\equiv1\pmod6\), so \(k\equiv1\pmod6\). [PROVED]

**Even exponent, minus sign with \(p=5\).** For all \(t\ge0\),
\[
85\in A\!\left(2-5^{\,12+16t}\right).
\]
Modulo \(5\), \(85\equiv1\pmod4\). [PROVED] Modulo \(17\), \(2^{85}\equiv2^5\equiv-2\), while \(\operatorname{ord}_{17}(5)=16\) and \(5^{12}\equiv4\pmod{17}\), so \(k\equiv2-4\equiv-2\pmod{17}\). [PROVED] The exponent is even, so \(k\equiv1\pmod6\). [PROVED]

Each displayed family gives, for infinitely many gap values \(k\), a prime solution and a fixed composite solution; it does not by itself prove \(A(k)\) infinite for a fixed \(k\). [PROVED] Infinitude for those fixed \(k\) remains open in this context. [OPEN]

### Prime-power criterion

For odd prime \(p\) and \(e\ge1\),
\[
p^e\in A(k)\iff p^e\mid 2^{p^{e-1}}-k
\iff k\equiv2^{p^{e-1}}\pmod{p^e}.
\]
Proof: \(\varphi(p^e)=p^e-p^{e-1}\), and \(\gcd(2,p)=1\), so \(2^{p^e}=2^{p^{e-1}}2^{\varphi(p^e)}\equiv2^{p^{e-1}}\pmod{p^e}\); therefore \(2^{p^e}\equiv k\) iff \(2^{p^{e-1}}\equiv k\). [PROVED] This strengthens the requested implication to an equivalence. [PROVED]

Consequently, for odd \(p\) and \(k=2+\sigma p^E\),
\[
p^b\in A(k)\iff 2^{p^{b-1}}\equiv2+\sigma p^E\pmod{p^b}. \tag{*}
\]
[PROVED] If \(b\le E\) and \(b\ge2\), \((*)\) is equivalent to \(\operatorname{ord}_{p^b}(2)\mid p^{b-1}-1\). [PROVED] For example, with \(p=5,b=2,E\ge2\), \(25\notin A(2\pm5^E)\) because \(2^5=32\not\equiv2\pmod{25}\); but \(25\in A(7)\) for \(E=1\) plus sign, since \(32\equiv7\pmod{25}\). [PROVED]

## 4. Transfer between \(A(c)\) and \(A(\pm c^m)\): exact criteria and sign obstructions

The verified positive-power transfer theorem is: if \(c\ne0\), \(t\in A(c)\), \(m\ge1\), then
\[
mt\in A(c^m)\iff
\bigl(2\mid m\Rightarrow c\text{ even}\bigr)\ \wedge\
\forall\,\text{odd prime }p\mid m:\ p\nmid c\ \wedge\ 
\operatorname{ord}_p(2^t c^{-1})\mid m .
\]
[PROVED, Phase-5 verified theorem]

Immediate unconditional corollaries are:

- If \(c\) is even, \(t\in A(c)\), and \(m=2^a\), then \(2^a t\in A(c^{2^a})\). [PROVED]
- If \(t\in A(c)\) and an odd prime \(p\mid2^t-c\), then \(p\nmid c\) and \(2^t c^{-1}\equiv1\pmod p\), so \(pt\in A(c^p)\); more generally any odd \(m\) all of whose prime factors divide \(2^t-c\) works. [PROVED]
- If \(c\) is even and \(A(c)\) is infinite, then \(A(c^{2^a})\) is infinite for each fixed \(a\), via the injective map \(t\mapsto2^a t\). [PROVED]
- The scaled-seed description is not exhaustive for \(A(c^m)\): \(7\in A(16)\) since \(2^7-16=112\), but \(7\) is not of the form \(2t\) with \(t\in A(4)\). [PROVED]

For the negative target there is a parallel exact criterion for seeds satisfying the necessary power-of-two restriction.

**Minus-target transfer theorem.** Let \(c\ne0\), \(t\in A(c)\), \(m\ge1\). Then
\[
mt\in A(-c^m)
\]
iff \(t\) is a power of \(2\), \(2\mid m\Rightarrow c\) even, and for every odd prime \(p\mid m\),
\[
p\nmid c,\qquad 
\frac{\operatorname{ord}_p(2^t c^{-1})}{\gcd(\operatorname{ord}_p(2^t c^{-1}),m)}=2 .
\]
[PROVED]

Necessity of the power-of-two condition: if an odd prime \(p\mid t\), then \(2^t\equiv c\pmod p\) and \(p\nmid c\); membership in \(A(-c^m)\) would force \(c^m\equiv2^{mt}=(2^t)^m\equiv-c^m\pmod p\), hence \(p\mid2c^m\), impossible. [PROVED] Necessity of the displayed ratio: for odd \(p\mid m\) with \(p\nmid c\), membership modulo \(p\) is \((2^t c^{-1})^m\equiv-1\pmod p\), which is equivalent to the order of \(2^t c^{-1}\) divided by its gcd with \(m\) being \(2\). [PROVED] Sufficiency follows prime-power by prime-power: for odd \(p^e\Vert m\), the order of \(2^t c^{-1}\) modulo \(p^e\) is its order modulo \(p\) times a power of \(p\), and the factor \(p^e\mid m\) kills that extra \(p\)-factor in the gcd, so the ratio-\(2\) condition lifts to modulus \(p^e\); the \(2\)-primary part follows from \(v_2(2^{mt}+c^m)\ge\min(mt,mv_2(c))\) together with \(2^s\mid c\) when \(t=2^s\in A(c)\). [PROVED]

The sign obstructions are now exact:

- If \(m\) is even, \(c^m=(-c)^m=|c|^m>0\); thus \(A((-c)^m)=A(c^m)\), not \(A(-c^m)\), and applying the positive theorem with base \(-c\) cannot produce the negative target. [PROVED]
- If \(m\) is odd, \(-c^m=(-c)^m\), but the positive theorem applied to base \(-c\) requires a seed \(\tau\in A(-c)\), with order condition on \(-2^\tau c^{-1}\); a seed \(t\in A(c)\) works for the negative target only in the power-of-two intersection case above. [PROVED]
- If \(m\) is even and \(c\) is odd, then \(mt\) is even while \(\pm c^m\) is odd; an even integer cannot divide the odd number \(2^{mt}\mp c^m\), so both positive and negative transfers fail. [PROVED]
- An odd prime divisor of the seed \(t\) obstructs transfer to \(-c^m\) for every \(m\), but does not obstruct the positive target \(c^m\) by itself. [PROVED]
- For \(m=1\), \(t\in A(c)\cap A(-c)\) with \(t\in A(c)\) iff \(t\) is a power of \(2\). [PROVED]

In particular, the positive criteria are necessary and sufficient for the scaled-seed construction, so no hypothesis in them can be dropped in general. [PROVED]
