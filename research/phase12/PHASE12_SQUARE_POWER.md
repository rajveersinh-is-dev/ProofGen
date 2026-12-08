# Phase 12, S1 (Square-Power Algebraist) — Perfect-Power Targets \(k=c^m\)

**Status:** structural analysis. Erdős Problem 479 is still **OPEN** on
\(K_{\text{remaining}}=\mathbb Z\setminus(\{0,-1,1\}\cup\{\pm2^i:i\ge1\})\). No new fixed
\(k\) is solved here. Established: (i) perfect-power transfer can never leave the solved set
\(S\) (§1), (ii) exact membership criteria for square targets \(k=c^2\) with a new
parity/quadratic-residue obstruction (§2), (iii) a clean split of cube/general-power cases
(§3), (iv) a ranking of \(9,25,49,36,125,27\) with one exact sufficient sub-lemma (§4).
Labels: **[PROVED]** = complete argument or kernel-checked Lean theorem;
**[CONDITIONAL]** = reduced to a named open statement; **[COMPUTED]** = finite machine check
(nothing about infinitude); **[HEURISTIC]** = judgment; **[OPEN]**.

## 1. What the existing transfer theorems give

Notation: \(A(k)=\{n\ge1:n\mid2^n-k\}\), \(S=\{0,-1,1\}\cup\{\pm2^i:i\ge1\}\); for \(n\),
\(\operatorname{rad}(n)=\prod_{p\mid n}p\), \(\operatorname{oddPart}(n)=n/2^{v_2(n)}\),
\(d_p=\operatorname{ord}_p(2)\).

### 1.1 The five engines (all kernel-checked)

| Engine | Lean name | Hypotheses | Conclusion |
|---|---|---|---|
| A | `even_or_odd_power_transfer_mem_A` | \(m>0\); \(2\mid m\Rightarrow c\) even; \(\forall\) odd \(p\mid m\): \(p\mid t\) or \((p-1\mid m\wedge p\nmid c)\); \(t\in A(c)\) | \(mt\in A(c^m)\) |
| B | `odd_prime_pow_transfer_mem_A` | \(p\) odd prime, \(p\mid t\), \(t\in A(c)\) | \(p^r t\in A(c^{p^r})\) |
| C | `even_base_unified_power_transfer_mem_A` | \(m\) even; \(p-1\mid m\) for odd \(p\mid m\); \(c\) even; \(\gcd(c,\operatorname{oddPart}m)=1\); \(t\in A(c)\) | \(mt\in A(c^m)\) |
| D | `mem_A_prime_mul_of_prime_dvd_two_pow_sub` | \(r\) prime, \(r\nmid t\), \(t\in A(c)\), \(r\mid2^t-c\) | \(rt\in A(c^r)\) |
| E | `even_base_two_pow_transfer_mem_A` | \(c\) even, \(t\in A(c)\) | \(2^r t\in A(c^{2^r})\) |

Infinite versions (`..._infinite`, `infinite_pow_of_infinite_prime_dvd_two_pow_sub`) need
\(c\ne1\) and \(c^m\ne1\).

**Corollary 1.1 [PROVED].** If \(m\) is odd, \(\operatorname{rad}(m)\mid t\) and \(t\in A(c)\),
then \(mt\in A(c^m)\) for **every** \(c\in\mathbb Z\) (use the "\(p\mid t\)" branch of Engine A;
\(2\mid m\) is vacuous). If \(m\) is even, \(c\) even, \(\operatorname{rad}(\operatorname{oddPart}m)\mid t\)
and \(t\in A(c)\), then \(mt\in A(c^m)\); for \(m=2\) this is \(2t\in A(c^2)\) (Engine E, \(r=1\)).

### 1.2 The closure obstruction: perfect powers never leave \(S\)

**Proposition 1.3 [PROVED].** \(S\) is closed under positive powers: \(0^m=0\), \(1^m=1\),
\((-1)^m=\pm1\), \((2^i)^m=2^{im}\), \((-2^i)^m=(-1)^m2^{im}\in\{\pm2^{im}\}\).

**Proposition 1.4 [PROVED].** If \(c\in S\) and \(m\ge1\) then \(c^m\in S\); hence a perfect-power
transfer with base \(c\in S\) can never produce a target in \(K_{\text{remaining}}\).

**Corollary 1.5 [PROVED].** If \(k=c^m\in K_{\text{remaining}}\), \(m\ge2\), then
\(c\in K_{\text{remaining}}\). (If \(c\in S\) then \(c^m\in S\) by 1.3.)

The solved bases feed only solved targets: \(c=0\mapsto0\); \(c=-1\mapsto-1\) (odd \(m\)) or
\(1\) (even \(m\), where \(A(1)\) is finite and Engine A's \(c^m\ne1\) correctly fails);
\(c=\pm2^i\mapsto\pm2^{im}\). The infinite transfers of §1.1 therefore close **no new \(k\)**;
their only use is downward: solving the base \(c\) solves all \(c^m\).

## 2. Square targets \(k=c^2\)

### 2.1 The \(2\)-adic structure

**Proposition 2.1 [PROVED].** For every \(c\) and every \(n\in A(c^2)\),
\(v_2(n)\le v_2(c^2)=2v_2(c)\). In particular, if \(c\) is odd then every \(n\in A(c^2)\) is odd.

*Proof.* With \(v=v_2(c)\), \(u=v_2(n)\le n\): if \(n>2v\) then \(v_2(2^n-c^2)=2v\); if \(n<2v\)
then it is \(n\); if \(n=2v\) then \(1-(c/2^v)^2\equiv0\pmod8\) gives \(v_2\ge2v+3\). So
\(v_2(2^n-c^2)\ge\min(n,2v)\), and \(n\mid2^n-c^2\) forces \(u\le2v\). Conversely \(u\le2v\)
makes the \(2\)-part automatic. \(\square\) **[COMPUTED]** no counterexample for \(c<40\), \(n<3000\).

### 2.2 Exact criteria

**Proposition 2.2 (prime members) [PROVED].** For every prime \(p\),
\[
p\in A(c^2)\iff p\mid c^2-2.
\]
*Proof.* For odd \(p\), \(2^p\equiv2\pmod p\), so \(p\mid2^p-c^2\iff p\mid2-c^2\); for \(p=2\),
\(2\in A(c^2)\iff c\) even \(\iff2\mid c^2-2\). \(\square\)

So the prime members of \(A(c^2)\) are exactly the prime divisors of \(c^2-2\): finite. Any
infinitude of \(A(c^2)\) must come from composites.

**Proposition 2.3 [PROVED].** If \(n\in A(c^2)\) is odd then \(\gcd(n,c)=1\).
(If an odd \(p\mid n\) and \(p\mid c\), then \(2^n\equiv c^2\equiv0\pmod p\), so \(p\mid2^n\),
impossible.)

**Proposition 2.4 (intersection criteria) [PROVED].** For all \(c,n\),
\[
A(c^2)\cap A(-c)=\{n\in A(-c):n\mid c(c+1)\},\qquad
A(c^2)\cap A(c)=\{n\in A(c):n\mid c(c-1)\}.
\]
*Proof.* \(n\in A(c^2)\cap A(-c)\) gives \(n\mid2^n-c^2\) and \(n\mid2^n+c\), hence
\(n\mid c^2+c\); conversely \(n\mid2^n+c\) and \(n\mid c(c+1)\) give \(n\mid2^n-c^2\). The second
identity is the first with \(c\mapsto-c\). \(\square\)

Both intersections are **finite** (bounded by \(|c(c\pm1)|\)). Hence:

**Corollary 2.5 [PROVED].** If \(A(c^2)\) is infinite, infinitely many of its elements lie in
neither \(A(c)\) nor \(A(-c)\). The natural transfer building square-members from \(A(c)\) and
\(A(-c)\) factors can only ever produce finitely many of them.

**Proposition 2.6 (exact CRT criterion for odd \(n\)) [PROVED].** Let \(n=\prod_i p_i^{e_i}\) be
odd, \(d_i=\operatorname{ord}_{p_i^{e_i}}(2)\), \(a_i\) any integer with
\(2^{a_i}\equiv c^2\pmod{p_i^{e_i}}\). Then \(n\in A(c^2)\) iff for every \(i\),
\(c^2\in\langle2\rangle\subseteq(\mathbb Z/p_i^{e_i})^\times\) and \(n\equiv a_i\pmod{d_i}\);
consistency forces \(p_i^{v_{p_i}(d_i)}\mid a_i\). For even \(n=2^um\) use exponent \(2^um\), plus
\(u\le v_2(c^2)\) from 2.1. This is the self-referential logarithm structure of Phase 11, with
base \(2\) and target the square \(c^2\).

### 2.3 The factorization transfer \(n=ts\) and its rigidity

**Proposition 2.7 [PROVED].** Let \(c\) be odd, \(t\in A(c)\), \(s\in A(-c)\), \(\gcd(t,s)=1\),
\(t\) odd, \(\operatorname{ord}_t(c)\mid s-2\) and \(c^{t-2}\equiv-1\pmod s\). Then \(ts\in A(c^2)\).

*Proof.* Mod \(t\): \(2^{ts}=(2^t)^s\equiv c^s=c^2c^{s-2}\equiv c^2\). Mod \(s\):
\(2^{ts}=(2^s)^t\equiv(-c)^t=-c^t=c^2(-c^{t-2})\equiv c^2\). CRT. \(\square\)

**[COMPUTED]** For odd \(3\le c<20\), \(t,s<200\): **zero** instances satisfy all hypotheses.
The conditions are mutually rigid (\(s\mid c^{t-2}+1\) couples \(s\) to \(t\), while \(s\in A(-c)\)
couples it back), supporting Cor. 2.5: the factorization route is essentially inert.

### 2.4 Why no existing engine reaches \(c^2\) when \(c\) is odd

**Proposition 2.8 [PROVED].** For odd \(c\), no engine A–E derives \(A(c^2)\) infinite from
\(A(c)\) infinite. To reach \(m=2\): A, C, E need \(c\) even; B has \(m=p^r\) odd; D would need
\(r=2\) and \(2\mid2^t-c\), i.e. \(c\) even. So "\(c\) odd, \(m\) even" is exactly the uncovered
case; it contains every odd square and every odd fourth power.

### 2.5 Self-log structure and a quadratic-residue parity lemma

For odd \(n\) and \(p\mid n\), Fermat gives \(2^n=(2^p)^{n/p}\equiv2^{n/p}\pmod p\); hence
\(n\in A(c^2)\Rightarrow2^{n/p}\equiv c^2\pmod p\) for every \(p\mid n\) **[PROVED]**. For
squarefree \(n=pq\) this is exactly a *reciprocal pair* for target \(c^2\)
(\(p\mid2^q-c^2\), \(q\mid2^p-c^2\)); the large Phase 11 witnesses for odd squares are
self-log, \(n=p\,a_p\), with \(a_p\) the discrete log of \(c^2\) base \(2\) mod \(p\).

**Lemma 2.9 (parity) [PROVED].** Let \(p\) be odd with \(c^2\in\langle2\rangle\bmod p\) and
\(2^{a_p}\equiv c^2\pmod p\), \(0\le a_p<d_p\). If \(2\) is a quadratic non-residue mod \(p\)
(\(p\equiv3,5\pmod8\)) and \(a_p\) is odd, then \(2^{a_p}\) is a non-residue while \(c^2\) is a
residue, contradiction. Hence \(a_p\) is even.

**Corollary 2.10 [PROVED].** For \(p\equiv3,5\pmod8\), a self-log hit for \(k=c^2\) has
\(a_p=2\), hence \(p\mid4-c^2\).

For \(k=9\) this leaves only \(p=5\), and \(2\nmid2^5-9=23\); so no self-log hit for \(9\) has
\(p\equiv3,5\pmod8\). Both known witnesses have \(p\equiv7\pmod8\):
\(131063=2^{17}-9\) and \(70663\) (\(a_p=239\)). **[COMPUTED]**

## 3. Cubes and general powers \(k=c^m\)

**Proposition 3.1 [PROVED].** For \(m=p^r\) (\(p\) odd prime): if \(t\in A(c)\) and \(p\mid t\),
then \(p^rt\in A(c^{p^r})\) (Engine B). In particular \(3t\in A(c^3)\) whenever
\(3\mid t\in A(c)\).

**Proposition 3.2 [PROVED].** Perfect powers propagate only downward through
\(K_{\text{remaining}}\): if \(k=c^m\in K_{\text{remaining}}\) then \(c\in K_{\text{remaining}}\)
(Cor. 1.5), and an infinite transfer \(A(c)\rightsquigarrow A(c^m)\) yields \(A(c^m)\) infinite
**only if** \(A(c)\) is infinite. Since \(c\in S\Rightarrow c^m\in S\) for all \(m\ge1\)
(Prop. 1.3), no perfect-power target in \(K_{\text{remaining}}\) is reachable from a solved
base: the monoid generated by \(S\) is \(S\), \(K_{\text{remaining}}\) is closed under \(m\)-th
roots, the primitive base carries all the difficulty, and \(k=c^m\) is never easier than \(c\).

**Proposition 3.3 (iteration) [PROVED].** Engine A composes: if \(m_1t\in A(c^{m_1})\) and its
hypotheses hold again for \(t'=m_1t\) and \(m_2\), then \(m_2m_1t\in A(c^{m_1m_2})\). So
\(A(c^{m_1m_2})\) is infinite whenever \(A(c)\) is infinite and both supply conditions hold;
this is the only way cubes and higher powers interact with squares.

## 4. Ranking of \(9,25,49,36,125,27\) and the most promising sub-lemma

Data **[COMPUTED]**: hits \(n<2\cdot10^5\) by direct check \(n\mid2^n-k\); Phase 11 hits from
`research/phase11/PHASE11_COMPUTATIONAL_RESULTS.md`. Automatic prime hits \(p\mid k-2\) explain
\(7\in A(9)\), \(23\in A(25)\), \(47\in A(49)\), \(2,17\in A(36)\), \(3,41\in A(125)\),
\(5\in A(27)\) (from \(p\in A(k)\iff p\mid k-2\) for odd \(p\), and Prop. 2.2 for \(k=c^2\)).

| \(k\) | factorization | base \(c\) | proved reduction from \(A(c)\) | hits \(<2\cdot10^5\) | smallest nontrivial witness | self-log hits |
|---|---|---|---|---|---|---|
| \(9\) | \(3^2\) | \(3\) | none (odd square) | 2 \((1,7)\) | \(2228071\) | \(2228071,\,16888457\) |
| \(25\) | \(5^2\) | \(5\) | none | 3 \((1,23,95921)\) | \(95921\) | none |
| \(49\) | \(7^2\) | \(7\) | none | 3 \((1,47,943)\) | \(943\) | \(1075439\) |
| \(36\) | \(6^2\) | \(6\) | **yes**: \(A(6)\infty\Rightarrow A(36)\infty\) (E) | 10 | \(1738\) | \(1738,\,21338\) |
| \(125\) | \(5^3\) | \(5\) | conditional: \(A(5)\cap3\mathbb N\infty\Rightarrow A(125)\infty\) | 9 | \(39\) | none |
| \(27\) | \(3^3\) | \(3\) | conditional: \(A(3)\cap3\mathbb N\infty\Rightarrow A(27)\infty\) | 2 \((1,5)\) | none beyond 5 | none |

**Ranking [HEURISTIC]**, weighting (a) a kernel-checked reduction, (b) number/size of
independent witnesses, (c) size of the base:

1. **\(36\)** — the only target with a *proved* infinite transfer from a base (\(A(6)\infty\Rightarrow A(36)\infty\), Engine E) and the richest small-\(n\) spectrum.
2. **\(9\)** — smallest possible base \(3\); two large self-log witnesses; Lemma 2.9 halves the search; solving \(3\) also solves \(27\).
3. **\(49\)** — small witness \(943=23\cdot41\) and a self-log hit.
4. **\(125\)** — conditional cube transfer, 9 small hits, but it needs a multiple of \(3\) in \(A(5)\) (only \(3\) is known).
5. **\(25\)** — one witness \(95921\); base \(5\) has \(19147\in A(5)\).
6. **\(27\)** — cube of \(3\); only the automatic hit \(5\); no multiple of \(3\) is known in \(A(3)\), so the transfer is inert.

**Single most promising exact sub-lemma.**
\[
\boxed{\ \text{SelfLogSupply}_9^{+}:\ \
\#\{\,p\equiv1,7\ (\mathrm{mod}\ 8)\ \text{prime}:\ a_p=\log_2 9\text{ prime and }a_p\mid2^p-9\,\}=\infty.\ }
\]

*Why this one.* By Phase 11's kernel-checked schema `selfLogSupply_implies_infinite`, a supply
of self-log primes \(p\) with \(a_p\) prime and \(a_p\mid2^p-9\) gives \(A(9)\) infinite
[CONDITIONAL]. By Lemma 2.9 the restriction \(p\equiv1,7\pmod8\) is *necessary* [PROVED], so the
boxed statement is the sharpened sufficient condition, strictly weaker than "\(A(9)\) infinite".
It has two validated witnesses (\(p=131063,a_p=17\); \(p=70663,a_p=239\)) and inherits the Phase 11
descent forest; proving it solves \(9\) and, through \(9=3^2\), gives the first
\(k\in K_{\text{remaining}}\) of the form \(3^m\).
