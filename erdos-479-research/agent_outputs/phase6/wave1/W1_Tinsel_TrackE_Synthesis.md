# Track E: Lifting dichotomy and prime-power structure

Notation: $\ell$ denotes the prime base in $k=\pm \ell^a$ and in $k=2\pm\ell^a$, while $q$ denotes an odd prime divisor of $n\in A(k)$. Unless stated otherwise, $k\notin\{-1,0,1\}$, $\ell$ is odd, and $a\ge 1$. [PROVED]

## 0. Audit of the Phase 6 order identity

Let $n\in A(k)$, $m=\operatorname{oddPart}(n)>1$, and
\[
X(n)=\frac{\Lambda(n)}{\gcd(\Lambda(n),n)},\qquad
\Lambda(n)=\operatorname{lcm}_{q\mid m}\operatorname{ord}_q(2).
\]
The cited definitions and theorems give the following. [PROVED]

1. For every $q^e\parallel m$, `orderOf_k_prime_pow_eq_of_mem_A` gives
   $\operatorname{ord}_{q^e}(k)=\operatorname{ord}_q(k)$. [PROVED]
2. Coprimality/CRT gives
   $\operatorname{ord}_{m}(k)=\operatorname{lcm}_{q\mid m}\operatorname{ord}_{q^e}(k)
   =\operatorname{lcm}_{q\mid m}\operatorname{ord}_q(k)$. [PROVED]
3. Since $q\mid 2^n-k$, in $\mathbf F_q^\times$ one has $\bar k=\bar 2^{\,n}$, hence
   $\operatorname{ord}_q(k)=d_q/\gcd(d_q,n)$ where $d_q=\operatorname{ord}_q(2)$. [PROVED]
4. Prime-wise, for $D=\max_q v_r(d_q)$,
   \[
   \max_q \bigl(v_r(d_q)-\min(v_r(d_q),v_r(n))\bigr)
   =D-\min(D,v_r(n)),
   \]
   so $\operatorname{lcm}_q(d_q/\gcd(d_q,n))=\Lambda(n)/\gcd(\Lambda(n),n)$. [PROVED]

Consequently, for $m>1$,
\[
\boxed{X(n)=\operatorname{ord}_{\operatorname{oddPart}(n)}(k)}.
\]
[PROVED, conditional on the cited verified theorems.] The case $m=1$ is the usual empty-lcm convention $\Lambda=1$. [OPEN: the supplied excerpt does not state the formal empty-lcm convention.]

Since every $q\mid m$ satisfies $q\nmid k$, one has $\gcd(k,m)=1$ and therefore
\[
m\mid k^{X(n)}-1.
\]
[PROVED]

Hence, for every fixed $B$,
\[
\{n\in A(k):X(n)\le B\}\ \text{is finite}.
\]
[PROVED] Indeed, writing $n=2^b m$ with $m$ odd, membership gives $2^b\mid k$, so $2^b\le |k|$, while $m\le |k|^{X(n)}+1\le |k|^B+1$ unless $m=1$, in which case the bound is trivial. [PROVED]

Thus the corrected dichotomy is
\[
\boxed{A(k)\text{ infinite}\iff X(n)\text{ is unbounded on }A(k).}
\]
[PROVED, conditional on the order identity above.] In particular $X(n)\to\infty$ as $n\to\infty$ through $A(k)$ iff $A(k)$ is infinite. [PROVED]

The set $W_k^*$ is no longer an independent alternative in this dichotomy. [PROVED, conditional on the same identity.] Its remaining role is local: if $q^e\mid n\in A(k)$ with $e\ge2$, then $q^2\mid k^{\operatorname{ord}_q(k)}-1$, i.e. $q\in W_k^*$. [PROVED] But exponent $\ge2$ at $q$ does not increase $X(n)$ beyond $\operatorname{ord}_q(k)$. [PROVED]

## 1. Prime-power parameters $k=\pm\ell^a$

Assume $\ell$ is odd; the case $\ell=2$ is excluded from $K_{\rm remaining}$. [PROVED] For $n\in A(k)$, every odd prime divisor $q\mid n$ satisfies $q\nmid k$, hence $q\ne\ell$ when $k=\pm\ell^a$. [PROVED] Also $n$ is odd, because $2^b\mid n\in A(k)$ implies $2^b\mid k$ and $v_2(k)=0$. [PROVED]

### 1.1 Case $k=\ell^a$

For $q\nmid\ell$, write $d_q=\operatorname{ord}_q(\ell)$ and
$t_q=\operatorname{ord}_q(\ell^a)=d_q/\gcd(d_q,a)$. [PROVED] Let
$L_\ell(m)=\operatorname{lcm}_{q\mid m}d_q$ and $T=\operatorname{lcm}_{q\mid m}t_q$. [PROVED] Prime-wise valuation gives
\[
\boxed{T=\frac{L_\ell(m)}{\gcd(L_\ell(m),a)}}.
\]
[PROVED] Therefore, for $n\in A(\ell^a)$,
\[
\boxed{X(n)=\frac{L_\ell(\operatorname{oddPart}n)}
{\gcd(L_\ell(\operatorname{oddPart}n),a)}}.
\]
[PROVED, conditional on $X(n)=\operatorname{ord}_m(k)$.] In particular
$X(n)\mid L_\ell(m)\mid aX(n)$. [PROVED]

So the prime-power structure only divides the $\ell$-order lcm by a factor at most $a$. [PROVED] It gives no finite bound on $X(n)$. [PROVED] The missing assertion is still that $L_\ell(\operatorname{oddPart}n)$ is unbounded for $n\in A(\ell^a)$. [OPEN]

Also $\ell\notin W_{\ell^a}^*$, because $W_k^*$ requires the prime not to divide $k$. [PROVED] For $q\ne\ell$,
\[
q\in W_{\ell^a}^*\iff q^2\mid \ell^{\operatorname{lcm}(\operatorname{ord}_q(\ell),a)}-1,
\]
since $a\operatorname{ord}_q(\ell^a)=\operatorname{lcm}(\operatorname{ord}_q(\ell),a)$. [PROVED] Hence $W_\ell^*\subseteq W_{\ell^a}^*$: if $q^2\mid\ell^{d_q}-1$ and $d_q\mid\operatorname{lcm}(d_q,a)$, then $q^2$ divides the larger number $\ell^{\operatorname{lcm}(d_q,a)}-1$. [PROVED]

### 1.2 Case $k=-\ell^a$

Let $h=\ell^a\bmod q$ and $t=\operatorname{ord}_q(h)$. [PROVED] In the cyclic group $\mathbf F_q^\times$,
\[
\operatorname{ord}_q(-h)=
\begin{cases}
2t,&t\text{ odd},\\
t/2,&t\equiv2\pmod4,\\
t,&4\mid t.
\end{cases}
\]
[PROVED] Indeed, if $t$ is even then $-1=h^{t/2}$, so $-h=h^{t/2+1}$ and $\operatorname{ord}(-h)=t/\gcd(t,t/2+1)$, which evaluates to the last two cases; if $t$ is odd, $(-h)^t=-1$ and no smaller positive exponent gives $1$. [PROVED]

Consequently the odd part of $\operatorname{ord}_q(-\ell^a)$ equals the odd part of $t_q=\operatorname{ord}_q(\ell^a)$. [PROVED] Taking lcms over $q\mid m$ gives
\[
\boxed{
X(n)=
\begin{cases}
T,&T\text{ even},\\
2T,&T\text{ odd},
\end{cases}
\qquad
T=\frac{L_\ell(m)}{\gcd(L_\ell(m),a)}.
}
\]
[PROVED, conditional on $X(n)=\operatorname{ord}_m(k)$.] The only extra effect of the minus sign is therefore a possible factor $2$ at the prime $2$. [PROVED] In particular $X(n)$ is unbounded on $A(-\ell^a)$ iff $L_\ell(\operatorname{oddPart}n)$ is unbounded there. [PROVED]

For $W_{-\ell^a}^*$, if $o=\operatorname{ord}_q(-\ell^a)$ is even then the condition is $q^2\mid \ell^{ao}-1$, whereas if $o$ is odd — exactly the case $t\equiv2\pmod4$ above — it is $q^2\mid\ell^{ao}+1$. [PROVED] There is no clean identification with $W_\ell^*$ in the minus case. [PROVED]

## 2. Gap parameters $k=2\pm\ell^a$

Here $k$ is odd, so every $n\in A(k)$ is odd. [PROVED] Also $k\equiv2\pmod\ell$, so $\ell\nmid k$; unlike the prime-power case, $\ell$ is not barred from dividing $n$. [PROVED] If $\ell\mid n$, then $\operatorname{ord}_\ell(k)=\operatorname{ord}_\ell(2)$, and if $\ell^e\mid n$ then $\operatorname{ord}_{\ell^e}(k)=\operatorname{ord}_\ell(k)$ by the cited prime-power theorem. [PROVED]

For $\ell\ne3$, one has $k\bmod6\in\{1,3\}$ for both signs: if $\ell^a\equiv1\pmod6$ then $2\pm\ell^a\equiv3$ or $1$, and if $\ell^a\equiv5\pmod6$ then $2+\ell^a\equiv1$ and $2-\ell^a\equiv3\pmod6$. [PROVED] Since $|2-k|=\ell^a$ is a prime power, these $k$ lie exactly in the exceptional family of `density_one_exists_two_gt_one_mem_A`, so that theorem gives no seed. [PROVED] For $\ell=3$, $k\equiv5\pmod6$, so the exceptional mod-$6$ condition fails and the density theorem does give two seeds $>1$, apart from the excluded value $k=-1$ in the minus sign with $a=1$. [PROVED]

There is no multiplicative reduction formula for $\operatorname{ord}_q(2+\ell^a)$ from $\operatorname{ord}_q(2)$ and $\operatorname{ord}_q(\ell^a)$ alone. [PROVED] Counterexample in residue terms: modulo $17$, both $u=2$ and $u=9$ have order $8$ and $2$ has order $8$, but $2+2=4$ has order $8$ while $2+9=11$ has order $16$. [PROVED] Thus for gap parameters,
\[
X(n)=\operatorname{lcm}_{q\mid\operatorname{oddPart}n}\operatorname{ord}_q(2\pm\ell^a),
\]
with no forced reduction to $L_2$ or $L_\ell$ unboundedness. [PROVED, conditional on the order identity; existence of unbounded examples is OPEN.]

The prime $\ell$ can belong to $W_k^*$ in the gap case: for $k=7=2+5$ and $q=5$, $\operatorname{ord}_5(7)=4$ and $5^2\mid 7^4-1=2400$. [PROVED]

The example $85\in A(2-5^s)$ for $s\equiv12\pmod{16}$ checks directly: modulo $5$, $2^{85}\equiv2$ and $2-5^s\equiv2$; modulo $17$, $2^{85}\equiv2^5\equiv15$, while $5^s\equiv5^{12}\equiv4$ and $2-4\equiv15$. [PROVED] This gives one fixed seed $85$ for infinitely many different parameters $k=2-5^s$. [PROVED] It does not give infinitely many $n$ for one fixed gap $k$. [PROVED] The same logical distinction applies to `crt_prime_pair_gap_family_mem_A`: varying $t$ varies $k=2+p^{e_0+(q-1)t}$. [PROVED]

## 3. Single-prime boosting terminates

Fix $k\notin\{-1,0,1\}$ and an odd prime $q$.

**Theorem.** If $q^e\mid n\in A(k)$ with $e\ge1$, then $q\nmid k$ and
\[
e\le V_q(k):=v_q\!\left(k^{\operatorname{ord}_q(k)}-1\right)<\infty.
\]
[PROVED] This is immediate from `odd_prime_pow_dvd_k_pow_orderOf_sub_one`, which gives $q^e\mid k^{\operatorname{ord}_q(k)}-1$; the integer is nonzero because $|k|\ge2$. [PROVED]

The qualification $q\nmid k$ is essential. [PROVED] If $q\mid k$ is odd, no $n\in A(k)$ is divisible by $q$, so the correct bound is $e=0$, while $\operatorname{ord}_q(k)$ is not a unit-group order. [PROVED] The unqualified formula “$e\le v_q(k^{\operatorname{ord}_q(k)}-1)$” is therefore REFUTED as a universal statement without the $q\nmid k$ qualification. [REFUTED]

For $q=2$, the correct bound is separate: $2^b\mid n\in A(k)$ implies $b\le v_2(k)$ for $k\ne0$. [PROVED]

The bound $V_q(k)$ is an upper bound, not an attained maximum. [PROVED] Example: $k=3$, $q=7$ gives $\operatorname{ord}_7(3)=6$ and $v_7(3^6-1)=v_7(728)=1$, but no $n\in A(3)$ is divisible by $7$, because $2^n\bmod7\in\{1,2,4\}$ never equals $3$. [PROVED] Hence “terminates at $V_q(k)$” must mean “no later than $V_q(k)$”; attainment is REFUTED in general. [REFUTED]

Consequently there is no infinite chain in $A(k)$ obtained by boosting the exponent of one fixed prime. [PROVED] More generally, if $A(k)$ is infinite then the union of prime factors over $A(k)$ is infinite: otherwise `finite_mem_A_of_primeFactors_subset` would make $A(k)$ finite. [PROVED] For a divisibility-increasing infinite chain, new prime factors must therefore appear at infinitely many steps. [PROVED]

## 4. Candidate bridge theorems and the exact missing hypotheses

The necessary conditions $X(n)\to\infty$, infinitely many distinct prime factors, and infinitely many primes $q$ whose orders enlarge the lcm are consequences of infinitude. [PROVED] They cannot be used as a proof of infinitude unless one also constructs elements of $A(k)$ realizing them. [PROVED] The missing point is a construction step that stays inside $A(k)$ and forces growth. [PROVED]

### Bridge A: one new prime adjoin step

Let $M\in A(k)$ and let $q$ be an odd prime not dividing $M$. [PROVED] Then
\[
Mq\in A(k)\iff k^q\equiv k\pmod M\ \text{and}\ 2^M\equiv k\pmod q.
\]
[PROVED] For the first congruence, $2^{Mq}=(2^M)^q\equiv k^q\pmod M$; for the second, $2^{Mq}=(2^M)^q\equiv2^M\pmod q$ by Fermat. [PROVED] Moreover $k^q\equiv k\pmod M$ is equivalent to $X(M)\mid q-1$: on the odd part this is $\operatorname{ord}_{\operatorname{oddPart}M}(k)\mid q-1$, and on the $2$-part both sides are $0$ modulo $2^{v_2(M)}$ when $v_2(M)\ge1$. [PROVED]

If the step succeeds, then
\[
X(Mq)=\operatorname{lcm}(X(M),\operatorname{ord}_q(k)),
\]
so $X$ strictly grows iff $\operatorname{ord}_q(k)\nmid X(M)$. [PROVED]

**Missing hypothesis MH-Adj$(k)$.** There exist a seed $M_0\in A(k)$ and a sequence $M_{j+1}=M_jq_j$ with $q_j$ odd prime, $q_j\nmid M_jk$, such that for every $j$,
\[
q_j\mid 2^{M_j}-k,\qquad X(M_j)\mid q_j-1,\qquad
\operatorname{ord}_{q_j}(k)\nmid X(M_j).
\]
[OPEN] Under MH-Adj$(k)$, iteration gives infinitely many distinct elements of $A(k)$ with strictly increasing $X$, hence $A(k)$ is infinite. [PROVED]

At fixed $M_j$ in $K_{\rm remaining}$, the condition $q_j\mid2^{M_j}-k$ allows only finitely many primes, since $2^{M_j}-k\ne0$. [PROVED] Thus MH-Adj is a sequence-dependent factorization hypothesis, not a Chebotarev statement at one fixed step alone. [PROVED]

Audit note: the displayed `adjoin_odd_prime_pow_boost_iff`, read literally without extra hypotheses, is false: $M=1$, $a=0$, $e=1$, $p=7$, $k=3$ would predict $7\in A(3)$, but $7\nmid2^7-3=125$. [REFUTED] The intended formal statement must carry additional hypotheses not reproduced in the summary. [OPEN: exact omitted hypotheses.]

### Bridge B: exact power transfer, only for perfect powers

Let $k=c^m$ with $m>1$. [PROVED] By `exact_power_transfer_mem_A_iff`, the map $t\mapsto mt$ sends the set
\[
\{t\in A(c): (2\mid m\to \operatorname{Even}c)\ \wedge\
\forall p\mid m,\ p\nmid c\ \wedge\ \operatorname{ord}_p(2^tc^{-1})\mid m\}
\]
into $A(k)$. [PROVED] Hence if that set is infinite, then $A(k)$ is infinite. [PROVED]

**Missing hypothesis MH-PT$(k,c,m)$.** The above transfer set is infinite. [OPEN]

This route is blocked for many prime-power parameters. [PROVED] If $m$ is even and $c$ is odd, the parity clause fails for every $t$. [PROVED] If some odd prime $p\mid m$ also divides $c$, the clause $p\nmid c$ fails for every $t$. [PROVED] For $k=\pm\ell^a$ with $\ell$ odd, a nontrivial unblocked representation exists iff $a$ has an odd prime divisor $r\ne\ell$: take $m=r$ and $c=\pm\ell^{a/r}$ with sign forcing $m$ odd in the negative case. [PROVED] Thus $k=27=3^3$ and $k=81=3^4$ have no unblocked nontrivial power-transfer representation. [PROVED]

Two concrete illustrations show the exact residue form of MH-PT. [PROVED] For $k=125=5^3$, every $t\in A(5)$ is odd, and $\operatorname{ord}_3(2^t5^{-1})\mid3$ holds exactly when $t$ is odd; hence $A(5)$ infinite would imply $A(125)$ infinite by this bridge. [PROVED] For $k=243=3^5$, MH-PT is equivalent to infinitely many $t\in A(3)$ with $t\equiv3\pmod4$. [PROVED] Whether $A(5)$ or that subclass of $A(3)$ is infinite is OPEN in the supplied context. [OPEN]

For a general gap parameter $k=2\pm\ell^a$, which is usually not a perfect power, MH-PT is inapplicable except for sporadic perfect-power coincidences, and even then the parity/$p\nmid c$ blockers above apply. [PROVED]

### Bridge C: ExpFamAP

Assume ExpFamAP$(k)$ exactly as defined in the shared context. [OPEN as an existence assertion for remaining $k$.] For each $j$ choose odd $Q>2^j$ with $Q\mid2^{s_0+Dt}-k$ and $Q\equiv s_0+Dt\pmod{\operatorname{ord}_{p^e}(2)}$ for every odd $p^e\mid Q$. [PROVED] Then $2^Q\equiv2^{s_0+Dt}\equiv k\pmod{p^e}$ for each exact prime power $p^e\parallel Q$, so $Q\in A(k)$ by CRT. [PROVED] Since such $Q$ are unbounded, $A(k)$ is infinite. [PROVED] Moreover $Q\mid k^{X(Q)}-1$ forces $X(Q)\to\infty$ along these examples. [PROVED, conditional on the order identity.]

## 5. Synthesis

| Statement | Status |
|---|---|
| $X(n)=\operatorname{ord}_{\operatorname{oddPart}n}(k)$ for $n\in A(k)$ | [PROVED] |
| $\{n\in A(k):X(n)\le B\}$ finite for all $B$ | [PROVED] |
| $W_k^*$ is an independent infinite alternative in the dichotomy | [REFUTED, conditional on the order identity] |
| Prime-power reduction $X(n)=L_\ell(m)/\gcd(L_\ell(m),a)$ for $k=\ell^a$ | [PROVED] |
| Single-prime exponent bound $e\le v_q(k^{\operatorname{ord}_q(k)}-1)$, for odd $q\nmid k$ | [PROVED] |
| Attainment of that bound for every $q$ | [REFUTED] |
| $A(k)$ infinite for all $k\in K_{\rm remaining}$ | [OPEN] |
| MH-Adj, MH-PT, or ExpFamAP existence in the needed generality | [OPEN] |

The lifting dichotomy is therefore collapsed to one necessary growth condition, $X(n)\to\infty$ inside $A(k)$. [PROVED] Exponent boosting at fixed primes cannot supply that growth. [PROVED] Prime-power parameters merely reparameterize $X(n)$ through orders of $\ell$, losing at most $\gcd(L_\ell,a)$ and a possible factor $2$ in the negative case. [PROVED] Gap parameters receive no comparable reduction and, for $\ell\ne3$, fall in the density theorem’s exceptional family. [PROVED] The exact missing mathematical input is a constructive supply of new elements of $A(k)$ with growing $X$, formalized above as MH-Adj, MH-PT in the perfect-power subcase, or ExpFamAP. [OPEN]
