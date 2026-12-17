## Executive verdict

| Formulation | Exact status | Verdict |
|---|---|---|
| Fixed-modulus dynamics $x\mapsto 2^x\bmod M$ | Locally **equivalent** to a discrete-log congruence modulo $\operatorname{ord}_M(2)$; globally only necessary, not sufficient for $n\in A(k)$. | [PROVED] |
| Lifted orbit $M_t\mid M_{t+1}$, $2^{M_t}\equiv k\pmod{M_t}$ | A chain is **sufficient** for infinitude; necessity for $A(k)$ is unknown. Compatibility alone is insufficient. | [PROVED] for sufficiency; [OPEN] for necessity |
| Prime-divisor iteration using $p\mid 2^n-k$ | Reduces one adjunction step exactly to a period-alignment congruence; always succeeding is false. | [PROVED] reduction; [REFUTED] always-progress claim |
| Norms in $\mathbf Q(k^{1/d})$ | $n\mid 2^n-k$ iff $n\mid N(2^{n/d}-k^{1/d})$ when $d\mid n$: a tautological equivalence, not a discrete-log removal. | [PROVED] |
| Prime ideals / power residues | For a prime $p\mid n$, conditions become Frobenius/power-residue conditions in residue fields; fixed-degree versions capture only bounded congruence data. | [PROVED] for the equivalence; [OPEN] for an infinite construction |
| Cyclotomic primitive prime divisors | Give strong obstructions and finite-support finiteness; construction works in the already-solved power-of-two cases, not yet for $K_{\rm remaining}$. | [PROVED] obstruction; [OPEN] general construction |
| Divisibility graph | Encoding is exact; an infinite path is sufficient but not necessary for arbitrary sets, and necessity for $A(k)$ is unknown. | [PROVED] encoding/sufficiency; [REFUTED] general necessity; [OPEN] for $A(k)$ |
| Density/Chebotarev heuristics | Predict sparsity and congruence filters, but do not prove the required unbounded-order discrete-log conditions. | [CONJECTURED] heuristic; [OPEN] proof |

Overall, none of the three reformulations presently replaces the discrete-log bottleneck. They localize it modulo $\operatorname{ord}_p(2)$, encode it in residue fields, or repackage the adjunction conditions as graph edges. [OPEN]

---

## 1. Dynamical systems: $x\mapsto 2^x\bmod M$ and lifted orbits

### 1.1 Fixed modulus: periodic points and collisions are exactly discrete logs

Let $M$ be odd, work in $(\mathbf Z/M\mathbf Z)^\times$, and put $d=\operatorname{ord}_M(2)$. For $a,b\in\mathbf N$,
\[
2^a\equiv 2^b\pmod M \iff a\equiv b\pmod d .
\]
[PROVED]

Consequently, the collision set $\{n:2^n\equiv k\pmod M\}$ is either empty, if $k\bmod M\notin\langle 2\rangle$, or a single residue class modulo $d$, if $k\bmod M\in\langle 2\rangle$. [PROVED]

Thus fixed-modulus periodic/collision dynamics is an **exact local equivalence** to the discrete-log problem modulo $M$, not a replacement for it. [PROVED]

The diagonal condition defining $A(k)$ is stricter: the modulus and exponent are the same integer $n$, namely $2^n\equiv k\pmod n$. [PROVED by definition]

A fixed point of $x\mapsto 2^x\bmod M$ says $2^x\equiv x\pmod M$ for a representative $x$, which is an off-diagonal relation between modulus $M$, exponent $x$, and target $x$; it is not the condition $2^n\equiv k\pmod n$ unless one also imposes the diagonal specialization. [PROVED]

**Counterexample to fixed-modulus sufficiency.** Take $k=3$, $M=5$. Then $2^n\equiv3\pmod5$ iff $n\equiv3\pmod4$, so $n=3,7,15,\dots$ are periodic collisions modulo $5$. [PROVED] But $3\nmid 2^3-3=5$ and $7\nmid 2^7-3=125$, so these collisions do not give elements of $A(3)$. [PROVED]

For even moduli the $2$-part is separate: if $2^a\mid n\in A(k)$ with $a\ge1$, then $2^a\mid k$, by the verified baseline theorem `two_pow_dvd_k_of_mem_A`. [PROVED]

### 1.2 Lifted orbits: compatibility is period alignment, but not closure

Consider a lifted orbit $M_t\mid M_{t+1}$ with every $M_t\in A(k)$. Reducing the defining congruence at level $t+1$ modulo $M_t$ gives
\[
2^{M_{t+1}}\equiv 2^{M_t}\equiv k\pmod{M_t},
\]
hence $M_{t+1}\equiv M_t\pmod{\operatorname{ord}_{M_t}(2)}$ on the odd part. [PROVED]

For coprime adjunction $M'=MQ$, the verified baseline `adjoin_coprime_iff` says
\[
MQ\in A(k)\iff k^Q\equiv k\pmod M\ \text{and}\ Q\mid 2^{MQ}-k,
\]
and `pow_modEq_self_mem_A_iff_orderOf` identifies the first condition with $\operatorname{ord}_{\rm odd}(k)\mid Q-1$. [PROVED, baseline]

So in dynamical language, “orbit compatibility” is exactly period alignment $\operatorname{ord}_{{\rm oddPart}\,M}(k)\mid Q-1$, while the genuinely new content at the next level is the fiber condition $Q\mid2^{MQ}-k$. [PROVED]

**Counterexample to compatibility-alone.** Let $k=-19$ and $n=7\in A(-19)$ (since $2^7+19=147=7\cdot21$). [PROVED] $\operatorname{ord}_7(-19)=3$, and $13\equiv1\pmod3$, so $13$ passes period alignment for $n=7$. [PROVED] But $91=7\cdot13\notin A(-19)$, because modulo $13$ one needs $2^{91}\equiv-19\equiv7$, whereas $2^{91}\equiv2^7\equiv11\pmod{13}$. [PROVED]

Hence compatibility of lifted orbits is necessary but not sufficient. [PROVED]

An infinite lifted chain $M_0\mid M_1\mid\cdots$ inside $A(k)$ is sufficient for $(A(k)).\mathrm{Infinite}$. [PROVED]

For arbitrary subsets of $\mathbf N$, infinitude does not imply an infinite divisibility chain: the set of primes is infinite and has no divisibility edges between distinct elements. [PROVED]

Whether every infinite $A(k)$ contains an infinite divisibility chain is unknown. [OPEN]

### 1.3 Prime-divisor dynamics: FLT removes half the adjunction problem

The most useful dynamical reduction is the following. Let $n\in A(k)$, let $p$ be an odd prime not dividing $n$, and assume $p\mid 2^n-k$. Then
\[
2^{np}=(2^p)^n\equiv2^n\equiv k\pmod p
\]
by Fermat’s little theorem, so the second adjunction condition $p\mid2^{np}-k$ is automatic; the remaining condition is exactly
\[
np\in A(k)\iff \operatorname{ord}_{{\rm oddPart}\,n}(k)\mid p-1 .
\]
[PROVED, from baseline `adjoin_coprime_iff`]

This is a genuine simplification: choosing prime divisors of the explicit integer $2^n-k$ removes the $p$-fiber discrete-log condition for that step, leaving a congruence alignment condition on $p$. [PROVED]

But the naive claim “some prime divisor of $2^n-k$ always continues the orbit” is false. [REFUTED]

**Counterexample: alignment failure.** For $k=-19$, $n=7$, one has $2^7+19=147=3\cdot7^2$. The coprime prime divisor is $p=3$, but $\operatorname{ord}_7(-19)=3\nmid2=p-1$, and indeed $21\notin A(-19)$ since $2^{21}\equiv1\not\equiv2\equiv-19\pmod7$. [PROVED]

**Counterexample: no coprime prime divisor.** For $k=17$, $n=3\in A(17)$, but $2^3-17=-9$ has only the prime divisor $3$, which already divides $n$; coprime prime adjunction stalls, although the prime-power boost $9\in A(17)$ holds since $2^9-17=495=9\cdot55$. [PROVED]

The two-prime version is also exact. If $n\in A(k)$ and $p,q$ are distinct odd primes not dividing $n$ with $p,q\mid2^n-k$, then
\[
npq\in A(k)\iff 
\operatorname{ord}_{{\rm oddPart}\,n}(k)\mid pq-1,\quad
\operatorname{ord}_p(k)\mid q-1,\quad
\operatorname{ord}_q(k)\mid p-1 .
\]
[PROVED, from baseline `adjoin_two_primes_iff` plus $2^n\equiv k$ modulo $p,q$]

Here the cross conditions come from $2^{nq}\equiv k^q\pmod p$ and $2^{np}\equiv k^p\pmod q$. [PROVED]

This pair criterion is finite and checkable for each fixed $n$: one only inspects prime divisors of the fixed integer $2^n-k$. [PROVED]

Whether pair steps from divisors of $2^n-k$ can be iterated infinitely often for every $k\in K_{\rm remaining}$ is unknown. [OPEN]

A strengthened statement—that such divisor-pair steps suffice infinitely often for all remaining $k$—is a conjecture, not a theorem at present. [CONJECTURED]

### 1.4 Fixed support, bounded order, and Mersenne/Fermat obstructions

If $\operatorname{ord}_p(2)=d$ is fixed, then $p\mid2^d-1$, so only finitely many such primes exist. [PROVED]

Thus a dynamical construction based on bounded-order primes cannot produce infinitely many new prime factors. [PROVED]

More generally, the baseline results `finite_mem_A_of_primeFactors_subset`, `finite_fixed_cofactor_prime_of_not_two_pow`, and `A_le_one_infinite_iff` imply that, outside the solved families, an infinite construction cannot remain inside a fixed finite prime support or inside $\omega_O\le1$. [PROVED, baseline]

The baseline Mersenne/Fermat obstruction `mersenne_fermat_multiple_not_mem_A` says, roughly, that large numbers $2^u\pm1$ cannot divide elements of $A(k)$ when $|k|+1<2^{u-1}$. [PROVED, baseline]

Therefore lifted orbits modulo growing Mersenne/Fermat moduli are obstructed as a general construction for remaining $k$. [PROVED, baseline consequence]

### 1.5 Profinite/tower formulation

If $M_t\mid M_{t+1}$, then $\operatorname{ord}_{M_t}(2)\mid\operatorname{ord}_{M_{t+1}}(2)$ on odd parts. [PROVED]

Hence exponent residues $M_t\bmod \operatorname{ord}_{M_t}(2)$ form a coherent inverse-limit system along any lifted $A(k)$-chain. [PROVED]

However, extracting actual integers $M_t$ that are simultaneously moduli and exponents from a profinite exponent is precisely the diagonal problem; profinite coherence alone does not construct the chain. [OPEN]

---

## 2. Resultants, cyclotomic factorization, and algebraic number theory

### 2.1 Norm formulation: exact but tautological

Assume $k\ne0$, $d\mid n$, $s=n/d$, and let $\theta$ satisfy $\theta^d=k$ in a degree-$d$ étale algebra (for example when $x^d-k$ is irreducible over $\mathbf Q$, or formally via resultants). Then
\[
N_{\mathbf Q(\theta)/\mathbf Q}(2^s-\theta)
=\prod_{j}(2^s-\zeta_d^j\theta)
=(2^s)^d-\theta^d
=2^n-k .
\]
[PROVED, under the stated degree/irreducibility caveat]

Equivalently, $\operatorname{Res}_x(x^d-k,x-2^s)=\pm(2^{sd}-k)$ up to sign convention. [PROVED]

Hence $n\mid2^n-k$ iff $n\mid N(2^s-\theta)$, so the norm formulation is an exact equivalence but introduces no new divisibility content by itself. [PROVED]

For fixed $s$ and $d$, the integer $2^{sd}-k$ has only finitely many prime divisors; therefore any prime-ideal/norm construction with fixed $s,d$ yields only finitely many rational primes. [PROVED]

So an algebraic construction must let $s$, $d$, or both grow with $n$. [PROVED]

### 2.2 Prime-ideal formulation: exact equivalence, but residue-field discrete logs

Let $K=\mathbf Q(\theta)$, $\alpha=2^s-\theta\ne0$, and let $\mathfrak p$ be a prime ideal of $\mathcal O_K$ above a rational prime $p$. Standard algebraic number theory gives: $p\mid N_{K/\mathbf Q}(\alpha)$ iff $\alpha\in\mathfrak p$ for some $\mathfrak p\mid p$. [PROVED, standard ANT]

In the residue field $\mathcal O_K/\mathfrak p$, the condition $\alpha\in\mathfrak p$ means $\bar\theta=2^s$. [PROVED]

Since $2^s$ lies in the prime field $\mathbf F_p$, this forces the chosen prime ideal to have residue degree $1$ and forces $x^d-k$ to have the root $2^s$ modulo $p$. [PROVED]

Thus the ANT formulation replaces an integer discrete log by a finite-field discrete log/root condition in $\mathbf F_{p^f}$, and in the degree-$1$ case it is again the condition $p\mid2^{sd}-k$. [PROVED]

**Concrete obstruction.** For $k=3$, $d=2$, $s=2$, the norm is $2^4-3=13$. [PROVED] But $13$ cannot divide any $n\in A(3)$: if $13\mid n\in A(3)$, then $2^n\equiv3\pmod{13}$ forces $n\equiv4\pmod{12}$, hence $n$ even, contradicting the baseline fact that $n\in A(k)$ with $k$ odd must be odd. [PROVED]

So a norm prime divisor can be completely incompatible with the diagonal exponent condition. [PROVED]

### 2.3 A useful necessary power-residue condition

Let $p$ be an odd prime dividing $n\in A(k)$, and let $g=\gcd(n,p-1)$. Then $k\equiv2^n\pmod p$ lies in the unique subgroup of $\mathbf F_p^\times$ of order $(p-1)/g$, equivalently $k$ is a $g$-th power modulo $p$, and $\operatorname{ord}_p(k)\mid(p-1)/g$. [PROVED, cyclicity of $\mathbf F_p^\times$]

For fixed $g$, this is a Kummer/Chebotarev condition in a fixed extension such as $\mathbf Q(\zeta_g,k^{1/g})$: prescribed $g$-th-power residue data are Frobenius conditions in finitely ramified Kummer-cyclotomic fields. [PROVED, standard Kummer/Chebotarev]

But in general $g=\gcd(n,p-1)$ grows with $p$ and $n$, so no single fixed field controls all prime divisors. [PROVED]

This is the ANT version of the same bottleneck: bounded-degree formulations see only bounded parts of $\operatorname{ord}_p(2)$ and $\operatorname{ord}_p(k)$. [PROVED]

### 2.4 Cyclotomic resultants: computations and a twisted-factor obstruction

A clean resultant computation is
\[
\operatorname{Res}_x(\Phi_e(x),x^d-k)
=\prod_{\substack{\zeta\ {\rm primitive}\ e{\rm -th\ root}}}(\zeta^d-k)
=\pm\,\Phi_{e'}(k)^{\varphi(e)/\varphi(e')},
\qquad e'=\frac{e}{\gcd(e,d)},
\]
for $k\ne0$, up to the sign convention for resultants. [PROVED]

Thus prime divisors of this resultant are governed by cyclotomic values at $k$, i.e. by $\operatorname{ord}_p(k)$-type data, not directly by $\log_2 k\bmod{\operatorname{ord}_p(2)}$. [PROVED]

The standard primitive-divisor fact is: if $p\nmid d$ and $p\mid\Phi_d(2)$, then $\operatorname{ord}_p(2)=d$; conversely, if $\operatorname{ord}_p(2)=d$ and $p\nmid d$, then $p\mid\Phi_d(2)$. [PROVED, standard cyclotomic]

At the same time, the baseline bounded-index and exponential-factor obstructions show that bounded $\operatorname{ord}_p(2)/\gcd(\operatorname{ord}_p(2),Q-1)$ outside a fixed support forces finiteness in the stated situations. [PROVED, baseline]

Hence cyclotomic factorization is presently an obstruction engine for $K_{\rm remaining}$, except in solved cases such as $k=\pm2^i$ and $k=0,-1$ where the discrete log is explicitly known. [PROVED, baseline]

There is also a specific twisted obstruction. Let $A=2^n$ and let $p$ be a primitive prime divisor of the homogeneous cyclotomic value $\Phi_D(A,k)$ in the sense that $A/k$ has order $D$ modulo $p$, with $D\mid p-1$. [PROVED, standard primitive-divisor criterion under $p\nmid Dk$]

Then $2^n\equiv\zeta k\pmod p$ for a primitive $D$-th root $\zeta\ne1$, and for the candidate adjunction $np$ one gets $2^{np}\equiv\zeta k\not\equiv k\pmod p$ when $p\equiv1\pmod D$. [PROVED, computation using $\zeta^p=\zeta$ and $k^p\equiv k\pmod p$]

So primitive divisors of $\Phi_D(2^n,k)$ have the wrong twist for direct single-prime adjunction: they supply alignment $D\mid p-1$ but fail the fiber condition by the factor $\zeta$. [PROVED]

### 2.5 Prime powers: ANT does not bypass LTE obstructions

For odd prime powers, the baseline theorem `odd_prime_pow_dvd_two_pow_mul_sub_iff` gives an exact criterion of the form
\[
p^e\mid2^{Mp^e}-k
\iff
p\mid2^M-k\ \text{and}\ p^e\mid k^{p-1}-1
\]
in the stated setting. [PROVED, baseline]

In ANT language, $v_p(N\alpha)$ is a sum of local valuations over prime ideals above $p$, weighted by residue degrees and ramification; this must recover the same LTE obstruction rather than avoid it. [PROVED, standard valuation formula plus baseline equivalence]

Therefore any algebraic formulation claiming to construct prime powers must still prove the $p^e\mid k^{p-1}-1$ lifting condition. [PROVED]

---

## 3. Divisibility graphs, density, and empirical counterexamples

### 3.1 Exact graph encoding

Define a directed graph on $A(k)$ with an edge $a\to b$ when $a\mid b$ and $a<b$. [PROVED, definition]

For coprime quotients, edges are characterized exactly by baseline `adjoin_coprime_iff`; for prime-power quotients, edges are characterized by the baseline boost theorems `adjoin_odd_prime_pow_boost_iff` and `adjoin_two_pow_boost_iff`. [PROVED, baseline]

Thus the graph is an exact encoding of adjunction, not an independent criterion. [PROVED]

An infinite directed path gives infinitely many elements of $A(k)$. [PROVED]

The converse is false for arbitrary sets, as shown by the infinite antichain of primes. [PROVED]

For $A(k)$ specifically, “infinite implies infinite path” is unknown. [OPEN]

Prime vertices alone cannot suffice for remaining $k\ne2$: by baseline `prime_mem_A_iff`, a prime $p$ lies in $A(k)$ iff $p\mid2-k$, so for fixed $k\ne2$ there are only finitely many prime solutions. [PROVED, baseline]

Also, for $k\notin\{0,-1\}\cup\{2^i:i\ge1\}$, every infinite subset of $A(k)$ has elements with two distinct odd prime factors in arbitrarily prescribed finite-exclusion ranges, by baseline `two_primes_gt_of_infinite_subset_A`. [PROVED, baseline]

### 3.2 Computational data and what they refute

The reported Phase 5 Cycle 1 computation found zero divisibility pairs $(a,b)$ with $1<a<b$, $a\mid b$, $a,b\le200000$ for $21$ values in $K_{\rm remaining}\cap[-40,40]$: $-39,-35,-29,-27,-21,-17,-15,-11,-3,3,5,6,9,11,13,21,25,27,31,33,39$. [PROVED, computational in stated range]

This refutes the bounded claim that a divisibility chain/edge up to $200000$ exists for every remaining $k$ in that interval. [REFUTED]

It does **not** refute existence of chains starting beyond the search bound. [OPEN]

Longest chains up to $10^6$ were reported for some $k$, e.g. $k=-24:[2,4,8,40,200,1400]$, $k=10:[2,6,18,262134]$, $k=14:[2,10,1010,61610]$, $k=17:[3,9,99,53559]$, $k=18:[2,14,98,686]$, $k=-19:[7,49,343]$. [PROVED, computational in stated range]

For $k=3$, there was no solution in $[2,10^6]$ in the reported scan, but the verified baseline theorem gives the solution $4700063497=19\cdot47\cdot5263229\in A(3)$. [PROVED, baseline plus computation]

Hence “empty graph up to $10^6$ implies empty $A(k)$” is false. [REFUTED]

For the multiplicity-gap family $k\equiv1,3\pmod6$ with $|2-k|$ a prime power, the reported scan up to $10^6$ found $51$ cases, of which $37$ had at least two solutions and $14$ had only one solution $\le10^6$. [PROVED, computational in stated range]

Therefore “at least two small solutions $\le10^6$ are always available in the gap family” is false. [REFUTED]

Whether those $14$ cases have a second solution beyond $10^6$ is not decided by the scan. [OPEN]

### 3.3 Density heuristics

A naive random model assigns probability $\asymp1/n$ to the condition $2^n\equiv k\pmod n$ for admissible $n$, suggesting $|A(k)\cap[2,X]|\asymp c_k\log X$ for some $k$-dependent constant after local obstructions are removed. [CONJECTURED]

If such a lower bound $\gg \log X$ were proved, infinitude would follow. [PROVED, implication]

But the heuristic is not a proof: the distribution of $2^n\bmod n$, the constraints on prime divisors of $n$, and the $k=3$ huge minimal solution show that the effective constant and local-correlation effects are not yet controlled. [OPEN]

The failure of small divisibility chains is consistent with sparse, mostly isolated vertices rather than dense graph connectivity at computational scales. [CONJECTURED]

---

## 4. Proposed Lean 4 theorem programme

Priority P0 means consequences of baseline plus elementary group theory; P1 means plausible Mathlib1000-scale formalization; P2 means heavy new infrastructure or conjectural input. [PROVED] below refers to mathematical status, not existing Lean status.

### Dynamics / lifted orbits

1. **`two_pow_eq_iff_modEq_orderOf_units`** — for odd $M$,
   \[
   (2:(\mathbf Z/M\mathbf Z)^\times)^a=(2:(\mathbf Z/M\mathbf Z)^\times)^b
   \iff a\equiv b \pmod{\operatorname{ord}_M(2)} .
   \]
   Priority P0/P1; Mathlib group-power lemmas should apply. [PROVED math; Lean OPEN]

2. **`mem_solutionSet_mod_iff_mem_zpowers`** — for odd $M$,
   \[
   (\exists n,\ 2^n\equiv k\pmod M)\iff (k:\mathbf Z/M\mathbf Z)\in\langle2\rangle .
   \]
   Priority P0. [PROVED math; Lean OPEN]

3. **`liftedOrbit_compat_oddPart`** — if $M\mid M'$, $M'\in A(k)$, then $M'\equiv M\pmod{\operatorname{ord}_{{\rm oddPart}\,M}(2)}$ after passing to odd parts. Priority P0 from baseline. [PROVED math; Lean OPEN]

4. **`prime_divisor_adjoin_iff`** — if $n\in A(k)$, $p$ is an odd prime with $p\nmid n$ and $p\mid2^n-k$, then
   \[
   np\in A(k)\iff \operatorname{ord}_{{\rm oddPart}\,n}(k)\mid p-1 .
   \]
   Priority P0: combine `adjoin_coprime_iff`, `pow_modEq_self_mem_A_iff_orderOf`, and FLT modulo $p$. [PROVED math; Lean OPEN]

5. **`pair_divisor_adjoin_iff`** — if $p,q$ are distinct odd primes not dividing $n$ and $p,q\mid2^n-k$, then $npq\in A(k)$ iff the three congruences in §1.3 hold. Priority P0/P1 from baseline `adjoin_two_primes_iff`. [PROVED math; Lean OPEN]

6. **`no_infinite_chain_fixed_support`** — corollary of baseline `finite_mem_A_of_primeFactors_subset`: no infinite chain in $A(k)$ has all elements’ odd prime factors contained in a fixed finite set, for $k\notin\{-1,0,1\}$ in the baseline hypotheses. Priority P0. [PROVED math; Lean OPEN]

Formalizing the dynamical step function itself is less important than the above arithmetic criteria; defining $f_M(x)=2^x\bmod M$ on representatives is possible but the useful theorems are the congruence/order statements. [PROVED]

### Resultants / cyclotomic / ANT

7. **`resultant_pow_sub`** — for $a,k\in\mathbf Z$,
   \[
   \operatorname{Res}_x(x^d-k,\ x-a)=\pm(a^d-k)
   \]
   up to documented sign convention. Priority P1 depending on Mathlib resultant API. [PROVED math; Lean OPEN]

8. **`resultant_cyclotomic_pow_sub`** — the formula in §2.4:
   \[
   \operatorname{Res}_x(\Phi_e(x),x^d-k)
   =\pm\Phi_{e/\gcd(e,d)}(k)^{\varphi(e)/\varphi(e/\gcd(e,d))}.
   \]
   Priority P1; proof via roots in $\overline{\mathbf Q}$ and Galois grouping of primitive roots. [PROVED math; Lean OPEN]

9. **`prime_dvd_cyclotomic_two_iff_orderOf`** — for odd prime $p\nmid d$, $d>1$:
   \[
   p\mid\Phi_d(2)\iff \operatorname{ord}_p(2)=d .
   \]
   Priority P1; first search Mathlib for existing cyclotomic prime-divisor/order lemmas. [PROVED math; Lean OPEN]

10. **`pow_gcd_sub_one_of_prime_dvd_mem`** — if odd prime $p\mid n\in A(k)$ and $g=\gcd(n,p-1)$, then $k$ is a $g$-th power modulo $p$ and $\operatorname{ord}_p(k)\mid(p-1)/g$. Priority P1 via cyclicity of $(\mathbf Z/p\mathbf Z)^\times$. [PROVED math; Lean OPEN]

11. **`norm_primeIdeal_iff_mem`** — ANT statement: for $\alpha=2^s-\theta\ne0$ in $\mathcal O_K$, $p\mid N\alpha$ iff some prime ideal above $p$ contains $\alpha$. Priority P2; likely heavy in current Mathlib number-field API. [PROVED math; Lean OPEN]

12. **`twisted_cyclotomic_not_adjoin`** — formalize the $\Phi_D(2^n,k)$ twist computation: if $2^n\equiv\zeta k\pmod p$ with $\zeta$ of order $D>1$ and $p\equiv1\pmod D$, then $p\nmid2^{np}-k$. Priority P1 elementary finite-field computation. [PROVED math; Lean OPEN]

### Graphs and density

13. **`infinite_chain_imp_infinite_solutionSet`** — if $f:\mathbf N\to\mathbf N$ is strictly increasing, divisibility-compatible, and lands in `solutionSet k`, then `(solutionSet k).Infinite`. Priority P0. [PROVED math; Lean OPEN]

14. **`finite_prime_mem_solutionSet_of_ne_two`** — for $k\ne2$, $\{p\ {\rm prime}:p\in A(k)\}$ is finite because it is contained in the divisors of the nonzero integer $2-k$. Priority P0 from baseline `prime_mem_A_iff`. [PROVED math; Lean OPEN]

15. **Conjecture definitions, not theorems:** define propositions such as “there are infinitely many divisor-pair adjunction steps starting from some seed” or “$|A(k)\cap[2,X]|\sim c_k\log X$”. These should be formalized as `def ... : Prop` conjectures, not as proved theorems. [CONJECTURED]

Chebotarev-density and KummerTheoretic existence statements should be treated as P2 analytic/ANT infrastructure; Mathlib formalization is presently a substantial project. [OPEN]

---

## Bottom line

Dynamical iteration becomes genuinely useful only when the next prime is chosen as a divisor of $2^n-k$: Fermat’s little theorem then removes the next fiber condition and leaves period alignment. [PROVED]

Resultant/ANT methods exactly encode the same conditions in finite fields, but fixed-degree or fixed-modulus versions capture only bounded congruence data and are obstructed by unbounded order, prime-power LTE conditions, and twisted cyclotomic factors. [PROVED]

Divisibility graphs are the correct bookkeeping device for adjunction steps, but the computational record refutes small-chain/small-multiplicity universality while leaving the existence of huge isolated vertices and possible long chains open. [PROVED for stated ranges; OPEN in general]
