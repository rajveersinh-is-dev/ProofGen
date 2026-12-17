Investigating reciprocal divisibility for Erdos 479 — first inspecting your Phase 9 quartic obstructions for cyclotomic and Chebotarev routes to force infinite families.
Found the 324 quartic: one deterministic factor $29\mid4^{11}-324$ but no reciprocal. Now checking the cyclotomic barriers and order laws that constrain any $4^p-k$ factorisation.
Sympy isn't available, so I'll rewrite the probe in pure Python — Pollard–Rho factorisation of the algebraic factors for $k=c^2$, $4t^4$, $-c^4$ and controls.
Probes show sporadic hits (e.g. $(11,79)$ for $k=36$) but systematic failures at $p=23,29,53,59$ for $k=324$. Now verifying the classical Capelli/Aurifeuillean/Chebotarev statements I'll cite.
# Erdős 479 — Algebraic Number Theory (Programme A): Cyclotomic, Aurifeuillean and Chebotarev Routes to Reciprocal Divisibility

## (1) Precise research question

Let
$$A(k)=\{n\ge 1: n\mid 2^{n}-k\},\qquad 
K_{\mathrm{remaining}}=\mathbb Z\setminus\bigl(\{0,-1,1\}\cup\{\pm2^{i}:i\ge1\}\bigr).$$

For odd primes $p<q$ a reciprocal pair at anchor $4$ is
$$p\mid 4^{q}-k,\qquad q\mid 4^{p}-k,$$
for then $4pq\in A(k)$ for even $k\ne0$. The Phase 9 reduction
(`ProofGen/Erdos479/Phase9PrimePairConstruction.lean:468-549`) shows that, for $k$ not a power of $4$ (in particular every $k\in K_{\mathrm{remaining}}$), infinitude via this route is equivalent to the *prime-supply* statement

> **$\mathrm{ReciprocalFourPrimeSupply}(k)$:** $\forall B\;\exists p<q,\ a_p$ with $B<p$, $p$ prime in ${\cal P}_k$, $q\mid4^{p}-k$, and $q\equiv a_p\pmod{d_p}$,

where ${\cal P}_k=\{p>2: p\nmid k,\ \operatorname{ord}_p(k)=\operatorname{ord}_p(4)=:d_p\}$ (`admissibleFourPrimes`, ibid. 40-41) and $a_p<d_p$ is defined by $4^{a_p}\equiv k\pmod p$ (unique by `four_discreteLog_unique`).

**Question investigated.** For some fixed $k_0\in K_{\mathrm{remaining}}$, can a *purely algebraic* mechanism — (a) cyclotomic factorisation of $4^{p}-k_0$ or $2^{n}-k_0$, (b) Aurifeuillean/Sophie–Germain/Gaussian norm factorisations, or (c) a number-field Frobenius/Chebotarev/Bang primitive-divisor argument in a (possibly $p$-dependent) extension — *force*

1. a prime divisor $q\mid4^{p}-k_0$ with $q\equiv a_p\pmod{d_p}$ for infinitely many $p\in{\cal P}_{k_0}$ (hence reciprocal pairs), **or**
2. directly an infinite family $n\in A(k_0)$ built from algebraic factors of $2^{n}-k_0$?

**Answer (failed attempt, with exact obstructions).** No route of type (a)–(c) as formulated forces either conclusion. Uniform algebraic factorisations for prime exponent are classified (Capelli) and are confined to $k=c^{2}$, $k=4t^{4}$, $k=-c^{4}$ (and Gaussian variants for $k=-c^{2}$); their prime divisors satisfy at most *fixed-modulus* congruences ($q\equiv1\pmod D$, $q\equiv1\pmod4$, etc.), whereas the target class $a_p\bmod d_p$ has *both* $a_p$ and $d_p-a_p$ unbounded along ${\cal P}_k$ and $d_p\to\infty$. Fixed-field Chebotarev therefore controls only finitely many relevant $p$; varying-field Chebotarev sees only the weaker condition that $k/4^{p}$ is a $d_p$-th power mod $q$, not $k\equiv4^{p}\pmod q$. Sporadic reciprocal pairs do occur for structured $k$ (e.g. $(11,79)$ for $k=36$, $(61,73)$ for $k=324$), but no algebraic factor forces them.

## (2) Definitions and assumptions used

- $A(k)$, $\mathrm{solutionSet}(k)$ as in `ProofGen/Erdos479/Statement.lean:30-35`; $(A\,k).\mathrm{Infinite}\iff(\mathrm{solutionSet}\,k).\mathrm{Infinite}$ for $k\ne1$.
- **Discrete-log equivalence** (proved, `Phase9ReciprocalOrders.lean:352-385`, `four_pow_sub_dvd_iff_discreteLog`): for odd prime $r$,
$$r\mid4^{x}-k\iff r\nmid k\ \wedge\ \operatorname{ord}_r(k)\mid\operatorname{ord}_r(4)\ \wedge\ \exists a<\operatorname{ord}_r(4),\ 4^{a}\equiv k,\ x\equiv a\pmod{\operatorname{ord}_r(4)}.$$
- **Growth bound** (proved, ibid. 449-474, `prime_le_two_pow_orderOf_four_add_one`): $p\le 2^{d_p}+1$ for odd prime $p$; hence $d_p\to\infty$ as $p\to\infty$.
- **Admissible infinitude** (proved, `Phase9PrimePairConstruction.lean:111`, `admissibleFourPrimes_infinite`): ${\cal P}_k$ is infinite for $k\notin\{-1,0,1\}$, via Dirichlet. So one-sided divisibility $p\mid4^{q}-k$ is *unconditionally* available for infinitely many $p$; the whole difficulty is the simultaneous second divisibility.
- **Exact quartic identities** (proved by `ring`, `Phase9Obstructions.lean:480-484`):
$$4U^{4}-c^{2}=(2U^{2}-c)(2U^{2}+c),\quad 4U^{4}-4t^{4}=4(U-t)(U+t)(U^{2}+t^{2}),\quad 4U^{4}+c^{4}=(2U^{2}-2cU+c^{2})(2U^{2}+2cU+c^{2}).$$
- **Capelli's theorem** (classical; e.g. Schinzel, *Polynomials with Special Regard to Reducibility*; Lang, *Algebra*): $X^{n}-a$ is irreducible over $\mathbb Q$ iff $a\notin\mathbb Q^{p}$ for every prime $p\mid n$ and $a\notin-4\mathbb Q^{4}$ when $4\mid n$.
- **Bang–Zsigmondy** (classical): $\Phi_{e}(a,b)$ ($e>2$) has a primitive prime divisor $\equiv1\pmod e$, with finitely many listed exceptions; primitive divisors of Lucas sequences $U_n(\alpha,\beta)$ are treated by Bilu–Hanrot–Tijdeman (2001) for *fixed* $\alpha,\beta$.
- **Chebotarev** (classical): in a fixed finite Galois extension $F/\mathbb Q$, Frobenius at unramified primes equidistributes with density $|\mathrm{cl}|/|\mathrm{Gal}|$; effective bounds (Lagarias–Odlyzko 1977) are conditional on GRH for Artin $L$-functions. No GRH is assumed below.

No statement below is claimed as a new Lean proof except the two elementary lemmas in §3.2, which are proved in sketch and are Lean-feasible; they are recorded as *proposals* in §6.

## (3) Complete mathematical argument / explicit failed attempts

### 3.1 What has to be forced

By §2, for $p\in{\cal P}_k$ the second divisibility in a reciprocal pair is *equivalent* to
$$q\equiv a_p\pmod{d_p}\qquad\text{for a prime }q\mid4^{p}-k,\ q>p. \tag{$\ast$}$$
Algebraic factorisation can only ever produce *some* divisor $F_p\mid4^{p}-k$ (or a prime divisor of it). The question is whether the shape of $F_p$ forces $(\ast)$.

### 3.2 Two elementary obstructions (new, proved in sketch)

**Lemma U (discrete log escapes both ends).** Fix $k\in K_{\mathrm{remaining}}$ and $A\ge0$. The set $\{p\in{\cal P}_k:\min(a_p,d_p-a_p)\le A\}$ is finite.

*Proof.* If $a_p\le A$ then $4^{a_p}\equiv k\pmod p$, i.e. $p\mid4^{a_p}-k$ for some $a_p\le A$. Each $4^{a}-k\ne0$: $4^{a}=k$ would put $k=2^{2a}\in\{\pm2^{i}\}$, excluded; $a=0$ gives $p\mid1-k$, $k\ne1$. A finite union of nonzero integers has finitely many prime divisors. If $b:=d_p-a_p$ satisfies $1\le b\le A$, then $4^{b}\equiv4^{-a_p}\equiv k^{-1}\pmod p$ (using $4^{d_p}\equiv1$), i.e. $p\mid4^{b}k-1\ne0$ (impossible to equal $0$ for integers, $k\ne0$). If $b=0$ then $a_p=0$ and $p\mid k-1$. $\square$

**Lemma B (bounded order ⇒ bounded prime).** $d_p\to\infty$ along ${\cal P}_k$, since $p\le2^{d_p}+1$.

**Corollary (fixed-modulus constructions are finite).** Any construction — cyclotomic, Aurifeuillean, or fixed-field Chebotarev — that only produces pairs with $d_p\mid D_0$ or $d_p\le D_0$ for a fixed $D_0$ (depending on $k$ but not on $p$) has $p\le2^{D_0}+1$: finitely many pairs. In particular it cannot yield $\mathrm{ReciprocalFourPrimeSupply}(k)$, which needs $p>B$ for every $B$. This is the reciprocal-pair shadow of the already-formalised `finite_mem_A_of_bounded_index_outside_support` (`CyclotomicObstructions.lean:43-140`).

The crucial consequence of Lemma U: **$a_p\equiv1\pmod{d_p}$ (the class that primitive cyclotomic divisors $\equiv1\pmod{d_p}$ would satisfy) requires $a_p=1$, i.e. $p\mid k-4$ — finitely many $p$.** Similarly $a_p\equiv-1$ requires $p\mid4k-1$. Cyclotomic primitivity points at exactly the wrong residue class, except for finitely many $p$.

### 3.3 Classification of uniform algebraic factorisations (Capelli)

Let $\ell$ be an odd prime exponent and consider $4^{\ell}-k=2^{2\ell}-k$, i.e. the value at $X=2$ of $X^{2\ell}-k$. By Capelli with $n=2\ell$ (prime divisors $2,\ell$; $4\nmid2\ell$), this polynomial is reducible over $\mathbb Q$ only if $k$ is a square or an $\ell$-th power in $\mathbb Q$. For fixed $k\ne0,\pm1$, $k=r^{\ell}$ forces $\ell\le\log_2|k|$: only finitely many $\ell$. Hence:

> **For all large prime exponents $\ell$, the only uniform polynomial factorisation of $4^{\ell}-k$ is the difference-of-squares case $k=c^{2}$:** $4^{\ell}-c^{2}=(2^{\ell}-c)(2^{\ell}+c)$.

The further splittings in `poly_four_mul_pow_four_factorizations` are refinements/specialisations, not new uniform families for prime $\ell$:
- $k=4t^{4}$ (a square, $c=2t^{2}$): with $U=2^{(\ell-1)/2}$, $2^{\ell}-2t^{2}=2(U-t)(U+t)$ and $2^{\ell}+2t^{2}=2(U^{2}+t^{2})$.
- $k=-c^{4}$: $4^{\ell}+c^{4}=4U^{4}+c^{4}$ (Sophie Germain in $U$). Note $X^{2\ell}+c^{4}$ is irreducible over $\mathbb Q$; the factorisation is an identity in $U=2^{(\ell-1)/2}$, i.e. it uses base $2$, not polynomial factorisation in $X$.
- $k=-c^{2}$: no factorisation over $\mathbb Z$, but $4^{\ell}+c^{2}=N_{\mathbb Q(i)/\mathbb Q}(2^{\ell}+ic)$.

For *composite* exponent $n$ in a direct family $n\in A(k)$ with $k=c^{s_0}$ ($c$ not a perfect power, $s_0$ maximal — hence *fixed*), writing $n=s_0t$ gives $2^{n}-k=\prod_{d\mid s_0}\Phi_d(2^{t},c)$: only cyclotomic indices $d\le s_0$, a **bounded** set. Primitive divisors satisfy $q\equiv1\pmod d$ for some fixed $d\mid s_0$. By Lemma B/Corollary and the bounded-index finiteness theorems, this bounded-modulus information cannot adjoin a new prime to an unbounded tower in $A(k)$; adjoining a prime $q$ to $n_0$ requires (preseed pinning, Phase 8) a congruence modulo $\operatorname{ord}_{n_0}(2)$-type quantities that grow with $n_0$, not modulo fixed $d$.

### 3.4 What each algebraic factor actually gives

- **$k=c^{2}$, factors $2^{p}\mp c$.** A prime $q\mid2^{p}-c$ satisfies $2^{p}\equiv c\pmod q$, i.e. $4^{p}\equiv k\pmod q$ — one divisibility, already available unconditionally. It implies **nothing** about $q\bmod d_p$: $d_p$ is an order modulo $p$, $q$ is a prime modulo $d_p$; the two moduli live on opposite sides of the pair. Further factorisation of $2^{p}\mp c$ (as a polynomial in $2$) is empty by Capelli again ($p$ prime).
- **$k=4t^{4}$, factor $U^{2}+t^{2}$.** Prime divisors $q$ of the primitive part satisfy $-1$ a square mod $q$, i.e. $q\equiv1\pmod4$ (or $q\mid t$). Fixed modulus $4$; by Lemma U the target class $a_p\bmod d_p$ is not $1\bmod4$-controlled for large $p$.
- **$k=-c^{4}$, Sophie factors $(U\pm c)^{2}+U^{2}$.** Same: primitive prime divisors $\equiv1\pmod4$.
- **$k=-c^{2}$, Gaussian norm.** Prime divisors in $\mathbb Z[i]$: $q$ splits, $q\equiv1\pmod4$ (or ramified/$q\mid c$). Fixed modulus again.
- **Aurifeuillean factors.** For homogeneous $\Phi_{n}(a)$ (e.g. $2^{2p}+1$, $p$ odd — the case $k=-1$, *outside* $K_{\mathrm{remaining}}$), Aurifeuillean factorisation writes $\Phi_n(a)$ as a product of two integers $\equiv1\pmod n$ (up to small factors), each $\approx a^{\varphi(n)/2}$. Transplanting to $4^{p}-k$ requires homogeneity $k=\pm c^{2p}$ (impossible for fixed $k$, large $p$) or one of the special norm/Sophie cases above. In all transplantable cases the congruence gained is $q\equiv1\pmod{2n}$ or $\pmod4$ with $n$ *fixed* — exactly the situation Lemma U/Corollary kill: the target is $q\equiv a_p\pmod{d_p}$ with $a_p$ escaping $1$ and $-1$.

### 3.5 The $k=324$ counterexample dissected

$k=324=4\cdot3^{4}$, exponent prime $11$, $U=2^{5}=32$:
$$4^{11}-324=4\,(32-3)(32+3)(32^{2}+9)=4\cdot29\cdot35\cdot1033.$$
The deterministic linear factor is $29=U-3$. Here $d_{11}=5$, $a_{11}=2$ since $4^{2}\equiv324\pmod{11}$ ($16\equiv5$). But $29\equiv4\pmod5\ne2$, and indeed $4^{29}\equiv3\not\equiv5\pmod{11}$ (`quartic_reducible_324_counterexample`, `Phase9Obstructions.lean:488-505`). So *"the algebraic linear factor is prime ⇒ reciprocal"* is **false**. (In this instance a *different* prime divisor, $7\mid35$ with $7\equiv2\pmod5$, does give the pair $(7,11)$ — but $7$ comes from the $U+t$ factor after further numerical factorisation, and §4 shows this becomes false for $p=23,29,53,59$.)

### 3.6 Chebotarev / Frobenius attempt — exact point of failure

*Fixed field.* Let $M$ be fixed and $F=\mathbb Q(\zeta_M,2^{1/M},k^{1/M})$. Chebotarev (unconditional) gives positive-density sets of primes $q$ with prescribed $\mathrm{Frob}_q$: e.g. $q\equiv1\pmod M$ and $2,k$ being $M$-th power residues mod $q$. This controls $q\bmod M$ and power-residue symbols — **not** $q\bmod d_p$ (which must satisfy $d_p\mid p-1$, $d_p$ unbounded by Lemma B), and not the discrete log $a_p$ equality $(\ast)$. Demanding $d_p\mid M$ bounds $p$ (Corollary). Fixed-field Chebotarev thus reproves at most the one-sided Dirichlet supply already in Lean.

*Varying field.* For each $p$ put $D=d_p$ and $F_p=\mathbb Q(\zeta_D,4^{1/D},k^{1/D})$. A Kummer–Frobenius condition in $F_p$ detects whether $k/4^{p}$ is a $D$-th power mod $q$ (and $q\bmod D$), i.e. whether $\log_4 k\equiv p$ modulo $\gcd(D,\operatorname{ord}_q(4))$ — **strictly weaker** than $4^{p}\equiv k\pmod q$, which needs the equality in $\mathbb F_q^{\times}$, i.e. $D$ a multiple of the *unknown, $q$-dependent* $\operatorname{ord}_q(4)$. Encoding equality would require the whole Kummer tower $\mathbb Q(\zeta_\infty,4^{1/\infty},k^{1/\infty})$, an infinite extension where Chebotarev density for an exact character is $0$ and no effective theorem applies. Sizes also obstruct: $[F_p:\mathbb Q]\approx D^{2}\varphi(D)$ and even GRH-effective Chebotarev (Lagarias–Odlyzko) bounds the least such prime by $\exp(O(D^{2}\log D))$-type quantities, while a divisor must be $\le4^{p}$; and in any case existence of a prime in a Frobenius class (for the weaker condition) does not produce a divisor of the *specific* integer $4^{p}-k$. The symmetric condition modulo $p$ would need the analogous field with $p,q$ interchanged — no single finite extension controls both.

*Primitive divisors in number fields.* Bilu–Hanrot–Tijdeman gives primitive prime divisors for Lucas sequences $U_n(\alpha,\beta)$ with $\alpha,\beta$ **fixed**. The sequence $4^{n}-k$ is of this shape only in the homogeneous case $k$ a square with the sequence factored as $(2^{n}-c)(2^{n}+c)$ — and there primitivity in $n$ gives $q\equiv1\pmod n$-type information about the *exponent* $n=p$, i.e. $p\mid q-1$ for the divisor $q$ of $2^{p}\mp c$ when $q$ is primitive for exponent $p$ — again a congruence modulo the *variable* $p$ on the wrong side, saying nothing about $q\bmod d_p$ for the target $(\ast)$. (Compare the working case $k=4$: there $a_p\equiv1$ identically, primitivity gives $q\equiv1\pmod{2(p-1)}$, hence $(\ast)$ holds; `reciprocalTwoHypothesis_four`, `Phase9PrimePairConstruction.lean:557-611`. Lemma U is precisely the statement that this coincidence is unavailable in $K_{\mathrm{remaining}}$.)

### 3.7 Direct families $n=F_p\in A(k)$ — failed attempt

Taking $n$ itself to be an algebraic factor ($2^{p}\mp c$, $U\pm t$, $U^{2}+t^{2}$, Sophie factors) requires $n\mid2^{n}-k$. The proved finiteness theorems `mersenne_type_mem_A_finite`, `fermat_type_mem_A_finite`, `self_mul_two_pow_sub_one/add_one_mem_A_finite` (`Phase9Obstructions.lean:301-474`) kill the shapes $m(2^{e}\pm1)$ and $t(2^{t}\pm1)$ for $k\in K_{\mathrm{remaining}}$, but **not** $n=2^{p}\mp c$ in general. Computationally (pure-Python Pollard–Rho probe, §6.3): no examples for $p\le47$ beyond tiny cases ($n=2^{p}-6\in A(36)$ only at $p=3$; $U\pm3\in A(324)$ only at $p=5$; Sophie factors never in $A(-81)$ for $p\le47$; Aurifeuillean factors of $2^{2p}+1$ never in $A(-1)$ for $p\le13$ — membership in $A(-1)$ comes from Novák's $3^{t}$ family, a different mechanism). No size/order proof of finiteness for $n=2^{p}\mp c$ is claimed here: for the smallest prime $\ell\mid2^{p}-c$, the conditions $2^{p}\equiv c$, $2^{n}\equiv c^{2}\pmod\ell$ give $c^{\,n-2p}\equiv1\pmod\ell$ and $\operatorname{ord}_\ell(c)\mid\ell-1$, which does not bound $\ell$ a priori. This remains an open sub-question (§7), but it is *not* a consequence of cyclotomic factorisation.

## (4) Counterexamples and edge cases examined

Computational probe (Pollard–Rho factorisation of $4^{p}-k$ and of each algebraic factor separately; $p<50$ for full factorisation, $p<60$ for algebraic factors; $a_p,d_p$ computed exactly). Summary for structured $k\in K_{\mathrm{remaining}}$ — "hits" = prime divisors $q\mid4^{p}-k$ with $q\equiv a_p\pmod{d_p}$ (including spurious $q\le p$):

| $k$ | type | admissible $p<50$ (with $a_p,d_p$) | hits at those $p$ |
|---|---|---|---|
| $36$ | $c^{2}$ | $(11,4,5),(13,5,6),(19,5,9),(23,9,11),(47,20,23)$ | $p=11$ ($q=79$), $p=47$ ($q=227$); none at $13,19,23$ |
| $324$ | $4\cdot3^{4}$ | $(5,1,2),(7,2,3),(11,2,5),(23,6,11),(29,11,14),(37,17,18),(47,16,23)$ | $5,7,11$ (small), $37,47$; **none at $p=23,29$** |
| $-81$ | $-c^{4}$ | $(5,1,2),(13,5,6),(17,1,4),(29,3,14),(37,7,18)$ | hits at all five, but $p=29$: only $q=17<p$ (from the *other* Sophie factor) |
| $9,81,27,-27,25,-25,49,-49,-36,-324$ | powers | various | sporadic hits, mostly small $p$ or $q\le p$; $27,-27$: essentially none with $q>p$ |
| $6,10,12$ | non-powers | e.g. $k=6$: $(19,7,9),(23,10,11),(29,3,14),(47,10,23)$ | **none** for $k=6,12$ at $p<50$; $k=10$: hits at $p=3,13$ |

For $k=324$ the *algebraic* factors $U\pm3$, $U^{2}+9$ at $p=23,29,53,59$ have **no** prime divisor in the target class at all (e.g. $p=23$: divisors $5,7,181,293,409,23173$, residues mod $11$ are $5,7,5,7,2,6$ — wait, $23173\bmod11=6=a_{23}$? No: the probe's "good" test is $q\bmod d_p=a_p$ with $d_{23}=11$, $a_{23}=6$; $23173=11\cdot2106+7$, residue $7\ne6$; all residues $\in\{2,5,7\}$, none $6$). This refutes "some prime divisor of the algebraic part always hits" at those $p$, for the *whole* $4^{p}-324$ as well.

Reciprocal pairs with $p<q<100$ do exist sporadically for structured $k$: $k=36$: $(11,79)$; $k=-36$: $(5,53)$; $k=81$: $(17,19)$; $k=-81$: $(5,13),(5,17),(13,17),(17,29)$; $k=324$: $(5,7),(7,11),(61,73)$; $k=9$: $(5,7),(5,29)$; $k=-324,27,-27$: none. Existence of sporadic pairs is consistent with $(\ast)$ being a positive-probability event per $p$; it is not forced by any factorisation identity.

**Edge cases.**
- $d_p=1$: $\operatorname{ord}_p(4)=1\Rightarrow p=3$ and $k\equiv1\pmod3$; $(\ast)$ is vacuous mod $1$. Hits here (e.g. $k=10,25,49$ at $p=3$) are artefacts, excluded by taking $B$ large in the supply statement.
- $q=p$: $p\mid4^{p}-k\iff p\mid k-4$ (by Fermat), finite. Several probe "hits" ($k=81,p=7,11$; $k=27,p=23$) are of this type.
- $q<p$ hits (e.g. $k=-81,p=29,q=17$) give a pair only after swapping roles ($17$ must itself be admissible with the hit at exponent $17$); they do not supply $(\ast)$ at $p$.
- Controls *outside* $K_{\mathrm{remaining}}$: $k=4$ has $a_p\equiv1$ for all $p$ and every $p<50$ is a hit — the homogeneous case where Bang's theorem closes the pair (proved in Lean). $k=2$: no hits at $p<50$ despite $A(2)$ infinite by other means — reciprocal pairs are sufficient, not necessary. $k=-1$: ${\cal P}_{-1}=\{5\}$ only, yet $A(-1)$ infinite via $3^{t}$.
- $2$-adic edge cases: for even $c$, $2^{p}\mp c$ is even; the odd prime divisors are what matter, and $v_2$ is fixed by $v_2(c)$ for $p$ large — no extra congruence mod $d_p$ arises.

## (5) Sources consulted

Repository (exact locations):
- `ProofGen/Erdos479/Phase9Obstructions.lean:480-505` — `poly_four_mul_pow_four_factorizations`, `quartic_reducible_324_counterexample`; `:301-474` — Mersenne/Fermat/self-multiplier finiteness.
- `ProofGen/Erdos479/Phase9ReciprocalOrders.lean:352-385` — `four_pow_sub_dvd_iff_discreteLog`; `:449-474` — `prime_le_two_pow_orderOf_four_add_one`; `:391-436` — smaller-prime order collapse and Legendre conditions.
- `ProofGen/Erdos479/Phase9PrimePairConstruction.lean:40-41,111,468-472,505-549,557-611` — ${\cal P}_k$, its infinitude, `ReciprocalFourPrimeSupply` and equivalence, $k=4$ Bang construction.
- `ProofGen/Erdos479/CyclotomicObstructions.lean:43-140,147-226` — bounded-index finiteness, exponential-factor obstruction (`mersenne_fermat_multiple_not_mem_A`).
- `ProofGen/Erdos479/Statement.lean:30-35` — definitions of $\mathrm{solutionSet}$, $A(k)$.
- `reports/erdos-479/phase9/PHASE9_UNRESOLVED_OBLIGATIONS.md:13-29` — Phase 9 gap statement (the congruence class $(\ast)$; pure-congruence obstruction).

Classical theorems (named, standard statements used in §3.3–3.6): Capelli's theorem on $X^{n}-a$; Bang–Zsigmondy primitive prime divisors; Bilu–Hanrot–Tijdeman on primitive divisors of Lucas sequences; Aurifeuillean factorisations of cyclotomic values $\Phi_n(a)$; Chebotarev density theorem; Lagarias–Odlyzko effective Chebotarev (GRH-conditional). No web sources were available in this environment; no GRH/Artin/Bateman–Horn hypothesis is invoked anywhere above.

## (6) Lean declarations / computational artifacts proposed

*Proposals only — none is claimed proved or verified here.*

1. **Lemma U formalisation** (Lean-feasible; finite-union-of-divisors argument over the already-proved `admissibleFourPrimes_infinite`):
```lean
theorem exists_admissible_gt_and_log_far {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hk2p : ∀ i, k ≠ (2:ℤ)^i) (hk2n : ∀ i, k ≠ -((2:ℤ)^i)) (B A : ℕ) :
    ∃ p a, B < p ∧ p ∈ admissibleFourPrimes k ∧ a < orderOf (4 : ZMod p)
      ∧ (4 : ZMod p)^a = (k : ZMod p) ∧ A < a ∧ A < orderOf (4 : ZMod p) - a
```
2. **Bounded-order finite supply** (corollary of `prime_le_two_pow_orderOf_four_add_one`): if every pair produced by a construction has $d_p\le D$, then $\neg\mathrm{ReciprocalFourPrimeSupply}(k)$ for $B=2^{D}+1$. As a standalone lemma:
```lean
theorem not_reciprocalFourPrimeSupply_of_orderOf_le {k : ℤ} {D : ℕ}
    (h : ∀ p ∈ admissibleFourPrimes k, orderOf (4 : ZMod p) ≤ D) :
    ¬ ReciprocalFourPrimeSupply k
```
(would need the supply's $p\in{\cal P}_k$ extracted via `four_pow_sub_dvd_iff_discreteLog`).
3. **Sophie/Gaussian prime-divisor congruence** (Lean-feasible via `ZMod` square roots of $-1$):
```lean
theorem prime_one_mod_four_of_dvd_sophie_factor {q U c : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (h : (q:ℤ) ∣ 2*U^2 - 2*c*U + c^2) (hcop : Nat.Coprime U q) : q ≡ 1 [MOD 4]
```
   (with the coprimality/degenerate cases $q\mid c$ handled separately). Analogous statement for $q\mid U^{2}+t^{2}$.
4. **Capelli classification for values** (conditional — Mathlib's coverage of Capelli for $X^{n}-a$ over $\mathbb Q$ should be checked before attempting from scratch):
```lean
theorem dvd_four_pow_prime_sub_imp_sq_or_pow {k : ℤ} {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {F : ℤ} (hF : F ∣ (4:ℤ)^ℓ - k) (hFpoly : ...) : IsSquare k ∨ ∃ c, k = c^ℓ ∨ ...
```
   Precisely: any factorisation of the *polynomial* $X^{2\ell}-k$ over $\mathbb Q$ forces $k$ a square or an $\ell$-th power; recorded as a named external input, not a Lean proof obligation to discharge casually.
5. **Explicit non-hit certificates** (decidable, kernel-checkable via factorisation + `Nat.Prime.dvd_mul` case split, *not* `native_decide`): e.g. for $k=324$, $p=23$: $\forall q$ prime, $q\mid4^{23}-324\to q\not\equiv6\pmod{11}$, from $4^{23}-324=4\cdot5\cdot7\cdot181\cdot293\cdot409\cdot23173$ with each factor prime by `norm_num`.
6. **Computational artifact** (deposit under `research/phase10/computational/`): the pure-Python Pollard–Rho probe used here (no external dependencies; deterministic Miller–Rabin bases for $<2^{64}$, factorisations verified by multiplication), extended to: for each structured $k\in\{9,25,27,36,49,81,-25,-27,-36,-49,-81,-324,324\}$ and prime $p<200$, record $(p,a_p,d_p$, prime divisors of each algebraic factor, whether any divisor lies in class $a_p\bmod d_p$ with divisor $>p$). Output so far (ranges in §4): hits are sporadic and concentrated at small $p$ / small $d_p$; no algebraic factor has a *forced* hit.

## (7) Remaining gaps

1. **The main gap is unchanged.** $\mathrm{ReciprocalFourPrimeSupply}(k)$ for a single $k\in K_{\mathrm{remaining}}$ — equivalently, a prime divisor $q\mid4^{p}-k$ in the class $a_p\bmod d_p$ for infinitely many $p\in{\cal P}_k$ with $p\to\infty$ — remains open. This report shows it cannot be reached by uniform algebraic factorisation or fixed/varying-field Chebotarev as formulated; it needs analytic control of prime divisors of the exponential sequence $4^{p}-k$ in *varying* moduli $d_p$, which is essentially the statement itself.
2. **Lemma U / Corollary** (§3.2) are proved here in sketch but are not yet Lean declarations; §6.1–6.2 are the proposed formalisations.
3. **Capelli step** is not in Lean in the needed form; the classification in §3.3 rests on the classical theorem. A Lean proof would need either Mathlib's $X^{n}-a$ irreducibility criteria or a direct elementary argument for $n=2\ell$, $\ell$ prime (doable but nontrivial: for prime $\ell$, $X^{2\ell}-k$ reducible $\Rightarrow$ $k$ a square or $\ell$-th power can be approached via roots and Galois degree, still substantial).
4. **Direct families $n=2^{p}\mp c\in A(c^{2})$** (§3.7): no finiteness proof and no infinite family found; the smallest-prime-factor/order constraints noted there do not obviously bound solutions. This is a concrete open sub-problem separable from reciprocal pairs.
5. **Aurifeuillean prime-divisor congruences** were used qualitatively ($q\equiv1\pmod n$ / fixed modulus). A fully precise statement (exact moduli for the two Aurifeuillean factors of $\Phi_{4m}(a)$, including the prime divisors of the factors themselves vs. the factors mod $4m$) should be pinned down before any Lean formalisation attempt; it does not affect the obstruction, since every variant gives a *fixed* modulus or the class $1$, both killed by Lemma U.
6. **Non-algebraic routes are untouched** and remain the plausible direction: multi-prime reciprocal cycles ($r\ge3$), composite anchors $2^{a}$, or a genuinely analytic sieve for divisors of $4^{p}-k$ in varying classes — each with its own obstructions already partly formalised in Phase 9.

## (8) Candid confidence assessment

- **High confidence (structural, essentially proved modulo classical Capelli):** no uniform cyclotomic/Aurifeuillean/Sophie/Gaussian factorisation of $4^{p}-k$ or $2^{n}-k$ ($k$ fixed in $K_{\mathrm{remaining}}$, $p$ prime $\to\infty$) can force the congruence $(\ast)$. The chain — Capelli classification (§3.3) $\Rightarrow$ only fixed-modulus conclusions (§3.4) $\Rightarrow$ incompatible with Lemmas U+B (§3.2) — is robust; the $k=324$, $p=11$ counterexample in Lean and the $p=23,29,53,59$ computational non-hits are concrete witnesses, not heuristics.
- **High confidence:** fixed-field Chebotarev cannot yield reciprocal supply (it controls fixed moduli; $d_p$ is unbounded, and $d_p\mid M$ bounds $p$). **Medium-high confidence** that varying-field Chebotarev also fails as formulated: the Kummer condition recovers only $k/4^{p}$ being a $d_p$-th power mod $q$, not equality $k\equiv4^{p}\pmod q$, and effective least-prime bounds are incompatible with $q\le4^{p}$ for typical $d_p\asymp p$. I cannot rule out a future *sieve-theoretic* (not Frobenius-theoretic) argument exploiting $d_p$ small on a sparse subsequence of ${\cal P}_k$ (where $p\approx2^{d_p}$), but producing infinitely many such $p$ with a divisor in class $a_p$ is itself an unsolved exponential-Diophantine distribution problem, comparable in difficulty to the original conjecture.
- **Low confidence (<5%)** that extending the $k=c^{2}$ / $k=4t^{4}$ / $k=-c^{4}$ tables (e.g. higher perfect powers $k=c^{4}$, $-c^{6}$, or Aurifeuillean factors for composite exponents) will produce an infinite family in $A(k)$: by Capelli + Lemma U each new case still lands in a fixed modulus. The one genuinely untested algebraic shape is $n=2^{p}\mp c$ as a direct element of $A(c^{2})$ (§7.4), where current evidence is negative but no obstruction theorem is known.
- **Computation reliability:** factorisations were produced by a self-contained Pollard–Rho/Miller–Rabin probe and are consistent with the Lean-verified $k=324$ counterexample ($29\mid4^{11}-324$, $11\nmid4^{29}-324$); the key negative instances ($p=23$ for $k=324$: all prime divisors $\in\{5,7,181,293,409,23173\}$, none $\equiv6\pmod{11}$) involve only small primes and are independently checkable by hand. Miller–Rabin was deterministic for the ranges involved; no conclusion rests on a probabilistic primality above $2^{64}$.

**Bottom line:** algebraic factorisation explains *why* the known cases ($k=\pm2^{i}$, $k=-1$, $k=4$) work — homogeneity makes $a_p$ constant ($a_p\equiv1$) so that primitive cyclotomic divisors land in the target class — and Lemma U shows this mechanism is *provably unavailable* throughout $K_{\mathrm{remaining}}$. Any successful attack on Erdős 479 in the remaining range must therefore be non-algebraic in the sense above: it must manufacture prime divisors of $4^{p}-k$ in classes that vary with $p$ in a way no fixed polynomial identity or fixed Frobenius condition can see.
