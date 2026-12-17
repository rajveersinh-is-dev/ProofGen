Investigating the pair-vs-cycle obstruction — first pinning down the exact definition of A(k) for Erdős 479, then proving the necessary and sufficient network conditions.
Definition recovered: $A(k)=\{n:2^n\equiv k\pmod n\}$, which explains why the pair works. Now verifying exactly which prime kills the $k=-6$ 3-cycle.
Found a genuine triple product example for $k=-2$. Now checking whether it contains a directed cycle — to show cycles are not necessary either.
## Programme C — Reciprocal networks for Erdős Problem 479

*Compliance note: no `lake build` was run and no repo files were read, per instruction. The results below are mathematical proofs, not a Lean machine-verification sign-off.*

### 1. Executive verdict

Fix even $k\ne 0$ and $A(k)=\{n\ge1:2^{n}\equiv k\pmod n\}$.

1. **Exact criterion (squarefree case).** For $n=2^{c}\prod_{i=1}^{r}p_i$, distinct odd primes, $c\ge1$:
   $$n\in A(k)\iff c\le v_2(k)\ \text{and}\ \forall i:\ 2^{\,c-1}\!\!\prod_{j\ne i}p_j\equiv a_{p_i}\pmod{d_{p_i}},$$
   where $d_p=\operatorname{ord}_p(4)$ and $4^{a_p}\equiv k\pmod p$ (see §2–3). The pair case $r=2,c=1$ is exactly the quoted mutual divisibility. For $r\ge3$ a directed $r$-cycle is **neither necessary nor sufficient** (§4).
2. **Network/DAG relaxation.** The pairwise condition $q\equiv a_p\pmod{d_p}$ *can* be relaxed, but only to the exact global product condition above (equivalently a specific coset/union of classes for a variable factor, §6). It cannot be weakened further (e.g. modulo a divisor of $d_p$) without admitting failures. A DAG/hub picture is valid only after out-of-neighbourhood factors are neutralised modulo the relevant $d_p$.
3. **Unbounded $X(n)$.** For genuine multi-prime constructions ($r\ge2$, squarefree, $c\ge1$) producing infinitely many distinct $n$, the auxiliary exponent $X(n)$ of §7 **must be unbounded**. The only bounded-$X$ infinite squarefree families are the degenerate $r=1$ families for $k=4^{t}$ with $t=2^{c-1}$.

### 2. Definitions and discrete-log data

For an odd prime $p\nmid k$ let $d_p=\operatorname{ord}_p(4)$, the least $t>0$ with $4^t\equiv1\pmod p$. If $k\bmod p\in\langle4\rangle$ there is a unique $a_p\in\{0,\dots,d_p-1\}$ with $4^{a_p}\equiv k\pmod p$, and
$$4^{E}\equiv k\pmod p\iff E\equiv a_p\pmod{d_p},\qquad p\mid 4^{E}-k\iff E\equiv a_p\pmod{d_p}.$$
If $k\bmod p\notin\langle4\rangle$ (in particular if $p\mid k$), no exponent works. Note $d_p\mid p-1$, hence
$$p\equiv1\pmod{d_p},$$
the single most used reduction below. Since $n$ will be even, $2^n=4^{n/2}$, which is why base $4$ (not $2$) is the right language.

### 3. Exact necessary and sufficient condition: squarefree case

**Theorem 1.** Let $c\ge1$, $p_1,\dots,p_r$ distinct odd primes, $n=2^{c}\prod p_i$. Then $n\in A(k)$ iff

- (A) $c\le v_2(k)$, and
- (B) for every $i$, $a_{p_i}$ exists and $\displaystyle 2^{\,c-1}\prod_{j\ne i}p_j\equiv a_{p_i}\pmod{d_{p_i}}$.

*Proof.* ($\Rightarrow$) Modulo $2^c$: $n\ge2^c\ge c+1>c$, so $2^n\equiv0\pmod{2^c}$; hence $k\equiv0\pmod{2^c}$, i.e. (A) (using $k\ne0$). Modulo $p_i$: $4^{n/2}=2^n\equiv k$, so $a_{p_i}$ exists and $n/2\equiv a_{p_i}\pmod{d_{p_i}}$. But $n/2=2^{c-1}p_i\prod_{j\ne i}p_j$ and $p_i\equiv1\pmod{d_{p_i}}$, giving (B).

($\Leftarrow$) The moduli $2^c,p_1,\dots,p_r$ are pairwise coprime. Mod $2^c$ both sides are $0$ by (A); mod $p_i$, $n/2\equiv2^{c-1}\prod_{j\ne i}p_j\equiv a_{p_i}$ by (B), so $4^{n/2}\equiv k$. CRT gives $2^n\equiv k\pmod n$. $\square$

**Corollaries.** $r=2,c=1$: conditions are $q\equiv a_p\pmod{d_p}$, $p\equiv a_q\pmod{d_q}$, i.e. $p\mid4^q-k$, $q\mid4^p-k$ — the known pair theorem, now seen to be an *iff* for $n=2pq$. $r=1$: condition is $2^{c-1}\equiv a_p\pmod{d_p}$. The anchor contributes the factor $2^{c-1}$ and is bounded: $c\le v_2(k)$ (for $k=-6$, $c=1$ only). For $c\ge2$ there is an extra solvability obstruction: $2^{c-1}\prod_{j\ne i}p_j\equiv a_{p_i}$ needs $\gcd(2^{c-1}\prod_{j\ne i}p_j,d_{p_i})\mid a_{p_i}$.

### 4. Directed cycles and the $k=-6$ obstruction

Draw edge $q\to p$ ($q\ne p$) if $q\equiv a_p\pmod{d_p}$, i.e. $p\mid4^q-k$; this is the $c=1$ normalisation. Let $r\ge3$ and suppose $p$ has a designated predecessor $\operatorname{pred}(p)$ in a directed Hamiltonian cycle, and write $M_p=\prod_{q\ne p,\operatorname{pred}(p)}q$ (product of the *other* $r-2$ primes). Since $\prod_{j\ne i}p_j=\operatorname{pred}(p)M_p$ and $\operatorname{pred}(p)\equiv a_p$, Theorem 1 at $p$ is equivalent to
$$a_p(M_p-1)\equiv0\pmod{d_p}\iff M_p\equiv1\pmod{d_p/\gcd(a_p,d_p)}.$$
So a directed cycle gives membership **iff every "rest-product" $M_p$ is neutral** in this reduced sense.

**The $k=-6$ 3-cycle.** In source$\to$target notation the cycle is $5\to103\to79\to5$ (all three divisibilities $4^{5}+6\equiv0\pmod{103}$ since $1030=10\cdot103$; $4^{103}+6\equiv0\pmod{79}$; $4^{79}+6\equiv0\pmod5$). But $2\cdot5\cdot103\cdot79=81370\notin A(-6)$:

| $p$ | $d_p$ | $a_p$ | pred | $M_p$ | $\prod_{j\ne i}p_j\bmod d_p$ | needed | verdict |
|---|---|---|---|---|---|---|---|
| 5 | 2 | 1 | 79 | 103 | $103\cdot79\equiv1$ | 1 | pass (parity accident) |
| 103 | 51 | 5 | 5 | 79 | $5\cdot79=395\equiv38$ | 5 | **fail** |
| 79 | 39 | 25 | 103 | 5 | $103\cdot5\equiv8$ | 25 | **fail** |

E.g. at $103$: $4^5=1024\equiv97\equiv-6$, so $a_{103}=5$ with $\gcd(5,51)=1$; neutrality would require $79\equiv1\pmod{51}$, but $79\equiv28$. The pair $\{5,103\}$ *does* give $1030\in A(-6)$; adjoining $79$ multiplies the exponent at $103$ by $79$ and destroys it. Membership is not monotone under adding primes.

**Cycles are not necessary either.** For $k=-8$, $n=2\cdot3\cdot11\cdot43=2838\in A(-8)$: at $11$, $d=5,a=4$ and $3\cdot43=129\equiv4$; at $43$, $d=7,a=5$ and $3\cdot11=33\equiv5$; at $3$, $d=1$ trivially. Yet no edge enters $11$ ($3,43\equiv3\not\equiv4\pmod5$) or $43$ ($3\equiv3$, $11\equiv4\not\equiv5\pmod7$): genuine *product compensation*, no Hamiltonian cycle. Hence for $r\ge3$ the correct object is the row-product system of Theorem 1, not a cycle in the pairwise graph.

### 5. Anchor powers, unequal exponents, prime powers, composite multipliers

**Theorem 2 (general $n$).** Write $n=2^{c}\prod p_i^{e_i}$ ($p_i$ distinct odd, $e_i\ge1$). By CRT, $n\in A(k)$ iff every prime-power divisor satisfies its local congruence. Concretely, for $c\ge1$: (i) $c\le v_2(k)$; (ii) for each $i$, $p_i\nmid k$, $k\in\langle4\rangle\bmod p_i^{e_i}$, and $n/2\equiv a_{p_i,e_i}\pmod{D_i}$ where $D_i=\operatorname{ord}_{p_i^{e_i}}(4)$. (For $c=0$ replace $4,n/2$ by $2,n$.)

Differences from §3 when some $e_i\ge2$: now $n/2=2^{c-1}p_i^{e_i}\prod_{j\ne i}p_j^{e_j}$, and $p_i^{e_i}\not\equiv1\pmod{D_i}$ in general, since $D_i\mid p_i^{e_i-1}(p_i-1)$ need not divide $p_i-1$. Reducing mod $p_i$ gives the *necessary* product condition $2^{c-1}\prod_{j\ne i}p_j^{e_j}\equiv a_{p_i}\pmod{d_{p_i}}$, but the exact condition is modulo $D_i=d_{p_i}\,p_i^{t_i}$ for some $0\le t_i\le e_i-1$ (the reduction kernel $1+p_i\mathbf Z$ is a $p_i$-group, so $D_i/d_{p_i}$ is a $p_i$-power). Only when $t_i=0$ does the condition collapse to the product-of-others form. Composite multipliers are handled prime-power by prime-power via CRT; any odd $p\mid k$ in the multiplier makes membership impossible. Multiplying a valid $n_0$ by a coprime odd block $M$ preserves the condition at an old squarefree prime $p_i$ iff $a_{p_i}(M-1)\equiv0\pmod{d_{p_i}}$; increasing $c$ instead multiplies by a power of $2$ and additionally needs $c\le v_2(k)$.

### 6. Networks, DAGs, hub-and-spoke, and coset relaxation

**Fixed-cofactor lemma.** Fix $p$ and all factors except one variable prime $q$, with condition $Cq\equiv a_p\pmod{d_p}$. Let $g=\gcd(C,d_p)$. Solvable iff $g\mid a_p$; then $q$ must lie in the single class $q\equiv q_0\pmod{d_p/g}$, i.e. a union of $g$ residue classes mod $d_p$. If $g=1$ this is the shifted class $q\equiv C^{-1}a_p\pmod{d_p}$ — a genuine relaxation of $q\equiv a_p$, exemplified by $k=-8$, $p=43$: fixing factor $3$, one needs $q\equiv4\pmod7$ (realised by $q=11$), not $q\equiv5$.

**No further weakening is possible.** For a fixed tuple the product residue must equal $a_p\bmod d_p$ exactly, since distinct exponents mod $d_p$ give distinct powers of $4\bmod p$. Replacing mod $d_p$ by mod a divisor $d'\mid d_p$ admits the other residue classes in the fibre, all of which fail at $p$. Concrete realisation: in §4, at $p=103$, $38\equiv5\pmod3$ passes a mod-$3$ weakening but $38\not\equiv5\pmod{51}$ fails exact membership.

**DAG criterion.** For each $p$ split the other primes into intended neighbours $N_p$ and extras $R_p$; put $P_p=2^{c-1}\prod_{N_p}q$, $M_p=\prod_{R_p}q$. Exact membership at $p$ is $P_pM_p\equiv a_p\pmod{d_p}$. The neighbour-only system $P_p\equiv a_p$ is sufficient **iff** $a_p(M_p-1)\equiv0\pmod{d_p}$ for all $p$; it is not necessary (compensation, §4, $k=-8$), and without neutrality not sufficient (the $k=-6$ cycle). *Hub-and-spoke* is the case $N_p=\{$hub$\}$ for spokes: valid iff the product of the *other spokes* is neutral at each spoke — spokes interact through the exponent whether or not the graph draws the edges. *Layering* works for preserving old primes exactly when the new layer's product is neutral at all old primes, but see §7: the new primes' own conditions are divisor conditions on a fixed integer, so a DAG ordering cannot be chosen freely prime-by-prime via Dirichlet alone — the interaction graph is complete modulo the $d_p$'s, with "neutral" meaning $\equiv1$ modulo the reduced modulus $d_p/\gcd(a_p,d_p)$ (a prime can be an edge into one node and neutral for another).

### 7. Is unbounded $X(n)$ forced?

For squarefree $n=2^{c}\prod p_i\in A(k)$, $c\ge1$, define $E_i(n)=2^{c-1}\prod_{j\ne i}p_j$ and $X(n)=\max_iE_i(n)$. Since $n/2=E_i(n)\,p_i$ and $4^{p_i-1}\equiv1\pmod{p_i}$, membership implies $p_i\mid4^{E_i(n)}-k$.

**Theorem 3.** If $\mathcal N$ is an infinite set of distinct squarefree members of $A(k)$ with $c\ge1$ and $r\ge2$, then $X(n)$ is unbounded on $\mathcal N$.

*Proof.* Suppose $X(n)\le B$ on $\mathcal N$. Each prime divisor of any $n\in\mathcal N$ lies in the finite set consisting of primes $\le B$ together with prime divisors of $\prod_{1\le E\le B,\,4^E\ne k}(4^E-k)$: indeed if $4^{E_i}\ne k$ then $p_i\mid4^{E_i}-k$; if $4^{E_i}=k$, pick another prime divisor $p_j$ ($r\ge2$), and $E_j$ is a multiple of $p_i$, so $p_i\le E_j\le B$. With finitely many choices of $c\le v_2(k)$ and finitely many squarefree subsets of a finite prime pool, $\mathcal N$ is finite — contradiction. $\square$

**Degenerate exception.** For $r=1$, $E_1=2^{c-1}$; if $k=4^{t}$ with $t=2^{c-1}$ (e.g. $k=4,16,256$ with $c=1,2,3$), every $n=2^{c}p$ lies in $A(k)$ with $X(n)=t$ bounded. Outside this, $r=1$ gives $p\mid4^{2^{c-1}}-k\ne0$ with finitely many $c$, hence finitely many $p$. *Conclusion:* multi-prime network constructions of infinitely many $n$ are forced to use unbounded auxiliary exponents; no fixed exponent or finite prime pool suffices. (Analogous statements hold for $c=0$ with $2^{E}-k$, and for prime-power families with unbounded $D_{i}$.)

### 8. Consequences for Erdős 479 and formalisation checklist

The pair theorem is the $r=2$ shadow of the global product system of Theorem 1; directed cycles of length $\ge3$ are a red herring unless the neutral-rest conditions of §4 hold. Any infinite construction for general even $k$ must solve the simultaneous system $\prod_{j\ne i}p_j^{e_j}\equiv(\text{anchor-adjusted }a_{p_i})$ with self-referential $(a_{p_i},d_{p_i})$, with $X(n)\to\infty$ along the family — this characterisation does not by itself prove infinitely many solutions for every even $k$, which remains the hard existence step.

Proposed Lean lemmas to formalise (not yet formalised; no build or axiom audit run, per instruction): local CRT criterion modulo prime powers; exponent-mod-order equivalence for $4\bmod p$ and $\bmod p^e$; Theorem 1; the $k=-6$ cycle failure at $103$ and $79$ (finite modular computations); the neutral-rest cycle criterion; Theorem 3's finite-divisor argument, including the $k=4^{2^{c-1}}$ exception. Under the project's ProofGen rules, none of the above may be reported as machine-verified until these are formalised and `lake build` passes with `#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound`.
