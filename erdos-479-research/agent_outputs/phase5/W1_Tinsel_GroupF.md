## Bottom line

- The already-covered residues even or \(5\bmod 6\) have density \(2/3\). [PROVED]
- For \(k\equiv1,3\bmod6\), the non-prime-power case already gives at least two elements and has density \(1/3\). [PROVED]
- Thus the density of \(k\) whose proved \(\lvert A(k)\cap\{n>1\}\rvert\ge2\) covered set lies beyond the \(2/3\) baseline is exactly \(1/3\); equivalently, the total covered density is \(1\), although a density-zero prime-power exceptional set remains. [PROVED]
- Fixed-pair congruence classes give additional points inside that density-zero exceptional set, but no new fixed-\(k\) infinitude theorem. [OPEN]

## 1. The two-prime criterion

**Theorem 1.** For distinct odd primes \(p,q\),
\[
pq\in A(k)\quad\Longleftrightarrow\quad
p\mid 2^q-k\ \text{and}\ q\mid 2^p-k .
\]
[PROVED]

Indeed, \(pq\mid 2^{pq}-k\) iff the two prime moduli divide it. Modulo \(p\),
\(2^{pq}=2^q2^{q(p-1)}\equiv2^q\), by Fermat. The \(q\)-modulus is symmetric. [PROVED]

**Corollary 1.** For fixed distinct odd primes \(p,q\), there is exactly one residue class modulo \(pq\) for which \(pq\in A(k)\):
\[
k\equiv2^q\pmod p,\qquad k\equiv2^p\pmod q.
\]
[PROVED]

For example, \((5,7)\) gives \(k\equiv18\pmod{35}\), while \((5,11)\) gives \(k\equiv43\pmod{55}\). [PROVED]

## 2. The immediate density-\(1/3\) theorem for \(1,3\bmod6\)

Let
\[
\mathcal P=\{k: |2-k|=p^m\text{ for some prime }p,\ m\ge1\}.
\]

**Theorem 2.** If \(k\equiv1,3\bmod6\), \(|2-k|>1\), and \(k\notin\mathcal P\), then
\(\lvert A(k)\cap\{n>1\}\rvert\ge2\). [PROVED]

Indeed, \(|2-k|\) then has two distinct prime divisors \(p,q\). By the verified prime criterion \(p\in A(k)\iff p\mid2-k\), both \(p\) and \(q\) lie in \(A(k)\). [PROVED]

The exceptional set \(\mathcal P\) has natural density \(0\): its elements with \(|k|\le X\) are bounded by prime powers \(\le X+2\), whose count is \(o(X)\). [PROVED]

The residues \(1,3\bmod6\) have total density \(1/3\), and removing \(\mathcal P\) and the finite possibility \(|2-k|=1\) does not change density. Hence Theorem 2 covers density \(1/3\) beyond the baseline \(2/3\). [PROVED]

This is the exact density statement: congruence constructions below can cover further points in \(\mathcal P\), but only a density-zero subset of \(\mathbb Z\). [PROVED]

## 3. Auxiliary-prime divisor families

**Theorem 3.** Fix an odd prime \(p_0\), let \(d=\operatorname{ord}_{p_0}(2)\), and choose \(a\) coprime to \(d\). If
\[
k\equiv2^a\pmod{p_0},
\]
and \(q\ne p_0\) is an odd prime with \(q\equiv a\pmod d\) and \(q\mid2^{p_0}-k\), then
\[
p_0q\in A(k).
\]
[PROVED]

This follows from Theorem 1 because \(2^q\equiv2^a\pmod{p_0}\). [PROVED]

For \(p_0=5\), \(d=4\). If \(k\equiv3\pmod5\) and \(q\equiv3\pmod4\) divides \(32-k\), then \(5q\in A(k)\). [PROVED] If \(k\equiv2\pmod5\) and \(q\equiv1\pmod4\) divides \(32-k\), then \(5q\in A(k)\). [PROVED]

Distinct such \(q\)'s give distinct composites \(5q\). [PROVED] If \(|2-k|>1\), a prime divisor \(\ell\mid2-k\) also lies in \(A(k)\) and is distinct from every composite \(5q\). [PROVED] Consequently, two such \(q\)'s plus \(|2-k|>1\) give at least three elements \(>1\) in \(A(k)\). [PROVED]

The motivating examples fit exactly: \(k=-17\) uses \((p_0,q)=(5,7)\) and \(\ell=19\); \(k=43\) uses \((5,11)\) and \(\ell=41\); \(k=13\) uses \((5,19)\) and \(\ell=11\). [PROVED] Also \(k=85\) uses \(p_0=11\), \(d=10\), \(a=3\), \(q=13\), and \(\ell=83\), giving \(143,83\in A(85)\). [PROVED]

### Exact finite-family density

Let \(Q\) be a finite set of primes \(q\equiv3\pmod4\), \(q\ne3,5\), and let \(E_Q\) consist of those \(k\equiv3\pmod5\) such that at least two distinct \(q\in Q\) divide \(32-k\). [PROVED]

By the Chinese remainder theorem, its natural density is
\[
\delta(E_Q)=\frac15\left[
1-\prod_{q\in Q}\left(1-\frac1q\right)
-\sum_{q\in Q}\frac1q\prod_{r\in Q,\ r\ne q}\left(1-\frac1r\right)
\right].
\]
[PROVED]

For \(Q=\{7,11,19\}\), the conditional probability of at least two hits is
\[
\frac1{77}+\frac1{133}+\frac1{209}-\frac2{1463}
=\frac{35}{1463}=\frac5{209},
\]
so \(\delta(E_Q)=1/209\). [PROVED]

Because \(5\cdot7\cdot11\cdot19\) is coprime to \(6\), exactly one-third of this density lies in \(k\equiv1,3\bmod6\). Thus this standalone congruence family covers density \(1/627\) in the two missing residues. [PROVED]

Similarly, \(k\equiv2\pmod5\) with \(Q=\{13,17\}\subset\{q\equiv1\pmod4\}\) has density \(1/1105\) in \(\mathbb Z\) and \(1/3315\) in \(1,3\bmod6\). [PROVED]

These positive densities are **not** incremental over Theorem 2: removing the already-covered non-prime-power points leaves only a subset of \(\mathcal P\), hence density \(0\). [PROVED]

### Infinitely many prime-power-gap examples with at least three elements

Intersecting the \((5,7)\) and \((5,11)\) classes gives \(k\equiv263\pmod{385}\). [PROVED] Its \(1\bmod6\) branch is \(k\equiv1033\pmod{2310}\). [PROVED] Writing \(k=2-\ell\) gives \(\ell\equiv1279\pmod{2310}\), which is coprime to \(2310\). [PROVED] Dirichlet's theorem therefore gives infinitely many primes \(\ell\) in this progression, and for each corresponding \(k\), \(35,55,\ell\in A(k)\). [PROVED]

The \(3\bmod6\) branch is \(k\equiv1803\pmod{2310}\); here \(\ell\equiv509\pmod{2310}\), also coprime to \(2310\), giving the same conclusion. [PROVED]

These are genuinely infinitely many points in the prime-power gap, but they have density \(0\) in \(\mathbb Z\). [PROVED]

## 4. Edge cases

- **\(k=1\).** No distinct odd-prime pair class contains \(k=1\): its conditions would imply \(\operatorname{ord}_p(2)=q\) and \(\operatorname{ord}_q(2)=p\), hence \(q<p\) and \(p<q\). [PROVED] Also \(k=1\) is excluded from the target and from the \(k\ne1\) transfer from \(A(k)\) to `solutionSet`. [PROVED]
- **\(k=3\).** Here \(|2-k|=1\), so there is no prime-divisor element. [PROVED] For \(p_0=5\), \(32-3=29\equiv1\pmod4\), so the \(q\equiv3\pmod4\) branch gives no witness for \(k=3\). [PROVED]
- **\(p_0=q\).** Theorem 1 does not apply to \(n=p^2\); such elements require the separate prime-power criterion. [PROVED] In particular, \(q=5\) must be excluded from the \(5q\) family. [REFUTED]
- **The prime \(3\).** For \(p_0=3\), one must have \(k\equiv2\pmod3\), whereas \(k\equiv1,3\bmod6\) gives \(k\equiv1,0\pmod3\). Hence the \(p_0=3\) family contributes nothing to the missing residues. [REFUTED]
- **\(pq=|2-k|\) collisions.** Membership of \(|2-k|\) itself is not automatic: for \(k=35\), \(|2-k|=33=3\cdot11\), but \(33\notin A(35)\) because \(2^{33}-35\equiv6\pmod{11}\). [REFUTED] In the constructions above, composite witnesses are nevertheless distinct from prime witnesses. [PROVED]
- **The zero-divisor exception.** If \(2^{p_0}-k=0\), every prime divides it; this occurs only for \(k=2^{p_0}\), already in the solved power-of-two range rather than \(K_{\mathrm{remaining}}\). [PROVED]

## 5. Transfer and infinitude

For fixed \(k\ne2^{p_0}\), Theorem 3 produces only the finitely many numbers \(p_0q\) arising from prime divisors of the nonzero integer \(2^{p_0}-k\). [PROVED] Thus a fixed-pair or fixed-\(p_0\) construction by itself does not prove \(A(k)\) infinite. [REFUTED]

The cited power-transfer theorem sends \(t\in A(c)\) to \(mt\in A(c^m)\), subject to its congruence/divisibility hypotheses. [PROVED]

If \(c\) is one of the solved seeds \(0,-1,1,\pm2^i\), then \(c^m\) remains in that solved set for every \(m>0\). [PROVED] Therefore power transfer from a known infinite seed cannot produce an infinite \(A(k)\) for a new \(k\in K_{\mathrm{remaining}}\). [PROVED]

For example, transfer from \(c=-17\), \(t=35\), and \(m=5^a7^b\) gives \(35m\in A((-17)^m)\), but this varies the exponent \(k\) rather than producing infinitely many elements for one fixed \(k\). [PROVED]

Finally, invoking the cited equivalence `H_multi_pair k ↔ (solutionSet k).Infinite` without proving its hypothesis is circular as an infinitude argument. [PROVED]

**Conclusion.** At least two solutions are now covered on a density-\(1\) set, with exact additional density \(1/3\) beyond the baseline \(2/3\). [PROVED] A proved infinite subclass inside \(K_{\mathrm{remaining}}\), and a genuinely new fixed-\(k\) transfer theorem, remain open. [OPEN]
