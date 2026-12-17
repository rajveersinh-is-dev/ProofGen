Investigating direct even-$k$ seeds without reciprocal pairs — first computing small members of $A(6),A(10),A(12)$ and their $X(n)$ values to locate a possible induction.
For $k=6,10,12$ the known seeds have no small admissible prime divisor; for $k=18$, $35\to86555$ works. Now testing composite multipliers and whether the $k=18$ chain continues.
Erdős 479 is Graham's conjecture for all $k\ne1$; powers of two and $-1$ are known. Checking Tang's note for the power-of-two mechanism to see exactly what fails when an odd factor is added.
No cyclotomic ($\Phi_X(2)$) divisor works for the priority seeds. Searching the admissible progression $q\equiv1\pmod{X(n)}$ far beyond $2\cdot10^6$ for $k=6,12$.
## 1. Objective and definitions

Let
\[
A(k)=\{n>0:n\mid 2^{n}-k\},\qquad 
L(n)=\operatorname{lcm}_{p\mid n,\ p\ {\rm odd}}\operatorname{ord}_{p}(2),\qquad
X(n)=\frac{L(n)}{\gcd(L(n),n)} .
\]
The assumed diagnostic is: for \(k\notin\{-1,0,1\}\), \(A(k)\) is infinite iff \(X(n)\) is unbounded on \(A(k)\).

The task was to find a direct unconditional proof, not using reciprocal prime pairs, that \(A(k_{0})\) is infinite for one fixed even \(k_{0}\) not already covered by \(k_{0}=2^{s}\) — prioritising \(k_{0}=6,10,12\) — by CRT exponent constructions, prime-adjoining, algebraic identities, or an explicit recursion.

Known background, for orientation only: Erdős Problem 479 asks whether \(A(k)\) is infinite for every \(k\ne1\). The cases \(k=2^{i}\ (i\ge1)\) and \(k=-1\) are known. Thus the relevant even remaining cases are those with an odd factor \(>1\); \(6,10,12\) are of this type.

No `lake build` was run, as instructed. No proof is claimed below. The conclusion is that the direct approaches reduce to a precise missing “admissible prime” lemma.

## 2. Background and necessary conditions

Write an even \(k_{0}>1\) as
\[
k_{0}=2^{s}u,\qquad s=v_{2}(k_{0})\ge1,\quad u\ {\rm odd}.
\]
For the priority cases:
\[
6=2\cdot3,\qquad 10=2\cdot5,\qquad 12=4\cdot3 .
\]

**2-adic bound.** If \(n>s\), then
\[
2^{n}-k_{0}=2^{s}\bigl(2^{\,n-s}-u\bigr),
\]
and \(2^{\,n-s}-u\) is odd. Hence \(v_{2}(2^{n}-k_{0})=s\). Therefore \(n\in A(k_{0})\), \(n>s\), implies
\[
v_{2}(n)\le s.
\]
In particular \(v_{2}(n)\le1\) for \(k_{0}=6,10\) and \(v_{2}(n)\le2\) for \(k_{0}=12\), apart from finitely many small \(n\). The growing \(2\)-part cannot be used to absorb exponent conditions.

**Odd part sees \(u\).** For odd \(p^{a}\Vert n\) and \(n\ge s\),
\[
2^{n}\equiv k_{0}\pmod{p^{a}}
\iff
2^{\,n-s}\equiv u\pmod{p^{a}} .
\]
Also \(p\nmid k_{0}\) for odd \(p\mid n\), and raising \(2^{n}\equiv k_{0}\pmod p\) to \(\operatorname{ord}_{p}(2)\) gives
\[
k_{0}^{\operatorname{ord}_{p}(2)}\equiv1\pmod p .
\]
Thus an odd prime divisor \(p\) of an element of \(A(k_{0})\) must satisfy \(k_{0}\in\langle2\rangle\bmod p\), equivalently \(u\in\langle2\rangle\bmod p\) after the shift by \(s\).

**Fixed prime powers are bounded.** Fix an odd prime \(p\) and \(k_{0}>1\). If \(v_{p}(n)\ge A-1\) and \(n\in A(k_{0})\), then modulo \(p^{A}\),
\[
k_{0}^{p-1}\equiv (2^{n})^{p-1}\equiv1,
\]
because \(\varphi(p^{A})=(p-1)p^{A-1}\mid n(p-1)\). If \(v_{p}(n)\) were unbounded on \(A(k_{0})\), then \(k_{0}^{p-1}\equiv1\pmod{p^{A}}\) for all \(A\), forcing \(k_{0}^{p-1}=1\), impossible. Hence, for each fixed \(p\), \(v_{p}(n)\) is bounded on \(A(k_{0})\). Raising the exponent of one fixed prime indefinitely cannot produce infinitude.

## 3. Method: the \(X(n)\) diagnostic and exact prime-adjoining criterion

Restrict to squarefree \(n\) to avoid prime-power orders \(\operatorname{ord}_{p^{a}}(2)\), which are not seen by \(X(n)\).

**Prime-adjoining lemma.** Let \(k_{0}\) be even, let \(n\in A(k_{0})\) be squarefree, and let \(q\) be an odd prime, \(q\nmid n\). Then \(nq\in A(k_{0})\) iff
\[
q\mid 2^{n}-k_{0}
\qquad\text{and}\qquad
X(n)\mid q-1 .
\]

*Proof sketch.* For odd \(p\mid n\),
\[
2^{nq}\equiv2^{n}\pmod p
\iff \operatorname{ord}_{p}(2)\mid n(q-1).
\]
For all \(p\mid n\) this is \(L(n)\mid n(q-1)\), i.e. \(X(n)\mid q-1\). Modulo \(q\), \(\operatorname{ord}_{q}(2)\mid q-1\mid n(q-1)\), so \(nq\equiv n\pmod{\operatorname{ord}_{q}(2)}\); hence \(2^{nq}\equiv k_{0}\pmod q\) iff \(2^{n}\equiv k_{0}\pmod q\). The prime \(2\), if present, is harmless because \(k_{0}\) is even and \(v_{2}(n)\le s\) is preserved. \(\square\)

So a one-prime-at-a-time recursion is *exactly* equivalent to repeatedly finding a new prime divisor \(q\) of the fixed integer \(2^{n}-k_{0}\) with \(q\equiv1\pmod{X(n)}\).

**Monotonicity of \(X\).** If moreover \(q\nmid L(n)\), then \(X(n)\mid X(nq)\). Indeed, prime-by-prime valuations do not decrease except possibly at \(q\), and \(v_{q}(L(n))=v_{q}(\operatorname{ord}_{q}(2))=0\). If in addition \(\operatorname{ord}_{q}(2)\) has a prime factor \(\ell\nmid nqL(n)\), then \(\ell\mid X(nq)\), \(\ell\nmid X(n)\), and \(X(nq)\ge \ell X(n)\); in particular \(X\) grows.

Therefore an explicit induction would be:

- base: a squarefree seed \(n_{0}\in A(k_{0})\);
- step: find \(q_{j}\mid2^{n_{j}}-k_{0}\), \(q_{j}\nmid n_{j}\), \(X(n_{j})\mid q_{j}-1\);
- then \(n_{j+1}=n_{j}q_{j}\in A(k_{0})\) by the lemma.

The whole difficulty is the step.

## 4. Results: seed data for \(k_{0}=6,10,12\)

The following nontrivial squarefree seeds were checked by modular arithmetic. Small searches are evidence only, not proofs of nonexistence.

| \(k_{0}\) | seed \(n\) | factorisation | \(L(n)\) | \(X(n)\) | discrete logs \(2^{a}\equiv k_{0}\) |
|---:|---:|---|---:|---:|---|
| 6 | 10669 | \(47\cdot227\) | \(\operatorname{lcm}(23,226)=5198\) | 5198 | \(a=20\bmod23,\ a=47\bmod226\) |
| 10 | 16666 | \(2\cdot13\cdot641\) | \(\operatorname{lcm}(12,64)=192\) | 96 | \(a=10\bmod12,\ a=26\bmod64\) |
| 12 | 3763 | \(53\cdot71\) | \(\operatorname{lcm}(52,35)=1820\) | 1820 | \(a=19\bmod52,\ a=18\bmod35\) |

Prime divisors \(q\le2\cdot10^{6}\) of \(2^{n}-k_{0}\), found by testing \(2^{n}\equiv k_{0}\pmod q\), are:

- \(k_{0}=6,\ n=10669:\ q\in\{11,47,227,757\}\). The new primes \(11,757\) do not satisfy \(5198\mid q-1\).
- \(k_{0}=10,\ n=16666:\ q\in\{3,13,191,641\}\). The new primes \(3,191\) do not satisfy \(96\mid q-1\).
- \(k_{0}=12,\ n=3763:\ q\in\{53,71,44491\}\). Here \(44491-1=44490\not\equiv0\pmod{1820}\).

Stronger progression searches \(q=X(n)a+1\) found no prime divisor \(q\mid2^{n}-k_{0}\) with
\[
q\le10^{9}\quad(k_{0}=6,12),\qquad q\le10^{8}\quad(k_{0}=10).
\]
Also \(\gcd(\Phi_{X(n)}(2),2^{n}-k_{0})=1\) in these three cases, where \(\Phi_{D}\) is the \(D\)-th cyclotomic polynomial.

**Diagnostic example \(k_{0}=18\).** Here \(35=5\cdot7\in A(18)\), \(L(35)=12\), \(X(35)=12\). The prime \(2473\mid2^{35}-18\) satisfies \(12\mid2472\), so \(86555=35\cdot2473\in A(18)\), with \(X(86555)=1236=12\cdot103\). This works because
\[
2^{35}-18=2(2^{17}-3)(2^{17}+3),\qquad 2^{17}-3=53\cdot2473 .
\]
But at the next step, the prime divisors \(\le10^{7}\) of \(2^{86555}-18\) are \(5,7,2473,992281\); none is new and admissible (\(992281-1\not\equiv0\pmod{1236}\)). So the chain stalls in the searched range: adjoining one prime made \(\operatorname{ord}_{2473}(2)=618=2\cdot3\cdot103\) introduce the new prime factor \(103\) into \(X\), making the next congruence much stricter.

A similar jump occurs for \(k_{0}=34\): \(110\in A(34)\) has \(X=2\), adjoining \(3\) gives \(330\) with \(X=2\), but adjoining \(83231\) (with \(\operatorname{ord}=41615=5\cdot8323\)) jumps \(X\) to \(16646\). Small \(X\) is not preserved.

## 5. Method attempted: CRT exponent constructions

Fix a cofactor \(C\) with \(2^{C}\equiv k_{0}\) modulo its prime powers, and adjoin new primes \(p_{1},\dots,p_{m}\), \(n=Cp_{1}\cdots p_{m}\). For \(p_{j}\) to be allowed, \(k_{0}\) must lie in \(\langle2\rangle\bmod p_{j}\); write \(2^{a_{j}}\equiv k_{0}\pmod{p_{j}}\), \(d_{j}=\operatorname{ord}_{p_{j}}(2)\). Since \(p_{j}\equiv1\pmod{d_{j}}\), the condition modulo \(p_{j}\) is
\[
C\prod_{i\ne j}p_{i}\equiv a_{j}\pmod{d_{j}}.\tag{*}
\]
The old cofactor can be preserved by Dirichlet’s theorem by forcing all \(p_{i}\equiv1\) modulo a fixed \(\lambda_{C}\). The difficulty is \((*)\).

**One new prime is impossible for fixed \(C\) when \(u>1\).** For \(m=1\), \(n=Cp\), and modulo \(p\) the exponent satisfies \(Cp\equiv C\pmod{p-1}\). Hence \(2^{C}\equiv k_{0}\pmod p\), i.e. \(p\mid2^{C}-k_{0}\). For fixed \(C\) there are only finitely many such \(p\). This is the exact point where \(k_{0}=2^{s}\) is special: choosing \(C=s\) gives \(2^{C}=k_{0}\), so the condition is automatic. For \(k_{0}=6,10,12\), \(2^{C}=k_{0}\) has no integer solution.

**Sequential CRT reduces to a last-prime divisor problem.** Choose \(p_{1},\dots,p_{m-1}\) first. Their conditions \((*)\) can be arranged by choosing later primes in prescribed residue classes modulo \(d_{j}\) (Dirichlet). But for the last prime \(p_{m}\), \((*)\) involves only earlier primes:
\[
p_{m}\ \Big|\ 2^{\,C p_{1}\cdots p_{m-1}}-k_{0},
\]
and \(p_{m}\) must simultaneously lie in prescribed residue classes modulo \(\operatorname{lcm}(\lambda_{C},d_{1},\dots,d_{m-1})\). Dirichlet and Chebotarev produce infinitely many primes in fixed residue classes or fixed Frobenius conditions, but they do not produce a prime divisor of a *given fixed integer* in a prescribed class. That finite divisor set may avoid the class entirely.

**Simultaneous choice does not remove the problem.** For \(m\ge2\), \((*)\) is a simultaneous system in which the moduli \(d_{j}=\operatorname{ord}_{p_{j}}(2)\) depend on the primes themselves. Fixed-field Chebotarev does not apply: if \(\operatorname{ord}_{p}(2)\) ranged over a finite set, then \(p\mid2^{D}-1\) and \(k_{0}^{D}\equiv1\pmod p\) for bounded \(D\), so \(p\) would be bounded. For large \(p\), \(\operatorname{ord}_{p}(k_{0})\mid\operatorname{ord}_{p}(2)\) must grow. The case \(m=2\) is the excluded reciprocal-pair route; \(m\ge3\) is a higher cycle of the same type and was not closed.

Composite multipliers \(m\) composed of prime divisors of \(2^{n}-k_{0}\) do not fix this. One needs \(m\equiv1\pmod{X(n)}\) and \(m\equiv1\pmod{\operatorname{ord}_{q}(2)}\) for every \(q\mid m\) (in the \(t=1\) formulation). A subset-product/Davenport argument would need at least \(\gg X(n)\) available prime factors, whereas
\[
\omega(2^{n}-k_{0})=O\!\left(\frac{n}{\log n}\right),
\]
while for the seeds above \(X(n)\asymp n\). Size alone gives no unconditional subset.

## 6. Method attempted: algebraic identities and recursions

**Iteration \(N=2^{n}-k_{0}\) fails.** If \(n\in A(k_{0})\) and \(N=2^{n}-k_{0}\), then \(N\in A(k_{0})\) would require, for each odd \(p\mid n\), \(\operatorname{ord}_{p}(2)\mid N-n\). This is not implied by \(n\in A(k_{0})\). For \(k_{0}=6\), \(n=10669\), \(p=47\), \(\operatorname{ord}_{47}(2)=23\), but
\[
N-n\equiv9\pmod{23},
\]
so \(N\notin A(6)\). Direct modular checks also give \(2^{n}-k_{0}\notin A(k_{0})\) for the seeds \((10,16666)\) and \((12,3763)\).

**Perfect-power factorisation is too weak, and absent for \(6,10,12\).** If \(u=v^{e}\) and \(e\mid n-s\), then
\[
2^{\,n-s}-u=(2^{t})^{e}-v^{e},\qquad t=(n-s)/e,
\]
factors cyclotomically. Prime divisors from the primitive \(e\)-factor satisfy \(q\equiv1\pmod e\) (unless \(q\mid e\)). This only forces a fixed modulus \(e\), not \(X(n)\), and does not control \(\operatorname{ord}_{q}(2)\). For \(k_{0}=6,10,12\), \(u=3,5,3\) is not a perfect power, so even this limited factorisation is unavailable. For \(k_{0}=18\) (\(u=9\)) it explains the finite accident \(2473\), but not an iteration.

**Cyclotomic exact-order primes.** A prime divisor \(q\) of \(\Phi_{D}(2)\) has \(\operatorname{ord}_{q}(2)=D\), hence \(D\mid q-1\). To use this for adjoining to \(n\), one needs \(X(n)\mid D\) and \(q\mid\gcd(\Phi_{D}(2),2^{\,n\bmod D}-k_{0})\). For \(D=X(n)\) this gcd is \(1\) for the priority seeds, as computed above. Allowing \(D\) to be a multiple of \(X(n)\) is again the same unproved common-divisor problem.

**Prime powers.** Adjoining a prime already dividing \(n\) requires \(\operatorname{ord}_{p^{a+1}}(2)\mid n(p-1)\), a Wieferich-type lifting condition invisible to \(X(n)\). By §2, \(v_{p}\) is bounded for each fixed \(p\) when \(k_{0}>1\), so this route cannot give an infinite sequence by itself.

## 7. Exact obstruction

The direct prime-adjoining/CRT programme is blocked by the following unproved statement.

**Missing Admissible Prime Lemma.** Let \(k_{0}\in\{6,10,12\}\) (or any even \(k_{0}=2^{s}u\), \(u>1\)), and let \(n\in A(k_{0})\) be squarefree. There exists a prime \(q\) such that
\[
q\nmid n,\qquad q\mid2^{n}-k_{0},\qquad X(n)\mid q-1,
\]
and, for unboundedness, \(\operatorname{ord}_{q}(2)\) has a prime factor \(\ell\nmid nqL(n)\).

By §3 this lemma is necessary and sufficient for the next prime-adjoining step. No standard theorem supplies it:

- **Zsigmondy** applies to \(2^{m}-1\) or \(2^{m}+1\) (the cases \(u=1\) or \(u=-1\)), not to \(2^{m}-u\) with \(u>1\) not a perfect power of \(2\). For \(u=3,5\), \(2^{m}-u\) is not a Lucas sequence.
- **Dirichlet** gives infinitely many primes \(q\equiv1\pmod{X(n)}\), but the lemma needs such a prime dividing the fixed integer \(2^{n}-k_{0}\).
- **Chebotarev in a fixed extension** cannot fix \(\operatorname{ord}_{q}(2)\) or the discrete logarithm, because those must grow with \(q\) by \(k_{0}^{\operatorname{ord}_{q}(2)}\equiv1\pmod q\).
- **Counting** gives only \(\omega(2^{n}-k_{0})=O(n/\log n)\) distinct prime divisors, too few for a Davenport/subset-product guarantee modulo \(X(n)\asymp n\).

This is an obstruction to the proof strategy, not a disproof: for the seeds above an admissible prime \(>10^{9}\) (resp. \(>10^{8}\) for \(k_{0}=10\)) is not ruled out. It is simply not forced by any available unconditional argument found.

## 8. Conclusion and recommendations

**Verdict: blocked.** No direct unconditional proof was found that \(A(k_{0})\) is infinite for \(k_{0}=6,10,12\) or any other even \(k_{0}\) with odd part \(u>1\), without reciprocal prime pairs. The elementary \(2\)-adic and fixed-cofactor obstructions are rigorous; the remaining step is exactly the Missing Admissible Prime Lemma in §7.

If that lemma were proved, the induction in §3 would complete the proof immediately: starting from e.g. \(10669\in A(6)\), each admissible \(q\) gives a strictly larger squarefree element of \(A(6)\), \(X\) is nondecreasing, and the growth clause makes \(X\) unbounded, matching the assumed criterion.

Recommended next steps, in order:

1. Search for a seed/case where \(X(n)\) divides a fixed integer \(E\) arising from an algebraic factorisation (e.g. \(k_{0}=2v^{E}\)), and where prime divisors of the relevant cyclotomic factor also have controlled \(\operatorname{ord}_{q}(2)\).
2. Investigate prime divisors of \(2^{P}-k_{0}\) in prescribed residue classes modulo \(\operatorname{lcm}(X,\text{earlier orders})\) using resultant/cyclotomic estimates, rather than Dirichlet alone.
3. Extend computational chains for diagnostic cases such as \(k_{0}=18,34,50\) to see whether \(X\) ever returns to a small divisor after a jump; this would suggest a new invariant, but by itself would not be a proof.
4. Treat any \(m\ge3\) simultaneous-prime construction as a new cycle problem; the sequential CRT reduction in §5 shows it must overcome the same last-prime divisor obstruction.
