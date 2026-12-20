# Project A109905 Wave 3 Agent 4  
## Multi-Prime Structured Families and Pairwise-Coprimality Consequences

Let \(P_n(k)=k(n-k)+1\), \(1\le k\le \lfloor n/2\rfloor\), and let \(\chi_q\) denote the Legendre symbol. I read \(a(n)=0\) as “no value \(P_n(k)\) is prime”; the multiplicity results below do not depend on that convention.

### 1. The family \(n=2\cdot 3^b\)

Put \(k=6j\), \(A=3^{b-1}\), and \(J=\lfloor A/2\rfloor=(3^{b-1}-1)/2\). Then
\[
P_n(6j)=36j(A-j)+1
= -36\left(j-\frac A2\right)^2+9^b+1.
\]
For \(q\nmid 6\), \(36\) is a nonzero square mod \(q\). Hence \(q\mid P_n(6j)\) for some \(j\) iff \(9^b+1\) is a square mod \(q\). The number of \(j\)-classes is \(0\) if \(\chi_q(9^b+1)=-1\), one if \(9^b\equiv -1\), and two otherwise. The period in \(b\) is \(\operatorname{ord}_q(9)\).

- \(q=5\): \(9\equiv-1\), order \(2\). If \(b\) is even, \(9^b+1\equiv2\), and \((2/5)=-1\); if \(b\) is odd, \(9^b+1\equiv0\). Thus \(5\) is dead exactly for even \(b\).
- \(q=7\): powers \(1,2,4\), order \(3\). \(x+1\) equals \(2,3,5\); only \(2\) is a square. Thus \(7\) is dead exactly when \(3\nmid b\).
- \(q=11\): powers \(1,9,4,3,5\), order \(5\). \(x+1\) equals \(2,10,5,4,6\); only \(5,4\) are squares. Thus \(11\) is dead exactly when \(b\bmod5\in\{0,1,4\}\).
- \(q=13\): powers \(1,9,3\), order \(3\). \(x+1\) equals \(2,10,4\); only \(10,4\) are squares. Thus \(13\) is dead exactly when \(3\mid b\).

Now require all four to be dead. The \(7\)-condition gives \(b\bmod3\in\{1,2\}\), while the \(13\)-condition gives \(b\bmod3=0\). These are incompatible. Therefore the requested set of residues \(b\bmod30\) is
\[
\boxed{\varnothing.}
\]
So no \(b\) makes \(\{5,7,11,13\}\) simultaneously immune. For every \(b\), at least one of \(7,13\) is live; for \(b\ge3\) the \(j\)-range is large enough to realize the relevant class. Thus a hypothetical zero \(n=2\cdot3^b\) cannot be explained by total small-prime immunity on the \(k=6j\) subsequence. It must be composite despite a live small prime. This is consistent with the known zeros \(b=1,3\).

### 2. The family \(n=2\cdot3^b5^c\), \(b,c\ge1\)

Let \(A=3^{b-1}5^c\), \(k=6j\), and \(J=\lfloor A/2\rfloor=(A-1)/2\). Modulo \(5\), since \(5\mid n\) and \(k\equiv j\),
\[
P_n(6j)\equiv 1-j^2 \pmod5.
\]
Thus \(5\nmid P_n(6j)\) exactly when \(j\bmod5\in R=\{0,2,3\}\). The survivor polynomial is
\[
S_{b,c}(j)=36j(3^{b-1}5^c-j)+1,\qquad j\bmod5\in R,\quad 1\le j\le J.
\]
If \(J=5M+s\), \(0\le s<5\), the exact survivor count is
\[
C=3M+\mathbf1_{s\ge2}+\mathbf1_{s\ge3}.
\]
For \(c\ge1\), \(A\equiv0\pmod5\), so \(J\equiv2\pmod5\), and
\[
C=\frac{3J-1}{5}=\frac{3^b5^c-5}{10}.
\]

For \(q=7,11,13\), set \(x=3^b5^c\). The same completing-square argument gives \(q\mid P_n(6j)\) for some \(j\) iff \(x^2+1\) is a square mod \(q\). The exact periodic rules are:
\[
\begin{array}{c|c|c|c}
q & \text{period in }(b,c) & \text{dead }x\bmod q & \text{live }x\bmod q\\\hline
7 & (6,6) & \{\pm2,\pm3\} & \{0,\pm1\}\\
11 & (5,5) & \{\pm1,\pm3,\pm4\} & \{0,\pm2,\pm5\}\\
13 & (3,4)\text{ i.e. }12 & \{\pm1,\pm2,\pm6\} & \{0,\pm3,\pm4,\pm5\}
\end{array}
\]
Here \(x=0\) never occurs, and “dead” means \(\chi_q(x^2+1)=-1\).

### 3. Exact multiplicity for \(n/2<p<n\)

**Theorem.** Let \(p\) be prime, \(n/2<p<n\). If \(p\mid P_n(k_1)\) and \(p\mid P_n(k_2)\) with \(1\le k_1<k_2\le n/2\), then
\[
\boxed{k_1+k_2=n-p.}
\]

**Proof.** The congruence \(p\mid P_n(k)\) is
\[
k^2-nk-1\equiv0\pmod p.
\]
The two distinct roots \(k_1,k_2\) of this monic quadratic satisfy \(k_1+k_2\equiv n\pmod p\). But \(3\le k_1+k_2\le n-1\), and \(0<n-p<n/2<p\). The only multiple of \(p\) in the interval \((k_1+k_2)-n\in[-n+3,-1]\) is \(-p\). Hence \(k_1+k_2=n-p\). ∎

A quadratic has at most two roots mod \(p\), and the interval \([1,n/2]\) has length \(<p\), so
\[
\#\{k\in[1,n/2]:p\mid P_n(k)\}\le2.
\]
If \(p\ge n\), the same root-sum argument gives \(k_1+k_2\equiv n\pmod p\) with \(0<k_1+k_2<n\le p\), impossible; for \(p=n\), \(P_n(k)\equiv1\pmod n\). Thus the count is at most \(1\).

For the exact two-root condition put \(s=n-p\). Two roots occur iff \(s^2+4\) has a square root \(d\bmod p\) with \(0<d<s\) and \(d\equiv s\pmod2\); then \(k=(s\pm d)/2\). Parity alone does not reduce the count: \(n=18,p=11,s=7\) gives \(k=2,5\). If \(s<3\), two roots are impossible. If \(s^2+4\) is a nonresidue, there are none; if it is \(0\), there is at most one double root. One root may occur when exactly one of the two residues lies in \([1,n/2]\).

### 4. Can this be combined with \(a(n)=0\)?

Only partially. The bound controls large prime divisors. If \(k<n/2\) and \(P_n(k)\) is composite, then \(P_n(k)\le n^2/4\), so not all prime factors can exceed \(n/2\); hence some prime \(p\le n/2\) divides it. Thus \(a(n)=0\) is fundamentally a small-prime covering statement, while the sharp bound above concerns \(p>n/2\). It is useful for uniqueness and collision tracking, but it does not by itself imply or refute \(a(n)=0\).

**Three-line summary**
- Simultaneous immunity of \(\{5,7,11,13\}\) is impossible: the \(7\)- and \(13\)-conditions conflict modulo \(3\), so the residue set is empty.
- For \(n=2\cdot3^b5^c\), the \(5\)-survivors are \(j\equiv0,2,3\pmod5\), with count \((3^b5^c-5)/10\) when \(c\ge1\), and \(q=7,11,13\) obey \(\chi_q((3^b5^c)^2+1)\) with periods \(6,5,12\).
- Pairwise multiplicity is at most \(2\) for \(n/2<p<n\) and at most \(1\) for \(p\ge n\), but this does not decide \(a(n)=0\).