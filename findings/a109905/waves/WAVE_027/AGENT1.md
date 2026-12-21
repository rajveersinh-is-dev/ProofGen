**A109905 Wave 27 Agent 1: resultant identity for $\gcd(P_N(k),P_N(k+d))$**

Let $P_N(k)=k(N-k)+1$ and use $S(N)$ for the admissible indices, so $k\in S(N)$ implies $\gcd(P_N(k),N)=1$. Discovery class 2: elementary identity, new covering consequences.

### 1. Exact identity

Completing the square gives $4P_N(k)=N^2+4-(N-2k)^2$. Also $P_N(k+d)-P_N(k)=d(N-2k-d)$, whence $P_N(k+d)-P_N(k)+d^2=d(N-2k)$.-square and substitute:

$$
4d^2P_N(k)+(P_N(k+d)-P_N(k)+d^2)^2=d^2(N^2+4),
$$

an identity in $\mathbb Z[N,k,d]$. If $g\mid P_N(k)$ and $g\mid P_N(k+d)$, then $g$ divides their difference, the squared term is $d^4\bmod g$, while the identity gives $d^2(N^2+4)\bmod g$. Hence, for $N^2+4-d^2\ne0$,

$$
\gcd(P_N(k),P_N(k+d))\mid d^2(N^2+4-d^2).
$$

In particular, any prime $q$ dividing both values satisfies $q\mid d$ or $q\mid N^2+4-d^2$. Up to sign this is $\operatorname{Res}_k(P_N(k),P_N(k+d))=d^2(N^2+4-d^2)$; here $N^2+4$ is the discriminant of $k^2-Nk-1$. Modulo an odd prime $q$, $P_N(k)\equiv0$ says $(2k-N)^2\equiv N^2+4$, so a common root at distance $d$ forces $q\mid d$ or $N^2+4\equiv d^2\pmod q$.

### 2. Specialization and stripping

For $d=1$, $\gcd(P_N(k),P_N(k+1))\mid N^2+3$, independent of $k$; for $d=3$, it divides $9(N^2-5)$. For $d=2$, it divides $4N^2$, since $N^2+4-4=N^2$.

If $N$ is even and $k\in S(N)$, then $k$ is even and $P_N(k)$ is odd; otherwise $2\mid\gcd(P_N(k),N)$. Hence, if $k,k+2\in S(N)$, every prime divisor of the gcd would be $2$ or divide $N$, both impossible. Therefore
$\gcd(P_N(k),P_N(k+2))=1$: distance-two coprimality for even $N$.

More generally, for $d=2m$ and even $N$,
$g\mid4m^2(N^2+4-4m^2)=16m^2(N^2/4+1-m^2)$.
If $k,k+2m\in S(N)$, then $g$ is odd, so $16$ may be removed:
$g\mid m^2(N^2/4+1-m^2)$. Any prime dividing both $m$ and $N$ may likewise be stripped, since $\gcd(P_N(k),N)=1$.

When $6\mid N$, membership in $S(N)$ forces $6\mid k$: $2$ forces $k$ even, and $3\nmid P_N(k)$ forces $k\equiv0\pmod3$. For successive multiples $k=6j$, $d=6$, write $N=6t$. The raw bound is $g\mid36(N^2-32)=144(9t^2-8)$, and $\gcd(g,144)=1$ leaves $g\mid9t^2-8=9(N/6)^2-8$. For a gap $d=6r$, similarly $g\mid r^2(9t^2+1-9r^2)$.

Checks: for $N=6$, $S(N)=\varnothing$. For $N=54$, $S(N)=\{6,12,18,24\}$ and successive distance-six values $289,505,649,721$ are coprime in successive pairs. For $N=30$, $S(N)=\{12\}$ is vacuous. For $N=20$, non-$S$ values $P_{20}(4)=65$, $P_{20}(6)=85$ have gcd $5$, showing $\gcd(P_N(k),N)=1$ is essential. For $N=10$, $P_{10}(2)=17$, $P_{10}(4)=25$ are coprime although $4\notin S(10)$.

### 3. Covering corollary

Let $q\mid P_N(k)$ for $k\in S(N)$. If $q$ also divides $P_N(k+d)$, then $q\mid d^2(N^2+4-d^2)$ and $q\nmid N$. For $d=1$, repetition requires $N^2\equiv-3\pmod q$. For $d=2$, repetition is impossible for odd $q\nmid N$, and outright impossible in $S(N)$. For $d=3$ and $q\ne3$, repetition requires $N^2\equiv5\pmod q$; $q=3$ is exceptional through the factor $9$. For even $N$, distances $1$ and $3$ cannot occur inside $S(N)$ by parity. Equivalently, $q$ hits $k$ and $k+d$ only when the two roots modulo $q$ differ by $\pm d$, i.e. $N^2+4\equiv d^2\pmod q$, unless $q\mid d$. Thus primes cannot be reused across distance-two $S(N)$-edges, and across distance-six edges when $6\mid N$ must divide $9(N/6)^2-8$.

Summary: $4d^2P_N(k)+(P_N(k+d)-P_N(k)+d^2)^2=d^2(N^2+4)$ forces every common divisor into $d^2(N^2+4-d^2)$.
For even $N$, distance-two $S(N)$-values are coprime; for $6\mid N$, distance-six common divisors divide $9(N/6)^2-8$.
Hence small primes repeat at distances $1,2,3$ only under $N^2\equiv-3$, $q\mid N$, or $N^2\equiv5\pmod q$, with $q=3$ exceptional at distance three.