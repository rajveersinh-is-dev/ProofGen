**Project A109905 — Wave 28, Agent 1: Specialization to $6\mid N$ and Distance-$6r$ Coprimality**

Let $P_N(k)=k(N-k)+1$. We use the verified bound $\gcd(P_N(k),P_N(k+d))\mid d^2(N^2+4-d^2)$. For indices in the $6$-sublattice write $k=6j$, $d=6r$, so $0\le j\le j+r\le t$ for $N=6t$.

**1. Consecutive survivors: $r=1$**

Substitution gives $g_{j,r}\mid (6r)^2((6t)^2+4-(6r)^2)=144r^2(9t^2+1-9r^2)$, where $g_{j,r}=\gcd(P_{6t}(6j),P_{6t}(6(j+r)))$. Both entries are $36j(t-j)+1\equiv1\pmod{36}$, hence $\gcd(g_{j,r},144)=1$; Euclid's lemma therefore removes the factor $144$ entirely. For $r=1$ this is exactly $g_{j,1}\mid 9t^2-8=:M_1$, with no residual factor.

For general $r$, put $M_r=9t^2+1-9r^2$ and decompose $g_{j,r}=g^{(r)}g'$, where $g^{(r)}$ collects prime powers at $p\mid r$ and $\gcd(g',r)=1$. Valuations at $p\nmid r$ then give $g'\mid M_r$; the $r$-primary part $g^{(r)}$ is exactly what may fail to divide $M_r$. Only stripping $\gcd(r,t)$ is insufficient: $t=12,r=7,j=2$ gives $P_{72}(12)=721$, $P_{72}(54)=973$, $\gcd=7$, but $M_7=856$ is prime to $7$ and $\gcd(r,t)=1$. For $0<r\le t$, $M_r\ge1$; at $r=t$ only $j=0$ occurs and $M_t=1$.

**2. Symmetry and maximality**

The governing identity is $P_N(k+d)-P_N(k)=d(N-2k-d)$, so for $N=6t,d=6r$ the difference is $36r(t-2j-r)$. Thus the two entries are equal iff $\delta:=t-2j-r=0$, i.e. iff $6j$ and $6(j+r)$ are symmetric about $3t$. On the $6$-sublattice this is possible iff $t-r$ is even; then $j_0=(t-r)/2$ and both entries equal $3(t-r)\cdot3(t+r)+1=M_r$. Hence $g_{j_0,r}=M_r$: the stripped bound is attained as the common value exactly at central symmetry. The same identity explains why symmetry $k\leftrightarrow N-k$ of each individual value, not merely bound algebra, creates equality: reflected arguments are precisely pairs with midpoint $N/2$.

If $\delta\ne0$, the entries are $M_r-9\delta(\delta+2r)$ and $M_r-9\delta(\delta-2r)$; their difference is $36r\delta$, so they cannot both equal $M_r$. In the full lattice, $M_r=P_{6t}(3(t-r))$ always, the lower centrally symmetric entry; restricting that entry to $6\mathbb Z$ is exactly parity $t\equiv r\pmod2$. For example, $t=4,r=2,N=24,j_0=1$ gives $P_{24}(6)=P_{24}(18)=109=M_2$, the same saturation at larger separation.

For $r=1$ and $t$ odd, $j_0=(t-1)/2$ straddles the centre, and $9t^2-8$ is the maximum of $P_{6t}$ on $6\mathbb Z$, attained twice. If $t$ is even and $r=1$, no equal consecutive pair exists; the sublattice peak is the single central value $P_{6t}(3t)=9t^2+1$, whereas $M_1=9t^2-8$ remains the gcd bound. Checks: $t=5$ gives $P_{30}(12)=P_{30}(18)=217$; $t=9$ gives $P_{54}(24)=P_{54}(30)=721=7\cdot103$, while $\gcd(289,505)=\gcd(505,649)=\gcd(649,721)=1$.

**3. Prime-repetition graph, $r=1$**

Say $q$ hits $j$ if $q$ divides both $P_{6t}(6j)$ and $P_{6t}(6(j+1))$. Entries are $1\bmod6$, so $q\notin\{2,3\}$; subtracting entries gives $36(t-2j-1)$, hence a hit forces $2j\equiv t-1\pmod q$. Writing $P_{6t}(6j)=9t^2+1-9(t-2j)^2$ then gives $q\mid9t^2-8=M_1$. Conversely, if $q\mid M_1$ and $2j\equiv t-1\pmod q$, then $(t-2j)^2\equiv(t-2j-2)^2\equiv1\pmod q$, so $q$ hits $j$.

Thus every hitting prime divides $M_1$, a set of $\omega(M_1)\le\log_2(M_1)=O(\log t)$ primes; any other prime hits no consecutive pair at all. Equivalently, the prime-repetition graph on consecutive positions has all edge labels supported on prime divisors of $9t^2-8$. For fixed odd $q\mid M_1$, hits lie in the unique class $j\equiv2^{-1}(t-1)\pmod q$, giving at most $\lfloor(t-2)/q\rfloor+1\le t/q+1$ values $0\le j\le t-2$, and at most one if $q>t-2$. Summing over $q\mid M_1$, total hit incidences are at most $t\sum_{q\mid M_1}1/q+\omega(M_1)$; small admissible primes repeat periodically, but their labels are $O(\log t)$ in number.

Outside the union of these progressions, every consecutive gcd is $1$; when $t$ is odd the central pair is hit by every $q\mid M_1$, since both entries equal $M_1$. If $t$ is even, $q\mid M_1$ is necessary but not automatically sufficient within range: its residue class may miss $0\le j\le t-2$ when $q$ is large. For $t=9$, the only possible labels are $7$ and $103$; both occur at central $j=4$, and by the congruence no other consecutive pair is hit by either. For distance $6r$, a prime $q\nmid6r$ hitting a pair likewise forces $2j+r\equiv t\pmod q$ and $q\mid M_r$; only $r$-primary primes can escape this $M_r$-divisibility.

**Summary.** For $N=6t$, $r=1$ gcds divide $9t^2-8$ after the coprime factor $144$ is stripped.
For general $r$, gcds divide $r^2M_r$; the $M_r$-part is attained exactly by centrally symmetric pairs $2j=t-r$.
Consecutive prime repetitions use only $O(\log t)$ primes dividing $9t^2-8$, each confined to one residue class modulo $q$.