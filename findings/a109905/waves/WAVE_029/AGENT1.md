**Project A109905, Wave 29 Agent 1: $6\mid N$ distance-$6r$ collisions and even-$N$ genus obstructions**

### 1. $N=6t$, distance $6r$

For $N=2m$, $P_{2m}(k)=m^2+1-(m-k)^2$. Hence, with $m=3t$ and $k=6j$,
$$
P_{6t}(6j)=9t^2+1-9(t-2j)^2=1+36j(t-j).
$$
For $0\le j\le j+r\le t$, direct expansion gives
$$
P_{6t}(6(j+r))-P_{6t}(6j)=36r(t-2j-r),
$$
since $(j+r)(t-j-r)-j(t-j)=r(t-2j-r)$. Put
$$
D=9t^2+1,\qquad M_r=D-9r^2,\qquad 
g_{j,r}=\gcd(P_{6t}(6j),P_{6t}(6(j+r))).
$$
The verified shift bound gives $g_{j,r}\mid144r^2M_r$, but the factor $r^2$ cannot generally be removed.

Let $q\mid r$ be prime. Since $q$ automatically divides the displayed difference,
$$
q\mid g_{j,r}\iff q\mid P_{6t}(6j)
\iff 36j(t-j)\equiv-1\pmod q
\iff 9(t-2j)^2\equiv D\pmod q.
$$
As $P_{6t}(6j)\equiv1\pmod{36}$, necessarily $q\nmid6$. Writing $s=t-2j$, the exact criterion is: $q\mid r$, $q>3$, and $9s^2\equiv D\pmod q$. Equivalently, either $(D/q)=+1$ and $3s\equiv\pm a\pmod q$ for some $a^2\equiv D\pmod q$, or $(D/q)=0$ and $s\equiv0\pmod q$. For fixed $j$, this congruence is sharp; $(D/q)\ne-1$ alone is only the existence condition for some residue $j\bmod q$. Also $q\nmid t$ is **not** necessary: if $q\mid t$, then $D\equiv1$ and the criterion becomes $6j\equiv\pm1\pmod q$; e.g. $t=14,r=7,j=1$ gives $P_{84}(6)=469=7\cdot67$.

By contrast, if $q\mid g_{j,r}$ and $q\nmid r$, then $q\nmid6$ forces $q\mid t-2j-r$, so $t-2j\equiv r\pmod q$ and
$$
0\equiv P_{6t}(6j)\equiv D-9r^2=M_r\pmod q.
$$
Thus every common prime divisor with $q\nmid r$ must divide $M_r$; primes dividing $r$ are precisely the exceptional mechanism.

The W28 example $t=12,r=7,j=2$ shows this sharply: $P_{72}(12)=721=7\cdot103$, $P_{72}(54)=973=7\cdot139$, so $g_{2,7}=7$. Here $M_7=856\equiv2\pmod7$, while $D=1297\equiv2\pmod7$, $(D/7)=(2/7)=+1$, $s=8$, and $9s^2\equiv2\pmod7$. Also $\gcd(r,t)=1$. Hence $7\mid g_{2,7}$ through the $r$-factor in $144r^2M_r$, despite $7\nmid M_7$.

### 2. Even $N=2m$, index $2j$

Now
$$
P_{2m}(2j)=m^2+1-(m-2j)^2=1+4j(m-j),
$$
so $P_{2m}(2j)\equiv1\pmod4$ always, and modulo $8$ it is $1$ if $j(m-j)$ is even, $5$ if $j(m-j)$ is odd. Since $j(m-j)$ is odd iff $m$ is even and $j$ is odd:
- $m$ odd, i.e. $N\equiv2\pmod4$: $P_{2m}(2j)\equiv1\pmod8$ for all $j$.
- $m$ even, i.e. $4\mid N$: $P_{2m}(2j)\equiv1\pmod8$ for $j$ even, and $\equiv5\pmod8$ for $j$ odd.

Let $n_a=\sum_{q\equiv a\,(8)}v_q(P_{2m}(2j))$. Modulo $4$, primes $q\equiv3\pmod4$ contribute $-1$, so $P\equiv1\pmod4$ iff $n_3+n_7$ is even: the number of $3\bmod4$ prime factors with multiplicity is even. Modulo $8$, $P\equiv1$ iff $n_3+n_7$ and $n_3+n_5$ are even, i.e. $n_3,n_5,n_7$ have the same parity; $P\equiv5$ iff $n_3+n_7$ is even and $n_3+n_5$ is odd. These are only total-parity constraints: e.g. $3\cdot7\equiv1\pmod4$ and $3\cdot5\cdot7\equiv1\pmod8$, so congruence alone excludes no individual residue class. Indeed $P_{14}(6)=49=7^2$ has $7\equiv3\pmod4$ occurring twice.

Representability is sharper per prime: any odd $q\mid P_{2m}(2j)$ satisfies $(m-2j)^2\equiv m^2+1\pmod q$, hence
$$
\left(\frac{m^2+1}{q}\right)\in\{0,1\},\qquad\text{never }-1.
$$
The zero case is exactly $q\mid m^2+1$ and $q\mid m-2j$. For $q\nmid2(m^2+1)$ and $m$ even, reciprocity gives $\bigl(\frac{m^2+1}{q}\bigr)=\bigl(\frac{q}{m^2+1}\bigr)=+1$ since $m^2+1\equiv1\pmod4$. For $m$ odd, write $m^2+1=2D_0$ with $D_0=(m^2+1)/2\equiv1\pmod4$; the condition is $(2/q)(q/D_0)=+1$, where $(2/q)=+1$ iff $q\equiv\pm1\pmod8$. Thus a $3\bmod4$ prime can occur only when this genus character allows it, and then with even total $3\bmod4$ multiplicity.

**Summary:** For $6\mid N$, $q\mid r$ divides the distance-$6r$ gcd iff $9(t-2j)^2\equiv9t^2+1\pmod q$; $M_r$ need not be divisible by $q$.  
For $q\nmid r$, a common prime divisor must divide $M_r$; $r$-primes are the sole exception.  
For even $N$, $P_{2m}(2j)\equiv1\pmod4$ forces even $3\bmod4$ multiplicity, while each prime obeys $\bigl(\frac{m^2+1}{q}\bigr)\ne-1$.