## A109905 Wave 17, Agent 4 — Programme B report

### 1. Local densities for $p+j^2=m^2+1$

Let $h(j)=m^2+1-j^2$ and $\chi(q)=\left(\frac{m^2+1}{q}\right)$ (Kronecker symbol, $\chi(q)=0$ iff $q\mid m^2+1$). For odd $q$ the congruence $j^2\equiv m^2+1$ has exactly $1+\chi(q)$ solutions, so $q-1-\chi(q)$ classes of $j$ are good and the ratio to the random count $q-1$ is $1-\chi(q)/(q-1)$:

- $\chi=+1$: $(q-2)/(q-1)$;
- $\chi=-1$: $q/(q-1)$;
- $q\mid m^2+1$: $1$.

So $S(m^2+1)=\prod_{q\ \text{odd}}(1-\chi(q)/(q-1))$ is **confirmed**. The claim $c_2=1$ always is **false**: $h(j)$ is odd iff $j\not\equiv m\ (2)$. For even $m$ exactly half the $j$ qualify (ratio $1$); for odd $m$ only $(m-1)/2$ of $m$ do, ratio $(m-1)/m$. All three known zeros have odd $m$, so $c_2=\tfrac23,\tfrac{14}{15},\tfrac{26}{27}$.

### 2. The $Q_{in}$ identity and the known zeros

For odd $p\mid m$: $m^2+1\equiv1\pmod p$, so $\chi(p)=(1/p)=+1$ and the factor is $(p-2)/(p-1)=\frac{1-2/p}{1-1/p}$, exactly the Survivor ratio $\prod_{p\mid m}\frac{1-2/p}{1-1/p}$.

Values $h(j)$ coprime to $m$ (escapes from $Q_{in}$):

| $2m$ | $m^2+1$ | escapes |
|---|---|---|
| 6 | $10=2\cdot5$ | $10=2\cdot5$ |
| 30 | $226=2\cdot113$ | $226=2\cdot113$, $217=7\cdot31$, $82=2\cdot41$ |
| 54 | $730=2\cdot5\cdot73$ | $730$, $721=7\cdot103$, $694=2\cdot347$, $649=11\cdot59$, $586=2\cdot293$, $505=5\cdot101$, $406=2\cdot7\cdot29$, $289=17^2$, $154=2\cdot7\cdot11$ |

($3\nmid 730-j^2$ iff $3\mid j$.) Every escape is composite, so $a(6)=a(30)=a(54)=0$.

### 3. Class-number link and size

Let $d$ be the fundamental discriminant of $\mathbb Q(\sqrt{m^2+1})$ and $\chi=\chi_d$. Then
$$\prod_{q}\Bigl(1-\frac{\chi}{q-1}\Bigr)=\frac{1}{L(1,\chi)\cdot C},\qquad C=\prod_q\frac{1-\chi(q)/q}{1-\chi(q)/(q-1)}$$
with $C$ absolutely convergent (factors $1+O(q^{-2})$). The sign is **the same** as in $L(1,\chi)^{-1}=\prod(1-\chi/q)$: $1-\chi/(q-1)$ and $1-\chi/q$ are both positive for $\chi=+1$ and both $>1$ for $\chi=-1$. Hence
$$S=\frac{c_2}{C\,L(1,\chi_d)}=\frac{c_2\sqrt d}{2\,h(d)\log\varepsilon_d\,C}.$$
Since $L(1,\chi)\ll\log d$ unconditionally (and $\ll\log\log d$ on GRH), $S\gg1/\log m$ ($\gg1/\log\log m$ on GRH); since $h\ge1$, $S\ll\sqrt d/\log\varepsilon\ll m/\log m$. Forcing $S\ll(\log\log m)^{-2}$ requires $h(d)\log\varepsilon_d\gg m(\log\log m)^2$, i.e. an anomalously large class number times regulator. Numerically $S(6)\approx0.45$ ($h(40)=2$, $\varepsilon=3+\sqrt{10}$, $C\approx1.29$); for $m=15,27$, $S\approx1.34/h(904)$ and $\approx4.7/h(2920)$, i.e. of order $0.3$–$1$.

**Summary.** The local factors are $1-\chi(q)/(q-1)$, with a $2$-adic correction $(m-1)/m$ for odd $m$. The $p\mid m$ factor reproduces the Survivor ratio exactly, and all escapes are composite at $N=6,30,54$. $S\asymp1/L(1,\chi_d)$: small $S$ demands large $h\log\varepsilon$.