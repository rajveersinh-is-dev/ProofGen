# A109905 · Wave 5 · Agent 4

## Horn I-bis: ramified primes and the non-Horn-I barrier

**Setting.** Let $N>54$ be a zero of A109905 with minimal covering prime set $Q$, partitioned into
$Q_{\mathrm{in}}=\{q\in Q: q\mid N\}$, $Q_{\mathrm{ram}}=\{q\in Q: q\mid N^{2}+4,\ q\nmid N\}$,
$Q_{\mathrm{out}}=\{q\in Q: q\nmid N(N^{2}+4),\ \bigl(\tfrac{N^{2}+4}{q}\bigr)=+1\}$,
with $\nu_q=2$ for odd $q\in Q_{\mathrm{in}}$, $\nu_2=1$ if $2\in Q_{\mathrm{in}}$, $\nu_q=1$ for odd $q\in Q_{\mathrm{ram}}$, and $\nu_q=2$ for $q\in Q_{\mathrm{out}}$.

### 1. The ramified block lies in $1 \bmod 4$

**Lemma 1.** *Every $q\in Q_{\mathrm{ram}}$ is odd and satisfies $q\equiv 1\ (\mathrm{mod}\ 4)$; hence $q\ge 5$.*

*Proof.* If $2\mid N^{2}+4$ then $N^{2}$ is even, so $N$ is even, so $2\mid N$ and $2\in Q_{\mathrm{in}}$; disjointness of the partition gives $2\notin Q_{\mathrm{ram}}$. Now let $q$ be odd in $Q_{\mathrm{ram}}$. Then $N$ is a unit mod $q$ and $N^{2}\equiv -4$, so $(N/2)^{2}\equiv -1$. Thus $-1$ is a quadratic residue mod $q$, which for odd primes forces $q\equiv 1\ (\mathrm{mod}\ 4)$. In particular $q\neq 3$; indeed $N^{2}+4\equiv N^{2}+1\in\{1,2\}\ (\mathrm{mod}\ 3)$ for every $N$, since squares mod $3$ are $0,1$. $\square$

### 2. Horn I-bis

**Lemma 2.** $2^{|Q_{\mathrm{in}}|}\le N$.

*Proof.* $\operatorname{rad}(N)=\prod_{q\in Q_{\mathrm{in}}}q$ divides $N$, and each factor is $\ge 2$, so $2^{|Q_{\mathrm{in}}|}\le \operatorname{rad}(N)\le N$ (with $N>54>0$). $\square$

**Lemma 3 (Horn I-bis).** $5^{|Q_{\mathrm{ram}}|}\le N^{2}+4$; a fortiori $2^{|Q_{\mathrm{ram}}|}\le N^{2}+4$.

*Proof.* The elements of $Q_{\mathrm{ram}}$ are distinct prime divisors of $N^{2}+4$, so $\prod_{q\in Q_{\mathrm{ram}}}q\le N^{2}+4$, and by Lemma 1 each factor is $\ge 5$. $\square$

**Corollary.** $|Q_{\mathrm{in}}|+|Q_{\mathrm{ram}}|\le \log_2 N+\log_5(N^{2}+4)=\bigl(1+\tfrac{2}{\log_2 5}\bigr)\log_2 N+o(1)\approx 1.8614\,\log_2 N+o(1)$.

*Proof.* Take logarithms: $\log_5(N^{2}+4)=2\log_5 N+\log_5(1+4N^{-2})=\frac{2}{\log_2 5}\log_2 N+o(1)$, and $2/\log_2 5=2\log 2/\log 5\approx 0.8614$. $\square$

### 3. Consequence: the $Q_{\mathrm{out}}$ block is unavoidable

Theorem J2 gives $|Q|\gg N^{1/5}/(\log N)^{8/5}$. Since
$\dfrac{N^{1/5}}{(\log N)^{8/5}}\Big/\log N=\dfrac{N^{1/5}}{(\log N)^{13/5}}\to\infty$,
the Horn I-bis budget is lower order, so
$$|Q_{\mathrm{out}}|=|Q|-|Q_{\mathrm{in}}|-|Q_{\mathrm{ram}}|\ \ge\ |Q|-1.862\log_2 N\ \gg\ \frac{N^{1/5}}{(\log N)^{8/5}}.$$
Thus dividing $N$ or $N^{2}+4$ supplies only $O(\log N)$ covering primes; all but $O(\log N)$ of them must satisfy $\bigl(\tfrac{N^{2}+4}{q}\bigr)=+1$.

### 4. CRT cost of $Q_{\mathrm{out}}$ (Wave 2 Horn II)

Let $q$ be odd and $\chi$ the Legendre symbol mod $q$. **Claim:** $\sum_{t\bmod q}\chi(t^{2}+4)=-1$. With $t=2u$ this is $\sum_u\chi(u^{2}+1)$; the count of pairs $(u,v)$, $v^{2}=u^{2}+1$, is $q-1$ (from $(u-v)(u+v)=-1$, $u-v\neq 0$), while it also equals $\sum_u\bigl(1+\chi(u^{2}+1)\bigr)=q+\sum_u\chi(u^{2}+1)$. Hence the sum is $-1$. If $Z=\#\{t:q\mid t^{2}+4\}=1+\chi(-1)$, then
$$\#\{t:\chi(t^{2}+4)=+1\}=\frac{q-Z-1}{2}=\begin{cases}(q-3)/2,& q\equiv 1\ (4),\\ (q-1)/2,& q\equiv 3\ (4).\end{cases}$$
For distinct odd primes $q_1,\dots,q_r$ and $M=\prod q_i$, the admissible $N\bmod M$ number $\prod_i c(q_i)$, with density
$$\prod_{i}\frac{q_i-\delta_i}{2q_i},\qquad \delta_i=\begin{cases}3,& q_i\equiv 1\ (4),\\ 1,& q_i\equiv 3\ (4),\end{cases}\quad=\ 2^{-r}\prod_i\Bigl(1-\tfrac{\delta_i}{q_i}\Bigr)=2^{-r}e^{-O(\sum 1/q_i)}.$$
Since $q_i\ge 5$, the density lies between $2^{-r}e^{-7.5\sum 1/q_i}$ and $2^{-r}$, and $\sum_i 1/q_i\le \sum_{p\le r\text{-th prime}}1/p=\log\log M+O(1)$; so the density is $2^{-r}(\log M)^{-O(1)}$: leading order $2^{-r}$, exactly matching Horn II. (If $2\in Q_{\mathrm{out}}$ it contributes at most one extra factor.)

### 5. Remaining constructive frontier for Programme B

Horn I-bis is a *cost*, not an obstruction. The exact remaining task is to produce: (i) a finite covering of $\{k\ge 1\}$ by classes $k\equiv c_q\ (\mathrm{mod}\ \nu_q)$ with $\nu_q\in\{1,2\}$ as above; and (ii) residues $a_q$ with $a_q\equiv 0$ ($Q_{\mathrm{in}}$), $a_q^{2}\equiv -4$ ($Q_{\mathrm{ram}}$), $\chi(a_q^{2}+4)=+1$ ($Q_{\mathrm{out}}$), such that the CRT class mod $\prod Q$ contains a zero $N>54$ with $Q$ minimal. The $Q_{\mathrm{in}}\cup Q_{\mathrm{ram}}$ part costs only $O(\log N)$ primes; what remains open is precisely the $Q_{\mathrm{out}}$ completion at density $2^{-r}$.

> **Summary.**
> 1. $Q_{\mathrm{ram}}\subseteq\{q\equiv 1\ (4)\}$, so $5^{|Q_{\mathrm{ram}}|}\le N^{2}+4$ and $|Q_{\mathrm{in}}|+|Q_{\mathrm{ram}}|\le 1.8614\log_2 N+o(1)$.
> 2. With Theorem J2, $|Q_{\mathrm{out}}|\gg N^{1/5}/(\log N)^{8/5}$: almost every covering prime must satisfy $\chi(N^{2}+4)=+1$.
> 3. Each such prime halves the CRT density, so Programme B's frontier is exactly the Horn II covering problem on $Q_{\mathrm{out}}$.