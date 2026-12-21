# A109905 Wave 30 Agent 1: Divisor-Pair Sumset Reformulation

Let $a(n)=R(n)=\#\{1\le k\le\lfloor n/2\rfloor:k(n-k)+1\text{ prime}\}$ for $n\ge2$, and $a(n)=0$ for $n<2$.

### 1. Exact equivalence

Put $m=n-k$; then $k\le\lfloor n/2\rfloor$ iff $k\le m$, so representations are exactly pairs $k\le m$, $k+m=n$, with $km+1$ prime. Hence
\[
a(n)>0\iff \exists k,m\ge1:\ k\le m,\ k+m=n,\ km+1\text{ prime}.
\]

If such a pair exists, put $p=km+1$. Then $p-n=(k-1)(m-1)\ge0$, so $p\ge n$, while $km\le\lfloor n^{2}/4\rfloor$ gives $p\le\lfloor n^{2}/4\rfloor+1$. Also $d=k\mid p-1$ and $d+(p-1)/d=k+m=n$. Conversely, if prime $p$ lies in that interval and $d\mid p-1$ satisfies $d+(p-1)/d=n$, sorting $d$ and $(p-1)/d$ as $k\le m$ gives $k+m=n$ and $km+1=p$ prime. Sorting is essential: $d$ need not be $\le\sqrt{p-1}$, but its complementary divisor is and has the same sum.

Edges: for $n=0,1$, $a(n)=0$, no $k,m\ge1$ sum to $n$, and the intervals $[0,1]$, $[1,1]$ contain no prime. For $n=2,3,4,5,6$, the values $km+1$ are respectively $2$; $3$; $4,5$; $5,7$; $6,9,10$. Thus $a(2),\dots,a(5)>0$ with counts $1,1,1,2$, while $a(6)=0$; indeed the only prime in $[6,10]$ is $7$, whose divisor sums are $7,5$, never $6$.

### 2. Discriminant and parity

For prime $p$, pairs $k+m=n$, $km=p-1$ are roots of $t^{2}-nt+(p-1)=0$, with discriminant $\Delta=n^{2}-4(p-1)=n^{2}-4p+4$. If a pair exists, $s=m-k\ge0$ gives $\Delta=s^{2}$, $s=n-2k\le n-2$, and $s\equiv n\pmod2$. Conversely, if $\Delta=s^{2}$ for integer $s\ge0$, then $s\equiv n\pmod2$; setting $k=(n-s)/2$, $m=(n+s)/2$ gives integers with $k\le m$, $k+m=n$, and $km=p-1$. Since $p>1$, $km>0$, hence $k\ge1$. In the stated $p$-interval, $\Delta\ge0$. Therefore
\[
a(n)=0\iff \forall\text{ prime }p\in[n,\lfloor n^{2}/4\rfloor+1],\quad n^{2}-4p+4\text{ is not a perfect square}.
\]

Also $p=km+1=(n^{2}+4-s^{2})/4$. For $n\ge2$, $s\in[0,n-2]$, $s\equiv n\pmod2$, this value is an integer $>1$, minimally $n$ at $s=n-2$, and $k=(n-s)/2$ is a bijection with representations. Hence $a(n)=0$ iff every such value is composite. For $n<2$ the $s$-range is empty, matching $a(n)=0$ vacuously.

### 3. Multiplicity and the divisor sum

Swap the finite sum over sorted pairs:
\[
\sum_{n\le X}R(n)
=\#\{(k,m):1\le k\le m,\ k+m\le X,\ km+1\text{ prime}\}.
\]
Group by $p=km+1$. Since $km\le (k+m)^{2}/4\le X^{2}/4$, only $p\le\lfloor X^{2}/4\rfloor+1$ occur. Writing $d=k\mid p-1$, $m=(p-1)/d$, the bijection $(k,m)\leftrightarrow(p,d)$ gives exactly
\[
\sum_{n\le X}R(n)=\sum_{\substack{p\text{ prime}\\p\le\lfloor X^{2}/4\rfloor+1}}\tau_X(p-1),
\]
where $\tau_X(N)=\#\{d\mid N:d\le\sqrt N,\ d+N/d\le X\}$.

For $N=p-1$, $f(d)=d+N/d$ is decreasing on $(0,\sqrt N]$. Thus $f(d)\le X$ iff $d$ is at least the smaller root of $d^{2}-Xd+N=0$. Define
\[
d_-(X,p)=\left\lceil\frac{X-\sqrt{X^{2}-4(p-1)}}2\right\rceil .
\]
Then $\tau_X(p-1)\ge1$ iff some divisor $d\mid p-1$ lies in $[d_-(X,p),\sqrt{p-1}]$. If $p\le X$, then $d=1$ always works, giving $n=1+(p-1)=p$. If $X<p\le\lfloor X^{2}/4\rfloor+1$, then $d=1$ fails and a divisor $d>1$ in that upper window is necessary; mere membership in the $p$-interval is insufficient, e.g. $X=10$, $p=23$ has divisor sums $23,13>10$.

**Summary:** $a(n)>0$ exactly when a prime in $[n,\lfloor n^{2}/4\rfloor+1]$ has $p-1$ split by a divisor pair summing to $n$.  
Equivalently, $a(n)=0$ iff $\Delta$ is never square, i.e. all parity-matched values $(n^{2}+4-s^{2})/4$ are composite.  
Summing multiplicity interchanges pairs with primes $p\le\lfloor X^{2}/4\rfloor+1$ and divisors $d\in[d_-(X,p),\sqrt{p-1}]$; $p\le X$ always contributes via $d=1$.