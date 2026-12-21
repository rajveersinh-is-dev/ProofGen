Programme B Report — A109905 Wave 31 Agent 2: General `survFactor n ≤ B` Bounds

### 1. Exact local factors and the ratio

For $n>1$, put $v_p=v_p(n)$. The 2-factor is absent (i.e. 1) if $v_2=0$, and is $2^{v_2-1}$ if $v_2\ge1$; the naive $2^{v_2-1}$ at $v_2=0$ would wrongly give $1/2$. For odd $p\mid n$ the factor is $(p-2)p^{v_p-1}$. Thus
`survFactor n = (2^{v_2-1} if v_2≥1 else 1) ∏_{p|n,p odd}(p-2)p^{v_p-1}`.

Every local factor is a positive integer, so each is $\le$ `survFactor n`. If `survFactor n` $\le B$ then: $2^{v_2-1}\le B$ when $2\mid n$; $3^{v_3-1}\le B$ when $3\mid n$; and $(p-2)p^{v_p-1}\le B$ for odd $p\mid n$. In particular $p\le B+2$ for $p\ge5$, $v_2\le1+\log_2 B$, $v_3\le1+\log_3 B$, and $v_p\le1+\log(B/(p-2))/\log p$.

Crucially exponents cancel in the ratio: $n/\text{survFactor }n=(2\text{ if }2\mid n\text{ else }1)\prod_{p\mid n,p\text{ odd}}p/(p-2):=R(\operatorname{supp}n)$. Hence $n\le B\cdot R(\operatorname{supp}n)$, and maximising $n$ at fixed survFactor means maximising $R$, not exponents. In particular $2$ and $3$ at exponent 1 are free in survFactor but contribute factors $2$ and $3$ to $R$; this is why primorial-like supports win over one large prime such as $6(B+2)$.

Let $k$ be the number of prime divisors $\ge5$. Since $\prod_{p\ge5,p\mid n}(p-2)\le B$, replacing them by the smallest $k$ such primes only lowers the left side; Chebyshev's $\theta(y)\sim y$ gives the $k$-th such prime $\ll\log B$. Also $R\le2\prod_{3\le p\le y}p/(p-2)$ for $y\ll\log B$ (with 2 omitted if $n$ odd, so this is generous), and $\log\prod_{p\le y}p/(p-2)=\sum_{p\le y}[2/p+O(p^{-2})]=2\log\log y+O(1)$ by Mertens' $\sum_{p\le y}1/p=\log\log y+O(1)$. Thus $R=O((\log\log B)^2)$ and $\max\{n:\text{survFactor }n\le B\}=O(B(\log\log B)^2)$.

Conversely, let $Y$ be maximal with $\prod_{5\le p\le Y}(p-2)\le B$; $\theta$ estimates give $Y\sim\log B$. Start with $n_0=6\prod_{5\le p\le Y}p$, then multiply by a power of 2, staying $\le B$, until survFactor $\in(B/2,B]$. This preserves $R\asymp(\log Y)^2\asymp(\log\log B)^2$, giving $n\gg B(\log\log B)^2$. Hence $\max\{n:\text{survFactor }n\le B\}=\Theta(B(\log\log B)^2)$.

### 2. The step $B=23$ to $B=31$

Local factors $\le31$ for $p\ge5$ are $3,5,9,11,15,17,21,27,29$ ($p=5,7,11,13,17,19,23,29,31$), except $5^2$ also gives 15; $7^2$ gives $35>31$. Three distinct primes $\ge5$ cost at least $3\cdot5\cdot9=135>31$, so at most two occur. Write $A=2^{v_2-1}$ (or 1), $C=3^{v_3-1}$ (or 1), and $P$ for the $p\ge5$ contribution. Solving $ACP\in[24,31]$ by prime factorisation (no brute force) gives attainable survFactor only $24,27,29,30$; $25,26,28,31$ do not occur.

Representatives below include free $2,3$ (local factor 1) where possible:
- 24: $2^4\cdot3^2=144$; $2^4\cdot3\cdot5=240$.
- 27: $2\cdot3^4=162$; $2\cdot3^3\cdot5=270$; $2\cdot3^2\cdot11=198$; $2\cdot3\cdot5\cdot11=330$; $2\cdot3\cdot29=174$.
- 29: $2\cdot3\cdot31=186$.
- 30: $2^2\cdot3^2\cdot7=252$; $2^2\cdot3\cdot17=204$; $2^2\cdot3\cdot5^2=300$; $2^2\cdot3\cdot5\cdot7=420$.

New singleton primes are $29,31$; new prime-power/composite supports are $3^4$ (factor 27), $2^4\cdot3^2$ and $2^4\cdot5$ (factor 24), $3^2\cdot11$, $3^3\cdot5$, $5\cdot11$, $2^2\cdot3^2\cdot7$, $2^2\cdot17$, $2^2\cdot5^2$, $2^2\cdot5\cdot7$ (factors 27–30).

Maximum at $B=31$: with $k$ distinct primes $\ge5$, $R\le6$ ($k=0$), $\le10$ ($k=1$, best $p=5$), $\le14$ ($k=2$, best $5,7$, with $2,3$ present), and $k\ge3$ is impossible. Apart from the exceptional support $\{2,3,5,7\}$, the next $k=2$ ratio is $\{2,3,5,11\}$: $R=110/9$, so $n\le31\cdot110/9<420$. For $\{2,3,5,7\}$, $\text{survFactor}=15\cdot2^{a-1}3^{b-1}5^{c-1}7^{d-1}\le31$ forces the extra product $\le2$, giving $n=210$ or ($a=2$) $420$. Thus $420$ (survFactor 30) is the unique maximum.

Under the same threshold comparison used at $B=23$ (outside $\{1,6,30,54\}$), exclusion to $B$ gives $|S|\ge(B+1)/2$ for a zero: $B=23\to12$, $B=31\to16$, $B=39\to20$, once exclusion to 39 is supplied.

### 3. Why this cannot finish A109905

Pushing $B$ to 31 excludes only $n\le420$ by survFactor; even $B=1000$ gives $\max n$ of order $1000(\log\log1000)^2$, at most tens of thousands, whereas Outcome A concerns $N>10^9$. To reach $n\approx10^9$ by survFactor alone would need $B$ in the millions, with an astronomical support table. Thus larger $B$ is incremental finite exclusion, not a resolution: it never bounds a putative zero with large survFactor/$|S|$.

Summary: (1) $\max\{n:\text{survFactor}\le B\}=\Theta(B(\log\log B)^2)$, driven by free $2,3$ and smallest odd primes.
(2) At $B=31$ the new survFactor values are $24,27,29,30$ and the unique maximiser is $n=420$.
(3) This raises the zero threshold from $|S|\ge12$ to $16$, but is only finite small-survFactor exclusion, far from Outcome A.