# Project A109905 — Wave 16, Agent 1
## Exact ideal-norm counting and the small-prime obstruction in $K=\mathbb Q(\sqrt{N^2+4})$

**Setting.** $D=N^2+4$, $K=\mathbb Q(\sqrt D)$, $\varepsilon=\tfrac{N+\sqrt D}{2}$, $\varepsilon'=\tfrac{N-\sqrt D}{2}$. Then $\varepsilon+\varepsilon'=N$, $\varepsilon\varepsilon'=-1$, $\varepsilon^2=N\varepsilon+1$ (**PROVED**, elementary). For $\alpha=a-b\varepsilon$ the field norm is $N_{K/\mathbb Q}(\alpha)=a^2-abN-b^2$, and $-N_{K/\mathbb Q}(k-\varepsilon)=k(N-k)+1=:P_N(k)$. **Regulator:** $\varepsilon\approx N$, hence $R=\log\varepsilon=\log N+O(N^{-2})$ (**PROVED**). *Caveat:* for even $N$ one may have $[\mathcal O_K:\mathbb Z[\varepsilon]]=2$; every norm statement below is a field-norm statement and is unaffected.

### 1. Forcing $|b|\ge 2$ below $N$ (**PROVED**)
Put $g(a)=a(N-a)+1$. For $b=1$, $N(\alpha)=-g(a)$; for $b=-1$, $N(\alpha)=g(-a)$. If $0\le a\le N$ then $g\ge1$ and $g\ge N$ for $1\le a\le N-1$; if $a\le-1$ or $a\ge N+1$ then $g\le-N$. Hence $|g(a)|\ge N$ unless $a\in\{0,N\}$, where $|g|=1$. So a prime $q=|N(\alpha)|$ with $|b|=1$ satisfies $q\ge N$. Since multiplication by $\varepsilon$ shifts $b\mapsto a-bN$, *every* associate is covered. **Conclusion:** any principal prime ideal of norm $q<N$ has $\min_m|b_m|\ge2$. No splitting hypothesis and no hypothesis "$q\mid P_N(k)$" is needed; the brief's $Q_{\text{small}}$ case is a corollary. (The Wave-15 correction $\gcd(b_0,b_1)=\gcd(a_0,b_0)=1$ is consistent with this: primitivity of the generator is what excludes small $b$.)

### 2. Range and the $a(N)=0$ criterion
For $1\le k\le N-1$, $P_N(k)=k(N-k)+1\in[N,\,N^2/4+1]$ (**PROVED**; max at $k=N/2$).
**Conjugation identity (PROVED):** $(k-\varepsilon)(N-k-\varepsilon)=P_N(k)=-N(k-\varepsilon)$, hence $N-k-\varepsilon=-(k-\varepsilon)'$.
**Correction to the brief:** $k$ and $N-k$ give **conjugate** ideals, not associates. So $(k-\varepsilon)$ and $(N-k-\varepsilon)$ coincide iff the ideal is ambiguous. Also $(k-\varepsilon)$ is principal by construction, so the phrase "is principal with generator $k-\varepsilon$" must read $\mathfrak q=(k-\varepsilon)$; and $P_N(k)$ need not be prime, so $\mathfrak q$ must be a *prime factor* of $(k-\varepsilon)$.
**Corrected criterion:** $a(N)=0$ iff no prime ideal $\mathfrak q$ of prime norm $q\in[N,N^2/4+1]$ equals $(k-\varepsilon)$ **or its conjugate** for some $k\le\lfloor N/2\rfloor$. The symmetry half is **PROVED**; the identification with $a(N)$ is **CANDIDATE** (inherited from Wave 15).

### 3. Counts, $X=N^2/4+1$
- **Split prime ideals, norm $\le X$:** $\sim X/\log X=\Theta(N^2/\log N)$ (**PROVED**, PNT, split density $1/2$, two ideals per split $q$).
- **$|b|=1$ elements, $|N|\le X$, modulo units:** $\Theta(N)$; the admissible $a$ form an interval of length $\sim\sqrt2\,N$ for each sign of $b$, halved by the unit action. **PROVED.** The brief's "$\lfloor N/2\rfloor$ up to symmetry" undercounts: $k\leftrightarrow N-k$ is conjugation, not association, and $|a|$ may exceed $N$.
- **All $\alpha$ up to associates, $|N(\alpha)|\le X$:** $\sim\frac{2R}{\sqrt D}X=\Theta(N\log N)$ (**PROVED**, residue formula). **Correction:** not $\Theta(N^2/\log N)$; the count is $\Theta(\sqrt X\log X)$.
- **Principal split prime ideals:** $\sim X/(h\log X)$ **CANDIDATE** (needs equidistribution over the $h$ classes; here $D$ grows with $X$, so Chebotarev errors are not uniform).
- **Ratio** $\rho=\dfrac{\Theta(N)}{X/(h\log X)}=\Theta\!\left(\dfrac{h\log N}{N}\right)$. Then $h\ge1$ gives $\rho\gg\log N/N$; Gauss $h\ll N\log N$ gives $\rho\ll(\log N)^2$; Siegel $h\gg N^{1-\delta}$ gives $\rho\gg N^{-\delta}\log N$. **PROVED** conditionally on the previous line, otherwise **CANDIDATE**.

### Summary
1. **PROVED:** $\min_m|b_m|\ge2$ for every principal prime ideal of norm $q<N$; $k\leftrightarrow N-k$ is conjugation; counts $\Theta(N)$, $\Theta(N^2/\log N)$, $\Theta(N\log N)$.
2. **CANDIDATE:** the exact $a(N)=0$ criterion and $\rho=\Theta(h\log N/N)$ rest on class equidistribution and Wave-15 identifications.
3. **OPEN:** an effective, unconditional link between $\rho$ and $h(D)$.