# A109905 Wave 16 · Agent 2: The Higher-Moment No-Go Theorem

**Setting.** Let $Y \ge 0$ be a random variable with $\mathbb E[Y]=1$, $\mathbb E[Y^2]\le c_2$, and $\mathbb E[Y^k]\le c_k$ for $3\le k\le m$, where $c_2>1$ and $c_k\ge c_2^{\,k-1}$. Write
$$I(c_2,\dots,c_m)=\inf\{\mathbb P(Y>0)\}.$$

**Theorem (PROVED).** $I(c_2,\dots,c_m)=1/c_2$, and the infimum is attained.

**Attainment (upper bound).** Let $Y_\star$ satisfy $\mathbb P(Y_\star=c_2)=1/c_2$ and $\mathbb P(Y_\star=0)=1-1/c_2$. Then
$$\mathbb E[Y_\star^k]=\tfrac1{c_2}c_2^k=c_2^{\,k-1}\quad(k\ge1),\qquad \mathbb P(Y_\star>0)=\tfrac1{c_2}.$$
In particular $\mathbb E[Y_\star]=1$, $\mathbb E[Y_\star^2]=c_2\le c_2$, and $\mathbb E[Y_\star^k]=c_2^{\,k-1}\le c_k$ for $k\ge3$ is *exactly* the hypothesis. Hence $Y_\star$ is admissible and $I\le 1/c_2$.

**Lower bound (Paley–Zygmund).** For any admissible $Y$, Cauchy–Schwarz gives
$$\mathbb E[Y]=\mathbb E[Y\mathbf 1_{\{Y>0\}}]\le\sqrt{\mathbb E[Y^2]\,\mathbb P(Y>0)},$$
so $\mathbb P(Y>0)\ge 1/\mathbb E[Y^2]\ge 1/c_2$. Therefore $I=1/c_2$, attained by $Y_\star$.

**No-go content.** The moments $k\ge3$ are never used: because $c_k\ge c_2^{k-1}$, the two-atom law $\{0,c_2\}$ is feasible for *every* $m$. No finite family of upper bounds on $\mathbb E[Y^2],\dots,\mathbb E[Y^m]$ can force $\mathbb P(Y>0)>1/c_2$. Note also that if an upper bound $\mathbb E[Y^2]\le c_2'<c_2$ is available, the same proof yields $1/c_2'>1/c_2$.

**Sieve instance.** Theorem PD-1D-BV gives $c_2=4$ (BV dispersion plus the 1D Selberg sieve at level of distribution $\theta=1/2$), hence $1/4=25.0\%$. Moment log-convexity (below) forces $c_3\ge c_2^2=16$; the dimension-3 Selberg value $c_3=32\ge16$ is compatible, so $\{0,4\}$ is admissible for all $m$.

**Escape routes.**

*(i) Lower vs. upper bounds on $\mathbb E[Y^2]$.* A *lower* bound on $\mathbb E[Y^2]$ is useless: Paley–Zygmund consumes only an upper bound. However, log-convexity,
$$\mathbb E[Y^2]^2=\mathbb E[Y^{1/2}Y^{3/2}]^2\le \mathbb E[Y]\,\mathbb E[Y^3]\le c_3,$$
shows $\mathbb E[Y^2]=c_2$ together with $c_3<c_2^2$ is impossible. Conversely, if $c_3<c_2^2$ then $\mathbb E[Y^2]\le\sqrt{c_3}<c_2$ and Paley–Zygmund gives $1/\sqrt{c_3}>1/c_2$. So a third-moment bound below $c_2^2$ helps only by certifying a smaller effective $c_2$.

*(ii) Lower $c_2$.* Any improvement $c_2<4$ (level of distribution $\theta>1/2$, or Chen-type switching) yields $1/c_2>1/4$ immediately.

*(iii) Bounded support $Y\le M$.* If $M\ge M\!:\,Y\le M$ then $\mathbb E[Y^2]\le M\,\mathbb E[Y]=M$; so $M<c_2$ forces $\mathbb E[Y^2]\le M$ and gives $1/M>1/c_2$ (and the two-atom law $\{0,M\}$ shows this is sharp). If $M\ge c_2$, the law $\{0,c_2\}$ remains admissible and bounded support adds nothing. (If $M<1$ no admissible $Y$ exists.)

*(iv) Non-moment input.* Anything else must be structural: Bonferroni on small $k$, switching-sieve weights $w_{n,k}$, or conditioning $Y$ on residue classes $n \bmod q$. Such constraints cut the admissible class below "finitely many moments", which is precisely the hypothesis under which the no-go theorem applies.

**Summary.** Paley–Zygmund gives $\mathbb P(Y>0)\ge1/c_2$ for every $Y\ge0$ with $\mathbb E[Y]=1$, $\mathbb E[Y^2]\le c_2$. Because $c_k\ge c_2^{k-1}$, the two-atom law $\{0,c_2\}$ matches every moment bound, so $1/c_2$ is exact for all $m$. Higher moment bounds are therefore powerless; only lowering the effective second moment or genuinely structural information can beat $25.0\%$ for A109905.