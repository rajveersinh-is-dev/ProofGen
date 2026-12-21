## A109905 Wave 25 Agent 2: zero-black-box Brun–Richert, $7.0819\to<7.0$?

Baseline, with $b=2,\ \delta=0.25,\ \alpha=0.50,\ s=22.083$, is
$$\overline{\mathfrak{om}}\le R I_{\rm bare}+\frac4{0.99}
 =1.0190\cdot2.9845+4.0404=7.0819,$$
where
$$I_{\rm bare}=\int_{1/s}^{1/2}(1-2t)\frac{2}{t}\,dt
 =2\log(s/2)-2+\frac4s=2.9845.$$
The flat excess $R-1=0.0190$, evaluated only at the worst case $u=s(1-\alpha)=11.04$, contributes $0.0190\cdot2.9845=0.0567$. Every saving below is measured against $0.0567$ or $4.0404$; overlapping savings are never added.

### 1. $D=N/(\log N)^4$: exact saving $0.0404$

Put $D=N/(\log N)^4$. Since $2^{\omega(d)}\le\tau(d)$,
$$\sum_{d\le D}2^{\omega(d)}\ll D\log D\sim \frac{N}{(\log N)^3}.$$
Against the scale $N/(\log N)^2$ the ratio is
$$\frac{D\log D}{N/(\log N)^2}\sim\frac1{\log N}\to0,$$
exactly as required. This is the purely combinatorial Brun–Richert remainder, so no arithmetic-progression distribution input at level $\sim N$ is being smuggled in. Also $\theta_N=\log D/\log N=1-4\log\log N/\log N\to1$, hence $4/\theta_N\to4$. The saving is
$$\Delta_1=\frac4{0.99}-4=0.0404,\qquad 7.0819\to7.0415.$$
Coupling changes $s_N\to s$ are $o(1)$ in $\limsup$; this gives asymptotic uniformity for large $N$, not a practical explicit $N_0$.

### 2. Use $E_u^+(s(1-t))$ inside the integral: saving $\ge0.0517$

For a prime divisor with $t=\log p/\log N$, the cofactor sees level $D/p$, i.e. $u(t)\to s(1-t)$, running from $\approx21$ down to $11.04$. Replacing $E_u^+(u(t))$ pointwise by its value at $11.04$ is valid but wasteful. Provided the proved bound is used through a monotone majorant — the only structural requirement — the integral bound is rigorous with no new table: only the two already-established step bounds, excess $\le0.001$ for $u\ge14.35$ and $\le0.0190$ for $u\ge11.04$, are needed.

Split at $t=0.35$, where $u=22.083\cdot0.65=14.354$:
$$I_{[1/s,0.35]}=2\log(0.35s)-4(0.35-1/s)=2.8717,\qquad I_{[0.35,1/2]}=0.1128.$$
Hence the excess integral is at most
$$2.8717(0.001)+0.1128(0.0190)=0.00287+0.00214=0.00501,$$
so $\Delta_2\ge0.0567-0.0050=0.0517$. About $96\%$ of $I_{\rm bare}$ lies where the excess is already $\le0.001$. No separate $S_j/T_j$ saving is claimed — this captures it — and the old fixed-$\alpha$ gain must not be double-counted.

### 3. Switch to $b=3$ for $t\le0.4$: total variable-$u$ saving $0.0544$

For $t\le0.4$, $u(t)\ge22.083\cdot0.6=13.2498>13.04$, so $b=3,\ \delta=0.25$ is admissible with excess $\le0.0005$, while $b,\delta$ enter only through $E_u^+$ and leave $I_{\rm bare}$ unchanged. Splitting the $p$-sum at $0.4$ and using $b=3$ left, $b=2$ right is pointwise legitimate. Now
$$I_{[1/s,0.4]}=2.9381,\qquad I_{[0.4,1/2]}=0.0464,$$
$$\text{excess}\le2.9381(0.0005)+0.0464(0.0190)=0.00147+0.00088=0.00235.$$
Thus $\Delta_{2\cup3}=0.0567-0.00235=0.0544$: §3 supersedes §2, adding only $0.0027$ incrementally, not a further $0.0544$.

Total: $\limsup\overline{\mathfrak{om}}\le7.0819-0.0404-0.0544=6.9871<7$; even §§1–2 alone give $6.9898$. So every large $S(N)$ contains an element with $\omega\le6$: $P_6$, zero-black-box, conditional only on the previously proved analytic $E_u$ majorants and the combinatorial remainder form.

**Summary:** $D=N/(\log N)^4$ rigorously saves $0.0404$ since $D\log D/(N/(\log N)^2)\sim1/\log N\to0$.
Variable $u=s(1-t)$ inside the integral saves $0.0517$, and the $b=3$ switch raises the total variable-$u$ saving to $0.0544$ (not additive).
Hence $\limsup\overline{\mathfrak{om}}\le6.9871<7$: zero-black-box $P_6$ uniformly for all large $N$.