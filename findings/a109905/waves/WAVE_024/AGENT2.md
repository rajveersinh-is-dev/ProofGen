# A109905 Wave 24 Agent 2: Eliminating Cited $f_2,F_2$ Tables via Our Brun Sieve ($\kappa=2$)

Goal: replace Wave 23 Agent 3's cited DHR values $f_2(16)\ge0.82$, $F_2(8)\le1.22$ by closed-form bounds only. Zero-black-box here means: no DHR numerical tables, only the Lean-verified Brun inequalities named below, elementary $e,\log$ bounds, and explicit geometric/integral estimates.

## 1. Programme A — exact zero-black-box sifting limit

Take $(b,\delta)=(2,\tfrac14)$, $\kappa=2$. Correction on the $b$-term: $(e\delta/(2b))^{2b}=(e/16)^4=8.33\times10^{-4}$ is the $a_{2b}$ seed, **not** the ratio $\rho$. The block ratio (Lean: `brun_block_ratio_lt_one_at_quarter`, `brun_block_error_envelope`) is
$$
\rho\le e^{2\delta}\Bigl(\frac{e\delta}{2}\Bigr)^b=e^{1/2}\Bigl(\frac e8\Bigr)^2
=1.6487\times0.11545=0.19036<0.1904 .
$$
Wave 15's assembled envelope (via `brun_weighted_multi_block_error_le`, `inv_prod_one_sub_le_exp_two_sum`) gives $E(t)\le a_t/(1-\rho)$ with $a_t/a_{11}\le\rho^{\,t-11}$ and $a_{11}/(1-\rho)=E(11)<1$; i.e. $s_0\le11$, and for $t\ge11$,
$$
E(t)\le E(11)\rho^{\,t-11}\le\rho^{\,t-11}.
$$
Unweighted: $D=N^{1-\varepsilon}$, $z=D^{1/11}=N^{(1-\varepsilon)/11}$, values $\le M<N^2/4$. Every prime factor exceeds $z$, so
$$
\Omega(P_N(k))\le \frac{\log M}{\log z}<\frac{22}{1-\varepsilon}\le22
\qquad(\varepsilon<1/23,\ \text{large }N),
$$
i.e. $P_{22}$, completely black-box-free. This is the fallback if weights fail.

## 2. Programme B — Richert weights at $s=24$

$s=16,20$ are inadmissible zero-black-box: $s/2=8,10<11$, so $E(s/2)<1$ is unproved. Minimal admissible choice: $s=24$. Put $z=D^{1/24}$, $y=D^{1/2}$; then $\log y/\log z=12$, $\log D/\log z=24$. Errors:
$$
E(12)\le\rho=0.1904<0.20,\qquad
E(24)\le\rho^{13}=4.4\times10^{-10}<0.05 .
$$
Hence, with only our envelope,
$$
f_2^{\mathrm{Brun}}(24)=1-E(24)\ge0.999999999,\quad
F_2^{\mathrm{Brun}}(12)=1+E(12)\le1.1904,
$$
so $R:=F/f\le1.20$ safely. Richert weight for $z$-sifted $n$: $\lambda(n)=\sum_{p\mid n,\,p\le y}(1-\frac{\log p}{\log y})$, and pointwise $\Omega(n)\le\lambda(n)+\frac{\log X}{\log y}$ (factors $p>y$ contribute $\frac{\log p}{\log y}>1$ to the right side). Swapping sums, bounding each $p$-slice at level $D/p$ by the upper Brun sieve gives, for $\kappa=2$,
$$
\operatorname{avg}\lambda\le\kappa I(s)\,R,\qquad
I(s)=\int_1^{s/2}\Bigl(1-\frac{2v}{s}\Bigr)\Bigl(1-\frac{v}{s}\Bigr)\frac{dv}{v}
=\log\frac s2-\frac54+\frac3s-\frac1{s^2},
$$
so $I(16)=1.0126$ and $I(24)=1.3582$. Thus
$$
\operatorname{avg}\lambda\le2\times1.3582\times1.20\le3.26 .
$$
Also $\log X/\log y\le4/(1-\varepsilon)\le4.041$ for $\varepsilon\le0.01$ (large $N$), giving $\operatorname{avg}\Omega\le3.26+4.041=7.301<8$. Since $f_2^{\mathrm{Brun}}(24)>0$, the sifted main term is positive uniformly for large $N$; average $<8$ forces some $P_N(k)$ with $\Omega\le7$: uniform-in-$N$ $P_7$, zero tables. $P_6$ is **not** proved (bound $7.301>7$).

## 3. Honest comparison

Cited Wave 23: $P_7$ at $s=16$, $R\le1.22/0.82=1.488$, $I(16)=1.0126$, $\operatorname{avg}\Omega\le7.06<8$. Zero-black-box here: $P_7$ at $s=24$, $R\le1.20$, $I(24)=1.3582$, $\operatorname{avg}\Omega\le7.301<8$ — same integer $r$, margin $0.94\to0.70$, cost forced by $s/2\ge12$ vs. tabulated $8$. Unweighted zero-black-box is only $P_{22}$. Fixed-$N$ Iwaniec 1978 $P_2$ has stronger $r$ but is non-uniform in $N$, so not comparable to the uniform claim.

Zero-black-box Brun $(b,\delta)=(2,\tfrac14)$ gives $s_0\le11$, unweighted $P_{22}$.
At $s=24$: $E(12)<0.20$, $E(24)<0.05$, Richert gives uniform $P_7$ with no DHR tables.
Same integer $r$ as cited $P_7$, smaller margin; $P_6$/fixed-$N$ $P_2$ not claimed.