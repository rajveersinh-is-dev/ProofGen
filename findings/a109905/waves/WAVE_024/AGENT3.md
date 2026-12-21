**A109905 Wave 24 Agent 3: Can Richert κ=2 Push P7 to P6 or P5?**

Setting: $D=N^{0.99}$, $M=N^2/4$, $z=D^{1/s}$, $y=D^\alpha$, $s'=\log(D/y)/\log z=s(1-\alpha)$, and $w(k)=1-(1/\lambda)\sum_{z\le p<y}(1-\log p/\log y)$, $\kappa=2$. Test grid $\alpha\in\{0.50,0.60,0.65,0.70,0.75\}$, $s\in\{10,12,14,16,20\}$. Wave 23 used $(s,\alpha,\lambda)=(16,1/2,3.8)$ for uniform $P_7$.

**Exact algebra (i).** $I_{\rm bare}(s,\alpha)=\int_{1/s}^{\alpha}(1-t/\alpha)(2/t)\,dt=2(\log(s\alpha)-1+1/(s\alpha))$. Plain Richert feasibility is $\lambda>\lambda_{\min}:=RI_{\rm bare}$, $R:=F_2(s')/f_2(s)$, together with $\Omega(P_N(k))<\lambda+2/(0.99\alpha)$ on survivors; $0.99$ is forced by $4/0.99=4.0404$ at $\alpha=1/2$. Thus $P_r$ ($\Omega\le r$) requires $\lambda<B_r:=r+1-2/(0.99\alpha)$, equivalently $R<B_r/I_{\rm bare}$, with strict slack. The $2/(0.99\alpha)$ term is untouched by $\lambda$-optimisation and dominates at small $\alpha$.

**$\beta$-barrier.** Finite Richert $F_2(s')$ requires $s'>\beta_2\approx4.2665$ [CITATION_GAP: cited $\beta_2$]. Thus $\alpha=0.65,s=10$ gives $s'=3.5$ and $I_{\rm bare}=2.051$, but is inadmissible; $s=12$ gives $s'=4.2$, also inadmissible. $\alpha=0.75,s\le16$ gives $s'\le4.0$, inadmissible; only $s=20$ ($s'=5$) survives in the grid. $\alpha=0.70,s=14$ ($s'=4.2$) fails; $s=16$ survives.

Smallest admissible $s$ per $\alpha$ (largest bare allowance $B/I_{\rm bare}$; larger $s$ raises $I_{\rm bare}$):

| $\alpha$ | $s$ | $s'$ | $I_{\rm bare}$ | $B_6$ | $B_5$ | $R_{\max,P6}$ | $R_{\max,P5}$ |
|---|---|---|---|---|---|---|---|
|0.50|10|5.0|1.619|2.960|1.960|1.83|1.21|
|0.60|12|4.8|2.226|3.633|2.633|1.63|1.18|
|0.65|14|4.9|2.636|3.892|2.892|1.48|1.10|
|0.70|16|4.8|3.010|4.114|3.114|1.37|1.03|
|0.75|20|5.0|3.549|4.306|3.306|1.21|0.93|

**Tradeoff.** At fixed $\alpha$, raising $s$ raises $I_{\rm bare}\sim2\log s$ (e.g. $\alpha=0.65$: $2.051,2.365,2.636,2.876,3.284$ for $s=10,12,14,16,20$), lowering $R_{\max}=B/I_{\rm bare}$, while $f_2(s)\uparrow$ and $F_2(s')\downarrow$ should lower $R$ at uncited rates [CITATION_GAP]. Hence smallest admissible $s$ gives largest allowance, but often worst $R$ because $s'\approx4.8$–$5.0$ sits near $\beta_2$. Larger $s$ wins only if $R$ falls faster than $I_{\rm bare}$ rises; locating that optimum needs verified DHR tables.

**Wave-23 calibration (cited premise retained, flagged).** $s=16,\alpha=0.50,s'=8$, $f_2(16)\ge0.82$ [CITATION_GAP], $F_2(8)\le1.22$ [CITATION_GAP], so $R\le1.49$ [CITATION_GAP-dependent], $\lambda_{\min}\le3.59$, $\lambda=3.8$ works, $\Omega<7.8404<8$. At same $\alpha,s=16$, $P_6$ would need $R<2.960/2.409=1.23$, stricter than cited $1.49$; at $s=10$ allowance relaxes to $1.83$ but $s'$ falls $8\to5$, so the cited ratio cannot be transferred. That is the whole difficulty.

**Greaves / Halberstam–Richert Ch.10 second weight.** Optimising a second cutoff can only replace $I_{\rm bare}$ by $I_{\rm eff}\le I_{\rm bare}$ and $R$ by $R_G$, i.e. improve the penalty product $R_G I_{\rm eff}$, at fixed $2/(0.99\alpha)$. Required product is still $<R_{\max}$ above. $P_6$ is most permissive at $(\alpha,s)=(0.50,10)$: product $<1.83$, interval $1.619\cdot(\text{product})<\lambda<2.960$ — nonempty analytically iff product $<1.83$. $P_5$ is tightest: $(0.50,10)$ needs $<1.21$, $(0.65,14)$ needs $<1.10$, and $(0.75,20)$ needs $<0.93$, so under standard normalisation $R\ge1$ [CITATION_GAP] plain Richert already fails at $(0.75,20)$ because $I_{\rm bare}=3.549>B_5=3.306$, and Greaves must first erase $>7\%$ plus any $R$-excess. No $\kappa=2,u=2$ Greaves/DHR numerical constant is supplied in the brief; any claimed percentage gain would be fabricated [CITATION_GAP].

**Honesty audit (ii)/(iii).** (i) Exact here, conditional on cited $\beta_2$: $I_{\rm bare}$, $s'$, $2/(0.99\alpha)$, $B_r$, $R_{\max}$ arithmetic, $\beta$-admissibility. (ii) CITATION_GAP: every new $f_2(s),F_2(s'),R$, Greaves $I_{\rm eff}$; Wave-23 $f_2(16),F_2(8)$ remain cited premises, flagged above. (iii) Smallest justified $r$: $7$ only, uniform, conditional on those Wave-23 citations/hypotheses. $P_6$ is analytically closest at low $\alpha$/small admissible $s$, $P_5$ analytically open everywhere in the grid, but neither is justified without a table-verified bound $R<R_{\max}$ (resp. a Greaves product bound).

Summary: Richert optimisation does not reach $P_6/P_5$ on supplied data.
$\alpha=0.65,s=10$ is a $\beta$-trap; admissible points need $R$ below $0.93$–$1.83$ depending on $(\alpha,r)$.
Verdict: retain uniform $P_7$; $P_6/P_5$ await verified DHR/Greaves tables at $s'\approx4.8$–$5.0$.