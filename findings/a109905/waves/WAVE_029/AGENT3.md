**Programme A — OEIS A109905, Wave 29 Agent 3: DHR $\kappa=2$ weighted sieves, Richert vs Greaves/Diamond–Halberstam**

**Normalisation (the factor-of-2 trap).** Put $D=N^{1-\varepsilon}$, $X=\max_kP_N(k)\le N^{2}/4=D^{\mu+o(1)}$, $\mu=2$, $u=\log D/\log z$ (DHR $s$), $z=D^{1/u}$, $\sigma:=u/\mu$, $\lambda:=\log X/\log z=\mu u=2u$. This $\sigma$ is the one in the verified $\varpi_{\mathrm{id,min}}(\sigma)=2\log(\sigma+1)+2$; conventions with $\sigma'=\mu u$ must rewrite that formula. Since $X\le D^{2+o(1)}$, $\alpha_{\max}=1$ for the Richert support $t\in[\alpha,1]$, $\alpha$ here being the weight parameter, not $\alpha_2$.

DHR usage requires $u\ge\beta_2+\eta$, $\beta_2\approx4.266450$ **[CITATION_GAP: Table 17.1]**, i.e. $\sigma\ge\beta_2/2+\eta\approx2.133$, $u_{\min}\approx4.266$ — not $u_{\min}=2\beta_2$, and not $\sigma_{\min}=\beta_2$. Also $\alpha_2\approx5.357727$ **[CITATION_GAP]** is the corresponding upper-function threshold. Neither follows from the DDE alone without DHR definitions/tables.

Exact companions: $\mathcal F_2(u)=1$, $\mathcal f_2(u)=0$ for $0\le u\le1$; $u\mathcal F_2'(u)=2\mathcal f_2(u-1)$, $u\mathcal f_2'(u)=2\mathcal F_2(u-1)$ for $u>1$. Normalised $\bar F_2=\mathcal F_2/u^2$, $\bar f_2=\mathcal f_2/u^2$ ($u\ge1$; $u^{-2},0$ for $u\le1$, so $\bar F_2(1)=1$, $\bar f_2(1)=0$) satisfy $u\bar F_2'=2[(1-1/u)^2\bar f_2(u-1)-\bar F_2]$ and the symmetric equation. $\beta_2$ is a quoted-bound threshold, not merely $\inf\{u:\mathcal f_2(u)>0\}$.

**Plain Richert + DHR.** With
$$J_2(u,\alpha)=\int_\alpha^1\frac{\mathcal F_2(u(1-t))}{\mathcal f_2(u)}\Bigl(1-\frac{\alpha}{t}\Bigr)dt,$$
ideal $\mathcal F_2(v)=v^2$, $\mathcal f_2(u)=u^2$ gives ratio $(1-t)^2$ and, at $\alpha=\tfrac12$, $J_2^{\mathrm{id}}\approx0.0076$. Real DHR inflates this by $\mathcal R_2(u,\alpha)=J_2/J_2^{\mathrm{id}}\ge1$ **[CITATION_GAP for values]**, decreasing in $u$, large near $\beta_2$. Effective Richert minimum is $\varpi_{\mathrm{id,min}}(\sigma)\mathcal R_2$ up to $o(1)$; $P_r$ needs this $<r+1$.

Ideal thresholds: $P_6$ needs $\sigma<e^{5/2}-1\approx11.18$ ($u<22.36$, consistent with Brun $u=22$, $\sigma=11$, $\varpi_{\rm id}=6.8847$); $P_5$ needs $\sigma<e^2-1\approx6.389$ ($u<12.78$); $P_4$ needs $\sigma<e^{3/2}-1\approx3.482$ ($u<6.96$). Minimising $\varpi_{\rm id}(u/2)\mathcal R_2(u)$ over $u>\beta_2$ gives optimum $u^*\approx8$–$10$, $\sigma^*\approx4$–$5$, $\varpi_{\rm id}\approx5.2$–$5.6$, product $\approx5.5$–$5.9$ **[CITATION_GAP: $\mathcal R_2(u^*)$ table]**. Hence plain Richert+DHR $\kappa=2$ yields **$P_5$, conditional on the DHR integral table**, and **not $P_4$**: for $u<6.96$, $\mathcal R_2$ growth defeats the ideal gain; for $u>12.78$, $\varpi_{\rm id}$ alone exceeds $6$.

**Greaves/Diamond–Halberstam weights.** Replacing $(1-\alpha/t)_+$ by optimised piecewise-linear/log $g(t)$ multiplies $\mathcal R_2$ by $\eta_g<1$ **[CITATION_GAP: exact $g$, $\eta_g$]**. Crossing $P_5\to P_4$ needs $\eta_g\lesssim5/5.7\approx0.88$ at the Richert optimum, beyond established gain once ideal optimisation limits are included; no full-integer gain to $P_4$ is established in Wave 29. Under Brun alone ($u=22$, $\varpi_{\rm id}=6.8847$), $P_6\to P_5$ would need $\eta_g<6/6.8847=0.872$ **[CITATION_GAP]**, in any case superseded by DHR $P_5$ above.

Gaps: $\alpha_2,\beta_2$, all $\bar F_2,\bar f_2$ values, $\mathcal R_2(u^*)$, exact Richert/Greaves theorem inequalities, and $\eta_g$ are **[CITATION_GAP]** here.

Summary: correct normalisation is $u>\beta_2$, $\sigma=u/2$, $\lambda=2u$.
Plain Richert+DHR $\kappa=2$ conditionally gives $P_5$, not $P_4$.
Greaves/DH improves margin only; $P_4$ remains unproved.