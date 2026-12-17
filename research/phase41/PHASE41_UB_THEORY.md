# Phase 41 (S1) — UB Theory: Bad Sets, the Multiplicity Obstruction, and the Correct Tail Form

**Status.** Research theory note only. No Lean files were edited. Nothing here
proves `FinMainHyp`, `TailAbsHyp`, sector density, or Erdős 479 for any $k$.
Tags: **[PROVED]** = elementary proof given here, **[MODEL]** = tower/product
model of Phase 40, **[COMPUTED]** = §8 script output, **[OPEN]** = no known
unconditional proof, **[GRH-CONDITIONAL]** = would follow from Hooley/GRH
Chebotarev input, **[LEAD-FORM]** = schematic form for the lead's Lean.

**Deliverables.** This file;
`research/phase41/computational/phase41_ub_check.py` (+`.json`, stdlib only,
$X=2\cdot10^5$, $\pi(X)=17984$).

**Scope.** Base $4$, $k$ fixed in the Phase 40 five
$k\in\{36,18,10,6,-30\}$ unless otherwise flagged; $|k|\ge6$, $k\ne0,\pm1$.
Universe $U_X=\{p\le X: p\text{ odd prime},\ p\nmid k\}$, $t_p=(p-1)/2$.
The $j=2$ sector in the lead's $t$-formulation is
$\{p\in U_X: J_4(p)=J_k(p)=1\}$ (§1), and
$\#\text{sector}=\sum_{m,n\ge1}\mu(m)\mu(n)M_{m,n}(X)$ (finite sum).

## 0. Verdict

> **1. Bad sets must be separate.** Use
> $\mathrm{Bad4}_\ell=\{p\in U_X:\ell\mid J_4(p)\}$ and
> $\mathrm{Badk}_\ell=\{p\in U_X:\varepsilon_k(p)\wedge\ell\mid J_k(p)\}$
> (equivalently $\ell\mid t_p\wedge a^{t_p/\ell}\equiv1$, §1).
> Then $\ell\mid m\Rightarrow M_{m,n}\text{-set}\subseteq\mathrm{Bad4}_\ell$ and
> $\ell\mid n\Rightarrow M_{m,n}\text{-set}\subseteq\mathrm{Badk}_\ell$.
> The union $\mathrm{Bad}_\ell=\mathrm{Bad4}_\ell\cup\mathrm{Badk}_\ell$ is
> the sector-failure set. **[PROVED §1]**
>
> **2. Clean per-$\ell$ UB does NOT imply TailAbsHyp.** The summed bound
> $\sum_{\ell>y_0}\#\mathrm{Bad}_\ell\le\varepsilon\pi(X)$ (from pointwise
> $\#\mathrm{Bad}_\ell\ll\pi(X)/\ell^2$ for $\ell\le\sqrt X\log X$, plus the
> unconditional large-$\ell$ union bound) does **not** imply
> $\sum_{(m,n):\max>y_0}M_{m,n}\le(\delta/2)\pi(X)$, nor even its squarefree
> restriction. §4 gives an abstract countermodel satisfying the per-$\ell$
> bounds (even $\sum\#\mathrm{Bad}_\ell/\pi(X)\to0$) with
> $\text{TailSq}/\pi(X)\to\infty$: one prime $p$ with
> $J_4(p)=\prod_{i\le r}\ell_i$ lies in $r$ sets $\mathrm{Bad}_{\ell_i}$ but
> contributes $2^r-1$ squarefree pairs. Pair/composite-level input, absent
> from per-$\ell$ UB, is what rules this out arithmetically. **[PROVED §4]**
>
> **3. Cauchy–Schwarz + elementary divisor moments do not repair this.**
> $\sum_p\tau(t_p)^2\ll\pi(X)(\log X)^A$ ($A>0$ fixed) + per-$\ell$ UB gives
> only $\text{Weighted}\ll\pi(X)(\log X)^{(A+1)/2}/\sqrt{y_0}$ by CS, and
> §4.3 sketches an abstract model satisfying UB + that moment bound with
> weighted sum $/\pi(X)\to\infty$. A sharp bounded $J$-moment would close
> CS, but proving it is composite-level Chebotarev strength, not elementary.
> **[PROVED §4, quantified]**
>
> **4. Corrected TailAbs$'$ (squarefree) IS implied by weighted UB$'$.**
> Replace TailAbsHyp by $\text{TailAbsSqHyp}$: sum only over squarefree
> $(m,n)$ with $\max>y_0$ (the $\mu(m)\mu(n)\ne0$ terms; sufficient for the
> lead's identity split, strictly weaker than the original). Then
> $\text{TailAbsSq} \le \text{FiniteSmoothTail} + \tfrac12\sum_{\ell>y_0}
> (W4_\ell+Wk_\ell)$ where $W$ is the *product-weighted* Bad sum
> ($w(p)=2^{\omega(J_4)}2^{\omega(J_k)}$). So the exact sufficient UB for
> the Möbius route is **WUB$'$** (§5.2), not UB1. WUB$'$ is GRH-strength
> and $[OPEN]$ unconditionally; it is essentially TailAbsSq regrouped by
> rough prime factors. **[PROVED derivation §5.2, modulo WUB$'$ + finite
> Chebotarev for the smooth part]**
>
> **5. Recommended weaker route (UB1 suffices).** Bypass the Möbius tail:
> $\text{sector}=\text{FinPass}_{y_0}\setminus\bigcup_{\ell>y_0}
> \mathrm{Bad}_\ell$, so
> $\#\text{sector}\ge\#\text{FinPass}_{y_0}-\sum_{\ell>y_0}
> (\#\mathrm{Bad4}_\ell+\#\mathrm{Badk}_\ell)_{\ell\le Z_X}
> -\#\{\text{large-}\ell\text{ union}\}$.
> Here UB1 (summed, intermediate $\ell$) + unconditional large-$\ell$
> $\Phi_d$ bound + finite Chebotarev for FinPass suffice; no multiplicity,
> no moments, no weights. If the lead can change the Lean implication from
> identity-split to this union bound, this is the correct TailAbs$'$
> in UB1 form (§5.4). If the identity split is retained, posit
> TailAbsSqHyp/WUB$'$, not TailAbsHyp-from-UB1. **[PROVED §3, §5.4]**
>
> **6. FinMainHyp is unconditional modulo (finite) Chebotarev.**
> For each fixed $(m,n)$, $M_{m,n}(X)\sim c_{m,n}\pi(X)$ with
> $c_{m,n}=1/[K_{m,n}:\mathbb Q]$,
> $K_{m,n}=\mathbb Q(\zeta_{2\operatorname{lcm}(m,n)},4^{1/2m},k^{1/2n})$.
> Finite sum over $m,n\le y_0$: error $o(\pi(X))$, no rate needed.
> $\delta(y_0)=\sum_{m,n\le y_0}\mu\mu c_{m,n}\to\delta_{k,2}>0$
> (absolute convergence, §6), so some fixed $y_0$ gives FinMainHyp with
> $\delta=\delta_{k,2}/2$. This is a true unconditional theorem
> mathematically (Chebotarev density theorem), but **absent from Mathlib**
> (Phase 40 S3: 0 hits), so it is not dischargeable in Lean today.
> Tail/UB is the sole genuinely GRH-strength input. **[PROVED §6 modulo
> cited Chebotarev + Phase 40 local factors]**

## 1. Indices and Bad sets [PROVED]

Fix $p\in U_X$, $a\in\{4,k\}$, $N=p-1=2t_p$, $\operatorname{ord}_p(a)=
\operatorname{ord}(a\bmod p)$ in $\mathbb F_p^\times$ ($a\not\equiv0$),
$j_a(p)=N/\operatorname{ord}_p(a)\in\mathbb Z_{\ge1}$ (the index).
Since $4^{t_p}=2^{p-1}\equiv1$, $\operatorname{ord}_p(4)\mid t_p$ and
$j_4$ is always even; set $J_4(p)=j_4/2=t_p/\operatorname{ord}_p(4)$.
For $k$: set $\varepsilon_k(p)=1$ if $k^{t_p}\equiv1$ (equivalently
$\operatorname{ord}_p(k)\mid t_p$, $2\mid j_k$, i.e. $(k/p)=+1$) and $0$
otherwise; if $\varepsilon_k=1$ set $J_k(p)=j_k/2=t_p/\operatorname{ord}_p(k)$,
else $J_k$ undefined (in predicates always conjoin $\varepsilon_k$; never
use the sentinel "$m\mid0$" — see §9 traps).

**Lemma 1.1 (divisibility = power condition).** For $m\ge1$, $a=4$ or $k$:
$$
m\mid t_p\ \wedge\ a^{t_p/m}\equiv1\pmod p
\iff \varepsilon_a(p)\wedge m\mid J_a(p),
$$
($\varepsilon_4\equiv1$).
*Proof.* $a^{t/m}\equiv1\iff\operatorname{ord}\mid t/m$.
$\operatorname{ord}\mid t/m\iff 2m\mid 2t/\operatorname{ord}=j_a
\iff m\mid j_a/2$ (with $2\mid j_a$ forced); conversely
$m\mid J_a\Rightarrow2m\mid j_a\mid2t\Rightarrow m\mid t$. ∎

Consequently, with $M_{m,n}(X)$ as in the brief,
$M_{m,n}$-set $=\{p\in U_X: m\mid J_4(p)\wedge\varepsilon_k(p)\wedge
n\mid J_k(p)\}$, and
$\sum_{m\mid J_4}\mu(m)=[J_4=1]$,
$\sum_{n\mid J_k}\mu(n)=[\varepsilon_k\wedge J_k=1]$, giving the double
Möbius identity for $\#\{p:J_4=J_k=1\}$, i.e. the Phase 40 sector
($\operatorname{ord}_p4=\operatorname{ord}_pk=t_p$).

**Definition 1.2 (Bad sets, separate form — the form that makes derivation work).**
For prime $\ell\ge2$:
$$
\begin{aligned}
\mathrm{Bad4}_\ell(X)&=\{p\in U_X:\ell\mid t_p\wedge
4^{t_p/\ell}\equiv1\}=\{p:\ell\mid J_4(p)\},\\
\mathrm{Badk}_\ell(X)&=\{p\in U_X:\ell\mid t_p\wedge
k^{t_p/\ell}\equiv1\}=\{p:\varepsilon_k\wedge\ell\mid J_k(p)\},\\
\mathrm{Bad}_\ell(X)&=\mathrm{Bad4}_\ell\cup\mathrm{Badk}_\ell .
\end{aligned}
$$
For odd $\ell$, $\ell\mid J_a\iff\ell\mid j_a\wedge2\mid j_a$.
*Remark (new vs Phase 40).* Phase 40's $\mathrm{Bad}_\ell$ was
$\{\ell\mid p-1,\ a^{(p-1)/\ell}\equiv1\}=\{\ell\mid j_a\}$ (no $2\mid j_a$).
For $a=4$ the two agree for odd $\ell$ ($j_4$ always even); for $k$,
$\mathrm{Badk}_\ell^{\text{new}}=\mathrm{Badk}_\ell^{\text{old}}\cap
\{\varepsilon_k\}$, a density factor $1$ if $k\in(\mathbb Q^\times)^2$,
$1/2$ otherwise (tower model; §8 COMPUTED: $k=36$ full, $k=18,10,6,-30$
half, to $\le1\%$ at $\ell=3,5$). Upper bounds $\ll\pi(X)/\ell^2$ are
unaffected ($c_k\le1$); the new form is the one with
$ M_{m,n}\subseteq\mathrm{Bad}$ inclusions below, because $M$ sees $J$, not $j$.

**Lemma 1.3 (inclusions).** If prime $\ell\mid m$ then
$\{p:m\mid t_p,\,4^{t_p/m}\equiv1\}\subseteq\mathrm{Bad4}_\ell$; hence
$M_{m,n}$-set $\subseteq\mathrm{Bad4}_\ell$. Dropping one coordinate,
$M_{m,n}\le\#\{p:m\mid t_p,4^{t_p/m}\equiv1\}$ and
$M_{m,n}\le\#\{p:n\mid t_p,k^{t_p/n}\equiv1\}$ separately. Similarly
$\ell\mid n\Rightarrow M_{m,n}\text{-set}\subseteq\mathrm{Badk}_\ell$.
*Proof.* $\ell\mid m\mid J_4$ (Lemma 1.1); in exponents
$4^{t/\ell}=(4^{t/m})^{m/\ell}$. ∎

No joint ("$\ell\mid m$ and $\ell\mid n$") Bad set is needed for the
Möbius tail: the $4$-condition is controlled by $m$, the $k$-condition
by $n$ separately. The joint union $\mathrm{Bad}_\ell$ is used only in
the union route (§3), where sector failure at $\ell$ is
$\ell\mid J_4$ **or** $\ell\mid J_k$.

**Model densities [MODEL].** For odd $\ell$ (away from finitely many
entanglements $\ell\mid2k$ etc.):
$\#\mathrm{Bad4}_\ell\sim\pi(X)/(\ell(\ell-1))$,
$\#\mathrm{Badk}_\ell\sim c_k\pi(X)/(\ell(\ell-1))$,
$c_k=1_{[k]=1\in\mathbb Q^\times/(\mathbb Q^\times)^2}+\tfrac12
1_{[k]\ne1}$; joint $\sim c_k\pi/((\ell-1)\ell^2)$;
$\#\mathrm{Bad}_\ell\sim\pi(X)[(1+c_k)\ell-c_k]/[\ell^2(\ell-1)]
\asymp\pi(X)/\ell^2$. (Phase 40's $(2\ell-1)/(\ell^2(\ell-1))$ is the
$c_k=1$ case.) Summed tail $\sum_{\ell>y_0}\asymp\pi(X)/y_0$.

## 2. The identity split and per-prime pair counts [PROVED]

For $p\in U_X$ let $D_a(p)=\{d\ge1:\varepsilon_a\wedge d\mid J_a\}$
($D_k=\varnothing$ if $\varepsilon_k=0$), $D_a^{\mathrm{sqf}}$ its
squarefree part. Then $|D_a^{\mathrm{sqf}}|=2^{\omega(J_a)}$ if
$\varepsilon_a$, else $0$; write $w_4,w_k,w=w_4w_k$ for these counts
($w_4$ always, $w_k$ includes $\varepsilon_k$). Swapping sums:
$$
\sum_{m,n}M_{m,n}=\sum_p|D_4||D_k|,\qquad
\sum_{\mathrm{sqf}\,(m,n)}M_{m,n}=\sum_p w(p),
$$
$$
\text{TailSq}_{y_0}:=\sum_{\substack{\mathrm{sqf}\,(m,n)\\\max>y_0}}M_{m,n}
=\sum_p\Big(w_4w_k-\#\{m\in D_4^{\mathrm{sqf}}:m\le y_0\}
\#\{n\in D_k^{\mathrm{sqf}}:n\le y_0\}\Big).
$$
Also $\text{TailSq}_{y_0}\le\sum_p\big(A_4(p)w_k(p)+w_4(p)A_k(p)\big)$
where $A_a(p)=\#\{d\in D_a^{\mathrm{sqf}}:d>y_0\}$.
The signed tail in the sector identity is
$\sum_{\max>y_0}\mu(m)\mu(n)M_{m,n}$, and $\mu(m)\mu(n)=0$ off squarefree
pairs, so
$\big|\text{signed tail}\big|\le\text{TailSq}_{y_0}\le
\text{TailAll}_{y_0}$ (original TailAbsHyp sum over *all* $m,n$).
**Hence TailAbsSqHyp (§5.1) suffices for the lead's split, and TailAbsHyp
implies it trivially (subset of nonnegative terms); the converse is
false in general** — non-squarefree divisors contribute
$\tau(J)/2^{\omega(J)}$-fold multiplicity (COMPUTED §8:
$\text{TailAll}/\text{TailSq}\approx2$–$3.5$ at $y_0=10,20$).
Per-prime signed cancellation is also destroyed by absolute values:
$\sum_{m\mid J}\mu(m)=0$ for $J>1$, while $\sum_{m\mid J}|\mu(m)|=
2^{\omega(J)}$; TailAbs controls the latter. This is precisely why the
absolute Möbius tail is harder than the union bound (§3), where
cancellation is never needed.

## 3. Clean UB1 and the union route [PROVED modulo UB1 + finite Chebotarev]

**UB1 (pointwise, GRH-strength [OPEN]).** For $Z_X=\lfloor\sqrt X\log X\rfloor$
and $X$ large, all primes $\ell\le Z_X$:
$\#\mathrm{Bad4}_\ell+\#\mathrm{Badk}_\ell\le C_k\pi(X)/\ell^2$.
This is implied by (indeed, is a weak form of) averaged Chebotarev for
$K_\ell=\mathbb Q(\zeta_{2\ell},4^{1/2\ell},k^{1/2\ell})$, degree $\asymp\ell^3$,
uniform to $\ell\asymp\sqrt X$ — Phase 40 §4.5: Brun–Titchmarsh sees only
$p\equiv1\,(2\ell)$ and gives $\ll\pi(X)/\ell$ (divergent sum);
unconditional Lagarias–Odlyzko is effective only for
$\ell\le(\log X)^c$. We do not prove UB1 here.

**Summed form [PROVED from pointwise].** UB1 pointwise $\Rightarrow$
$\sum_{y_0<\ell\le Z_X}(\#\mathrm{Bad4}_\ell+\#\mathrm{Badk}_\ell)
\le C_k\pi(X)\sum_{\ell>y_0}\ell^{-2}\le 2C_k\pi(X)/y_0$
($\sum_{n>y_0}n^{-2}\le y_0^{-2}+1/y_0$). So the summed UB1 needed below,
$\forall\varepsilon>0\,\exists y_0\,\forall X$ large:
$\sum_{y_0<\ell\le Z_X}(\cdots)\le\varepsilon\pi(X)$, is a consequence
of per-$\ell$ $C\pi(X)/\ell^2$. (Averaged/BV forms of UB1-sum are weaker;
either form suffices for §3.)

**Lemma 3.1 (large-$\ell$ union, unconditional [PROVED]).**
$\#\{p\in U_X: P^+(J_4)>Z_X\text{ or }P^+(J_k)>Z_X\}=o(\pi(X))$,
$P^+$ = largest prime factor.
*Proof.* $\ell\mid J_a$, $\ell>Z_X\Rightarrow\operatorname{ord}_p(a)\mid
t_p/\ell<X/(2Z_X)<\sqrt X/(2\log X)=:Z'$.
Count $\{p\le X:\operatorname{ord}_p(a)=d\le Z'\}$: for $p>Z'\ge d$ we have
$p\nmid d$, so $a\bmod p$ is a primitive $d$-th root in characteristic
$\nmid d$ and $\Phi_d(a)\equiv0\pmod p$; also
$0\ne|\Phi_d(a)|\le(|a|+1)^{\varphi(d)}$,
so count $\le\omega(|\Phi_d(a)|)\ll_k\varphi(d)$; sum $d\le Z'$ gives
$\ll Z'^2\ll X/(\log X)^2=o(\pi(X))$; $p\le Z'$ contribute $O(Z')$. ∎
(Adapted from Phase 40 §4.4; needs $|a|\ge2$ so $\Phi_d(a)\ne0$.)

**FinPass.** $\mathrm{FinPass}_{y_0}(X)=\{p\in U_X:
\varepsilon_k\wedge\forall\ell\le y_0:\ell\nmid J_4\wedge\ell\nmid J_k\}$
($J$'s are $y_0$-rough; includes the 2-condition $\ell=2$).
Then $\text{sector}=\mathrm{FinPass}_{y_0}\setminus
\bigcup_{\ell>y_0}\mathrm{Bad}_\ell$ exactly, and
$$
\#\text{sector}\ \ge\ \#\mathrm{FinPass}_{y_0}
-\sum_{y_0<\ell\le Z_X}\big(\#\mathrm{Bad4}_\ell+\#\mathrm{Badk}_\ell\big)
-\#\text{large-}\ell\text{ union}.
$$
$\#\mathrm{FinPass}_{y_0}(X)/\pi(X)\to c^{\mathrm{pass}}_{y_0}$ by finite
Chebotarev (compositum over $\ell\le y_0$, §6), and
$c^{\mathrm{pass}}_{y_0}=\sum_{\substack{m,n\ \mathrm{sqf}\\y_0\text{-smooth}}}
\mu\mu c_{m,n}\to\delta_{k,2}$. Choosing $y_0$ large (FinPass $\ge
3\delta_{k,2}/4$, UB1-sum $\le\delta_{k,2}/4$) and $X$ large gives
sector density **from UB1-sum alone** (plus finite Chebotarev).
No multiplicity arises: union bound counts each bad $p$ once on the
good side. This is the Phase 40 §4.1 decomposition in $J$-language.

## 4. Why UB1 does not give the Möbius tail; CS failure [PROVED]

### 4.1 The multiplicity is exponential in $\omega(J)$

For fixed $p$ with $r_a=\omega_{>y_0}(J_a)$ rough prime factors and
$s_a=\omega_{\le y_0}(J_a)$ smooth prime factors,
$A_a^{\mathrm{rough}}(p)=\#\{\mathrm{sqf}\ m\mid J_a:\text{rough part}>1\}
=2^{s_a}(2^{r_a}-1)\ge2^{r_a}-1$, and by union bound over $\ell\mid m$,
$A_4^{\mathrm{rough}}w_k\le\sum_{\ell\mid J_4,\ell>y_0}2^{\omega(J_4)-1}w_k$
(union bound over $\ell\mid m$). The factor $2^{\omega(J_4)-1}$ is the
multiplicity: $p\in\mathrm{Bad4}_\ell$ for $r_4$ values of $\ell$ (counts
$r_4$ times in $\sum\#\mathrm{Bad}$) but in $2^{r_4}$-many $m$'s
(counts $2^{r_4}$ times in TailSq). Smooth parts contribute the bounded
factor $2^{\omega_{\le y_0}(J_a)}\le2^{\pi(y_0)}=:C(y_0)$ (fixed $y_0$),
handled in §5.2; the rough exponential is the obstruction. Bounding
$2^{\omega(J)}\le\tau(J)\le X^{o(1)}$ and absorbing into $1/y_0$ needs
$y_0\gg X^{o(1)}$ growing — FinMain/FinPass at growing $y_0$ then needs
uniform Chebotarev (GRH range $y_0=X^\theta$ in Hooley's proof), not
fixed-field qualitative Chebotarev. With $y_0$ fixed, $X^{o(1)}/y_0\to\infty$.

### 4.2 Abstract countermodel: UB1 $\not\Rightarrow$ TailSq/WUB [PROVED]

Fix $y_0\ge3$. Let $\ell_1<\ell_2<\dots$ be primes $>y_0$,
$r=r_X=\lfloor\sqrt{\log X}\rfloor$, $N=\lfloor\pi(X)/\ell_r^2\rfloor$,
$S\subseteq U_X$, $|S|=N$. Assign $J_4(p)=\prod_{i\le r}\ell_i$ for
$p\in S$ ($\le\ell_r^{\,r}=e^{O(\sqrt{\log X}\log\log X)}\le X$ for large
$X$), $J_4=1$ off $S$; $J_k\equiv1$ ($\varepsilon_k=1$, $w_k=1$).
Then $\mathrm{Bad4}_{\ell_i}=S$ ($i\le r$), empty else:
$\#\mathrm{Bad4}_{\ell_i}=N\le\pi(X)/\ell_i^2$ (UB1 pointwise with $C=1$),
$\sum_{\ell>y_0}\#\mathrm{Bad}_\ell/\pi(X)=r/\ell_r^2\to0$.
But each $p\in S$ has $2^r-1$ squarefree $m\mid J_4$ with $m>y_0$, so
$\text{TailSq}_{y_0}/\pi(X)\ge(2^r-1)/\ell_r^2\to\infty$, and weighted
$\sum_\ell W4_\ell/\pi(X)\ge r2^r/\ell_r^2\to\infty$.
Hence **no argument using only per-$\ell$ counts (with
$p\in\mathrm{Bad}_\ell\iff\ell\mid J_p$, $J_p\le X$) can prove
TailSq/WUB**; arithmetic input excluding
$\bigcap_i\mathrm{Bad}_{\ell_i}$ large (pair/composite Chebotarev
$\#\{d\mid J\}\ll\pi(X)\rho(d)$) is essential. (This does not assert
TailSq is false arithmetically — tower model gives
$\text{TailSq}/\pi\to\sum_{\max>y_0}c_{m,n}^{\mathrm{sqf}}\to0$ as
$y_0\to\infty$; it asserts UB1 is insufficient input.)

### 4.3 Cauchy–Schwarz + elementary moments: quantified failure

Elementary/standard moment: $\sum_{p\le X}\tau(t_p)^2\ll\pi(X)(\log X)^A$
for some fixed $A>0$ (e.g. via $\sum_p\tau(t_p)=\sum_{d\mid t_p}1$,
divisor symmetry $d\leftrightarrow t_p/d$ reducing to $d\le\sqrt X$,
Brun–Titchmarsh $\sum_{d\le\sqrt X}\pi(X;2d,1)\ll\pi(X)\log X$ for the
first moment; higher moments by BV-type arguments, $A$ irrelevant).
Since $2^{\omega(J_a)}\le\tau(t_p)$, CS over pairs $(\ell,p)$ gives only
$$
\Big(\sum_{y_0<\ell\le Z_X}\sum_{p\in\mathrm{Bad4}_\ell}2^{\omega(J_4)}\Big)^2
\le\Big(\sum\#\mathrm{Bad4}_\ell\Big)
\Big(\sum_p2^{2\omega(J_4)}\omega_{>y_0}(J_4)\Big)
\ll \frac{\pi(X)}{y_0}\cdot\pi(X)(\log X)^{A+1},
$$
i.e. weighted $\ll\pi(X)(\log X)^{(A+1)/2}/\sqrt{y_0}$ — unbounded ratio
for fixed $y_0$. The loss is the majorant $2^{\omega(J)}\le\tau(t_p)$:
COMPUTED §8 $\overline{w^2}\approx8$–$19$ (bounded, tower) vs
$\overline{\tau(t_p)^2}=366$ at $X=2\cdot10^5$ and growing like a power
of $\log X$. A sharp bound $\sum_p w(p)^2\omega_{>y_0}(J_p)\ll\pi(X)$
*would* close CS, but that is itself weighted composite-level
Chebotarev strength. Moreover the implication
"UB1 + $\sum\tau(t_p)^2\ll\pi(X)(\log X)^A$ $\Rightarrow$ WUB" is false
as a numerical implication ($A>0$): modify §4.2 with $r_X$ maximal such
that $4^{r}/\ell_r^2\le(\log X)^A$ ($r\to\infty$, $r\asymp\log\log X$),
$t_p=J_4(p)$ on $S$; then $\sum\tau(t_p)^2\approx\pi(X)(\log X)^A$ and UB1
hold, while $W/\pi(X)\asymp r2^r/\ell_r^2\gtrsim(\log X)^{A/2}/\log r\to\infty$
(maximality of $r$ gives $2^r\gtrsim(\log X)^{A/2}\ell_r$). **[PROVED
sketch, abstract]** Conclusion: elementary moments do not give WUB for
fixed $y_0$; growing $y_0\gg(\log X)^{A+1}$ would absorb the loss but
breaks fixed-field FinMain uniformity (needs GRH-range uniformity —
Hooley's GRH proof chooses $y_0=X^\theta$ and pays for it with GRH
Chebotarev errors, a different theorem).

## 5. Corrected statements

### 5.1 TailAbsSqHyp (sufficient for lead's identity split) [LEAD-FORM]

$$
\exists y_0\ \forall X\ge X_0:\quad
\sum_{\substack{\mathrm{sqf}\,(m,n)\\\max(m,n)>y_0}}M_{m,n}(X)
\le\tfrac{\delta}{2}\pi(X),
$$
same $y_0,\delta$ as FinMainHyp (§6). Sufficiency: signed tail
$|\sum_{\max>y_0}\mu\mu M|\le\sum_{\mathrm{sqf},\max>y_0}M$ since
$\mu=0$ terms vanish. TailAbsHyp (all $m,n$) $\Rightarrow$ TailAbsSqHyp;
TailAbsSqHyp is the weakest absolute form the identity split can use.

### 5.2 Weighted UB$'$ and derivation of TailAbsSq [PROVED modulo WUB$'$]

Weights $w(p)=w_4(p)w_k(p)$ (§2),
$W4_\ell(X)=\sum_{p\in\mathrm{Bad4}_\ell(X)}w(p)$,
$Wk_\ell(X)=\sum_{p\in\mathrm{Badk}_\ell(X)}w(p)$.
$$
\textbf{(WUB$'$)}\quad
\forall\varepsilon>0\ \exists y_1\ \forall X\ge X_1(\varepsilon):\
\sum_{\ell>y_1}\big(W4_\ell(X)+Wk_\ell(X)\big)\le\varepsilon\pi(X),
$$
sum over primes $\ell\le X/2$ (terms vanish beyond). Split form:
(WUB-int) $\sum_{y_1<\ell\le Z_X}\le\varepsilon\pi(X)$ for large $X$;
(WUB-large) $\sum_{\ell>Z_X}\le\varepsilon\pi(X)$ for large $X$.
Note WUB-large is **weighted** large-$\ell$; Lemma 3.1 proves only the
unweighted union version — $\Phi_d$ counting does not control
$\sum_{p:P^+>Z}w(p)$ without a weighted small-order estimate (multiplicity
again: $w(p)\le X^{o(1)}$ vs $o(\pi)$ gain $1/\log X$).

**Theorem 5.1.** WUB$'$ + finite Chebotarev (smooth pairs, §6) +
absolute convergence $\sum_{\mathrm{sqf}}c_{m,n}<\infty$ $\Rightarrow$
TailAbsSqHyp (with $y_0$ shared with FinMainHyp).
*Proof (grouping).* Fix $y_0\ge3$. Per $p$, pairs counted in TailSq split:
(i) both $m,n$ $y_0$-smooth: in the finite set
$F_{y_0}=\{(m,n)\text{ sqf},\,P^+(m),P^+(n)\le y_0,\,\max>y_0\}$
($m,n\le\prod_{\ell\le y_0}\ell$, finite for fixed $y_0$);
contribution $\sum_{(m,n)\in F_{y_0}}M_{m,n}(X)
=(\sum_{F_{y_0}}c_{m,n})\pi(X)+o(\pi(X))$ by fixed-field Chebotarev per pair.
(ii) $m$ rough ($>1$ part outside $\le y_0$): count
$\le\#\{m\in D_4^{\mathrm{sqf}}:\text{rough}>1\}w_k
\le\big(\sum_{\ell\mid J_4,\ell>y_0}2^{\omega(J_4)-1}\big)w_k
=\tfrac12\sum_{\ell>y_0}\mathbf1_{\mathrm{Bad4}_\ell}(p)w(p)$.
(iii) $n$ rough: symmetric $\le\tfrac12\sum_{\ell>y_0}
\mathbf1_{\mathrm{Badk}_\ell}(p)w(p)$.
Pairs with $\max>y_0$ lie in (i)$\cup$(ii)$\cup$(iii); summing over $p$:
$\text{TailSq}_{y_0}\le\sum_{F_{y_0}}M+\tfrac12\sum_{\ell>y_0}(W4_\ell+Wk_\ell)$.
Quantifiers: choose $y_0$ large so $\sum_{F_{y_0}}c_{m,n}\le
\sum_{\max>y_0,\mathrm{sqf}}c_{m,n}$ is $<\varepsilon_1$ (absolute
convergence, monotone in $y_0$), $y_0\ge y_1(\varepsilon_2)$ from WUB$'$
(sum over $\ell>y_0$ $\le$ sum over $\ell>y_1$), and $y_0$ past the
FinMain threshold (§6; $\delta(y_0)\to\delta_{k,2}$ with monotone tail
bound). For $X$ large the $o(\pi)$ finite-sum error is $<\varepsilon_1\pi$.
Total $\le(\delta/2)\pi(X)$ for $\varepsilon_1,\varepsilon_2$ small. ∎

*Hierarchy.* Per-composite UB$_d$ ($\#\{d\mid J_4\}\ll\pi\rho_4(d)$,
$\#\{m\mid J_4,n\mid J_k\}\ll\pi\rho(m,n)$ for all sqf $m,n\le X$)
$\Rightarrow$ TailAbsAll by summing $\rho$; WUB$'$ $\approx$ TailAbsSq
regrouped (modulo $F_{y_0}$ and factor $\omega$ vs $1$); UB1 $\subsetneq$
WUB$'$ strictly (§4.2). WUB$'$ tower truth:
$\mathbb E[w\,\omega_{>y_0}]\asymp C/y_0\to0$. WUB$'$ is
$[GRH\text{-}CONDITIONAL]$ plausible via Hooley averaging; $[OPEN]$
unconditionally. Positing WUB$'$ is honest; deriving it from UB1 is not.

### 5.3 What is *not* claimed

TailAbsHyp/TailAbsSqHyp are heuristically true (absolute convergence of
$\sum c_{m,n}$ / $\sum c_{m,n}^{\mathrm{all}}$) but **not proved** here;
only the implications WUB$'\Rightarrow$TailAbsSq (above) and
UB1$\Rightarrow$union-route (§3) are proved, conditional on the stated
inputs. No unconditional sector density is claimed.

### 5.4 Recommendation to lead

Preferred: replace (FinMain + TailAbs + identity split) by
(FinPass + UB1-sum + LargeUnion), §3 — weakest input (UB1 is the
standard Hooley intermediate bound), implication is a union bound.
If identity split is retained: replace TailAbsHyp by TailAbsSqHyp
(§5.1) and record WUB$'$ (§5.2) as the UB input that implies it;
do not record "UB1 $\Rightarrow$ TailAbsHyp" — §4.2 refutes that step.

## 6. FinMainHyp plausibility [PROVED modulo finite Chebotarev]

For fixed $(m,n)\ge1$, let $L=\operatorname{lcm}(m,n)$ and
$K_{m,n}=\mathbb Q(\zeta_{2L},\,4^{1/2m},\,k^{1/2n})$
($4^{1/2m}=2^{1/m}$). For $p\in U_X$ unramified ($p\nmid2Lk$; ramified
$p$ are $O_{m,n}(1)=o(\pi(X))$):
$p$ splits completely in $K_{m,n}$ $\iff$ $2L\mid p-1$ (cyclotomic part)
$\wedge$ $x^{2m}-4$ has a root mod $p$ $\wedge$ $x^{2n}-k$ has a root mod $p$
$\iff$ $m\mid t_p\wedge n\mid t_p\wedge4^{t_p/m}\equiv1\wedge
k^{t_p/n}\equiv1$ (cyclic-group criterion in $\mathbb F_p^\times$ given
$2m\mid p-1$, $2n\mid p-1$). Hence by the Chebotarev density theorem
(fixed field, unconditional)
$M_{m,n}(X)=c_{m,n}\pi(X)+o(\pi(X))$, $c_{m,n}=1/[K_{m,n}:\mathbb Q]>0$.
For **fixed** $y_0$ the square sum has finitely many terms, so
$\sum_{m,n\le y_0}\mu\mu M_{m,n}(X)=\delta(y_0)\pi(X)+o(\pi(X))$,
$\delta(y_0)=\sum_{m,n\le y_0}\mu(m)\mu(n)c_{m,n}$ — no uniformity, no
error rate, no GRH needed. (Contrast tail $\ell$ growing with $X$.)

$\delta(y_0)\to\delta_{k,2}$: only sqf $(m,n)$ contribute ($\mu=0$
otherwise); for the Phase 40 five $k$, Kummer disjointness at distinct
odd primes (Phase 40 §3, with $(2,3)$/$(2,5)$ joint corrections) gives
local factors $c_{m,n}\le C_k\prod_{\ell\mid mn}2/(\ell(\ell-1))$ up to a
global 2-factor, whence $\sum_{\mathrm{sqf}}c_{m,n}
\le C\prod_\ell(1+O(\ell^{-2}))<\infty$ (absolute convergence;
$\sum_{\mathrm{sqf}}c=\mathbb E[w]$ tower, §8). Hence
$|\delta(y_0)-\delta_{k,2}|\le\sum_{\max>y_0,\mathrm{sqf}}c_{m,n}\to0$.
Phase 40 corrected values $\delta_{k,2}\approx0.340\,(36),\
0.147\,(18),\ 0.188\,(10),\ 0.198\,(6),\ 0.184\,(-30)$.
Choose fixed $y_0$ with tail $<\delta_{k,2}/4$; then for $X$ large
FinMainHyp holds with $\delta=\delta_{k,2}/2\ (>0.07$ for all five).

Caveats: (i) Chebotarev density theorem is absent from Mathlib
(Phase 40 S3 §3: 0 hits; only Frobenius-element definitions and
Dirichlet infinitude exist) — in Lean FinMainHyp remains a hypothesis
requiring new formalization, however standard mathematically.
(ii) The $c_{m,n}$ Euler-product computation is quoted from Phase 40
§3 for the five $k$; for general $k$ entanglements at $\ell\mid2k$,
$\ell$ with $[4],[k]$ dependent mod $\ell$, and $c_k$-factors (§1)
change local factors (boundedly), and $\delta_{k,2}>0$ must be checked
separately (fails e.g. for excluded $k=\pm1,0$; different sectors for
$k\in\pm2^{\mathbb Z}$). (iii) FinPassHyp (§3) is the same finite
Chebotarev step applied to one compositum; $c^{\mathrm{pass}}_{y_0}$
equals the $y_0$-smooth Möbius sum and has the same limit.

## 7. Large-$\ell$ summary

Unweighted large-$\ell$ union: proved $o(\pi(X))$ (Lemma 3.1, $\Phi_d$).
Summed $\sum_{\ell>Z_X}\#\mathrm{Bad}_\ell$: heuristic
$\asymp\pi(X)/(Z_X\log Z_X)\to0$ ratio, but crude
$\omega(J_p)\le\log_2X$ times Lemma 3.1 loses the $\log X$ gain at
$Z_X=\sqrt X\log X$; take threshold $\sqrt X(\log X)^{1+\delta}$ for the
summed form, or use union form (recommended). Weighted large-$\ell$
(WUB-large): part of hypothesis WUB$'$, not proved by $\Phi_d$ (§5.2).

## 8. Computational evidence [COMPUTED]

`phase41_ub_check.py` (stdlib; $X=2\cdot10^5$, $\pi=17984$; full Möbius
identity $\sum_p\prod_a\sum_{d\mid J_a}\mu(d)=\#\text{sector}$ asserted
exact for all five $k$). Ratios to $\pi(X)$:

| $k$ | sector | $y_0$ | FinMain | FinPass | $\sum\mathrm{Bad}/\pi$ | Weighted$/\pi$ | TailSq$/\pi$ | TailAll$/\pi$ |
|---|---|---|---|---|---|---|---|---|
| 36 | 0.34136 | 10 | 0.3484 | 0.3633 | 0.0635 | 0.3670 | 0.2648 | 0.7421 |
| 36 | | 20 | 0.3363 | 0.3481 | 0.0193 | 0.1103 | 0.1382 | 0.3754 |
| 18 | 0.14791 | 10 | 0.1521 | 0.1563 | 0.0484 | 0.2274 | 0.1634 | 0.5894 |
| 18 | | 20 | 0.1471 | 0.1507 | 0.0152 | 0.0655 | 0.0876 | 0.3047 |
| 10 | 0.18655 | 20 | 0.1872 | 0.1905 | 0.0153 | 0.0536 | 0.0735 | 0.1797 |
| 6 | 0.19762 | 20 | 0.1970 | 0.2016 | 0.0149 | 0.0579 | 0.0763 | 0.2015 |
| −30 | 0.18144 | 20 | 0.1805 | 0.1856 | 0.0156 | 0.0564 | 0.0693 | 0.1690 |

Read: FinMain/FinPass at $y_0=20$ already within $\sim0.007$ of sector;
$\sum\mathrm{Bad}$ is $4$–$7\times$ smaller than TailSq (multiplicity
ratio TailSq/$\sum$Bad $=7.16$ ($k{=}36$), $5.77$ ($k{=}18$) at $y_0=20$);
TailAll $\approx2$–$3.5\times$ TailSq. Union bound check ($k{=}36$,
$y_0=20$): FinPass $-$ $\sum$Bad $=0.3288\le$ sector $0.3414$. ✓

Bad$_3$ rates: $k{=}36$: Bad4 $0.16609$, Badk $0.16437$, union $0.27619$
(model $1/6,1/6,0.27778$); $k{=}18$: Bad4 $0.16609$, Badk $0.08146$
($\approx$half, $c_k=1/2$), union $0.22147$ (new model $0.2222$, §1;
Phase 40 old-union model $0.27778$ refers to $\ell\mid j_k$). Moments:
$\bar w=2.81/1.69$, $\overline{w^2}=19.1/12.6$ ($k{=}36/18$);
$\overline{\tau(t_p)}=13.93$, $\overline{\tau(t_p)^2}=366.3$ (all $k$) —
the $\tau(t)$ majorant already exceeds $\overline{w^2}$ by $\sim20$–$40\times$
at $X=2\cdot10^5$ and grows polylogarithmically (§4.3).

Finite-range evidence only; no asymptotic claim is made from $X=2\cdot10^5$.

## 9. Lean-form statements [LEAD-FORM schematic]

Traps first: (i) nat division $t/\ell$, $t/m$ is junk unless the
divisibility conjunct ($m\mid t$, $\ell\mid t$, $m,\ell\ge1$) is present;
$m=0$ gives exponent $0$ and $a^0=1$ vacuously. (ii) junk primes
$p=0,2$ and $p\mid k$ must be excluded by conjuncts (Phase 40 S3 T2:
bare $2\operatorname{ord}=p-1$ holds at $p=0$). (iii) $J_k$ sentinel:
define predicates, not "$m\mid J_k$" with $J_k=0$.

```lean
-- predicates (schematic; lead to fix names/decidability e.g. open Classical)
def badFourPred (k : ℤ) (l p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ¬ (p : ℤ) ∣ k ∧ 1 ≤ l ∧ l ∣ (p-1)/2 ∧
    (4 : ZMod p) ^ (((p-1)/2)/l) = 1
def badKPred (k : ℤ) (l p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ¬ (p : ℤ) ∣ k ∧ 1 ≤ l ∧ l ∣ (p-1)/2 ∧
    (k : ZMod p) ^ (((p-1)/2)/l) = 1
-- weights as sqf-divisor counts (avoids omega of undefined J_k)
noncomputable def wgtFour (k : ℤ) (p : ℕ) : ℕ :=
  ((Finset.range (p+1)).filter (fun m => 1 ≤ m ∧ Squarefree m ∧
     m ∣ (p-1)/2 ∧ (4 : ZMod p) ^ (((p-1)/2)/m) = 1)).card
noncomputable def wgtK (k : ℤ) (p : ℕ) : ℕ := ... -- with (k : ZMod p)
-- TailAbsSqHyp: same y0,δ as FinMainHyp; sum over sqf pairs, max > y0,
-- m,n in range (X+1) (terms > X/2 vanish once lead's M-bound is proved)
def TailAbsSqHypFour (k : ℤ) (δ : ℝ) : Prop :=
  ∃ y0 X0, ∀ X ≥ X0,
    (∑ mn ∈ ((Finset.range (X+1)).product (Finset.range (X+1))).filter
        (fun mn => Squarefree mn.1 ∧ Squarefree mn.2 ∧ y0 < max mn.1 mn.2),
      (levelCountFour k X mn.1 mn.2 : ℝ)) ≤ δ/2 * Nat.primeCounting X
-- WUB' (weighted UB input for §5.2): ∀ ε>0 ∃ y1 X1, ∀ X≥X1,
--   ∑_{l prime, y1<l≤X} (∑_{p∈badFourFinset k l X} wgtFour*wgtK + ...)
--     ≤ ε * π(X)    -- as ℝ casts
```

Route B forms: `finPassFinset k y0 X` (filter: $p$ prime odd, $\nmid k$,
$\varepsilon_k$, no $\ell\le y_0$ Bad-predicate) and
`UB1SumHypFour`: $\forall\varepsilon>0\,\exists y_0 X_0\,\forall X\ge X_0,\
\sum_{\ell\text{ prime},\,y_0<\ell\le Z_X}(\#\mathrm{Bad4}_\ell+
\#\mathrm{Badk}_\ell)\le\varepsilon\pi(X)$ with $Z_X$ lead's choice
($\lfloor\sqrt X\log X\rfloor$ or $\sqrt X(\log X)^{1+\delta}$ per §7).

## 10. Risks and open obligations

1. **UB1 / WUB$'$ [OPEN, GRH-strength].** Intermediate $\ell$ needs
   averaged Chebotarev to $\ell\asymp\sqrt X$ (Phase 40 §4.5). No
   unconditional proof known; under GRH (Hooley) both are plausible,
   WUB$'$ with extra composite-level averaging.
2. **Chebotarev absent from Mathlib.** FinMain/FinPass/FiniteSmooth are
   paper-unconditional but Lean-open (new formalization needed).
3. **$\delta_{k,2}$ values quoted** from Phase 40 §3 (five $k$;
   (2,3)/(2,5) corrections). Absolute convergence of $\sum c_{m,n}$ for
   general $k$ (entanglements, dependent mod $\ell$, $c_k$ factors) is
   flagged, not fully proved here.
4. **Lemma 3.1 $\Phi_d$ step** is paper elementary; Lean formalization
   (prime divisors of $\Phi_d(a)$, $\varphi$ sum bound, $p\mid d$ case)
   is separate work, not done here.
5. **Elementary moment** §4.3 stated with unspecified fixed $A$;
   first-moment sketch via BT+symmetry included, higher moment via
   standard BV divisor bounds quoted. Exact $A$ irrelevant to verdict.
6. **Scope of $k$.** $c_k$, $\delta_{k,2}>0$, and mod-$\ell$ independence
   are for the five Phase 40 $k$ (and similar $k$); excluded families
   ($k=0,\pm1$, $\pm2^{\mathbb Z}$, perfect powers with dependent
   symbols) need separate treatment and are not claimed.

## References

- Phase 40 S1: `research/phase40/PHASE40_SECTOR_THEORY.md` §§1–4
  (double Möbius, $\delta_{k,2}$ with (2,3)/(2,5) corrections,
  intermediate-$\ell$ gap, large-$\ell$ $\Phi_d$), §6 data.
- Phase 40 S3: `PHASE40_SECTOR_REDTEAM.md` §3 (Mathlib Chebotarev absent),
  §2 T1/T2 (filter decidability, junk-$p$ traps).
- Phase 39 S1 density theory (Hooley architecture, $L_2$ factors);
  `ProofGen/Erdos479/Phase40Sector.lean` (sector defs, chain to divergence).
- Hooley (1967), Artin density under GRH; Lenstra (1977) weakened GRH;
  Lagarias–Odlyzko (1977) effective Chebotarev; Montgomery–Vaughan
  Brun–Titchmarsh — as quoted in Phase 40 §4.3–4.5.
- Script/output: `research/phase41/computational/phase41_ub_check.py`,
  `phase41_ub_check.json` (§8).
