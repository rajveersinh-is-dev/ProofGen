# Phase 39 (S1) — Density Theory for $P_k$ (base-4 admissible primes)

**Status.** Research theory note only. No Lean files were edited. Nothing here
proves `DensityHypFour`, reciprocal divergence, or Erdős 479 for any $k$.
Tags: **[PROVED]** = elementary proof given here (or a conditional implication
with named hypotheses), **[HEURISTIC]** = random-model / standard-conjecture
derivation, **[COMPUTED]** = script output (§8), **[GRH-CONDITIONAL]** =
theorem-shaped statement whose proof would follow Hooley's GRH method for
Artin densities, not reproduced here, **[OPEN]** = no known proof.

**Scope.** Base $4$ throughout, $k$ fixed, odd primes $p\nmid k$:
$$P_k=\{p:\operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}
\quad(\texttt{admissibleFourPrimes }k,\ \texttt{Phase9PrimePairConstruction.lean:40-41}),$$
$\texttt{admLeFour }k\,X=P_k\cap[0,X]$ (`Phase15HDBridge.lean:44-45`).
Write $N=p-1$, $4=g^u$, $k=g^v$ for a generator $g$ of $\mathbb F_p^\times$,
$d_p=\operatorname{ord}_p(4)$, index $j_p=N/d_p=\gcd(N,u)$. Then
$p\in P_k\iff\gcd(N,u)=\gcd(N,v)$, i.e. for every prime $\ell$,
$\min(v_\ell(N),v_\ell(u))=\min(v_\ell(N),v_\ell(v))$ (Phase 20 §5.1).

## 0. Verdict

> **For every $k\in\{36,18,10,6,-30\}$: positive density is
> [GRH-CONDITIONAL-plausible] with $\delta_k\approx0.40,0.20,0.22,0.22,0.22$
> respectively (empirical, §8); unconditionally the density lower bound is
> [OPEN]. The Lean implication `DensityHypFour k ⇒ Σ_{P_k}1/p→∞` is
> [PROVED conditional] and needs no AP uniformity (§6).**

| $k$ | naive level product $\hat\delta_k$ **[HEURISTIC]** | empirical $\#P_k/\pi$ at $2\cdot10^6$ **[COMPUTED]** | verdict |
|---|---|---|---|
| 36 | 0.455 | 0.398 | GRH-conditional plausible; unconditional OPEN. Both $4,k$ squares: $\ell=2$ factor doubles, then $(2,3)$-entanglement $-8\%$ |
| 18 | 0.216 (0.228 naive-indep.) | 0.195 | GRH-conditional plausible; OPEN. $[k]=[2]$ in $\mathbb Q^\times/(\mathbb Q^\times)^2$ correlates the 2-level |
| 10 | 0.228 | 0.218 | GRH-conditional plausible; OPEN |
| 6 | 0.228 | 0.222 | GRH-conditional plausible; OPEN |
| −30 | 0.228 | 0.216 | GRH-conditional plausible; OPEN. Sign visible only at $\ell=2$ |

A safe conjectural witness in `DensityHypFour` (§6) is $c=1/10$ for all five
($<\tfrac12\min_k\hat\delta_k^{\rm emp}\approx0.195$); the hypothesis is
existential in $c$, so the exact $\delta_k$ is irrelevant for the Lean
implication. No $k$ among the five is distinguishable as proved, false, or
zero-density; §2–§3 explain why $\delta_k>0$ is expected for all of them and
where the $36$ vs. $18$ vs. rest differences come from.

**Load-bearing correction to the brief.** The decomposition
$P_k=\bigsqcup_{d\ge1}\{p:\operatorname{ord}_p(4)=\operatorname{ord}_p(k)=d\}$
does **not** yield $\delta_k=\sum_d\delta_{k,d}$ with $\delta_{k,d}>0$:
every fixed-$d$ sector is **finite**, hence $\delta_{k,d}=0$ for all $d$ (§1).
Positive density, if any, comes from $d$ growing with $p$ — equivalently from
fixed **index** sectors $j=(p-1)/d$ and from the $\ell$-level product (§2–§3).
Any argument summing fixed-$d$ Chebotarev densities is invalid as stated.

## 1. Fixed exact-order sectors are finite **[PROVED]**

For fixed $d\ge1$ let $E_{k,d}=\{p\in P_k:\operatorname{ord}_p(4)=d\}$.
If $p\in E_{k,d}$ then $d\mid p-1$ (so $p\nmid d$) and $4\bmod p$ is a
primitive $d$-th root of unity in $\mathbb F_p^\times$; hence
$p\mid\Phi_d(4)$ in $\mathbb Z$ (Mathlib: `isRoot_cyclotomic_iff`, cited
Phase 20 §5.5), and likewise $p\mid\Phi_d(k)$. In particular
$p\mid 4^d-1$, a fixed nonzero integer. Therefore:

- $E_{k,d}$ is finite, $\#E_{k,d}\le\omega(4^d-1)\le\log_2|4^d-1|\le 2d$;
- its natural density among primes is $\delta_{k,d}=0$ for **every** $d$;
- $\#\{p\in P_k:d_p\le D\}$ over *all* $p$ is $\le\sum_{d\le D}2d=O(D^2)$
  (Phase 20 §3 already formalizes the finiteness in Lean).

So $\sum_d\delta_{k,d}=0$, while empirically
$\#\{p\in P_k:p\le X\}/\pi(X)\to\approx0.2$–$0.4$ (§8). The interchange
$\lim_X\sum_d=\sum_d\lim_X$ fails: at scale $X$ the sum runs over
$d\le X/2$, and the mass sits at $d\asymp p$ (index $j_p$ bounded, §3).
There is no "density of sector $d$" of the form
$\frac1{\varphi(d)}\prod_{\ell\mid d}(1-\frac1{\ell-1})\cdots$ for exact
order $=d$; such formulas concern *divisibility/power-residue* conditions
below, not exact order.

**What Chebotarev does give at fixed level.** For fixed $m$, the conditions
"$m\mid p-1$" and "$4$, $k$ are $m$-th power residues mod $p$" are the
splitting condition in $K_m=\mathbb Q(\zeta_m,4^{1/m},k^{1/m})$: for
$p\nmid 2mk$, $p$ splits completely in $K_m$ iff both hold. Chebotarev
(unconditional, fixed $m$) gives this set density $1/[K_m:\mathbb Q]$, with
$[K_m:\mathbb Q]\le m\varphi(m)$, $=m\varphi(m)$ when $4,k$ are independent
in $\mathbb Q^\times/(\mathbb Q^\times)^m$ and there is no cyclotomic
entanglement; for prime $\ell$ odd, $[K_\ell:\mathbb Q]=\ell^2(\ell-1)$
under independence (§2). These splitting sets are the inputs to
inclusion–exclusion for **index** sectors (§4), not for fixed-$d$ sectors.

## 2. The $\ell$-level product heuristic **[HEURISTIC, validated COMPUTED]**

Admissibility is the conjunction over all primes $\ell$ of the level-$\ell$
condition $\min(e,\alpha)=\min(e,\beta)$, where $e=v_\ell(p-1)$,
$\alpha=v_\ell(u)$, $\beta=v_\ell(v)$ ($u,v$ as in the header).
Model: $e$ has the prime-distribution
$\mathbb P(e=0)=1-\frac1{\ell-1}$ ($\ell$ odd),
$\mathbb P(e\ge1)=\frac1{\ell-1}$, $\mathbb P(v_\ell(p-1)=e)=\frac1{\ell^{e-1}(\ell-1)}(1-\frac1\ell)$
for $e\ge1$ (density of $p\equiv1\bmod\ell^e$ is $1/\varphi(\ell^e)$);
given $e\ge1$, $(u\bmod\ell^e,v\bmod\ell^e)$ are uniform subject to the
relations between $4$ and $k$ in $\mathbb Q^\times/(\mathbb Q^\times)^{\ell^e}$.

### 2.1 Odd $\ell$: closed form, same for all five $k$

For odd $\ell$, $[4]=2e_2$ and $[k]=\sum_q v_q(k)e_q$ in
$\mathbb Q^\times/(\mathbb Q^\times)^\ell\cong(\mathbb Z/\ell)^{(\text{primes})}$
(sign invisible: $-1$ is an $\ell$-th power). Independence of $[4],[k]$:

| $k$ | $[k]$ (odd $\ell$) | dependent iff |
|---|---|---|
| 36 | $2e_2+2e_3$ | never ($\ell$ odd: $e_3$ coeff. $2\not\equiv0$) |
| 18 | $e_2+2e_3$ | never |
| 10 | $e_2+e_5$ | never |
| 6 | $e_2+e_3$ | never |
| −30 | $e_2+e_3+e_5$ | never |

The same holds mod $\ell^e$ (the $e_3/e_5$ coefficient is $1$ or $2$, a unit
mod $\ell^e$ for $\ell$ odd). Hence $(u,v)$ are independent uniform mod
$\ell^e$ given $e$, $\alpha,\beta$ are independent geometrics, and a short
computation (success given $e\ge1$:
$\sum_{a<e}\mathbb P(\alpha{=}a)^2+\mathbb P(\alpha{\ge}e)^2
=\frac{\ell-1}{\ell+1}+\frac{2}{\ell+1}\ell^{-2e}$; summing over $e$ with
$\sum_{e\ge1}\mathbb P(e)\ell^{-2e}=\frac1{\ell^3-1}$) gives the local factor
$$L_\ell=1-\frac{2}{\ell^2-1}+\frac{2}{(\ell+1)(\ell^3-1)}
=1-\frac{2}{\ell^2}+O(\ell^{-3}),\qquad
\prod_{\ell\ {\rm odd}}L_\ell\approx0.63764\ \textbf{[COMPUTED]}.$$
Convergence is absolute ($\sum_\ell 2/\ell^2<\infty$): this is why a positive
total density is plausible at all — failure at level $\ell$ costs $O(1/\ell^2)$.

*Empirical check* **[COMPUTED, §8]**: at $X=2\cdot10^6$ the level-$\ell$
success rates $v_\ell(\operatorname{ord}_p4)=v_\ell(\operatorname{ord}_pk)$
are $0.7686,0.9197,0.9587,0.9838,0.9882$ for $\ell=3,5,7,11,13$, against
model $L_\ell=0.7692,0.9194,0.9591,0.9835,0.9882$ — agreement to $\le7\cdot10^{-4}$
for every $k$ (identical odd levels for $k=6,36$ since $36=6^2$ and
$v_\ell$ for odd $\ell$ is unchanged by squaring).

### 2.2 $\ell=2$: relations, and the entanglement correction

At $\ell=2$, $e=v_2(p-1)\ge1$ always, $\mathbb P(e)=2^{-e}$, and $[4]=0$ in
$\mathbb Q^\times/(\mathbb Q^\times)^2$ ($4=2^2$), so $\alpha=1+v_2(S_2)\ge1$
where $S_q=\log_g q$. For $k$: $k=36$ is a square ($\beta\ge1$);
$k=18$ has $[k]=[2]$, i.e. $v=S_2+2S_3$, so $\beta=0\iff\alpha=1$ exactly
(strong correlation); $k=10,6,-30$ are non-squares with $v=S_2+S_3$ resp.
$S_2+S_5$, $S_2+S_3+S_5+2^{e-1}$ (the sign term $\log_g(-1)=2^{e-1}\bmod2^e$).
Enumerating the $2$-adic model ($S_q$ independent uniform mod $2^e$,
**[COMPUTED]** exact for $e\le6$ + MC tail):

| $k$ | $L_2$ naive-indep. | $L_2$ 2-adic model | $L_2$ empirical | $\hat\delta=L_2\cdot0.63764$ (2-adic) |
|---|---|---|---|---|
| 36 | 0.7143 ($=5/7$) | 0.7143 | 0.6790 | 0.455 |
| 18 | 0.3571 ($=5/14$) | 0.3393 | 0.3037 | 0.216 |
| 10 | 0.3571 | 0.3571 | 0.3392 | 0.228 |
| 6 | 0.3571 | 0.3571 | 0.3384 | 0.228 |
| −30 | 0.3571 | 0.3571 | 0.3399 | 0.228 |

The empirical $L_2$ sits $5$–$10\%$ **below** the independent-$S_q$ model for
every $k$: the $S_q$ are not independent of $p\bmod 2^e$ — $\sqrt2\in\mathbb Q(\zeta_8)$,
$\sqrt{\pm3},\sqrt5$ lie in cyclotomic fields, so Frobenius in
$\mathbb Q(\zeta_{2^e},2^{1/2^e},3^{1/2^e},5^{1/2^e})$ is Haar on a proper
subgroup of the naive product (the usual Artin $2$-entanglement). Cross-level
entanglement is also real **[COMPUTED]**: $\mathbb P(\text{ok}_3\mid\text{ok}_2)$
at $X=10^6$ is $0.709$ for $k=36$ (vs. marginal $0.769$), $0.795$ for $k=6$
(vs. $0.769$), and $\approx0.77$–$0.78$ for $18,10,-30$. Net effect:
$\hat\delta_k$ overestimates the empirical density by factors
$0.87$–$0.98$ (§0 table). The *correct* GRH density is the Haar measure of
the matching set in $\operatorname{Gal}(\mathbb Q(\zeta_\infty,4^{1/\infty},k^{1/\infty})/\mathbb Q)$,
entanglement included; its closed form is a finite $2$-tower Galois
computation **not done here** — the empirical values in §0/§8 are the best
current estimates. Perfect-power relations beyond $\ell=2$ do not occur for
these five $k$ (§2.1); $k=36=6^2$ matters only through $\ell=2$ (both
exponents even $\Rightarrow$ level-2 mod-2 condition automatic, factor
$0.714$ vs. $0.357$) plus the $(2,3)$ correlation above.

## 3. Index sectors: where the mass actually is

For even $j$, $G_{k,j}=\{p\in P_k:j_p=j\}$ (index $j_p=(p-1)/d_p$; $j_p$ is
always even in base $4$ since $d_p\mid(p-1)/2$). **[COMPUTED]** at
$X=2\cdot10^6$: $j=2$ carries $85\%$ ($36$), $75\%$ ($18$), $86\%$ ($10$),
$89\%$ ($6$), $85\%$ ($-30$) of $P_k$, and $j\le10$ carries $98\%$ for all
five; $d_p\le60$ occurs only $7$–$16$ times in total. So
$\delta_k=\sum_{j\ {\rm even}}\delta_{k,j}$ (in the tower model; tail
$\sum_{j>J}\delta_{k,j}\to0$ since index is finite a.s., heuristically
$O((\log J)/J)$) with mass concentrated at $j=2$ — the opposite end from
fixed order. Note $G_{k,2}$ alone has empirical density
$0.340,0.147,0.188,0.198,0.184$ for $k=36,18,10,6,-30$: a positive-density
index-2 sector would already give `DensityHypFour` with $c\approx0.1$.

## 4. GRH-conditional route; why unconditional is OPEN

**Fixed-index inclusion–exclusion (Hooley form).** For fixed even $j$,
$${\bf1}_{G_{k,j}}(p)=\sum_{m\ge1}\mu(m)\,
{\bf1}\{\,jm\mid p-1,\ 4,k\ \text{are }jm\text{-th power residues mod }p\,\},$$
since $\sum_{m\mid t}\mu(m)={\bf1}_{t=1}$ applied to the common index
multiple. The inner condition is splitting in $K_{jm}$, density
$1/[K_{jm}:\mathbb Q]$ (Chebotarev, identity class). Under GRH for the
Dedekind zeta functions of $K_{jm}$, effective Chebotarev gives, schematically,
$$\pi_{K_{jm}}(X)=\frac{\operatorname{li}X}{[K_{jm}:\mathbb Q]}
+O\!\big(\sqrt X\,[K_{jm}:\mathbb Q]^{A}(\log X)^{B}\big)$$
for absolute $A,B$ (via $\log\operatorname{disc}K_{jm}=O(n_{jm}\log jm)$,
$n_{jm}\le jm\varphi(jm)$). Summing the errors over $m\le M(X)$ is
$o(\pi(X))$ for $M(X)=X^{\theta}$ with $\theta$ small depending on $A$
(the brief's $d\ll X^{1/(2A)}$ shape); the inclusion–exclusion tail
$m>M$ has main terms $\sum_{m>M}O(1/m^2)=O(1/M)$ and is disposed of by
Hooley's refinement (large index $\Rightarrow$ small order
$d_p\le\sqrt X$, counted via prime divisors of $\Phi_d(4)$,
$\sum_{d\le X^{1/4}}O(d)=o(\pi(X))$ crudely, sharper as in Hooley).
This is exactly Hooley's GRH proof of Artin densities, run simultaneously
for the pair $(4,k)$ at fixed index $j$; choosing $j=2$ (or a finite $J$
with $\sum_{j\le J}\delta_{k,j}>0$ by §2) then yields
$\#P_k(X)\ge(\delta_{k,2}-o(1))\pi(X)$.

**Status of that paragraph:** [GRH-CONDITIONAL-plausible]. It is an
architecture, not a proved theorem here and not a cited named theorem for
this pair-equality set: the $m$-tail bookkeeping for two simultaneous
symbols, and the positivity $\delta_{k,2}>0$ from the entangled Haar
measure (§2.2), are the technical core. No reference in-tree or in
Mathlib provides it.

**Unconditional: [OPEN].** Finite-level Chebotarev (unconditional) controls
levels $\ell\le y$ for fixed $y$ only; the tail $\ell>y$ is the whole
problem. Brun–Titchmarsh on $p\equiv1\bmod\ell$ gives failure-at-$\ell$
count $\ll\pi(X)/\ell$, and $\sum_{\ell>y}1/\ell$ diverges — the extra
$1/\ell$ from the power-residue mismatch is precisely what large-$\ell$
Chebotarev would need and its unconditional error (degree/discriminant
$\asymp\ell^2,\ell^{O(\ell)}$) destroys it. Infinitude of $P_k$ is proved
in-tree (Phase 9) but gives no density/reciprocal divergence, and the
index-$2$ sector is simultaneous-Artin-type. Hence no unconditional
$c>0$ in `DensityHypFour` is currently available for any of the five $k$
(cf. Phase 20 §5.2–5.3, §8 verdict NEEDS-CHEBOTAREV+tail).

## 5. What is *not* claimed

Existence of the natural density $\delta_k$ (only $\liminf\ge c>0$ is needed
for §6, and only under GRH per §4); the exact Haar value of $\delta_k$
(§0 numbers are empirical); any GRH-conditional theorem as a citable result;
any Lean proof. The definitions in §6 are proposed statements for a future
formalization phase, in the style of Phase 20 §2.

## 6. Lean form: `DensityHypFour` and the block argument **[PROVED conditional]**

### 6.1 Exact sufficient hypothesis

```lean
/-- Positive lower density of admissible base-4 primes among all primes. -/
def DensityHypFour (k : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * (Nat.primeCounting X : ℝ) ≤ ((admLeFour k X).card : ℝ)
```
(`Nat.primeCounting`: `Mathlib/NumberTheory/PrimeCounting.lean:57`;
`admLeFour`: `ProofGen/Erdos479/Phase15HDBridge.lean:44`; in namespace
`ProofGen.Erdos479`). Cumulative form as above is exactly what the block
argument needs — no AP-relative density, no uniformity in $d$ or $\ell$.

### 6.2 $\pi(X)$ bounds available in Mathlib (verified names)

- `Nat.isEquivalent_primeCounting` (`Mathlib/NumberTheory/LSeries/WeakPNT.lean:143-144`):
  `(fun x:ℝ ↦ (Nat.primeCounting ⌊x⌋₊:ℝ)) ~[atTop] fun x ↦ x/Real.log x`.
  Via `Asymptotics.isEquivalent_iff_tendsto_one`
  (`Mathlib/Analysis/Asymptotics/AsymptoticEquivalent.lean:213`) this yields
  eventually $\tfrac12\frac{x}{\log x}\le\pi(\lfloor x\rfloor)\le2\frac{x}{\log x}$,
  hence in particular $\pi(X)\ge X/(2\log X)$ for large naturals
  ($\lfloor(X:ℝ)\rfloor_+=X$). **Answer to the brief: yes.**
- Elementary alternative (recommended for formalization, avoids ratio limits):
  lower `Chebyshev.pi_ge_of_four_le` (`Mathlib/NumberTheory/Chebyshev.lean:880-887`):
  for $4\le n$, $(n:ℝ)\log2/\log n\le\pi(n)$; upper
  `Chebyshev.eventually_primeCounting_le` (`Chebyshev.lean:859-860`, with
  $\varepsilon=1$): eventually $\pi(\lfloor x\rfloor)\le(\log4+1)x/\log x$.
  I.e. $\pi(X)\asymp X/\log X$ with explicit constants $a=\log2$, $b=\log4+1$
  is in Mathlib today; full PNT asymptotics are *not* needed for §6.3.
- `Nat.monotone_primeCounting` (`PrimeCounting.lean:75`),
  `Nat.primesLE_card_eq_primeCounting` (`PrimeCounting.lean:261`) give
  $\#\texttt{admLeFour }k\,X\le\pi(X)$ (via `mem_admLeFour_iff`,
  `Phase15HDBridge.lean:108`, and `Nat.mem_primesLE`).
- Target already in-tree: `sumInvPrimeFour` (`Phase20AbcBridge.lean:166-167`)
  and `tendsto_sumInvTotientFour_of_tendsto_sumInvPrimeFour` (`:178-181`).

### 6.3 Blocks: cumulative lower density $\Rightarrow$ $\sum1/p=\infty$ **[PROVED]**

Fix $c,X_0$ from `DensityHypFour` (enlarge $X_0\ge\max(4,\cdot)$ freely).
Let $a=\log2$, $b=\log4+1$ be as in §6.2, so eventually
$a\frac{Y}{\log Y}\le\pi(Y)\le b\frac{Y}{\log Y}$; enlarge $X_0$ so this
holds for all $Y\ge X_0$ and $\pi(Y)>0$. Choose a natural $R$ with
$$R\ge2,\qquad R>\frac{4b}{ac}\quad(\text{via }\texttt{exists\_nat\_gt}),$$
and blocks $X_j=X_0R^j$ (naturals; reindexing after enlarging $X_0$ as
above means all estimates below hold for every $j\ge0$ — no harmonic shift
is needed). For each $j$, with $A(Y)=\#\texttt{admLeFour }k\,Y$:

1. **Block count.** $A(X_{j+1})-A(X_j)\ge c\,\pi(X_{j+1})-\pi(X_j)$
   (hypothesis at $X_{j+1}$; trivial $A(X_j)\le\pi(X_j)$; casts via
   `Finset.card_sdiff_of_subset` + `admLeFour_mono`,
   `Phase15HDBridge.lean:112`).
2. **Ratio bound.** $\dfrac{\pi(X_j)}{\pi(X_{j+1})}
   \le\dfrac{b}{a}\cdot\dfrac1R\cdot\dfrac{\log X_{j+1}}{\log X_j}
   \le\dfrac{2b}{aR}<\dfrac c2$, using $\log X_{j+1}=\log X_j+\log R\le2\log X_j$
   for $X_j\ge R$. Hence block count $\ge\frac c2\pi(X_{j+1})$.
   (With PNT instead of Chebyshev, $b/a$ is replaced by $4$ and
   $R>2/c$ suffices — the brief's $cR>1$ with margin; any fixed
   $R>2/c$ works eventually since $\pi(X_j)/\pi(X_{j+1})\to1/R$.)
3. **Block sum.** Each $p$ in the block has $1/p\ge1/X_{j+1}$, so
   $\sum_{X_j<p\le X_{j+1}}1/p\ge\frac c2\cdot\frac{\pi(X_{j+1})}{X_{j+1}}
   \ge\frac{ca}{2\log X_{j+1}}$ (`Finset.card_nsmul_le_sum`).
4. **Harmonic divergence.** $\log X_{j+1}=\log X_0+(j+1)\log R\le C_1(j+1)$
   with $C_1=\log X_0+\log R>0$, so block$_j\ge\frac{ca}{2C_1(j+1)}$.
   Summing $j<J$ (telescoping via `Finset.sum_sdiff_eq_sub`; prefix
   $\ge0$) gives
   $\texttt{sumInvPrimeFour }k\,X_J\ge\frac{ca}{2C_1}\sum_{i<J}\frac1{i+1}\to\infty$
   by `Real.tendsto_sum_range_one_div_nat_succ_atTop`
   (`Mathlib/Analysis/PSeries.lean:359-365`). Monotonicity in $X$
   (`admLeFour_mono` + `Finset.sum_le_sum_of_subset_of_nonneg`) upgrades
   $X_J\to\infty$ to `Filter.Tendsto (sumInvPrimeFour k) atTop atTop`.

**Uniformity verdict (brief §3): confirmed — none needed.** The proof uses
the hypothesis only at the endpoints $X_j,X_{j+1}$, the trivial
$A\le\pi$, and two-sided $\pi(X)\asymp X/\log X$. No primes-in-AP, no sector
uniformity, no GRH error terms enter the *implication*; uniformity is
entirely inside the (open) task of proving `DensityHypFour`. Conditions are
exactly: some $c>0$, threshold $X_0$, and block ratio $R>4b/(ac)$ (Chebyshev)
resp. any $R>2/c$ (PNT). Via `tendsto_sumInvTotientFour_of_tendsto_sumInvPrimeFour`
this gives $\sum_{P_k}1/\varphi(d_p)\to\infty$; `Main→∞` additionally needs
eventual $\omega_p\ge1$ (abc route, Phase 20) — outside this note's scope.

## 7. Per-$k$ summary

All five: **[GRH-conditional plausible | unconditional OPEN]**, $c=1/10$
conjecturally admissible in `DensityHypFour`.
$\hat\delta_k$ (naive product, §2): $0.455,0.216,0.228,0.228,0.228$ for
$36,18,10,6,-30$. Empirical $\delta_k$: $0.398,0.195,0.218,0.222,0.216$.
Distinguishing features are only at $\ell=2$ (squareness/correlation,
§2.2) and the $(2,3)$ entanglement for $36$; odd-$\ell$ local factors are
identical for all five. No $k$ is special in the sense of a forced
relation $4^sk^t\in(\mathbb Q^\times)^\ell$ ($\ell$ odd), and none has
$\delta_{k,d}>0$ fixed-$d$ sectors (§1 applies verbatim).

## 8. Computational evidence **[COMPUTED]**

Scripts (stdlib only): `research/phase39/computational/phase39_density_probe.py`
($2\cdot10^6$ sieve; odd product, $L_2$ 2-adic enumeration $e\le6$ + seeded MC
tail, empirical densities/levels/index shares) →
`phase39_density_probe.json` (18.2 s); `phase39_level_corr.py`
(conditional level rates at $10^6$). Headline outputs are quoted in §0, §2,
§3. Densities at checkpoints $10^4,10^5,5\cdot10^5,10^6,2\cdot10^6$ are
stable to $\lesssim0.002$ for $k=36,18,10,-30$ ($6$: $0.227\to0.222$);
$R$-slopes vs. $\log\log X$ (last segment) $=0.399,0.196,0.218,0.221,0.218$,
matching densities as $\sum_{P_k}1/p\sim\delta_k\log\log X$ predicts.
Caveat: $\log\log X$ range $[2.2,2.67]$ is tiny; this is consistency
evidence for §2's model, not a density proof.

## References (in-tree)

- `ProofGen/Erdos479/Phase9PrimePairConstruction.lean:40-41` (`admissibleFourPrimes`);
  `Phase15HDBridge.lean:44-45,108-116` (`admLeFour`, `mem_admLeFour_iff`, `admLeFour_mono`);
  `Phase20AbcBridge.lean:166-181` (`sumInvPrimeFour`, divergence reduction).
- `research/phase20/PHASE20_RECIPROCAL_ATTACK.md` §3 (fixed-order finiteness),
  §5.1–5.3 (level decomposition, Chebotarev+tail necessity, Artin-hardness),
  §6 (data to $10^6$, cross-validated here to $2\cdot10^6$).
- Mathlib: `PrimeCounting.lean:57,75,261`; `WeakPNT.lean:143-144`;
  `Chebyshev.lean:859,880`; `AsymptoticEquivalent.lean:213`; `PSeries.lean:359`.
- Scripts/output: `research/phase39/computational/phase39_density_probe.py/.json`,
  `phase39_level_corr.py` (§8).
