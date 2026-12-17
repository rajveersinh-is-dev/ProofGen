# Phase 40 (S1) — Fixed-Index Sector Theory: the $j=2$ Sector and its Unconditionality Audit

**Status.** Research theory note only. No Lean files were edited. Nothing here
proves `DensityHypFour`, reciprocal divergence, or Erdős 479 for any $k$.
Tags: **[PROVED]** = elementary proof given here, **[COMPUTED]** = script
output (§6), **[MODEL]** = independent-tower Haar/product model (the density
the tower would have if the finite fields at distinct primes were linearly
disjoint; corrections in §3.3), **[GRH-CONDITIONAL]** = would follow from
Hooley's GRH method for Artin-type densities, **[OPEN]** = no known proof.

**Deliverables.** This file; `research/phase40/computational/phase40_sector_density.py`
(+ `.json`, stdlib only, $\approx$6 s at $X=2\cdot10^6$).

**Scope.** Base $4$ throughout, $k\in\{36,18,10,6,-30\}$ fixed, odd primes
$p\nmid k$. $P_k=\{p:\operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}$,
$d_p=\operatorname{ord}_p(4)$, index $j_p=j_4=(p-1)/d_p$ (always even: $4$ is a
square). The $j=2$ sector is
$G_{k,2}=\{p\in P_k:j_p=2\}=\{p:\operatorname{ord}_p(4)=\operatorname{ord}_p(k)=(p-1)/2\}$.

## 0. Verdict

> **Densities [MODEL, joint-corrected §3.3; COMPUTED §6]:**
> $\delta_{36,2}\approx0.340$, $\delta_{18,2}\approx0.147$,
> $\delta_{10,2}\approx0.188$, $\delta_{6,2}\approx0.198$,
> $\delta_{-30,2}\approx0.184$ (empirical at $2\cdot10^6$; corrected model
> agrees to $\le0.3\%$). The $j=2$ sector is $75$–$89\%$ of $P_k$ empirically.
>
> **Unconditionality: [GRH needed at one precise step; otherwise OPEN].**
> Positive lower density for $G_{k,2}$ is **not** currently provable
> unconditionally by finite Chebotarev + Brun–Titchmarsh. The finite part
> ($\ell\le y_0$) and the large-$\ell$ part ($\ell\gtrsim\sqrt X\log X$, via
> small order) are unconditional. The intermediate range
> $y_0<\ell\lesssim\sqrt X\log X$ needs
> $\#\{\text{failure at }\ell\}\ll\pi(X)/\ell^2$ summed over $\ell$ — i.e. a
> uniform (averaged) Chebotarev bound for $K_\ell=\mathbb Q(\zeta_\ell,4^{1/\ell},k^{1/\ell})$
> up to $\ell\asymp\sqrt X$. Brun–Titchmarsh gives only $\ll\pi(X)/\ell$
> (sum diverges); unconditional Lagarias–Odlyzko gives an asymptotic only for
> $\ell\le(\log X)^c$. GRH (Hooley) closes exactly this range. §4.

Two corrections to the brief as posed are load-bearing (§1–§2): in the $j=2$
sector $4,k$ must be quadratic **residues** (not non-residues; $4$ is a square
in $\mathbb Z$ anyway), and the inclusion–exclusion is a **double** Möbius sum
over $(m,n)$ for $(4,k)$ separately — the single sum $\sum_{m\ {\rm odd}}\mu(m)N_{2m}$
counts a strictly larger "gcd sector" (§2.2, with counterexamples).

## 1. Exact characterization of $j_p=2$ **[PROVED]**

Write $N=p-1$, $4=g^u$, $k=g^v$ for a generator $g$ of $\mathbb F_p^\times$,
$j_a=\gcd(N,\text{ind}_a)$ the index of $a\in\{4,k\}$, so
$\operatorname{ord}_p(a)=N/j_a$. For a prime $\ell\mid N$:
$a$ is an $\ell$-th power in $\mathbb F_p^\times \iff \ell\mid j_a
\iff a^{N/\ell}\equiv1\pmod p \iff \ell\mid\text{ind}_a$.

**Lemma.** $\operatorname{ord}_p(a)=(p-1)/2$ ($a\in\{4,k\}$) iff

1. ($2$-condition $C_2(a)$) $v_2(j_a)=1$, i.e. $\min(e_2,v_2(\text{ind}_a))=1$
   where $e_2=v_2(N)$: concretely
   - $e_2=1$ ($p\equiv3\pmod4$): $a$ is a square mod $p$;
   - $e_2\ge2$ ($p\equiv1\pmod4$): $a$ is a square but **not** a $4$-th power mod $p$;
2. (odd maximality) for every odd prime $\ell\mid N$: $a$ is **not** an
   $\ell$-th power mod $p$ (equivalently $a^{N/\ell}\not\equiv1$, i.e.
   $\ell\nmid j_a$).

*Proof.* $j_a=2$ iff $v_2(j_a)=1$ and $v_\ell(j_a)=0$ for all odd $\ell$.
$v_2(j_a)=\min(e_2,\alpha)$ with $\alpha=v_2(\text{ind}_a)$ (capped at $e_2$):
$=1$ iff ($e_2=1$ and $\alpha\ge1$, i.e. $a$ a square) or ($e_2\ge2$ and
$\alpha=1$, i.e. $a$ a square with $\text{ind}_a\not\equiv0\pmod4$, i.e. not a
$4$-th power, using $4\mid N$). For odd $\ell$: $\ell\nmid j_a$ iff
$\ell\nmid N$ or $\ell\nmid\text{ind}_a$. ∎

Consequences, correcting the brief's parenthetical:

- (2) at $\ell=2$ says $a^{(p-1)/2}\equiv1$: by Euler, $(a/p)=+1$. **Both $4$
  and $k$ are quadratic residues** in the $j=2$ sector ($4$ always is, being
  $2^2$; $k$ must satisfy $(k/p)=+1$). Non-residue is the index-**1**
  (primitive root) $2$-condition, shifted by one power of $2$ here.
  Empirically every first $j=2$ example has Legendre $(k/p)=+1$ (§6).
- Maximality failure at an odd $\ell$ is: $\ell\mid N$ **and** ($4$ is an
  $\ell$-th power **or** $k$ is an $\ell$-th power). Given $\ell\mid N$ each
  event has probability $1/\ell$ in the tower model, the union $\approx2/\ell$
  (failure is "either drops", not "both drop").
- $C_2$ is a **finite** condition: it depends only on $\text{ind}_a\bmod4$
  ($e_2\ge2$) resp. $\bmod2$ ($e_2=1$), i.e. on Frobenius in
  $\mathbb Q(\zeta_4,4^{1/4},k^{1/4})=\mathbb Q(i,\sqrt2,k^{1/4})$ — a union of
  conjugacy classes there. No infinite $2$-tower occurs (contrast $P_k$ as a
  whole, Phase 39 §2.2). Odd maximality at $\ell$ depends only on
  $\ell$-th power status, i.e. on Frobenius in
  $\mathbb Q(\zeta_\ell,4^{1/\ell},k^{1/\ell})$. This finiteness per $\ell$ is
  what makes the $j=2$ sector cleaner than $P_k$ overall — but uniformity in
  $\ell$ is the whole problem (§4).

## 2. Inclusion–exclusion: the exact formula

### 2.1 Double Möbius sum **[PROVED]**

Let $J_4,J_k$ be the indices, $C_2=C_2(4)\wedge C_2(k)$. For odd $m,n$ let

$$
M_{m,n}(X)=\#\{p\le X: C_2(p),\ m\mid p-1,\ 4\text{ is an }m\text{-th power},
\ n\mid p-1,\ k\text{ is an }n\text{-th power}\}.
$$

Then, with finite sums ($m,n\le X$),

$$
\boxed{\;N_2(X)=\sum_{m,n\ {\rm odd}}\mu(m)\mu(n)\,M_{m,n}(X)\;}
\qquad N_2(X)=\#\{p\le X:p\in G_{k,2}\}.
$$

*Proof.* $\mathbf 1_{J_4^{\rm odd}=1}=\sum_{m\mid J_4}\mu(m)$ and similarly for
$k$; multiply, and impose $C_2$ (which says $v_2(J_4)=v_2(J_k)=1$). The term
$m\mid J_4$ is exactly "$m\mid p-1$ and $4$ is an $m$-th power mod $p$". ∎

$M_{m,n}$ is a Chebotarev condition in
$L_{m,n}=\mathbb Q(\zeta_{4\operatorname{lcm}(m,n)},\,4^{1/4m},\,k^{1/4n})$
($4m=\operatorname{lcm}(4,m)$ since $m$ odd): $4$ an $m$-th power and
$C_2(4)$ together are splitting/non-splitting conditions for
$\mathbb Q(\zeta_{4m},4^{1/4m})$ ($4^{1/4m}$ encodes both $2$-power conditions:
square $\wedge$ not $4$-th power, via the $\mathbb Q(i)$-branch). Hence
$M_{m,n}(X)=c_{m,n}\,\mathrm{li}\,X+(\text{Chebotarev error})$ with
$c_{m,n}=|\mathcal C_{m,n}|/|\mathrm{Gal}(L_{m,n}/\mathbb Q)|$ for a union of
classes $\mathcal C_{m,n}$, and the $j=2$ density (when it is evaluated by
GRH/tower methods, §4) is $\delta_{k,2}=\sum_{m,n}\mu(m)\mu(n)c_{m,n}$,
absolutely convergent after grouping by $\ell$ (§3).

Relation to the brief's $K_{2m}=\mathbb Q(\zeta_{2m},4^{1/2m},k^{1/2m})$:
complete splitting in $K_{2m}$ is "$2m\mid p-1$ and $4,k$ are $2m$-th powers",
density $1/[K_{2m}:\mathbb Q]$ (Chebotarev, unconditional for fixed $m$).
That condition includes the square condition but **not** the
not-a-$4$-th-power half of $C_2$ when $e_2\ge2$; $C_2$ needs level $4m$, not
$2m$. Diagonal terms $M_{m,m}$ are the $K_{4m}$-analogue of the brief's
$N_{2m}$.

### 2.2 Why the single sum is wrong (gcd sector)

$\sum_{m\ {\rm odd}}\mu(m)N_{2m}^{\rm split}(X)$ counts
$\{p:2\mid J_4,\ 2\mid J_k,\ \gcd(J_4^{\rm odd},J_k^{\rm odd})=1\}$ (Möbius over
$\gcd$), which strictly contains $G_{k,2}$: e.g. $k=36$, $p=5$:
$J_4=2$, $J_{36}=4$ ($\operatorname{ord}_5(36)=1$) — counted by the single sum,
but $\operatorname{ord}_5(36)\ne\operatorname{ord}_5(4)$ **[COMPUTED §6]**.
Each base needs its own Möbius (its own maximality at each $\ell$). The single
sum would give a lower-density bound for a set that is not a subset of $P_k$.

## 3. The density $\delta_{k,2}$: product formula

### 3.1 Odd $\ell$ factor **[MODEL]**

At odd $\ell$, $4,k$ are independent in
$\mathbb Q^\times/(\mathbb Q^\times)^\ell$ for all five $k$ (Phase 39 §2.1:
$v_3$- or $v_5$-coefficient a unit mod $\ell$), so the $\ell$-th power symbols
of $4,k$ are independent uniform in $\mathbb Z/\ell$ given $\ell\mid p-1$.
With $\mathbb P(\ell\mid p-1)=1/(\ell-1)$ (density of $p\equiv1\pmod\ell$):

$$
L_\ell^{(2)}=\Big(1-\tfrac1{\ell-1}\Big)+\tfrac1{\ell-1}\Big(1-\tfrac1\ell\Big)^{2}
=1-\frac{2\ell-1}{\ell^2(\ell-1)}=1-\frac2{\ell^2}+O(\ell^{-3}),
\qquad
\prod_{\ell\ {\rm odd}}L_\ell^{(2)}=0.58940\ \textbf{[COMPUTED]}.
$$

(Primes $\le10^5$; tail factor $\ge0.99997$ since
$\sum_{\ell>10^5}(2\ell-1)/(\ell^2(\ell-1))\le3\cdot10^{-5}$.) Empirical
failure rates $1-L_\ell^{(2)}$ at $2\cdot10^6$ match to $\le3\%$ relative for
$\ell\le31$, all $k$ (§6). Absolute convergence ($\sum2/\ell^2<\infty$) is
what makes $\delta_{k,2}>0$ plausible at all.

### 3.2 The $2$-factor $L_2^{(2)}(k)$ **[MODEL, exact for $k=36,18$]**

Enumerate $S_q=\log_g q$ mod $4$ (independent uniform model, $e_2=1,2,\ge3$
with weights $1/2,1/4,1/4$; $\text{ind}_4=2S_2$; sign term
$\log_g(-1)=2^{e-1}$ for $k=-30$) **[COMPUTED exact rationals]**:

| $k$ | $e_2=1$ | $e_2=2$ | $e_2\ge3$ | $L_2^{(2)}(k)$ | naive $\delta_{k,2}=L_2^{(2)}\cdot0.58940$ |
|---|---|---|---|---|---|
| 36 | $1$ | $1/4$ | $1/4$ | $\mathbf{5/8=0.625}$ | 0.36837 |
| 18 | $1/2$ | $0$ | $0$ | $\mathbf{1/4=0.25}$ | 0.14735 |
| 10 | $1/2$ | $1/8$ | $1/8$ | $5/16=0.3125$ | 0.18419 |
| 6 | $1/2$ | $1/8$ | $1/8$ | $5/16=0.3125$ | 0.18419 |
| −30 | $1/2$ | $1/8$ | $1/8$ | $5/16=0.3125$ | 0.18419 |

Exactness notes. For $k=36$ and $k=18$ the conditions collapse to Legendre
symbols, so the values are **exact** (no quartic-symbol independence needed):

- $k=36$: $C_2\iff p\equiv3\pmod4$ **or** $p\equiv13\pmod{24}$
  ($e_2\ge2$ branch: $(2/p)=-1$ and $(3/p)=+1$ force $p\equiv5\pmod8$,
  $p\equiv\pm1\pmod{12}$, i.e. $13\bmod24$). Density $1/2+1/8=5/8$.
- $k=18$: $C_2\iff p\equiv7\pmod8$. Indeed for $e_2\ge2$, $C_2(4)$ forces
  $(2/p)=-1$, hence $(18/p)=(2/p)=-1$, so $C_2(18)$ fails — the $e_2\ge2$
  branch is empty because $[18]=[2]$ in $\mathbb Q^\times/(\mathbb Q^\times)^2$
  (Phase 39 §2.2). For $e_2=1$, $C_2\iff(18/p)=+\iff(2/p)=+\iff p\equiv7\pmod8$.
  Density $1/4$.

For $k=10,6,-30$ the $e_2\ge2$ condition involves quartic symbols
($S_q\bmod4$, $q\mid k$); $5/16$ is the value under independence of
$(S_2,S_3,S_5)\bmod4$ in $\mathbb Q(i,2^{1/4},3^{1/4},5^{1/4})$. Empirically
the $C_2$ densities at $2\cdot10^6$ are $0.31323,0.31233,0.31361$ vs $0.3125$
model (and $0.62570$ vs $0.625$, $0.25015$ vs $0.25$ for $36,18$) — the
independence/finite-field values hold to $<0.4\%$ **[COMPUTED]**.

### 3.3 (2,3)- and (2,5)-joint corrections; corrected $\delta_{k,2}$

The $2$-condition and the $\ell=3$ (resp. $\ell=5$) condition are **not**
independent when $3\mid k$ (resp. $5\mid k$): $(3/p)$ is determined by
$p\bmod12$ (resp. $(5/p)$ by $p\bmod5$), and a $C_2$ branch can force
$p\bmod3$ (resp. $p\bmod5$), hence force or forbid $\ell\mid p-1$. Branch
analysis over mod-$24$ (resp. mod-$40$) classes, with $\ell$-th power symbols
uniform given the class (finite Chebotarev in
$\mathbb Q(\zeta_{24},2^{1/3},3^{1/3})$ resp. $\mathbb Q(\zeta_{40},2^{1/5},5^{1/5})$;
given $3\mid p-1$, both-non-cube probability is $4/9$, both-non-$5$th-power
$(4/5)^2$), gives **[PROVED modulo that finite Kummer disjointness — and
COMPUTED-verified to $\le0.1\%$, §6]**:

| $k$ | joint factor | naive product | correction |
|---|---|---|---|
| 36 | $\mathbb P(C_2\wedge\text{pass}_3)=5/12=0.41667$ | $\tfrac58\cdot\tfrac{13}{18}=0.45139$ | $\times12/13=0.9231$ |
| 6 | $\mathbb P(C_2\wedge\text{pass}_3)=35/144=0.24306$ | $\tfrac5{16}\cdot\tfrac{13}{18}=0.22569$ | $\times14/13=1.0769$ |
| 10 | $\mathbb P(C_2\wedge\text{pass}_5)=29/100=0.29$ | $\tfrac5{16}\cdot0.91=0.28438$ | $\times1.0198$ |
| 18, −30 | naive products $13/72$, $65/288$ (resp. for $\ell=5$) | — | $\times1$ (no forcing: $C_2$ is mod $8$, resp. $S_3,S_5$ can absorb parity) |

Mechanisms: $k=36$: the $p\equiv13\pmod{24}$ branch has $3\mid p-1$ always
(only $4/9$ pass) instead of the average $13/18$. $k=6$: the $e_2\ge2$ branch
($S_3\equiv S_2\pmod4$, $S_2$ odd) forces $(3/p)=-1$, hence $3\nmid p-1$ and
pass$_3$ automatic. $k=10$: the $e_2\ge2$ branch forces $(5/p)=-1$, hence
$5\nmid p-1$ and pass$_5$ automatic. For $\ell\ge7$ (and $\ell=5$ when
$5\nmid k$, $\ell=3$ when $3\nmid k$ in the relevant symbol) no $C_2$ branch
forces $p\bmod\ell$, and the Kummer fields at distinct primes are linearly
disjoint over the cyclotomic base, giving the product over the remaining
$\ell$ (empirically: all other joint ratios $0.999$–$1.000$, §6).

Corrected densities $\hat\delta_{k,2}=(\text{joint})\times\prod_{\ell\ge5}L_\ell^{(2)}$
($\prod_{\ell\ge5}=0.81609$) resp. $\times\prod_{\ell\ne5}L_\ell^{(2)}$ ($0.64769$)
for $k=10$:

| $k$ | $\hat\delta_{k,2}$ (corrected model) | empirical $2\cdot10^6$ | empirical share of $P_k$ | model share $\hat\delta^{(0)}_{k,2}/\hat\delta_k^{\rm Ph39}$ |
|---|---|---|---|---|
| 36 | **0.34004** | 0.33990 | 85.3% | 80.9% |
| 18 | **0.14735** | 0.14698 | 75.3% | 68.1% |
| 10 | **0.18783** | 0.18797 | 86.2% | 80.9% |
| 6 | **0.19836** | 0.19824 | 89.1% | 80.9% |
| −30 | **0.18419** | 0.18376 | 84.9% | 80.9% |

Here $\hat\delta_k^{\rm Ph39}=L_2^{P_k}\cdot0.63764$ is Phase 39's model
($0.455,0.216,0.228,0.228,0.228$). Empirical shares exceed model shares
because Phase 39's $\hat\delta_k$ overestimates the true $\delta_k$ through
entanglement in the *higher* index sectors/deeper $2$-tower of $P_k$ overall,
whereas the $j=2$ sector sees only mod-$4$ at $2$ and the explicit
$(2,3)$/$(2,5)$ joints above. Identity check: empirical
$\hat\delta_{k,2}=\delta_k^{\rm emp}\times\text{share}^{\rm emp}$ **by
construction** ($0.39839\times0.8532$, etc.). Under GRH the $j=2$ sector
alone would give `DensityHypFour` with any $c<\delta_{18,2}\approx0.147$;
$c=1/10$ remains a safe conjectural witness (Phase 39 §6).

## 4. Unconditionality audit (core)

### 4.1 Decomposition of a lower-bound attempt

For fixed $y_0$ (to be chosen large) and $X\to\infty$:

$$
\underbrace{G_{k,2}}_{\text{want }\gg\pi(X)}
=\underbrace{\{C_2\ \wedge\ \text{pass}_\ell\ \forall\ell\le y_0\}}_{\text{(I) finite}}
\setminus
\underbrace{\bigcup_{\ell>y_0}\text{Bad}_\ell}_{\text{tail}},\qquad
\text{Bad}_\ell=\{p:\ell\mid p-1,\ 4\text{ or }k\ \ell\text{-th power}\}.
$$

(I) is a fixed finite Chebotarev condition (compositum over $\ell\le y_0$
plus the $C_2$ field): its density $c_{y_0}$ exists **unconditionally**
(Chebotarev density theorem), and $c_{y_0}\downarrow\delta_{k,2}^{\rm Haar}$
as $y_0\to\infty$ by §3. Choose $y_0$ with $c_{y_0}\ge\delta_{k,2}/2$ (model
value §3). It remains to show $\#\bigcup_{\ell>y_0}\text{Bad}_\ell\le(\delta/4)\pi(X)$
for large $X$. Split the tail at $\ell\asymp\sqrt X\log X$ (§4.4, §4.5).

### 4.2 Degrees and discriminants **[PROVED bounds]**

$[K_{2m}:\mathbb Q]\le\varphi(2m)\cdot m\cdot2m\le2m^{3}$ for odd $m$
($4^{1/2m}=2^{1/m}$); $[L_{m,n}:\mathbb Q]\ll(mn)^2$ (crude), and
$\log|\Delta|\ll n\log m$ for these Kummer/cyclotomic fields (ramified primes
$\le2m$resp. $4mn$). For prime $\ell$ (the tail), $[K_\ell]\asymp\ell^3$,
$\log|\Delta_{K_\ell}|\ll\ell^3\log\ell$. Comparing with the heuristic main
term $\pi(X)/\ell^2$ for $\text{Bad}_\ell$ is the whole difficulty.

### 4.3 Effective Chebotarev: what each hypothesis buys

**Needed theorem (GRH form).** *Lagarias–Odlyzko under GRH (explicit
formula; e.g. Murty's effective Chebotarev): for a Galois field $K$ and class
$\mathcal C$,*
$\pi_{\mathcal C}(X)=\frac{|\mathcal C|}{|G|}\mathrm{li}\,X
+O\!\big(\sqrt X\,[K:\mathbb Q]^{A}(\log X)^{B}\big)$
*for absolute $A,B$ (sharper forms replace $[K]^A$ by
$\log\Delta_K+n_K\log X$).* Summing over $m,n\le y$ (double sum,
$[L_{m,n}]\ll y^4$): total error $\ll\sqrt X\,y^{4A+2}(\log X)^B=o(\pi(X))$
for $y=X^{\theta}$, any $\theta<1/(8A+4)$ (single-sum bookkeeping:
$\theta<1/(6A+2)$). So GRH handles levels up to a small power $X^\theta$;
Hooley's argument additionally averages the explicit-formula bounds over
the Kummer characters in the intermediate range (§4.5). **[GRH-CONDITIONAL]**

**Unconditional form.** *Lagarias–Odlyzko (1977), unconditional:*
error $\ll X\exp(-c(\log X)^\alpha/(\log\Delta_K)^\beta)\cdot\Delta_K^{O(1)}$
($\alpha,\beta>0$ absolute; zero-free region, exceptional-zero term aside).
For $K_\ell$: $\log\Delta\asymp\ell^3\log\ell$, so the error beats the main
term $\pi(X)/\ell^2$ only when $\ell^3\log\ell\ll(\log X)^{\alpha/\beta}$,
i.e. $\ell\le(\log X)^{c}$ for some absolute $c>0$. In particular the brief's
"$O(Xe^{-c\sqrt{\log X}})[K]^A$ for $m\le y=X^{o(1)}$" is **not** a correct
unconditional statement: $e^{-c\sqrt{\log X}}$ is the shape *per fixed field*,
but the $[K]^A$/discriminant dependence (here $\exp(O(\ell^3\log\ell))$
factors, and the zero-free region itself shrinks with $n_K,\Delta_K$)
restricts unconditional effectivity to polylogarithmic $\ell$. The
$\sqrt X$ saving is GRH, not Lagarias–Odlyzko. (For *fixed* $y_0$ no rate is
needed at all — §4.1(I); the rate question is only about growing $y$.)

### 4.4 Large $\ell$: small-order counting **[PROVED, unconditional]**

If $\ell>\sqrt X\log X$ and $p\in\text{Bad}_\ell$ (for $a=4$ or $k$), then
$\operatorname{ord}_p(a)\mid(p-1)/\ell$, so $\operatorname{ord}_p(a)<\sqrt X/\log X=:Z$.
Primes with $\operatorname{ord}_p(a)=d$ divide $\Phi_d(a)$ in $\mathbb Z$
($a$ is a root of $\Phi_d\bmod p$ and $p\nmid d$), and
$|\Phi_d(a)|\le(|a|+1)^{\varphi(d)}$, so their number is
$\le\omega(|\Phi_d(a)|)\le\varphi(d)\log(|a|+1)/\log2$. Summing $d\le Z$:

$$
\#\{p\le X:\min(\operatorname{ord}_p4,\operatorname{ord}_pk)<Z\}
\ll\sum_{d\le Z}\varphi(d)\ll Z^2\ll X/(\log X)^2=o(\pi(X)).
$$

So the tail $\ell\gtrsim\sqrt X\log X$ is $o(\pi(X))$ unconditionally. ∎

### 4.5 Intermediate $\ell$: the gap (where GRH is needed)

For $y_0<\ell\le\sqrt X\log X$, Brun–Titchmarsh (Montgomery–Vaughan form
$\pi(X;\ell,1)\le2X/(\varphi(\ell)\log(X/\ell))$) applied to
$\text{Bad}_\ell\subseteq\{p\equiv1\pmod\ell\}$ gives only

$$
\#\text{Bad}_\ell\ \ll\ \frac{X}{\ell\log X}\ \asymp\ \frac{\pi(X)}{\ell},
\qquad
\sum_{y_0<\ell\le\sqrt X}\#\text{Bad}_\ell\ \ll\ \pi(X)\sum_{y_0<\ell\le\sqrt X}\frac1\ell
\ \sim\ \pi(X)\big(\log\log\sqrt X-\log\log y_0\big)\ \to\ \infty\cdot\pi(X)\text{ (ratio)}.
$$

Honest bookkeeping: the *heuristic* density of $\text{Bad}_\ell$ is
$\pi(X)(2\ell-1)/(\ell^2(\ell-1))\asymp2\pi(X)/\ell^2$ and
$\sum_{\ell>y_0}2/\ell^2\asymp2/(y_0\log y_0)$ converges — confirmed
empirically to $\ell=31$ (§6). But the extra factor $1/\ell$ (the
$\ell$-th power condition, probability $1/\ell$ given $\ell\mid p-1$) is
**not** supplied by Brun–Titchmarsh, which sees only the progression
$p\equiv1\pmod\ell$. Inserting it "by BT" is circular: it is exactly a
uniform upper-bound Chebotarev theorem for splitting in $K_\ell$,
$\#\text{Bad}_\ell\ll_C\pi(X)/\ell^2$ for all $\ell\le\sqrt X\log X$,
equivalently an averaged Bombieri–Vinogradov-type theorem for the fields
$K_\ell$ uniform to $\ell\asymp\sqrt X$. Unconditional Lagarias–Odlyzko
fails here by §4.3 (it is effective only for $\ell\le(\log X)^c$, and its
error for $\ell$ in the gap exceeds the main term $\pi(X)/\ell^2$).
GRH supplies this range (pointwise to $X^\theta$, averaged beyond, à la
Hooley); Lenstra's refinements weaken *which* GRH is assumed (GRH for
certain smaller fields/characters) but remain GRH-conditional. This is the
same obstruction as for Artin's conjecture: maximality at a growing prime
$\ell\asymp\sqrt X$ is a Chebotarev condition in a field of degree
$\asymp\ell^3\asymp X^{3/2}$, beyond unconditional effectivity, while
$\ell\gg\sqrt X$ is saved only by the small-order trick of §4.4.

> **Sufficient unconditional input (UB) (would suffice; not presently available
> from BT + Lagarias–Odlyzko in standard form):** for each fixed $y_0$,
> $\sum_{y_0<\ell\le\sqrt X\log X}\#\text{Bad}_\ell(X)\le\varepsilon(y_0)\pi(X)$
> for $X$ large, with $\varepsilon(y_0)\to0$ as $y_0\to\infty$ — e.g. an
> averaged $\#\text{Bad}_\ell\ll\pi(X)/\ell^2$ over $\ell\le\sqrt X\log X$
> (BV-Chebotarev for $K_\ell$). Given (UB), §4.1(I)+§4.4 give unconditional
> positive lower density $\ge c_{y_0}-\varepsilon(y_0)-o(1)>0$ for $y_0$
> large. **[OPEN whether (UB) is provable unconditionally with current
> technology; no such theorem is cited here.]**

**Verdict (task's three-way choice): [GRH needed — precise step: uniform/
averaged Chebotarev in the intermediate range $y_0<\ell\lesssim\sqrt X\log X$
(§4.5); the statement itself is open unconditionally, not disproved].**
Consequently no unconditional $c>0$ in `DensityHypFour` is obtained from the
$j=2$ sector today, matching Phase 39's verdict (§4 there: "OPEN",
now with the gap localized to intermediate $\ell$ for the fixed-index sector).

## 5. $k=36$: the both-squares case in the $j=2$ sector

Both $4=2^2$ and $36=6^2$ are squares in $\mathbb Z$ (Phase 39 §2.2: this is
why $L_2^{P_k}=5/7$ vs $5/14$ overall). In the $j=2$ sector (§3.2):
$e_2=1$ branch is automatic for both bases (density $1/2$ of primes pass
$C_2$ there, vs $1/4$ for the other $k$, and vs $1/4$ total for $k=18$ whose
$[k]=[2]$ correlation kills its $e_2\ge2$ branch); $e_2\ge2$ branch needs
$p\equiv13\pmod{24}$ (density $1/8$). Total $L_2^{(2)}(36)=5/8$, exactly
double the $5/16$ of $k=10,6,-30$ and $5/2\times$ that of $k=18$:

$$
\delta_{36,2}=\underbrace{\tfrac5{12}}_{(2,3)\text{-joint, §3.3}}\cdot
\prod_{\ell\ge5}L_\ell^{(2)}=0.34004,
\qquad\text{vs naive-product }0.36837.
$$

The $(2,3)$-entanglement here is forced-$3\mid p-1$ on the $13\bmod24$
branch (not a deeper-tower effect): $C_2$ for $36$ is a mod-$24$ condition,
and mod $24$ determines $p\bmod3$. Note the contrast with $P_k$ overall
(Phase 39: $\mathbb P(\text{ok}_3\mid\text{ok}_2)=0.709<0.769$): for the
$j=2$ sector the correction is the exact factor $12/13$ above, driven by the
same mod-$12$ coupling but through the *maximality* condition at $3$
(pass prob $4/9$ given $3\mid p-1$ vs marginal $13/18$). Squareness of $36$
does **not** force any odd-$\ell$ relation ($[36]$ independent of $[4]$ mod
$\ell$ for odd $\ell$, Phase 39 §2.1); its entire specialness is at $\ell=2$
plus this $(2,3)$ joint.

## 6. Computational evidence **[COMPUTED]**

`phase40_sector_density.py` (stdlib; $X=2\cdot10^6$, $\pi=148933$, $\approx$6 s):
odd product $0.5893985$ (tail $\ge0.99997$ factor); exact rational
$L_2^{(2)}$ by mod-$4$ enumeration ($5/8,1/4,5/16,5/16,5/16$); empirical
densities of $P_k$/$G_{k,2}$/$C_2$/pass$_3$/pass$_5$ and joints; per-$\ell$
failure rates; gcd-sector counterexamples ($k=36,p=5$: $J_4=2,J_{36}=4$).

Checkpoint densities of $G_{k,2}$ ($10^5,5\cdot10^5,10^6,2\cdot10^6$):
$36$: $0.34122,0.34003,0.33949,0.33990$;
$18$: $0.14867,0.14827,0.14752,0.14698$;
$10$: $0.18766,0.18732,0.18795,0.18797$;
$6$: $0.20069,0.19922,0.19910,0.19824$;
$-30$: $0.18359,0.18123,0.18274,0.18376$.
Stable to $\lesssim0.002$ since $10^5$ (finite-range evidence only, cf.
Phase 39 §8 caveat on $\log\log X$ range).

Failure rates $\#\text{Bad}_\ell/\pi(2\cdot10^6)$ vs model
$(2\ell-1)/(\ell^2(\ell-1))$ (all $k$ agree to shown precision; $k=36$ shown):
$\ell=3$: $0.27778/0.27778$; $5$: $0.08960/0.09000$; $7$: $0.04440/0.04422$;
$11$: $0.01701/0.01736$; $13$: $0.01227/0.01233$; $17$: $0.00720/0.00714$;
$19$: $0.00573/0.00569$; $23$: $0.00397/0.00387$; $29$: $0.00239/0.00242$;
$31$: $0.00197/0.00212$. The $1/\ell^2$ heuristic tail is real — §4.5 is
about proving its upper-bound form in the intermediate range, not about
its truth.

Joint ratios (both)/(marginals): $(C_2,\text{pass}_3)$:
$36$: $0.9224$ (exact $12/13=0.9231$); $6$: $1.0763$ (exact $14/13$);
$18,10,-30$: $0.9993,0.9982,1.0003$.
$(C_2,\text{pass}_5)$: $10$: $1.0193$ (exact $1.0198$);
$36,18,6,-30$: $0.9996,1.0000,0.9997,0.9992$. Corrected-model $\hat\delta_{k,2}$
vs empirical: relative differences $-0.04\%,-0.25\%,+0.07\%,-0.06\%,-0.23\%$.

## 7. Per-$k$ summary

| $k$ | $L_2^{(2)}$ | $\hat\delta_{k,2}$ corrected [MODEL] | GRH-conditional lower density via $G_{k,2}$ | unconditional |
|---|---|---|---|---|
| 36 | $5/8$ (exact) | 0.340 | yes ($c<0.340$) | OPEN (§4.5) |
| 18 | $1/4$ (exact) | 0.147 | yes ($c<0.147$) | OPEN |
| 10 | $5/16$ | 0.188 | yes | OPEN |
| 6 | $5/16$ | 0.198 | yes | OPEN |
| −30 | $5/16$ | 0.184 | yes | OPEN |

($L_2^{(2)}(18)=1/4$ exactness and $L_2^{(2)}(36)=5/8$ are §3.2; the
$(2,3)$/$(2,5)$ joints for $36,6,10$ are §3.3.) The $j=2$ sector alone
suffices for `DensityHypFour` under GRH with e.g. $c=1/10$ for all five $k$
(worst case $k=18$, $\delta_{18,2}\approx0.147$); unconditionally the
intermediate-$\ell$ Chebotarev bound (§4.5, box) is the single missing input.
Existence of the density $\delta_{k,2}$ itself is likewise
[GRH-CONDITIONAL]/tower-model, not proved here; only $\liminf$ statements
would be needed for `DensityHypFour`.

## References (in-tree + named standard theorems)

- Phase 39 S1: `research/phase39/PHASE39_DENSITY_THEORY.md` (§§1–4, 8:
  fixed-$d$ finiteness, $L_2^{P_k}$ values $0.714/0.339/0.357$, odd product
  $0.63764$, Hooley architecture); `PHASE39_DENSITY_DATA.md` (empirical
  $\delta_k$); `phase39_density_probe.json` (source of $L_2^{P_k}$ inputs).
- Chebotarev density theorem (unconditional, fixed field) — §4.1(I).
- Lagarias–Odlyzko effective Chebotarev (1977): unconditional error form
  and GRH form as quoted in §4.3 (cf. Murty, *Problems in Analytic Number
  Theory*, effective Chebotarev under GRH).
- Brun–Titchmarsh (Montgomery–Vaughan form for $\pi(X;q,1)$) — §4.5.
- Hooley (1967): Artin density under GRH; Lenstra (1977): weakened GRH
  hypotheses for Artin-type densities (still conditional) — §4.5.
- Script/output: `research/phase40/computational/phase40_sector_density.py`,
  `phase40_sector_density.json` (§6).
