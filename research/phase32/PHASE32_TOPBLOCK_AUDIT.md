# Phase 32 (S1) — Top Dyadic Block Audit: moving split at $\mathrm{ord}_p(4)>X/4$

**Scope.** Base $4$ track, $k\in\{36,18,10\}$.  Deliverable only: this file.
No Lean files were edited.  Computation (stdlib only):
`research/phase32/computational/phase32_s1_topblock.py`
(S1-prefixed, to avoid clobbering the parallel S2 script
`phase32_topblock.py`), output
`research/phase32/computational/phase32_s1_topblock.json`.
Run: `python research/phase32/computational/phase32_s1_topblock.py`
(default $X_{\max}=10^7$), exit $0$, $15.3$ s, `failures: []`.
All census counts below are exact admissible-prime counts to $10^7$;
all $\omega_p$-dependent quantities use the Phase 31 S1 $\mu$-model
$\mu_p=\log(p\log4)-\log(\log p)$ and are labelled **[HEURISTIC model]**
unless marked **[COMPUTED truncated]** (Phase 26/29/31 $Q$-truncated data).

**Labels.** [PROVED] paper derivation/certain finite algebra.
[COMPUTED] exact enumeration in the delivered run (adm sets, $d_p$,
$\varphi(d_p)$ are exact; no $q$-truncation).  [HEURISTIC] random-model
size reasoning.  [BLOCKED] the attempted route cannot pass this step
with available/standard inputs (no impossibility claim for HT-AD).

## 0. Verdict up front

| Question | Verdict |
|---|---|
| Top block $\{p\le X:\mathrm{ord}_p(4)>X/4\}$: $t_p$ forced? | **[PROVED]** $t_p=1$ exactly, $p\in(X/2,X]$, $d_p=(p-1)/2$. Not $t_p\in\{1,2\}$, not $t_p\le3$ (§1). |
| Top count / mass share | **[COMPUTED]** count $35$–$41\%$ of admLe at $10^6$–$10^7$ (not $85\%$; $85\%$ is the *cumulative* $t_p=1$ fraction); $\mu$-model mass $\mathrm{MainMu}_{\rm top}=\Theta(1)$ ($0.21$–$0.62$), share $2.2$–$3.7\%$ at $10^6$–$10^7$, $\asymp c/\log_2X$ (not $\sim0.9$ of Main) (§1–2). |
| Top pairs in q-side Step B ($e_q>X$, singleton fibres)? | **[PROVED]** *conditional*: every pair with $e_q>X$ is singleton with $p=\alpha_q$. **[HEURISTIC]** heuristically almost all top pairs are of this type (Phase 29 model). Universal claim "every top $q$ has $e_q>X$" is **false** — explicit counterexamples (§3). |
| Top-block cancellation $\sum_{\rm top}D_p=o(\mathrm{Main})$ provable by q-side/character averaging? | **[BLOCKED — top block is (a subset of) the Step B regime]**. Each top modulus $d_p=(p-1)/2\asymp p/2$ occurs for exactly one $p$; each $e_q>X$ fibre is a singleton. No averaging variable exists (§3). Signed statement itself is heuristically true (§5). |
| Small-moving CS bound $\sqrt{N_{\rm small}\sum_{\rm small}\mathrm{pairs}_p}=o(\mathrm{Main})$? | **[HEURISTICALLY FALSE]** conditional on $\mathrm{Main}\asymp\log X$: overshoot factor $\approx3.3$–$4.0\times10^3$ at $X=10^6$ and $\approx2.5$–$3.0\times10^4$ at $X=10^7$ ($\mu$-model pairs), growing $\asymp X/(\log X)^{3/2}$. Even with the ideal $\sum|D_p|^2\approx\mathrm{Main}_{\rm small}$ CS overshoots by $\approx32$–$35$ at $10^6$, $\approx84$–$91$ at $10^7$ (§4). CS route dead. |
| Smallest sub-statements | $\mathrm{TopSigned}$: heuristically true, **[BLOCKED]** to prove. $\mathrm{SmallSigned}$: heuristically true, $\equiv$ HT-AD modulo Top. $\mathrm{SmallCS}_{\rm pairs}$ ($N_{\rm small}\sum\mathrm{pairs}=o(\mathrm{Main}^2)$): sufficient for SmallSigned but heuristically **false** — do not use (§5). |

**Bottom line:** the moving split at $X/4$ does not circumvent HT-AD.
The top piece is one dyadic unit of mass ($\Theta(1)$) sitting inside
the Phase 29 Step B singleton regime; the small piece carries
$96$–$98\%$ of the $\mu$-model mass and is HT-AD itself modulo the top
piece; and the only second-moment (CS) sufficient condition for the
small piece is heuristically false by a polynomial factor.

## 0.5 Corrections to the brief (load-bearing)

The task text contains five claims that are wrong as stated; each is
corrected below with proof or computation, because they propagate into
the verdicts.

1. **"$t_p\in\{1,2\}$, possibly $3$".** False. If $\mathrm{ord}_p(4)>X/4$
   and $p\le X$ then $t_p=((p-1)/2)/\mathrm{ord}_p(4)<2$, hence
   $t_p=1$ exactly (§1, Lemma 1). The brief's bound
   "$<2\cdot X/(2\cdot X/4)=4$" mis-evaluates
   $X/(2\cdot X/4)=2$.
2. **"Count $\sim85\%$ of admissible".** False for $\mathrm{Top}(X)$.
   $75$–$85\%$ is $\Pr[t_p=1]$ over *all* $p\le X$ (Phase 31 S1 census,
   reproduced here: cumulative $t_p=1$ fractions $0.754/0.854/0.860$ for
   $k=18/36/10$ at $10^7$), and likewise over the annulus
   $p\in(X/2,X]$. But $\mathrm{Top}(X)$ is only the annulus part:
   $35$–$41\%$ of admLe$(X)$ (§1, Table 1).
3. **"$\mathrm{Main}_{\rm top}\approx\mathrm{Main}\cdot(\text{share}\sim0.9)$"**.
   False for the moving top block. $\mathrm{Top}(X)$ spans exactly one
   dyadic unit in $d_p\in(X/4,X/2]$, so its $\mu$-model mass is
   $\Theta(1)$ against $\mathrm{MainMu}\asymp\log X$:
   share $2$–$4\%$ at reachable $X$, $\to0$ like $c/\log_2X$ (§2).
   (The $0.9$ figure conflates the top block with the $e_q>X$ q-side
   regime, whose mass is heuristically $\approx\mathrm{Main}$; see §3.3
   — top $\subsetneq$ Step B, mass-wise.)
4. **"For $p$ in top block, prime divisors $q>p$ have $e_q>X$".**
   False universally (§3.2 counterexamples). True conditionally for
   pairs with $e_q>X$ [PROVED], and heuristically for almost all pairs
   [HEURISTIC, Phase 29 §4.2 model] — but no proved proportion exists.
5. **Small count "$\approx$ half".** Approximately right in order but
   exactly $59$–$64\%$ of admLe$(X)$ at $10^6$–$10^7$: all $p\le X/2$
   ($\approx52\%$) *plus* annulus primes with $t_p\ge2$ ($\approx7$–$12\%$)
   (§1).

## 1. Task 1 — Exact characterisation of the top block [PROVED + COMPUTED]

### 1.1 Notation

Base $4$, fixed even $k\ne4^c$.  $P_k=\{p>2\text{ prime}:p\nmid k,\
\mathrm{ord}_p(k)=\mathrm{ord}_p(4)\}$ (`admLeFour k X` $=P_k\cap[0,X]$),
$d_p=\mathrm{ord}_p(4)$, $\varphi_p=\varphi(d_p)$,
$\mathcal B_p=\{q\text{ prime}:q\mid4^p-k,\ q>p,\ q\nmid d_p\}$,
$\omega_p=|\mathcal B_p|$, $\nu_p=\#\{q\in\mathcal B_p:q\equiv a_p\pmod{d_p}\}$
($4^{a_p}\equiv k\pmod p$), $\mathrm{main}_p=\omega_p/\varphi_p$,
$D_p=\nu_p-\mathrm{main}_p$,
$\mathrm{Main}(X)=\sum_{p\in P_k,p\le X}\mathrm{main}_p$,
$\mathrm{pairs}_p=\#\{(q,q')\in\mathcal B_p^2:q\equiv q'\pmod{d_p}\}$.
HT-AD is $\sum_{p\le X}D_p=o(\mathrm{Main}(X))$.

Since $4^{(p-1)/2}=2^{p-1}\equiv1\pmod p$ for odd $p$,
$d_p\mid h_p:=(p-1)/2$; write $t_p=h_p/d_p\in\mathbb Z_{\ge1}$
(Phase 31 S1's "index"; $d_p=(p-1)/(2t_p)$).

Moving split at cutoff $X$:
$$
\mathrm{Top}(X)=\{p\in P_k:p\le X,\ d_p>X/4\},\qquad
\mathrm{Small}(X)=\{p\in P_k:p\le X,\ d_p\le X/4\},
$$
$S_{\rm top}(X)=\sum_{\mathrm{Top}(X)}D_p$, $S_{\rm small}(X)$ likewise;
$S_{\rm top}+S_{\rm small}=\sum_{p\le X}D_p$ exactly.

### 1.2 Lemmas [PROVED]

**Lemma 1 (top).** For $p\in P_k$, $p\le X$:
$$
d_p>X/4 \iff t_p=1\ \text{and}\ p>X/2+1
\quad\Bigl(\text{i.e. }2p>X+2\Bigr).
$$
Hence $\mathrm{Top}(X)=\{p\in P_k:X/2<p\le X,\ d_p=(p-1)/2\}$ up to the
single boundary prime with $(p-1)/2\le X/4<p$ possible only when
$p\le X/2+1$ (in fact the displayed iff is exact, no exceptions).

*Proof.* ($\Rightarrow$) $d_p\le h_p$ gives $h_p\ge d_p>X/4$, i.e.
$p>X/2+1$. And
$t_p=h_p/d_p<h_p/(X/4)\le\frac{(X-1)/2}{X/4}<2$,
with $t_p\ge1$ integer, so $t_p=1$.
($\Leftarrow$) $t_p=1$ gives $d_p=h_p=(p-1)/2>X/4$ from $p>X/2+1$. ∎

*Remark.* In integer form the test is $4d_p>X$ (as coded). The pair
$t_p=2$, $p>X/2$ mentioned in the brief is **small**, not top:
$d_p=(p-1)/4\le(X-1)/4<X/4$.

**Lemma 2 (small).**
$$
\mathrm{Small}(X)=\{p\in P_k:p\le X/2+1\}\ \cup\
\{p\in P_k:X/2<p\le X,\ t_p\ge2\}
$$
(disjoint up to the boundary point $p=X/2+1$).

*Proof.* If $p\le X/2+1$ then $d_p\le h_p\le X/4$ automatically.
If $p>X/2+1$ and $t_p=1$ then top by Lemma 1; if $t_p\ge2$ then
$d_p=h_p/t_p\le h_p/2=(p-1)/4<X/4$. ∎

**Corollary.** On $\mathrm{Top}(X)$, $d_p=(p-1)/2$ is *injective* in
$p$: distinct top primes have distinct moduli $d_p$, each occurring
exactly once. (§3 uses this.)

### 1.3 Census [COMPUTED] ($X$ to $10^7$, $k=36,18,10$)

Exact adm sets/$d_p$/$\varphi(d_p)$ (Phase 31 S1 criterion:
$\mathrm{ord}_p(k)=d_p\iff k^{d_p}\equiv1$ and $k^{d_p/\ell}\not\equiv1$
for primes $\ell\mid d_p$).  Cross-validation: adm counts at $10^6$
$31267/15296/17139$ ($k=36/18/10$) match Phase 20/26/31 S2 exactly;
totals at $10^7$ for $k=18,36$ ($129905/265108$) match Phase 31 S1
block sums; Lemma 1 characterisation mismatches $=0$ at every
checkpoint and $k$; $\max_{p\in\mathrm{Top}(X)}t_p=1$ everywhere
(script `failures: []`).

**Table 1.** Moving-split counts. "cum $t{=}1$" is over all $p\le X$;
"ann $t{=}1$" over $p\in(X/2,X]$ only.

| $k$ | $X$ | $N$ | $N_{\rm top}$ | frac top | $N_{\rm small}$ | $N_{p\le X/2}$ | ann $t{=}1$ / $t{\ge}2$ | cum $t{=}1$ | ann $t{=}1$ frac |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | $10^6$ | 31267 | 12524 | 0.401 | 18743 | 16558 | 12524 / 2185 | 0.852 | 0.851 |
| 36 | $10^7$ | 265108 | 107724 | 0.406 | 157384 | 139045 | 107724 / 18339 | 0.854 | 0.855 |
| 18 | $10^6$ | 15296 | 5421 | 0.354 | 9875 | 8103 | 5421 / 1772 | 0.757 | 0.754 |
| 18 | $10^7$ | 129905 | 46696 | 0.360 | 83209 | 67944 | 46696 / 15265 | 0.754 | 0.754 |
| 10 | $10^6$ | 17139 | 6973 | 0.407 | 10166 | 9064 | 6973 / 1102 | 0.861 | 0.864 |
| 10 | $10^7$ | 144756 | 59038 | 0.408 | 85718 | 76087 | 59038 / 9631 | 0.860 | 0.860 |

Reading: $N_{\rm top}/N\to$ a positive constant $\approx0.35$–$0.41$
(annulus share $\to\approx\tfrac12$ of cumulative count, times annulus
$t_p=1$ fraction $0.75$–$0.86$); $N_{\rm small}/N\approx0.59$–$0.65$.
At $X=10^5$ the same picture holds (fractions $0.35$–$0.40$ top;
full table in JSON).  The brief's "$\sim85\%$" is column "cum $t=1$"
($k=36,10$) — a statement about all scales $p\le X$, not about
$\mathrm{Top}(X)$.

## 2. Top-block size: $\varphi(d_p)$, $\mathrm{main}_p$, mass [PROVED bounds + COMPUTED model]

For $p\in\mathrm{Top}(X)$: $d_p=(p-1)/2\in(X/4,X/2]$, so $d_p\asymp X$
with ratio in $(1/4,1/2]$.

* $\varphi_p=\varphi(d_p)\le d_p-1\le X/2$, with equality iff $d_p$ prime.
  Standard lower bound $\varphi(d)\gg d/\log\log d$ ($d$ large) gives
  $\log\varphi_p/\log X\to1$ uniformly on top: $\varphi_p=X^{1-o(1)}$
  in the logarithmic sense, with a possible $1/\log\log X$ factor.
  [COMPUTED] at $X=10^7$: $\varphi_p/d_p$ over top has
  min $0.185\,(k{=}36)/0.363\,(18)/0.220\,(10)$, p10 $0.33/0.60/0.45$,
  median $0.80/0.86/0.77$; median $\varphi_p$ itself
  $2.83\times10^6/3.00\times10^6/2.70\times10^6$. At $10^6$ median
  $\varphi_p\approx2.7$–$3.0\times10^5$. So $\varphi_p\asymp X$ up to
  small factors — the brief's "$\varphi(d_p)\approx d_p\prod(1-1/\ell)$
  large" is right up to the $\prod(1-1/\ell)$ factor, which ranges
  over $[0.19,0.86]$ in the census, not $\approx1$ uniformly.
* $\mathrm{main}_p=\omega_p/\varphi_p$ (true). Heuristic
  $\omega_p\approx\mu_p\approx\log p$ gives
  $\mathrm{main}_p\approx(\log X)/X$ (tiny). [COMPUTED $\mu$-model]
  average $\mathrm{MainMu}_{\rm top}/N_{\rm top}$ at $10^7$ is
  $5.7/4.7/5.6\times10^{-6}$ ($k=36/18/10$), max over top
  $2.6/1.3/2.2\times10^{-5}$. Rigorous size bound
  $\omega_p\le p\log4/\log p$ (Phase 31 S1 §2.3) with
  $\varphi_p\gg d_p/\log\log d_p$ gives only
  $\mathrm{main}_p\ll\log\log X/\log X$ uniformly — $o(1)$ but with
  no useful finite-$X$ smallness; the tiny scale is **[HEURISTIC]**.
* Mass. [COMPUTED $\mu$-model] $\mathrm{MainMu}_{\rm top}(X)$ is
  essentially constant in $X$ (one dyadic unit, $t_p=1$ component only):

**Table 2.** $\mu$-model masses (heuristic denominator, not true Main).

| $k$ | $X$ | $\mathrm{MainMu}_{\rm tot}$ | $\mathrm{MainMu}_{\rm top}$ | share | $\sqrt{\mathrm{MainMu}_{\rm top}}$ | $\sqrt{\cdot}/\mathrm{MainMu}_{\rm tot}$ | $1/\log_2X$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | $10^6$ | 16.24 | 0.602 | 0.0371 | 0.776 | 0.0478 | 0.0502 |
| 36 | $10^7$ | 20.08 | 0.615 | 0.0306 | 0.784 | 0.0391 | 0.0430 |
| 18 | $10^6$ | 7.94 | 0.214 | 0.0270 | 0.463 | 0.0583 | 0.0502 |
| 18 | $10^7$ | 9.86 | 0.220 | 0.0223 | 0.469 | 0.0475 | 0.0430 |
| 10 | $10^6$ | 9.86 | 0.329 | 0.0334 | 0.573 | 0.0582 | 0.0502 |
| 10 | $10^7$ | 11.77 | 0.333 | 0.0283 | 0.577 | 0.0490 | 0.0430 |

$\mathrm{MainMu}_{\rm tot}/\log X$ drifts $0.61$–$1.25$ ($k=18$–$36$)
at $10^7$ (Phase 27/31 scale $\mathrm{Main}\asymp\log X$ premise).
Share $\approx0.52$–$0.74\times(1/\log_2X)$ at $10^6$–$10^7$: exactly the "one dyadic
block out of $\log_2X$, $t_p=1$ component" prediction of Phase 31 S1
§3.2 (plateau $M_k^*\approx0.55/1.11$ per full dyadic block;
top slice $0.22/0.62\approx40$–$55\%$ of a plateau block).

Also [COMPUTED $\mu$-model] $\sum_{p\in\rm top}\mu_p/X=0.144/0.063/0.079$
($k=36/18/10$ at $10^7$): top primes carry a *positive fraction of all
pairs* $\sum\omega_p$ (heuristically $\asymp0.4X$) while carrying only
$\mathrm{MainMu}_{\rm top}=\Theta(1)$ of the mass, because
$\mathrm{main}_p=\omega_p/\varphi_p$ divides by $\varphi_p\asymp X$.
Count-fraction and mass-fraction differ by $\asymp\log X$; conflating
them is correction 2/3 above.

## 3. Task 1 (continued) — q-side: top pairs and Step B

### 3.1 The conditional singleton lemma [PROVED] (Phase 29 §2, §4.1)

For odd prime $q\nmid k$, $e_q=\mathrm{ord}_q(4)$,
$4^{\alpha_q}\equiv k\pmod q$, $\alpha_q\in[0,e_q)$ when it exists:
$$
q\mid4^p-k \iff p\equiv\alpha_q\pmod{e_q}. \tag{3.1}
$$
Grouping $\sum_pD_p=\sum_{(p,q)\in S_X}\tau_{p,q}$,
$\tau_{p,q}=\mathbf1[q\equiv a_p\,(d_p)]-1/\varphi_p$, by $q$:
$I_q(X)=\sum_{p\in A_q(X)}\tau_{p,q}$,
$A_q(X)=\{p\in P_k:p\le X,p<q,p\equiv\alpha_q\,(e_q)\}$.

**Lemma (singleton).** If $e_q>X$ then $|A_q(X)|\le1$; if
$A_q(X)=\{p\}$ then $p=\alpha_q$ (in particular $\alpha_q\ge1$).
*Proof.* Two elements of $[1,X]$ in one class mod $e_q$ differ by
$\ge e_q>X$, impossible; the class representative in $[0,e_q)$ is
$\alpha_q$ itself. ∎

**Corollary (top pair).** If $(p,q)$ is a pair with $p\in\mathrm{Top}(X)$
and $e_q>X$, then $\alpha_q=p$ exactly, $|A_q(X)|=1$, and
$I_q(X)=\tau_{p,q}\in\{-1/\varphi_p,\,1-1/\varphi_p\}$.
There is nothing to average over for this $q$.

### 3.2 The universal claim is false [COMPUTED counterexamples]

Pair $(p,q)$ with $p\in\mathrm{Top}(X)$, $q>p$, $q\mid4^p-k$ and
$e_q\le X$ (regime (a)) exists: take $X=q$ in the construction below —
$p<q<2p$ puts $p\in(X/2,X]$ with $t_p=1$, i.e. top at $X=q$, while
$e_q\mid(q-1)/2<q=X$.  Six explicit instances (powmod-verified in-run;
full search details in JSON `counterexamples_top_with_e_q_le_X`):

| $k$ | $p$ ($t_p=1$, $d_p$) | $q\mid4^p-k$ | $e_q$ | $X:=q$ |
|---:|---|---|---:|---:|
| 36 | 11 ($d=5$) | 13 | 6 | 13 |
| 36 | 61 ($d=30$) | 103 | 51 | 103 |
| 18 | 239 ($d=119$) | 401 | 100 | 401 |
| 18 | 1759 ($d=879$) | 3041 | 760 | 3041 |
| 10 | 67 ($d=33$) | 71 | 35 | 71 |
| 10 | 163 ($d=81$) | 191 | 95 | 191 |

E.g. $k=36$, $p=11$, $q=13$: $4^{11}\equiv36\pmod{13}$, $e_{13}=6\le13$,
and at $X=13$, $d_{11}=5>13/4$: $p$ is top, $q$ is regime (a).
So "top $\Rightarrow$ all $q$ in Step B" is disproved. What survives
is (i) the conditional lemma above and (ii) the heuristic bulk claim.

### 3.3 Heuristic bulk: most top pairs are (b) [HEURISTIC, Phase 29 model]

Phase 29 §4.2: in the random-integer model $\omega_p\asymp\log p$,
$N:=\sum_{p\le X}\omega_p\asymp X$, and the (b)-pairs
($e_q>X$) satisfy $N^{(b)}\asymp N$ because the complement
($q\le X$, or exotic $q>X$ with $e_q\le X$) is heuristically $o(N)$.
Transferred to top $p$ (heuristic, unproved):

* $q\in(p,X]$ divisors per top $p$: expected
  $\sum_{p<q\le X}1/q\approx\log\log X-\log\log p
  \approx|\log(p/X)|/\log X\le\log2/\log X\to0$
  (random integer mod $q$). At $X=10^5$ this is $\lesssim0.06$ per
  top $p$ against $\omega_p\approx\mu_p\approx11$: a sub-percent
  finite-$X$ effect, $\to0$ relatively.
* Exotic $q>X$, $e_q\le X$: such $q$ divide
  $G_{e,\alpha}=\gcd(4^e-1,4^\alpha-k)$ for some $\alpha<e\le X$
  (Phase 29 §5.2). Random-gcd heuristic
  ($\Pr[\text{prime }\ell\mid\text{both}]\approx\ell^{-2}$ summed over
  $\ell>X$ and over $(e,\alpha)$) gives total exotic pairs across all
  integer $p\le X$ of order at most $X/\log X$ (hence $o(N\asymp X)$ for
  adm $p$, with adm density a further saving) — the same $o(N)$
  conclusion as Phase 29, not a proved bound
  (crude envelope $O(X^{2\theta})$ at $\theta=1$ is useless, Phase 29
  §5.2). No proved proportion for top pairs specifically exists.

Truncated Phase 29 data cannot measure this proportion: at
$X=5\times10^4$, $Q_{\max}=5\times10^5$ ($k=36$) it finds
$N_b=335$ of $1220$ truncated pairs with $\max$-multiplicity $1$
(the lemma in data) — but omitted $q>Q_{\max}$ pairs are
overwhelmingly (b)-type, so $335/1220$ is not an estimate of the true
(b) share in either direction. **[COMPUTED truncated]** only.

**Mass vs pairs (correction 3 made precise).** Heuristically
$\mathrm{Main}^{(b)}\approx\mathrm{Main}$ (Phase 29: (a)-mass is
$o(\mathrm{Main})$ in the model, fixed-$e_q$ part $O(1)$), while
$\mathrm{Main}_{\rm top}=\Theta(1)$. So
$$
\mathrm{Top}(X)\text{-pairs}\ \subsetneq\ \text{Step-B pairs:}
$$
top is the $p\in(X/2,X]$, $t_p=1$ slice of the (b) regime —
$\approx35$–$41\%$ of adm primes and a positive fraction of pairs,
but only $\asymp1/\log_2X$ of the mass. Cancellation in (b) for
$p\le X/2$ is equally singleton-blocked (Phase 29 §4.3); restricting
to top does not create the blocker, it inherits it.

### 3.4 Why no averaging is available on top [BLOCKED]

$S_{\rm top}=\sum_{p\in\mathrm{Top}(X)}(\nu_p-\omega_p/\varphi_p)$.
Three groupings all collapse:

1. **By $q$:** for (b)-pairs the fibre is a singleton (§3.1);
   $I_q=\tau_{p,q}$, $p=\alpha_q$. Summing over $q$ with
   $\alpha_q\in\mathrm{Top}(X)$ is a bijection onto the original
   per-$p$ divisor sum (Phase 29 §4.3: "regrouping by $q$ is a
   bijection onto the original $p$-side problem").
2. **By character mod $d_p$:** $D_p=\varphi_p^{-1}\sum_{\chi\ne1}
   \chi(a_p^{-1})T_p(\chi)$ (Phase 24). On top, each modulus
   $d_p=(p-1)/2$ occurs for **exactly one** $p$ (Corollary, §1.2), and
   $d_p\asymp X/2$: a grouped large sieve over moduli reduces to
   singleton groups; there is no fixed modulus, no family of primes
   sharing a character, and $T_p(\chi)$ is a sum over the
   $\omega_p\asymp\log X$ prime divisors of the *single* integer
   $4^p-k$ in classes mod $\approx p/2$.
3. **By $d$:** fixed-$d$ finiteness (Phase 31, proved) does not apply:
   top $d_p\in(X/4,X/2]$ grows with $X$; the top set at successive
   $X$ consists of *new* annulus primes. No eventually-constant
   block exists here.

The required estimate is, for $p\in\mathrm{Top}(X)$,
$\nu_p=\#\{q\mid4^p-k:q>p,\ q\equiv a_p\,(d_p)\}$ equidistributed
with mean $\omega_p/\varphi_p\approx\mu_p/\varphi_p\approx(\log X)/X$
per $p$ — a Hooley-type divisor-equidistribution for one integer
$4^p-k$ per $p$, moduli $\approx p/2$ varying with the summation
index (Phase 29 §4.5, eq. (4.2)): $\alpha_q$ *is* a discrete log mod
$q$ and $d_{\alpha_q}$ is a function of $\alpha_q$; no independence
statement is available. Absolute bounds pay
$\sum_{\rm top}\nu_p\le\sum_{\rm top}\omega_p\asymp X$ (heuristic
coefficient $\sum\mu_p/X=0.06$–$0.14$, Table in JSON) against a
target $o(\mathrm{Main})\asymp o(\log X)$ — off by $X/\log X$.

**Step-B verdict for top [BLOCKED].** Even the (a)-subset of top
pairs (counterexamples §3.2 exist) is Phase 29 Step A2: hit condition
$a_p\equiv q\pmod{d_p}$ with $d_p\asymp X$ unbounded, fixed-modulus
projections losing $\varphi(d_p)/\varphi(g)$. Top cancellation is
blocked in both sub-regimes; shrinking/growing the threshold moves
pairs between (a) and (b) but does not change the nature (Phase 29
§10.4).

## 4. Task 2 — Small-moving part and the Cauchy–Schwarz bound

### 4.1 The CS chain [PROVED, with the corrected Phase 26 bound]

$N_{\rm small}=|\mathrm{Small}(X)|$ (Table 1: $59$–$64\%$ of admLe).
For real $D_p$:
$$
|S_{\rm small}|^2\ \le\ N_{\rm small}\sum_{p\in\mathrm{Small}(X)}|D_p|^2
\ \le\ N_{\rm small}\sum_{p\in\mathrm{Small}(X)}\mathrm{pairs}_p
\ \le\ N_{\rm small}\sum_{p\in\mathrm{Small}(X)}\omega_p^2 .
\tag{4.1}
$$
Ingredients: Cauchy–Schwarz over the $N_{\rm small}$ terms;
corrected Phase 26 defect bound
$|D_p|^2\le(\varphi_p-1)(\mathrm{pairs}_p/\varphi_p-\mathrm{main}_p^2)
\le\mathrm{pairs}_p$ ([PROVED-LEAN] `defectSq*_le`, Phase 26; the
term bound is sharp, §3.3 there); $\mathrm{pairs}_p=\sum_bN_b^2\le
(\sum_bN_b)^2=\omega_p^2$.

**Warning (Phase 26 §3).** The frequently-quoted
$\sum_p|D_p|^2\le\mathrm{Main}+\mathrm{OffDiag}$ is **false**:
$\mathrm{Main}+\mathrm{OffDiag}-\sum\mathrm{main}_p^2$ is the
*class-averaged* variance $\sum_p\varphi_p^{-2}\sum_{\chi\ne1}|T_p(\chi)|^2$,
not $\sum_p|D_p|^2$ (counterexample: $k=18$, $p=137$,
$|D|^2=9/16$ vs average $3/16$; abstract $(\varphi,\omega,\nu)=(3,3,3)$).
Any CS computation must use (4.1) or $\sum|D_p|^2$ itself — not
$\mathrm{Main}+\mathrm{OffDiag}$. (The brief's
"$\sum|D_p|^2\le\sum\mathrm{pairs}_p$ (Phase 26)" is the correct
corrected form.)

### 4.2 Numerical overshoot [COMPUTED $\mu$-model; COMPUTED truncated context]

Model replacements (labelled heuristic): $\omega_p\sim\mathrm{Poisson}
(\mu_p)$, residues uniform mod $d_p$, so
$\mathbb E\,\mathrm{pairs}_p=\mu_p+\mu_p^2/\varphi_p$,
$\mathbb E\,\omega_p^2=\mu_p+\mu_p^2$,
$\mathbb E|D_p|^2=\mathrm{main}_p(1-1/\varphi_p)\approx\mu_p/\varphi_p$.
Census quantities ($N_{\rm small}$, $\varphi_p$, $\mu_p$) are exact
per-$p$ data; only $\omega_p$ is modelled.

**Table 3.** CS overshoot for the small part, $\mu$-model.
Denominator $\mathrm{MainMu}_{\rm tot}$ (heuristic true Main scale).

| $k$ | $X$ | $N_{\rm small}$ | $\sum_{\rm small}\mu_p/X$ | $\sum_{\rm small}\mathbb E\mathrm{pairs}_p/X$ | CS$_{\rm pairs}$/MainMu | CS$_{\omega^2}$/MainMu | CS$_{\rm ideal}$/MainMu |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | $10^6$ | 18743 | 0.188 | 0.188 | 3656 | 12195 | 33.3 |
| 36 | $10^7$ | 157384 | 0.192 | 0.192 | 27347 | 99576 | 87.2 |
| 18 | $10^6$ | 9875 | 0.100 | 0.100 | 3957 | 13248 | 34.8 |
| 18 | $10^7$ | 83209 | 0.102 | 0.102 | 29540 | 107925 | 90.8 |
| 10 | $10^6$ | 10166 | 0.102 | 0.102 | 3265 | 10887 | 31.6 |
| 10 | $10^7$ | 85718 | 0.104 | 0.104 | 25408 | 92496 | 84.1 |

Here CS$_{\rm pairs}=\sqrt{N_{\rm small}\sum_{\rm small}
\mathbb E\mathrm{pairs}_p}$, CS$_{\omega^2}$ uses
$\sum\mathbb E\omega_p^2$, and CS$_{\rm ideal}=
\sqrt{N_{\rm small}\cdot\mathrm{MainMu}_{\rm small}}$ replaces
$\sum|D_p|^2$ by its model expectation $\approx\mathrm{MainMu}_{\rm small}$
(**not a bound** — actual $\sum|D_p|^2$ can only be larger in the
hit-aligned worst case, Phase 26 CM2).

Asymptotic heuristic scales (coefficients from the $10^7$ census):
$N_{\rm small}\approx c_s X/\log X$ with
$c_s=N_{\rm small}/(X/\log X)=0.254/0.134/0.138$ ($k=36/18/10$);
$\sum_{\rm small}\mathbb E\mathrm{pairs}_p\approx\sigma_sX$,
$\sigma_s=0.192/0.102/0.104$;
$\sum_{\rm small}\mathbb E\omega_p^2\approx\sigma'_sX\log X$,
$\sigma'_s=0.158/0.085/0.086$;
$\mathrm{MainMu}\approx c\log X$, $c=1.25/0.61/0.73$ at $10^7$.
Hence
$$
\frac{N_{\rm small}\sum_{\rm small}\mathrm{pairs}_p}{\mathrm{Main}^2}
\ \asymp\ \frac{c_s\sigma_s}{c^2}\,\frac{X^2}{(\log X)^3}\ \to\infty,
\qquad
\frac{\mathrm{CS}_{\rm pairs}}{\mathrm{Main}}
\ \asymp\ \mathrm{const}\cdot\frac{X}{(\log X)^{3/2}},
$$
and even ideally
$\mathrm{CS}_{\rm ideal}/\mathrm{Main}\asymp
\mathrm{const}\cdot\sqrt{X}/\log X\to\infty$ ($87$–$91$ at $10^7$,
$\propto\sqrt{X}/\log X$ ✓). The brief's estimate
"$N\cdot\sum\omega^2\sim X\cdot\mathrm{polylog}$" understates the
overshoot: with pairs (not $\omega^2$) the product is
$\asymp X^2/\log X$; with the $\omega^2$ bound in (4.1) it is
$\asymp X^2$. Either way it exceeds $\mathrm{Main}^2\asymp(\log X)^2$
by a polynomial factor.

**Truncated context [COMPUTED truncated].** Phase 26 ($Q=10^7$,
all adm $p$, *not* split): $\sqrt{N\sum\mathrm{pairs}_Q}/\mathrm{Main}_Q$
at $X=10^6$ is $4149\,(k{=}36)/5036\,(18)/4426\,(10)$, and
$2900/2827/2745$ against the rigorous lower-bound denominator
$\mathrm{Main}^{lb}$. At fixed $X=10^6$ this truncated ratio grows
with $Q$: $1361\to2923\to4149$ ($k=36$; $1653\to3591\to5036$ for
$k=18$; $1326\to2883\to4426$ for $k=10$) as $Q=10^5\to10^6\to10^7$,
because $\sum\omega_Q$ grows toward the true $\sum\omega_p$ faster
than $\mathrm{Main}_Q$ grows toward Main. This is an observed
truncation trend, **not a bound** on the true ratio in either
direction (numerator and denominator both increase with $Q$);
it is consistent with, and much weaker than, the $\mu$-model
Table 3. Note $\sum\mathrm{pairs}_Q$ at $Q=10^7$, $X=10^6$ is only
$14924$ ($k=36$) vs heuristic $\sum\mu_p\approx3\times10^5$:
truncation undercounts pairs by $\gtrsim20\times$ at reachable $Q$.

### 4.3 Conclusion for Task 2

$\sqrt{N_{\rm small}\sum_{\rm small}\mathrm{pairs}_p}/\mathrm{Main}$
is $\approx3$–$4\times10^3$ at $10^6$ and $\approx2.5$–$3\times10^4$
at $10^7$ in the $\mu$-model, growing polynomially. The sufficient
condition $N_{\rm small}\sum_{\rm small}\mathrm{pairs}_p=o(\mathrm{Main}^2)$
is therefore **heuristically false** (conditional on the programme's
$\mathrm{Main}\asymp\log X$ scale premise — an unconditional
disproof would need $\mathrm{Main}=O(\log X)$, which is open, §6).
CS loses $\sqrt{N_{\rm small}}$ and the pairs bound loses a further
$\sum\omega_p/\mathrm{Main}\asymp X/\log X$ against the ideal
$\sum|D_p|^2\approx\mathrm{Main}_{\rm small}$; even the ideal loss
alone is fatal. **The CS route for the small-moving part is dead**,
exactly as in Phase 26 §4.1 for the unsplit sum.

## 5. Task 3 — Verdict: exact sub-statements, strength, heuristic truth

### 5.1 Statements (base 4; base-2 analogues mutatis mutandis)

$$
\begin{aligned}
\textbf{TopBlockHypFour}(k):\quad&
\sum_{\substack{p\in P_k,p\le X\\4d_p>X}}D_p\ =\ o(\mathrm{Main}(X)),\\
\textbf{SmallSignedHypFour}(k):\quad&
\sum_{\substack{p\in P_k,p\le X\\4d_p\le X}}D_p\ =\ o(\mathrm{Main}(X)),\\
\textbf{SmallCSHypFour}(k):\quad&
N_{\rm small}(X)\cdot\sum_{p\in\mathrm{Small}(X)}\mathrm{pairs}_p
\ =\ o(\mathrm{Main}(X)^2).
\end{aligned}
$$
(In `IsLittleO` form with the $X$-dependent filter written out;
squared form avoids defining a ratio.)

**Algebra [PROVED].** $S_{\rm top}+S_{\rm small}=\sum D_p$ at every $X$.
Hence (Top $\wedge$ SmallSigned) $\Rightarrow$ HT-AD;
HT-AD $\wedge$ Top $\Rightarrow$ SmallSigned; HT-AD $\wedge$
SmallSigned $\Rightarrow$ Top. As statement forms, the conjunction is
*strictly stronger* than HT-AD (abstract countermodel:
$S_{\rm top}=+\mathrm{Main}/2$, $S_{\rm small}=-\mathrm{Main}/2$ —
HT-AD holds, both halves fail; realizability from $4^p-k$ data not
claimed), and *neither half alone implies the other or HT-AD*.
SmallCS $\Rightarrow$ SmallSigned via (4.1) [PROVED implication];
converse false abstractly (Phase 26 CM4-type paired data: signed
cancellation with $\sum\mathrm{pairs}$ huge).

### 5.2 Heuristic truth under the random model [HEURISTIC]

Model: hits independent Bernoulli$(1/\varphi_p)$ over pairs
(Phase 29 §7.1), $\omega_p\approx\mu_p$, $\mathrm{Main}\asymp\log X$
(Phase 27/31 plateau, §2). Then
$\mathrm{Var}(S_{\rm top})\approx\mathrm{MainMu}_{\rm top}=\Theta(1)$
($0.21$–$0.62$ computed), $\mathrm{Var}(S_{\rm small})\approx
\mathrm{MainMu}_{\rm small}\asymp\log X$:

| Statement | Mass | Typical size | vs $\mathrm{Main}\asymp\log X$ | Heuristic truth |
|---|---|---|---|---|
| TopBlockHyp | $\Theta(1)$ | $\Theta(1)$: $\sqrt{\mathrm{MainMu}_{\rm top}}=0.46$–$0.78$ | ratio $0.039$–$0.048$ at $10^7$, $\asymp1/\log X\to0$ | **Plausible true** (conditional on $\mathrm{Main}\to\infty$ + hit equidistribution) |
| SmallSignedHyp | $\asymp\mathrm{Main}$ ($96$–$98\%$ of MainMu) | $\Theta(\sqrt{\log X})$ | ratio $\asymp1/\sqrt{\log X}\to0$ | **Plausible true**, same conditions; $\equiv$ HT-AD modulo Top |
| SmallCSHyp (pairs) | $N_{\rm small}\sum\mathrm{pairs}\asymp X^2/\log X$ | — | product$/\mathrm{Main}^2\asymp X^2/(\log X)^3\to\infty$ | **Heuristically false** |
| SmallCS ideal ($N\sum|D|^2$) | $\asymp X$ | — | product$/\mathrm{Main}^2\asymp X/(\log X)^2\to\infty$ | **Heuristically false** |

The brief's TopBlock heuristic ("$\sqrt{\mathrm{Main}_{\rm top}}=
o(\mathrm{Main})$ iff $\mathrm{Main}\to\infty$ ✓") is qualitatively
right but with the wrong share: $\mathrm{Main}_{\rm top}$ is
$\Theta(1)$, not $0.9\,\mathrm{Main}$, so the margin is actually
*logarithmic in the favourable direction*
($\mathrm{Main}/\sqrt{\mathrm{Main}_{\rm top}}\asymp\log X$) —
equivalently TopBlockHyp at reachable $X$ tolerates
$|S_{\rm top}|\le\varepsilon\log X$, i.e. it essentially requires
$\sum_{\rm top}\nu_p=\mathrm{Main}_{\rm top}^{\rm true}+o(\log X)$:
total top hits $o(\log X)$ (expected $\Theta(1)$), against the
trivial bound $\sum_{\rm top}\nu_p\le\sum_{\rm top}\omega_p\asymp X$.
Caveat (Phase 29 §7.1): if $\mathrm{Main}$ stayed bounded, the same
model gives $S_{\rm top}\Rightarrow\mathrm{Poisson}(L_{\rm top})-
L_{\rm top}\not\to0$, so TopBlockHyp (like HT-AD) fails in-model
without $\mathrm{Main}\to\infty$. Divergence is a companion input,
not a technicality.

### 5.3 Which is weaker / stronger? [PROVED form + HEURISTIC scale]

* **Formally:** Top and SmallSigned are incomparable; their
  conjunction is strictly stronger than HT-AD; SmallCS is strictly
  stronger than SmallSigned (sufficient, not necessary).
* **Quantitatively:** Top is the *smaller target* (mass $\Theta(1)$
  vs $\Theta(\log X)$; fluctuation $\Theta(1)$ vs
  $\Theta(\sqrt{\log X})$): TopBlockHyp is the weaker-looking half.
  But its proof difficulty is not smaller — §3.4: it is concentrated
  exactly in the singleton/no-averaging regime, whereas SmallSigned
  at least contains the fixed-$d$ free pieces and all small blocks
  (still $\equiv$ HT-AD modulo Top, so no easier overall).
* **SmallCS is not a viable "smallest sub-statement"**: it is
  stronger than SmallSigned *and* heuristically false by a
  $\asymp X^2/(\log X)^3$ factor. Assuming it would be assuming a
  false premise; deriving SmallSigned from it is vacuous.

### 5.4 Verdict box

> **Top-block attack: [BLOCKED — top block is Step B regime]**
> (subset thereof: the $t_p=1$, $p\in(X/2,X]$ slice; §3).
> **Small-moving CS attack: [DEAD — SmallCSHyp heuristically false]**
> (§4). **Moving split overall:** partition identity is free and
> exact; neither piece is provable by currently available means, and
> SmallSigned $\equiv$ HT-AD modulo TopBlockHyp. The smallest
> *sufficient* pair of sub-statements is
> (TopBlockHyp $\wedge$ SmallSignedHyp) — strictly stronger in form
> than HT-AD, heuristically true, and exactly as open as HT-AD.
> Formalising TopBlockHyp alone as "the" remaining obstruction
> would be misleading: it is sufficient only together with
> SmallSignedHyp, i.e. modulo HT-AD itself.

Recommended Lean content (if the lead wants it): the partition
identity $S=S_{\rm top}+S_{\rm small}$ with direct $4d_p>X$ filter
(split must be by $4d_p>X$, **not** by dyadic block $2^j>X/4$, which
misclassifies the partial block containing $X/4$ — cf. S2 script
docstring); Lemma 1 equivalence ($4d_p>X\iff t_p=1\wedge2p>X+2$) as a
free characterisation; TopBlockHypFour labelled
[OPEN, heuristically true, BLOCKED via Step B; not sufficient alone];
SmallCSHyp **not** recommended (labelled heuristically false if
recorded at all, cf. MV-L2 precedent Phase 25/26).

## 6. Caveats and what is NOT proved

1. **Scale premise.** $\mathrm{Main}\asymp\log X$ (hence
   $\mathrm{MainMu}$ as proxy, $\sum\omega_p\asymp X$, falsehood of
   SmallCS) is the Phase 27/31 model premise, supported by the
   $\mathrm{MainMu}_j$ plateau census to $10^7$ but **unproved**:
   no unconditional $\mathrm{Main}=O(\log X)$ is known (size bounds
   give $\mathrm{Main}\le\sum_p(p\log4/\log p)/\varphi_p$, useless).
   "SmallCS heuristically false" is conditional on this premise;
   TopBlockHyp plausibility additionally needs
   $\mathrm{Main}\to\infty$.
2. **$\mu$-model.** $\mathrm{MainMu}$, $\sum\mu_p$,
   $\mathbb E\mathrm{pairs}_p$ replace true $\omega_p$ by
   $\mu_p=\log(p\log4)-\log(\log p)$. True $\omega_p$ needs full
   factorisation of $4^p-k$; truncated $\omega_p^Q$ ($Q\le10^7$)
   undercounts by $\gtrsim20\times$ in aggregate at $X=10^6$ (§4.2).
   Census $(p,d_p,\varphi_p,t_p)$ themselves are exact [COMPUTED]
   to $10^7$ with 0 mismatches vs Phase 20/31 S1.
3. **Truncation of signed sums.** All $D_p^Q$ statements cited
   (Phase 29/31) have $\nu^Q_{\rm sum}=2/1/1$ frozen already at
   $Q=10^5$; every hit sits at $p\le137$, i.e. in Small$(X)$ at large
   $X$, so truncated top sums satisfy
   $S_{\rm top}^Q=-\mathrm{Main}^Q_{\rm top}$ exactly ($\nu_{\rm top}^Q=0$)
   and truncated top "smallness" is a mass-share artefact, not
   cancellation evidence. Missing-tail scale
   $\sqrt{\text{missing mass}}$ (Phase 29 certified lower bound
   $\ge1.08$–$1.50$ at $(10^6,10^7)$, i.e. $0.29$–$0.73\times
   \mathrm{Main}_Q$) exceeds every truncated top ratio. Nothing in
   truncated data distinguishes TopBlockHyp from its negation.
4. **Heuristic (b)-proportion.** "Almost all top pairs are (b)" is a
   random-model statement (§3.3); the proved content is the
   conditional singleton lemma + full-$e_q$ fibre analysis. The
   BLOCKED verdict does not depend on the proportion: the (b)-subset
   alone already requires per-$p$ equidistribution with no averaging,
   and the (a)-subset is Step A2.
5. **Not proved here:** Erdős 479 for any $k$; HT-AD / TopBlockHyp /
   SmallSignedHyp; $\mathrm{Main}\to\infty$ or
   $\mathrm{Main}=O(\log X)$; any bound on true
   $\sum_{\rm small}\mathrm{pairs}_p$ or exotic-$q$ counts beyond
   Phase 29's envelope. No Lean file was edited; no `lake build`
   claim is made (mandate: no Lean edits by S1).

## 7. Files / reproducibility

* Script: `research/phase32/computational/phase32_s1_topblock.py`
  (stdlib only; `--xmax` default $10^7$).
* Data: `research/phase32/computational/phase32_s1_topblock.json`
  (per-$k$ checkpoint tables: counts, annulus/cumulative $t_p$ splits,
  $\mathrm{MainMu}$/$\sum\mu_p$/$\sum\mathbb E\mathrm{pairs}_p$/
  $\sum\mathbb E\omega_p^2$ top+small, CS proxies, $\varphi_p/d_p$
  quantiles on top, boundary/characterisation mismatch counts,
  Phase 26 truncated CS context, counterexample list).
* Command: `python research/phase32/computational/phase32_s1_topblock.py`
  — exit $0$, $15.3$ s, `failures: []` (adm counts vs Phase 20 at
  $10^6$ and Phase 31 S1 totals at $10^7$; Lemma 1 mismatches $0$;
  counterexample powmod checks pass).
* Sources: Phase 29 (`PHASE29_QSIDE_ATTACK.md` §§2,4,5,7 — q-side
  rearrangement, singleton lemma, Step B/A2, variance caveats);
  Phase 31 S1 (`PHASE31_DYADIC_AUDIT.md` §§1–3 — $t_p$ census,
  $\mathrm{MainMu}$ plateau, $\omega_p$ size bound) and S2
  (`PHASE31_DYADIC_BLOCKS.md` — truncated dyadic grid, $\nu$-freezing);
  Phase 26 (`PHASE26_LSQ_DESIGN.md` §§1–4 — corrected
  $|D_p|^2\le\mathrm{pairs}_p$ bound, false average-variance bound,
  CS $\sqrt N$ obstruction, countermodels; `PHASE26_OFFDIAG.md` —
  truncated pairs/Main data); Phase 24 (character form of $D_p$);
  Phase 27 ($\mathrm{Main}\asymp\log X$ scale premise).
