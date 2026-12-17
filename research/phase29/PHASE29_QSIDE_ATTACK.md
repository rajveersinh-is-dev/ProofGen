# Phase 29 (S1) — Q-Side Direct Attack on HT-AD: Rearrangement, the $e_q>X$ Singleton Blocker, and QSHyp

**Scope.** Erdős Problem 479, base-4 track (base-2 track is verbatim with
$\operatorname{ord}(2)$ in place of $\operatorname{ord}(4)$; see §10.3).
This note attempts a *direct* proof of HT-AD by grouping the defining
double sum by the large prime divisor $q$ instead of by $p$, audits every
step of that attempt, and isolates the exact step at which the q-side
grouping ceases to provide any averaging. No Lean file was edited; the
only computational artefact is
`research/phase29/computational/qside_split.py` (+ `.json`/`.txt` output),
a truncated diagnostic described in §9. Per `AGENTS.md` §3 this note
claims no proved theorem about Erdős 479; labels below say exactly what
is proved on paper, what is heuristic, and what is open.

**Labels.** [PROVED] = complete paper derivation given here (finite
combinatorics / elementary group theory). [PRIOR] = established in an
earlier phase with a file citation. [HEURISTIC] = random-model size
reasoning, not a theorem. [OPEN] = not proved by anyone. [BLOCKED] =
the direct q-side attempt cannot pass this step with the estimates
available (no impossibility theorem for HT-AD itself is claimed); the
missing input is identified exactly.

## 0. Executive verdict

| # | Claim | Verdict |
|---|---|---|
| 1 | Finite rearrangement $\sum_p D_p=\sum_q I_q(X)$ over pairs $(p,q)$, with $I_q$ the per-$q$ inner sum | **[PROVED]** (§2) — exact finite identity, both regimes |
| 2 | Regime (b) $e_q>X$: $I_q$ is a *single* term or $0$ | **[PROVED]** (§4.1) — interval $[1,X]$ meets one residue class mod $e_q$ at most once; the survivor must be $p=\alpha_q$ |
| 3 | Absolute-value bounds in regime (b) | **Useless**: $\sum_b\lvert\tau\rvert\le \mathrm{Main}^{(b)}+\nu^{(b)}\le \mathrm{Main}^{(b)}+N_b$ with $N_b\le\sum_p\omega_p$; heuristically $N_b\asymp\sum_p\omega_p\asymp X\gg\mathrm{Main}$ (§4.2) |
| 4 | Cancellation in (b) from any q-side mechanism | **[BLOCKED at Step B]** (§4.3–4.5): no $q$ repeats, dual modulus $e_q>X$ exceeds dual length $X$, hit condition is a full-modulus discrete-log equality mod $d_p$ with $p=\alpha_q$; regrouping by $q$ is a bijection onto the original per-$p$ divisor problem |
| 5 | Regime (a) $e_q\le X$: fixed $e_q\le E_0$ | **[PROVED trivial]** (§5.1): $q$ ranges over a finite set and $p<q$ bounds $p$; contribution $O_{E_0}(1)$ |
| 6 | Regime (a2) $E_0<e_q\le X^\theta$ | **[BLOCKED at Step A2]** (§5.2–5.4): hits need $a_p\equiv q\pmod{d_p}$ with $d_p$ unbounded; fixed-modulus projections see only $a_p\bmod g$, $g\mid d_p$, losing the factor $\varphi(d_p)/\varphi(g)$; counting even $|A_q|$ needs $P_k$ in arithmetic progressions at Chebotarev strength [OPEN] |
| 7 | Fixed $q\le Q_0$ dual sum | **[PROVED trivial + correction]** (§6): with the definition $q>p$ in $\mathrm{big}(p)$ the contribution is $O_{Q_0}(1)$, *not* $\asymp X$; the $\asymp X$ AP bound applies only to an auxiliary sum that drops $q>p$ |
| 8 | Variance heuristic $\mathrm{Var}(\sum D_p)\approx\mathrm{Main}$ | **Consistent, not a proof** (§7): under the independent-Bernoulli model $\sum D_p=O_p(\sqrt{\mathrm{Main}})=o_p(\mathrm{Main})$ *conditional on* $\mathrm{Main}\to\infty$; the q-side covariance terms are exactly the unknown shared-$p$ (Phase 26) and shared-$q$ correlations, and a second-moment bound alone cannot imply HT-AD ($\nu\equiv0$ countermodel) |
| 9 | QSHyp (unsplit q-side hypothesis) vs HT-AD | **Exactly equivalent** (§8) [PROVED]: finite equality at every $X$; no strength gained or lost. Split-per-regime QSHyp is strictly stronger as a statement form; absolute-per-$q$ QSHyp is heuristically false |

**Verdict: [BLOCKED at Step B ($e_q>X$, §4), secondarily Step A2 (§5)]**
— the exact obstruction is stated in §11. HT-AD itself remains **[OPEN]**
and heuristically true conditional on $\mathrm{Main}(X)\to\infty$ (§7);
the q-side rearrangement is an exact bijection that creates no new
averaging variable in the regime carrying (heuristically) almost all
pairs. The minimal sufficient q-side hypothesis QSHyp is HT-AD itself
repackaged (§8).

## 1. Setup (Lean definitions, transcribed)

Fix even $k$ in the remaining range (in particular $k\ne 4^c$ for any
$c\ge0$, so $4^\alpha-k\ne0$ for all $\alpha$). Base 4 throughout.

- $P_k=\{p:\ p\text{ prime},\ p>2,\ p\nmid k,\
  \operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}$
  (`admissibleFourPrimes`, `Phase9PrimePairConstruction.lean:40-41`).
- For $p\in P_k$: $d_p=\operatorname{ord}_p(4)=\operatorname{ord}_p(k)$,
  $a_p\in[0,d_p)$ the unique class with $4^{a_p}\equiv k\pmod p$; then
  $\gcd(a_p,d_p)=1$ (`discLogFour_coprime`, `Phase15HDBridge.lean:143-147`).
- $\mathcal B_p=\mathrm{big}(p)=\{q\text{ prime}:q\mid 4^p-k,\ q>p,\ q\nmid d_p\}$
  (`bigPrimeDivsFour`, `Phase15HDBridge.lean:57-58`),
  $\omega_p=|\mathcal B_p|$.
- $\nu_p=\#\{q\in\mathcal B_p:q\equiv a_p\pmod{d_p}\}$ (`nuFour`),
  $\mathrm{main}_p=\omega_p/\varphi(d_p)$ (`mainTermFour`, with
  $\varphi$ = Euler's totient; write $\varphi_p=\varphi(d_p)$),
  $D_p=\nu_p-\mathrm{main}_p$.
- $\mathrm{Main}(X)=\sum_{p\in P_k,\,p\le X}\mathrm{main}_p$ (`mainFour`),
  and **HT-AD** is $\sum_{p\in P_k,\,p\le X}D_p=o(\mathrm{Main}(X))$
  (`HTADFour`, Phase 23; equivalence with `AvgCharHypFour` Phase 24).

Two simplifications used repeatedly [PROVED]:

(S1) $d_p\mid\frac{p-1}{2}$ (since $4^{(p-1)/2}=2^{p-1}\equiv1\pmod p$),
hence $0<d_p\le\frac{p-1}{2}<p$. Consequently, for $q>p$,
$q\nmid d_p$ is *automatic*: the clause $q\nmid d_p$ in $\mathcal B_p$
is redundant given $q>p$.

(S2) For $(p,q)$ a pair ($p\in P_k$, $q\in\mathcal B_p$) the hit condition
$q\equiv a_p\pmod{d_p}$ is equivalent to $p\mid 4^q-k$:
$q\equiv a_p\pmod{d_p}\Rightarrow 4^q\equiv4^{a_p}\equiv k\pmod p$ since
$4^{d_p}\equiv1\pmod p$; conversely $4^q\equiv k\equiv4^{a_p}\pmod p$ with
$\operatorname{ord}_p(4)=d_p$ gives $q\equiv a_p\pmod{d_p}$. (This is the
symmetry behind Lemma 1 of `PHASE12_ANALYTIC_CONDITIONAL.md` §1.)

## 2. The q-side rearrangement [PROVED]

### 2.1 The $q$-characterisation of divisibility

For an odd prime $q\nmid k$ let $e_q=\operatorname{ord}_q(4)$ and, when
$k\in\langle4\rangle\subseteq\mathbb F_q^\times$, let
$\alpha_q\in[0,e_q)$ be the discrete log: $4^{\alpha_q}\equiv k\pmod q$
(unique mod $e_q$). Then for any $p\ge0$ [PROVED by cyclicity of
$\langle4\rangle$]:

$$
q\mid 4^p-k\ \Longleftrightarrow\ k\in\langle4\rangle\pmod q\ \text{and}\ 
p\equiv\alpha_q\pmod{e_q}. \tag{2.1}
$$

(If $q\mid k$ then $4^p\equiv k\equiv0\pmod q$ is impossible for odd $q$,
so pairs automatically have $q\nmid k$ and the right side is the only
possibility.) This is the same DLP/arithmetic-progression mechanism the
Phase 17/22/26 computations sweep over (§9).

### 2.2 Exact finite identity

Let $S_X=\{(p,q):p\in P_k,\,p\le X,\,q\in\mathcal B_p\}$, finite
($q\le|4^p-k|$). By definition of $D_p$ as a sum over $\mathcal B_p$,

$$
\sum_{p\in P_k,\,p\le X}D_p
=\sum_{(p,q)\in S_X}\tau_{p,q},
\qquad
\tau_{p,q}:=\mathbf 1[q\equiv a_p\!\!\pmod{d_p}]-\frac1{\varphi_p}. \tag{2.2}
$$

Grouping by $q$ (finite sum, `Finset.sum_comm` over the pair finset; no
limit interchange is involved at any point in this note):

$$
\sum_p D_p=\sum_{q}I_q(X),\qquad
I_q(X):=\sum_{\substack{p\in P_k,\,p\le X\\ (p,q)\in S_X}}\tau_{p,q}, \tag{2.3}
$$

where by (2.1) and (S1) the inner condition is
$p\in P_k$, $p\le X$, $p<q$, $p\equiv\alpha_q\pmod{e_q}$ (and $\alpha_q$
exists). This is the entire content of "the q-side": (2.3) is a
bijection of index sets. Whether it *helps* depends on whether the
fibres $A_q(X)=\{p:(p,q)\in S_X\}$ are large enough to average over.
They are not, in opposite ways in the two regimes.

### 2.3 The split

Partition the occurring $q$'s (i.e. those with $I_q(X)$ possibly
nonzero) by

$$
\text{(a)}\ e_q\le X,
\qquad\text{(b)}\ e_q>X,
$$

and write $D^{(a)},D^{(b)}$, $\mathrm{Main}^{(a)},\mathrm{Main}^{(b)}$,
$\nu^{(a)},\nu^{(b)}$, $N^{(a)},N^{(b)}$ for the regime-restricted
versions of $\sum I_q$, $\sum 1/\varphi_p$ over pairs, hit counts, and
pair counts. Note the split is $X$-dependent: a fixed pair $(p,q)$
migrates from (b) to (a) as $X$ grows past $e_q$ (§9 exhibits this).

## 3. Proof-attempt map

| Step | Content | Status |
|---|---|---|
| 0 | Rearrangement (2.2)–(2.3) | [PROVED] §2 |
| 1 | Split (a)/(b) | [PROVED] §2.3 |
| 2 | (b): bound $\lvert I_q\rvert$, sum absolutely | [BLOCKED] §4.2 — loses $N_b/\mathrm{Main}$ |
| 3 | (b): find q-side cancellation inside/across $I_q$ | [BLOCKED] §4.3–4.5 — fibres are singletons; dual modulus $>X$ |
| 4 | (a1) $e_q\le E_0$ fixed | [PROVED] §5.1 — finite, $O_{E_0}(1)$ |
| 5 | (a2) $e_q\le X^\theta$: count $A_q$, evaluate $\sum_{A_q}1/\varphi_p$ | [OPEN] §5.2 — needs $P_k$ in APs (Chebotarev-strength) |
| 6 | (a2): evaluate hit count $H_q=\#\{p\in A_q:q\equiv a_p\ (d_p)\}$ | [BLOCKED] §5.3 — full-modulus condition, projections lose $\varphi(d_p)/\varphi(g)$ |
| 7 | Fixed $q\le Q_0$ | [PROVED] §6 — $O_{Q_0}(1)$ (correction to naive AP bound) |
| 8 | Variance/second moment $\Rightarrow$ HT-AD | Refuted as implication (§7.3) |
| 9 | Package remaining input as QSHyp | [PROVED] QSHyp $\iff$ HT-AD (§8) |

Steps 2–3 are the direct-attack core and fail first; Steps 5–6 would
fail independently even if (b) were assumed away.

## 4. Regime (b): $e_q>X$ — the primary blocker

### 4.1 Singleton lemma [PROVED]

**Lemma.** Let $e_q>X$. Then $|A_q(X)|\le1$. If $A_q(X)=\{p\}$ then
$p=\alpha_q$ (in particular $\alpha_q\ge1$ is prime, in $P_k$,
$\alpha_q<q$); if $\alpha_q=0$ then $A_q(X)=\varnothing$.

*Proof.* $A_q(X)$ is contained in the integers in $[1,X]$ congruent to
$\alpha_q\bmod{e_q}$. Two distinct such integers differ by $\ge e_q>X$,
impossible in an interval of length $X$. The unique candidate is the
representative $\alpha_q\in[0,e_q)$ itself if $\alpha_q\le X$;
$\alpha_q=0$ gives candidate $0$, not a prime. $\square$

Consequently $I_q(X)$ is either $0$ or the *single* term
$\tau_{p,q}\in\{-1/\varphi_p,\ 1-1/\varphi_p\}$ with $p=\alpha_q$, and

$$
D^{(b)}=\nu^{(b)}-\mathrm{Main}^{(b)},\qquad
\sum_{q\in(b)}|I_q|=\sum_{(p,q)\in S_X^{(b)}}|\tau_{p,q}|
=\mathrm{Main}^{(b)}+\nu^{(b)}-2\!\!\sum_{\text{hits }b}\frac1{\varphi_p}
\le \mathrm{Main}^{(b)}+\nu^{(b)}. \tag{4.1}
$$

### 4.2 Absolute bounds lose the whole problem

The trivial bound $|\tau_{p,q}|\le1$ summed over (b) gives
$|D^{(b)}|\le N^{(b)}\le\sum_p\omega_p$. The sharper $\sum|\tau|$ bound
is (4.1). Either way, closing (b) requires an upper bound
$\nu^{(b)}\le\mathrm{Main}^{(b)}+o(\mathrm{Main})$ *and* a matching lower
bound — i.e. equidistribution of the hit indicator over the (b)-pairs,
with $\mathrm{Main}^{(b)}$ typically $\ll N^{(b)}$: a miss costs only
$1/\varphi_p$, a hit costs $\approx1$, and hits must occur with average
frequency $1/\varphi_p$ per pair. Heuristic sizes [HEURISTIC, the
standard random-integer model]:

- $\omega_p\asymp\log p$ for $p\in P_k$ (distinct prime factors $>p$ of a
  random integer $\asymp4^p$: $\sum_{p<q\le4^p}1/q\approx\log p$);
- $|P_k\cap[1,X]|\asymp c_k X/\log X$ with $c_k>0$ (positive-density
  order condition — itself [OPEN] unconditionally, Phase 20);
- hence $N:=\sum\omega_p\asymp X$, and $N^{(b)}\asymp N$ because the
  complementary pairs ($q\le X$, forcing $e_q\le X$, or exotic
  $e_q\le X<q$, §5) are heuristically $o(N)$;
- whereas $\mathrm{Main}(X)$ grows only polylogarithmically in every
  fit to date (Phase 17/22: $\mathrm{main\_lb}$ vs $\log\log X$ slopes
  $1.2$–$3.1$; $S(X)=\sum1/\varphi_p\asymp\log\log X$), *conditional on*
  the divergence inputs discussed in §7.1.

So $N^{(b)}/\mathrm{Main}\to\infty$ polynomially-vs-polylogarithmically:
any bound that pays $1$ per (b)-pair is off by that factor, and any
bound that pays $1/\varphi_p$ per pair still owes a proof that the
$\approx1$-cost hits number $\approx\mathrm{Main}^{(b)}$, not
$\approx N^{(b)}$. **The rare-event frequency $1/\varphi_p$ over private
divisors is exactly HT-AD restricted to (b).**

### 4.3 No averaging variable exists in (b)

Fix $q$ in (b): the fibre $A_q$ has $\le1$ element (§4.1), so there is
nothing to average over $p$ for fixed $q$ — no law of large numbers, no
AP character sum with a long interval, no Bombieri–Vinogradov range.
Fix $p$ instead: the (b)-pairs over this $p$ are
$\{q\in\mathcal B_p:e_q>X\}$, and $\sum_{q}\tau_{p,q}$ over them is the
original per-$p$ divisor-residue sum restricted to large-order divisors.
The map $q\mapsto p=\alpha_q$ is many-to-one in the $p$-direction and
injective per fibre in the $q$-direction; regrouping by $q$ has merely
relabelled the same pairs. **Cancellation in (b) can only come from
across distinct $q$'s sharing the same $p=\alpha_q$ — which is the
$p$-side problem verbatim.** This is the precise sense in which the
q-side attack is circular in regime (b) (compare Phase 12 §2(iv) on
circular Chebotarev sets).

### 4.4 The dual modulus exceeds the dual length

Detecting the fibre condition $p\equiv\alpha_q\pmod{e_q}$ by characters
mod $e_q$ (orthogonality over $\mathbb Z/e_q\mathbb Z$) writes the
indicator as $\frac1{e_q}\sum_{t=0}^{e_q-1}e(t(p-\alpha_q)/e_q)$: a
complete sum of length $e_q>X$ evaluated at $p\le X$. Summed over
$p\in P_k\cap[1,X]$ this is not an incomplete character sum with
cancellation to be harvested; by §4.1 it collapses to the delta at
$p=\alpha_q$. In large-sieve language [HEURISTIC method obstruction,
cf. Phase 24 §2.4]: mean-value bounds for moduli $Q$ and interval length
$X$ have the trivial term $Q^2$; here the relevant dual moduli satisfy
$e_q>X$, i.e. $Q^2>X^2$, worse than the trivial bound $X\cdot\max|a_p|^2$
scale — the Bombieri–Vinogradov range (level $\le X^{1/2}$ for primes
$\le X$) is empty by a factor $>X^{1/2}$, and the coefficients
$\mathbf1[q\in\mathcal B_p]$ depend on the same $p$ that indexes the
sum, so no fixed coefficient sequence exists for a sieve inequality to
act on. Poisson summation in the $p$-variable modulo $e_q$ has
$X/e_q<1$ periods in range: there is no dual sum to bound.

### 4.5 Conditioning on $p=\alpha_q$ destroys the naive independence

The tempting heuristic — "for random $q$, $\Pr[q\equiv a_p\pmod{d_p}]
\approx1/\varphi_p$" — conditions on the wrong event. In regime (b)
the pair exists only under the conditioning
$\log_4 k\equiv p\pmod{e_q}$ *with equality* $p=\alpha_q<e_q$ and
$e_q>X$. The hit event is simultaneously $q\equiv a_p\pmod{d_p}$ where
$a_p$ is the discrete log of $k$ base $4$ **modulo $p$**. So a (b)-hit
is a prime $q$ satisfying two discrete-log conditions in two different
moduli linked by $p=\alpha_q$:

$$
4^{\alpha_q}\equiv k\pmod q,\quad \alpha_q=p\in P_k,\quad
q\equiv a_p\pmod{d_p},\quad 4^{a_p}\equiv k\pmod p,\quad e_q>X. \tag{4.2}
$$

Counting such $q$ for fixed $p$ is counting prime divisors of the
single integer $4^p-k$ in a residue class mod $d_p$ — a Hooley-type
divisor equidistribution for one integer, with no family to average
over. Counting them for fixed $q$ is empty by §4.1. There is no
independence statement available (or plausible as a theorem) between
$\alpha_q$ and $q\bmod d_{\alpha_q}$: $\alpha_q$ *is* a function of
$q$ (a discrete log mod $q$), and $d_{\alpha_q}$ is a function of
$\alpha_q$. Any claimed cancellation must come from a joint
equidistribution theorem for (4.2) summed over $p$ — i.e. from
$D^{(b)}=o(\mathrm{Main})$ itself.

**Step B verdict.** Direct q-side proof of the (b)-contribution is
[BLOCKED]: the fibre is a singleton, the dual range is empty, and the
required estimate $\nu^{(b)}=\mathrm{Main}^{(b)}+o(\mathrm{Main})$ is
HT-AD restricted to (b) with no new variable to average over.

## 5. Regime (a): $e_q\le X$ and exotic $q$

### 5.1 Fixed $e_q\le E_0$: finite [PROVED]

If $e_q\le E_0$ then $\alpha_q<E_0$ and $q\mid4^{\alpha_q}-k$. Hence $q$
divides the *fixed* nonzero integer $\prod_{\alpha<E_0}(4^\alpha-k)$:
only finitely many such $q$, each $\le\max_{\alpha<E_0}|4^\alpha-k|$.
Since pairs require $p<q$, only finitely many $p$ occur. The total
(a1)-contribution is $O_{E_0}(1)$, constant in $X$. (It is
$o(\mathrm{Main})$ iff $\mathrm{Main}\to\infty$ — a separate open
divergence input; see §7.2. Note §9: the exact $q\le1000$ contribution
is $+1.135$ for $k=36$, nonzero, constant once $X\ge1000$.)

### 5.2 Growing bound $e_q\le X^\theta$: counts already need new theorems

Fix $\theta\in(0,1)$. Let $\mathcal E_{\theta,X}=\{q:e_q\le X^\theta,\
\alpha_q\text{ exists}\}$ ("exotic" $q$: $q\mid4^\alpha-k$ for some
$\alpha<e_q\le X^\theta$). Crude counting [PROVED]:
$|\mathcal E_{\theta,X}|\le\sum_{\alpha<X^\theta}\omega(|4^\alpha-k|)
\le\sum_{\alpha<X^\theta}\log_2|4^\alpha-k|=O(X^{2\theta})$,
using $\omega(n)\le\log_2|n|$. (Most prime divisors of $4^\alpha-k$ have
$e_q\gg X^\theta$, so this is a worst-case envelope; the true size of
$\mathcal E_{\theta,X}$ is governed by gcds
$\gcd(4^e-1,4^\alpha-k)$, $e\le X^\theta$, $\alpha<e$ — heuristically
rarely $>1$ for large $e$, but no bound $|\mathcal E_{\theta,X}|
= X^{o(1)}$ is proved here. This uncertainty is part of the blocker.)

Group by $(e,\alpha)$: $\mathcal Q_{e,\alpha}=\{q:e_q=e,\alpha_q=\alpha\}$
is contained in the prime divisors of the fixed (given $e,\alpha$)
integer $G_{e,\alpha}=\gcd(4^e-1,\,4^\alpha-k)$; all its elements are
$\equiv1\pmod e$ (since $e=\operatorname{ord}_q(4)\mid q-1$).
For one $q\in\mathcal E_{\theta,X}$ with $q>X$ (so $p<q$ is automatic
for $p\le X$),

$$
A_q(X)=\{p\in P_k:p\le X,\ p\equiv\alpha_q\!\!\pmod{e_q}\},
\qquad
I_q=H_q-\sum_{p\in A_q}\frac1{\varphi_p}, \tag{5.1}
$$

with $H_q=\#\{p\in A_q:q\equiv a_p\pmod{d_p}\}\ge0$. Two independent
difficulties:

(i) **Counting $A_q$** needs primes $p\in P_k$ in an arithmetic
progression mod $e_q$, $e_q$ up to $X^\theta$. Even the count of $P_k$
in a *fixed* AP at positive density is [OPEN] unconditionally
(Phase 20: positive density of $P_k$ is Chebotarev-strength via the
exact-order condition $\operatorname{ord}_p(k)=\operatorname{ord}_p(4)$,
an infinite Kummer-tower condition, not a finite-field Frobenius
condition; no fixed AP lies inside $P_k$). Bombieri–Vinogradov counts
*all* primes in APs mod $e\le X^{1/2}$; it does not count the
$P_k$-subset, and it does not weight by $1/\varphi(d_p)$ whose
correlation with $p\bmod{e_q}$ is through $d_p\mid p-1$.

(ii) **The main-term sum** $\sum_{p\in A_q}1/\varphi_p$ is a sum of
same-sign terms: no cancellation is possible inside it. It must be
cancelled by $H_q$. Under a full independence model one expects
$\sum_{A_q}1/\varphi_p\approx S(X)/\varphi(e_q)$-type sizes
($S(X)=\sum_{P_k}1/\varphi_p$) and $H_q$ of the same expected size —
but proving $H_q=\sum_{A_q}1/\varphi_p+o(\cdot)$ summed over
$\asymp X^{2\theta}$ values of $q$ (envelope) is again the whole
problem, now per-$q$.

Per-$q$ fluctuation bookkeeping [HEURISTIC]: Poisson-scale fluctuations
of $I_q$ are $\asymp\sqrt{\mathrm{Main}_q}$ where
$\mathrm{Main}_q=\sum_{A_q}1/\varphi_p$, $\sum_q\mathrm{Main}_q=
\mathrm{Main}^{(a)}\le\mathrm{Main}$. Summing absolute per-$q$
fluctuations gives, by Cauchy–Schwarz,
$\sum_q\sqrt{\mathrm{Main}_q}\le\sqrt{|\mathcal E_{\theta,X}|\cdot
\mathrm{Main}^{(a)}}$ — with the envelope $|\mathcal E_{\theta,X}|=
O(X^{2\theta})$ this is $\gg\mathrm{Main}$ whenever
$\mathrm{Main}$ is polylogarithmic. So even *granting* per-$q$
equidistribution at Poisson scale, the q-side proof of (a2) still needs
signed cancellation **across** $q$'s — across different $(e,\alpha)$
groups with unrelated moduli — which is a first-moment statement of
exactly HT-AD type, now in the $q$ variable.

### 5.3 The hit condition for fixed $q$: only projections are fixed-modulus

This is the analytic heart of the (a2) blocker. Fix $q$ (hence fix
$e=e_q$, $\alpha=\alpha_q$).

*Symmetry reformulation.* By (S2), for $p\in A_q$:
$p$ is a hit $\iff p\mid4^q-k$. So $H_q$ counts prime divisors
$p\le X$ of the *single fixed integer* $4^q-k$ lying in
$P_k\cap(\alpha\bmod e)$. Note $q$ may be as large as $\asymp4^{X^\theta}$
in (a2), so $4^q-k$ is an enormous fixed integer; counting its small
prime factors in an AP inside $P_k$ is the same $\omega$-type problem
with roles swapped. No family remains.

*Sector decomposition.* Split $A_q$ by $d=d_p$. In sector $d$ the hit
condition is $a_p\equiv q\pmod d$ (now a fixed residue, since $d$ and
$q$ are fixed in the sector) plus $\operatorname{ord}_p(4)=d$. But
$\operatorname{ord}_p(4)=d$ forces $p\mid\Phi_d(4)$: for fixed $d$ the
sector is **finite** (Phase 12 §4). The asymptotic content is entirely
in the sum over $d\le X/2$ of varying fields
$L_d=\mathbb Q(\zeta_d,4^{1/d},k^{1/d})$: Frobenius of $p$ in a *fixed*
$L_D$ sees power-residue data mod $D$ (whether $4,k$ are $D$-th powers
mod $p$, $p\bmod D$), never the exact-order sector $\operatorname{ord}_p(4)=d$
with $d$ growing, and never the full discrete-log value below.

*Projection loss (exact).* A hit satisfies $a_p\equiv q\pmod{d_p}$,
hence $a_p\equiv q\pmod g$ for **every** $g\mid d_p$; in particular for
$g_q=\gcd(d_p,e_q)$ (the prompt's partial congruence). Under the uniform
model $a_p$ uniform over units mod $d_p$ [HEURISTIC], the full hit has
probability $1/\varphi(d_p)$ while its mod-$g$ projection has
probability $1/\varphi(g)$: any argument using only the projection
overcounts the expected hit count by the factor
$\varphi(d_p)/\varphi(g)$, which is unbounded as $d_p\to\infty$ with
$e_q$ (hence $g$) fixed or slowly growing. Even the projection itself
is not plain fixed-field Chebotarev: it is the $a_p\bmod{g_p}$ bias of
Phase 28 (`BMRespHyp(M)`): plausibly true for generic $(k,M)$, and
**heuristic-false for Kummer-dependent $(k,M)$**
($[k]=\lambda[4]\ne0$ in $\mathbb Q^\times/(\mathbb Q^\times)^\ell$
forces $a_p\bmod\ell$ to concentrate $\sim$96–99%; Phase 28 S1). And
BMResp uniformity in $M=e_q\le X^\theta$ summed over all exotic $q$ is
precisely what is unavailable: BMRespHyp($M$) for each fixed $M$ with
$M$-dependent error cannot be summed over $\asymp X^{2\theta}$ groups.

*Power-residue visibility (exact).* Even the mod-$\ell$ projection
($\ell$ prime, $\ell\mid d_p$) is only partially visible to fixed-field
Chebotarev [PROVED]: the $\ell$-th power residue symbol of $k$ mod $p$
is $k^{(p-1)/\ell}\equiv\bigl(4^{(p-1)/\ell}\bigr)^{a_p}$, and
$4^{(p-1)/\ell}$ has order $\ell/\gcd(\ell,s_p)$ where
$s_p=(p-1)/d_p$ is the index of $\langle4\rangle$. Hence fixed-$\ell$
power-residue data determine $a_p$ only modulo $\ell/\gcd(\ell,s_p)$ —
nothing when $\ell\mid s_p$. The full condition $a_p\equiv q\pmod{d_p}$
requires *all* prime-power divisors of the varying $d_p$ simultaneously,
with the index-loss factors resolved $p$-by-$p$. No single fixed field,
and no fixed-modulus Chebotarev, sees this. (This answers the prompt's
question directly: the condition is a Frobenius condition in
$\mathbb Q(\zeta_{d_p},k^{1/d_p})$ with $d_p$ varying with the summation
index $p$; a fixed field sees only the projections above, with the
stated losses.)

Hence $H_q$ has no proof available at the required strength:
$H_q=\sum_{A_q}1/\varphi_p+o(\mathrm{Main})$ summed over exotic $q$ is
HT-AD in the $q$ variable. **Step A2 verdict: [BLOCKED]**, independently
of Step B.

### 5.4 Why grouping by $(e,\alpha)$ does not trivialise (a2)

For fixed $(e,\alpha)$, $\mathcal Q_{e,\alpha}$ is finite (§5.2), but
its elements can be as large as $|G_{e,\alpha}|\le|4^\alpha-k|\le4^e$;
for $e$ up to $X^\theta$ the condition
$q>p$ does not bound $p$ below $X$ uniformly in the group. The
$(e,\alpha)$-group contribution is a partial sum over
$p\in P_k\cap(\alpha\bmod e)$, $p\le X$, of divisor-residue terms for
the finitely many $q\mid G_{e,\alpha}$ — signed cancellation within the
group is again required, and trivial absolute bounds pay
$\asymp X/e_q$ per $q$ against a Main budget that is polylogarithmic.

## 6. The dual fixed-$q$ attempt, corrected [task item 3]

Sum (2.3) over a fixed finite set of $q\le Q_0$ first. The prompt's
bound $|I_q|\le\sum_{p\le X,\,p\equiv\alpha_q(e_q)}1/\varphi_p$ omits
the defining constraint $p<q$ of $\mathrm{big}(p)$. With it, $q\le Q_0$
forces $p<q\le Q_0$: **finitely many $p$, contribution $O_{Q_0}(1)$**
[PROVED], constant for $X\ge Q_0$ (verified numerically, §9). The
$\asymp X/e_q$-type AP estimate is valid only for the auxiliary sum
with $q>p$ dropped, which is a different (larger) object: there the
trivial bound on the hit count is $|A_q^{\mathrm{aux}}|$ (heuristically
$\asymp X/(e_q\log X)\gg\mathrm{Main}$ for a unit class
$\alpha_q\bmod{e_q}$, as for all large fibre elements), while the
*expected* main-part
$\sum_{A_q^{\mathrm{aux}}}1/\varphi_p$ is only $\approx S(X)/\varphi(e_q)$
under independence — so the auxiliary problem is the same rarity
problem, not a size problem. The genuinely dangerous "small $e_q$,
large $q$" regime is §5.2, where $e_q$ is small relative to $X$ but $q$
is huge and $p<q$ is vacuous. Partial information
$a_p\equiv q\pmod{\gcd(d_p,e_q)}$ is exactly the §5.3 projection, with
its $\varphi(d_p)/\varphi(g)$ loss.

## 7. Variance heuristic and its limits [task item 4]

### 7.1 Random model: HT-AD is consistent

Condition on the pair set $S_X$ and model hit indicators as independent
Bernoulli$(1/\varphi_p)$, independent across pairs. Then
$\mathbb E\sum D_p=0$ and

$$
\mathrm{Var}\Bigl(\sum_p D_p\Bigr)
=\sum_{(p,q)\in S_X}\frac1{\varphi_p}\Bigl(1-\frac1{\varphi_p}\Bigr)
=\mathrm{Main}-\sum_p\frac{\omega_p}{\varphi_p^2}\le\mathrm{Main}. \tag{7.1}
$$

So $\sum D_p=O_p(\sqrt{\mathrm{Main}})$, and
$\mathrm{Var}/\mathrm{Main}^2\le1/\mathrm{Main}\to0$ **if**
$\mathrm{Main}(X)\to\infty$: $\sum D_p=o_p(\mathrm{Main})$.
HT-AD is therefore heuristically true — conditional on divergence of
Main, which is itself [OPEN] (the second clause of HD$'$, Phase 12 §3;
if $\mathrm{Main}$ stayed bounded the same model gives
$\sum D_p\to\mathrm{Poisson}(L)-L\ne0$, so HT-AD in the
$\mathrm{IsLittleO}$ sense would fail in the model: divergence is a
genuinely necessary companion input, not a technicality).

### 7.2 Q-side covariance decomposition

Write $\varepsilon_{p,q}=\mathbf1[\text{hit}]-1/\varphi_p$. Expanding
$\bigl(\sum_{(p,q)}\varepsilon_{p,q}\bigr)^2$ in the model, the
off-diagonal covariances split into three pair-types, all set to $0$ by
the independence assumption in §7.1 and all unknown for the true
indicators:

$$
\mathrm{Var}\Bigl(\sum\varepsilon\Bigr)
=\sum\mathrm{Var}(\varepsilon_{p,q})
+\sum_{\substack{(p,q)\ne(p',q')\\ q=q',\ p\ne p'}}\mathrm{Cov}
+\sum_{\substack{p=p'\\ q\ne q'}}\mathrm{Cov}
+\sum_{\substack{p\ne p'\\ q\ne q'}}\mathrm{Cov}. \tag{7.2}
$$

- *Shared-$q$ terms* ($q=q'$, $p\ne p'$; only in regime (a)):
  covariances of $a_p\equiv q\ (d_p)$ and $a_{p'}\equiv q\ (d_{p'})$
  over $p,p'\in A_q$. Common $q$ (hence common $e_q,\alpha_q$) with
  discrete logs modulo distinct primes $p,p'$: no independence theorem
  exists, and positive correlation through $q$'s arithmetic is not
  excluded by anything proved. This block is new in the q-side view.
- *Shared-$p$ terms* ($p=p'$, $q\ne q'$): covariances of residues of
  two distinct prime divisors of $4^p-k$ mod $d_p$. This block is
  governed by class-collision data $\mathrm{pairs}_p$ (Phase 26
  off-diagonal); boundedness at natural scale is LSQ-type information
  (Phase 26: plausible, [OPEN], and insufficient, next paragraph).
- *Fully distinct terms* ($p\ne p'$, $q\ne q'$): cross-prime
  covariances, likewise assumed away in the model.

In regime (b) the shared-$q$ block vanishes (singleton fibres, §4.1),
but the shared-$p$ and fully-distinct blocks remain — i.e. the (b)
variance problem is at least as hard as the Phase 26 second-moment
problem, before any signed first-moment input.

### 7.3 Second moments cannot imply HT-AD (logic)

Abstract countermodel [PRIOR, Phase 26 S1/S3]: data with $\nu_p\equiv0$
for all $p$ (same $\omega_p,\varphi_p$, hence same Main) has
$\sum_pD_p=-\mathrm{Main}$ (HT-AD fails maximally), $\mathrm{OffDiag}=0$,
and $\sum_pD_p^2=\sum_p\mathrm{main}_p^2\le(\max_p\mathrm{main}_p)\,
\mathrm{Main}$ — a natural-scale second-moment bound. Transferred to
q-side: $I_q=-\sum_{A_q}1/\varphi_p$ for every $q$ in this model, so
$\sum_qI_q^2=\sum_q\mathrm{Main}_q^2\le(\max_q\mathrm{Main}_q)\mathrm{Main}$
is likewise at natural scale whenever $\max_q\mathrm{Main}_q=O(1)$
(the abstract model can be taken with $\mathrm{main}_p\le1$)
while $\sum_qI_q=-\mathrm{Main}$.
Realizability by actual $4^p-k$ data is not claimed; the point is
formal: *no implication from a variance/second-moment estimate to the
signed first moment exists*, because second moments discard exactly
the signs/phases that make HT-AD true. The variance computation in
§7.1 is therefore a consistency check on HT-AD's plausibility, not a
proof strategy. (Phase 24 §2.2–2.4 reaches the same conclusion on the
$p$-side for `errSum`, pointwise GRH bounds, and large-sieve forms;
§4.4 above is its q-side mirror.)

## 8. QSHyp: the minimal q-side hypothesis, and its exact strength [task item 5]

**Definition (QSHyp, base 4).** With $I_q(X)$ as in (2.3) ($q$ ranging
over primes, finitely many nonzero at each fixed $X$),

$$
\mathrm{QSSumFour}(k,X):=\sum_q I_q(X)\quad(=\sum_pD_p\text{ by (2.2)}),
\qquad
\mathrm{QSHypFour}(k):\ \mathrm{QSSumFour}(k,\cdot)=o(\mathrm{Main}(k,\cdot)).
$$

**Proposition [PROVED].** $\mathrm{QSHypFour}(k)\iff\mathrm{HTADFour}(k)$
for every $k$, with no side conditions.

*Proof.* By (2.2) — a finite identity at every single $X$, hence an
equality of functions $\mathbb N\to\mathbb R$ —
$\mathrm{QSSumFour}(k,X)=\mathrm{nuSumFour}(k,X)-\mathrm{mainFour}(k,X)$
for all $X$. `IsLittleO` of equal functions against the same right side
is the same statement. (The complexified version is identical to
Phase 24's `HTADFour_iff_AvgCharHypFour` argument:
`Complex.norm_real` twice.) $\square$

So the unsplit q-side hypothesis is **equivalent** to HT-AD — confirm
(prompt's expectation): rearrangement neither weakens nor strengthens
an exact finite identity. In particular QSHyp is the *minimal*
sufficient q-side hypothesis in the strong sense: it is also necessary,
so no q-side statement that is formally weaker can suffice via (2.3)
alone.

Two stronger variants one might hope to prove separately (both imply
HT-AD; neither is implied by it as a statement form):

- **Split QSHyp:** $D^{(a)}(X)=o(\mathrm{Main})$ *and*
  $D^{(b)}(X)=o(\mathrm{Main})$. Sufficient by addition. Not necessary:
  abstract sequences with $D^{(a)}=+N/2$, $D^{(b)}=-N/2$,
  $\mathrm{Main}=N$, $\nu^{(a)}=N$, $\nu^{(b)}=0$ satisfy HT-AD with
  total $0$ while violating both halves (arithmetic realizability not
  claimed). Heuristically plausible (each regime equidistributes), but
  strictly stronger than HT-AD given only the regime constraints.
- **Absolute-per-$q$ QSHyp:** $\sum_q|I_q(X)|=o(\mathrm{Main})$.
  Sufficient by triangle inequality. Heuristically **false** when
  $\mathrm{Main}^{(b)}\asymp\mathrm{Main}$: by (4.1),
  $\sum_{b}|I_q|\approx\mathrm{Main}^{(b)}+\nu^{(b)}\approx
  2\,\mathrm{Main}^{(b)}$ in the random model. The signed sum over $q$
  is essential even in the singleton regime.

No Lean formalisation of QSHyp is claimed in this phase (deliverable
restriction); the paper proposition above is the recommended statement
if the lead wants it (§12).

## 9. Truncated computation (illustration only)

Script: `research/phase29/computational/qside_split.py` (stdlib only;
DLP marking sieve as Phase 17/22/26: for each odd prime $q\le Q$,
$e_q=\operatorname{ord}_q(4)$, $\alpha_q$ by direct enumeration/BSGS,
AP sweep over $p\in P_k$; every hit re-verified by `pow(4,p,q)==k%q`).
Parameters: $k\in\{10,36\}$, $X_{\max}=50000$, $Q_{\max}=500000$,
checkpoints $X\in\{1000,5000,20000,50000\}$. **Truncation caveat
(essential):** pairs with $q>Q_{\max}$ are omitted — at scale these are
the bulk of $\mathrm{big}(p)$ and almost all of true regime (b) — so
truncated regime sizes are *not* bounds or estimates for true regime
sizes. What was verified (exit 0, 0 failures, 3.7s):

- regime partition $N=N_{a,\le\sqrt X}+N_{a,\mathrm{mid}}+N_b$ (and Main,
  $\nu$) exact at every checkpoint;
- **(b)-multiplicity $=1$** at every checkpoint (distinct $q$'s $=N_b$):
  the singleton lemma §4.1 in data (also where the proof is two lines,
  so this is a sanity check on the sieve, not evidence);
- $q\le1000$ contribution constant in $X$ ($k=36$: $D=+1.135$;
  $k=10$: $D=+0.379$ at all checkpoints $\ge1000$): §6 in data;
- $N_b\gg\mathrm{Main}^{(b)}$ already in the truncated world
  ($k=36$, $X=50000$: $N_b=335$ vs $\mathrm{Main}^{(b)}_{\mathrm{trunc}}
  =0.424$), while total truncated hits are scarce ($\nu_{\mathrm{trunc}}
  =2$ for $k=36$, $1$ for $k=10$, both currently classified in
  $e_q\le\sqrt X$ at $X=50000$ — a small-number/truncation artefact:
  expected truncated hits $\approx\mathrm{Main}_{\mathrm{trunc}}
  \approx4.2$, and the $q>Q_{\max}$ hits that carry true regime (b) are
  invisible to this sieve).

Selected rows ($k=36$; "tr." = truncated at $Q_{\max}=500000$):

| $X$ | adm | $N_{\mathrm{tr}}$ | $\mathrm{Main}_{\mathrm{tr}}$ | $\nu_{\mathrm{tr}}$ | $N_b$ tr | $\mathrm{Main}^{(b)}_{\mathrm{tr}}$ | maxmult$_b$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1000 | 70 | 99 | 3.605 | 2 | 61 | 2.253 | 1 |
| 50000 | 2041 | 1220 | 4.216 | 2 | 335 | 0.424 | 1 |

Full tables (both $k$, all checkpoints, $S(X)$, $\sum|\tau|$ per regime,
sub-split at $\sqrt X$) are in `qside_split.json`/`qside_split_output.txt`.
Registry cross-checks: admissible counts agree with Phase 28's
`bmresp_bias_output.txt` ($k=36$: 2041 at $X=50000$; $k=10$: 1124) and
$S(X)$ with Phase 26 conventions.

## 10. Salvage attempts considered and rejected

### 10.1 Characters mod $e_q$ / dual AP sums
§4.4: complete sums, empty BV range in (b); in (a2) characters mod
$e_q$ detect $p\equiv\alpha_q$ but leave both $P_k$-membership and the
hit condition untouched, and re-expand the hit condition into
characters mod the varying $d_p$ — landing exactly on `AvgCharHyp`
(Phase 24), i.e. HT-AD.

### 10.2 Fixed-field Chebotarev in $L_D$, $D$ fixed
§5.3: sees power-residue projections with index loss
$\ell/\gcd(\ell,s_p)$; exact-order sectors are finite per $d$; summing
over $d\le X/2$ needs effective Chebotarev in degrees/discriminants
growing with $d$ at range $p\le X$ — error terms swamp main terms long
before $d$ reaches the bulk $d_p\asymp p$ (Phase 12 §2(iii)–(iv), §4).
Even GRH + Artin-type input does not see $a_p\bmod{d_p}$ (§5.3).

### 10.3 Base-2 track
Identical: $e_q=\operatorname{ord}_q(2)$, $\alpha_q=\log_2 k\bmod q$,
$d_p=\operatorname{ord}_p(2)\mid p-1$ (no halving); singleton lemma,
projection loss, and QSHyp$\iff$HT-ADTwo all transfer verbatim. The
halving $d_p\le(p-1)/2$ is used only in (S1) and is not load-bearing.

### 10.4 Treating (a2) with $\theta\to0$ slowly
Shrinking $\theta$ shrinks (a2) but enlarges (b) to
$e_q>X^\theta$ with fibre size up to $X^{1-\theta}$: the blocker moves
threshold but does not move nature — fibres of size $>1$ only help if
the hit indicators over them equidistribute, which is §5.3 again. At
$\theta=0$ (fixed $E_0$) §5.1 applies and everything else is in (b).

## 11. Exact obstruction (boxed) and verdict

> **Obstruction (q-side).** Grouping by $q$ gives $\sum_pD_p=\sum_qI_q$
> exactly, but:
> (i) for $e_q>X$, $I_q$ has at most one term, with $p=\alpha_q$ forced,
> so all cancellation must occur across distinct private divisors
> $q\mid4^p-k$ of a fixed $p$ — the original per-$p$ divisor
> equidistribution, with dual modulus $e_q>X$ strictly exceeding dual
> length $X$;
> (ii) for $e_q\le X^\theta$, cancellation inside $I_q$ requires
> $H_q=\#\{p\in A_q:a_p\equiv q\ (d_p)\}=\sum_{A_q}1/\varphi_p+o(\cdot)$
> with $d_p$ varying unboundedly; fixed-modulus information sees only
> $a_p\bmod g$ ($g\mid d_p$), losing the factor
> $\varphi(d_p)/\varphi(g)$, and only modulo $\ell/\gcd(\ell,s_p)$ at
> prime level in power-residue terms;
> (iii) summing (ii) over exotic $q$ additionally requires $P_k$ in
> APs mod $e_q\le X^\theta$ and its $1/\varphi(d_p)$-weighted counts —
> Chebotarev-strength, [OPEN].
> In each case the missing estimate is HT-AD (unsplit: equivalent;
> split: strictly stronger as a form). No new averaging variable is
> created by the rearrangement.

**Verdict: [BLOCKED at Step B ($e_q>X$ singleton regime), §4; and at
Step A2 (exotic hit equidistribution), §5.]** The q-side direct attack
does not prove HT-AD, and §§4–5 identify why no variant of it (absolute
bounds, dual characters, fixed-field Chebotarev, variance) can pass
those steps with inputs available or standardly conjectured short of
assuming a statement equivalent to HT-AD. HT-AD itself: **[OPEN]**,
heuristically true conditional on $\mathrm{Main}(X)\to\infty$ (§7.1).

## 12. What would unblock, and recommendations

1. **Unblocking input for (b)** would be a signed equidistribution
   theorem for prime divisors $q$ of $4^p-k$ with $\operatorname{ord}_q(4)>X$
   (equivalently: joint equidistribution of
   $(\alpha_q,\,q\bmod{d_{\alpha_q}})$ as in (4.2), summed over $p$).
   This is HT-AD restricted to (b) — proving it *is* the problem; no
   standard theorem (sieve, BV, large sieve, Chebotarev at fixed or
   GRH-effective varying level) has the right support/moment/range
   simultaneity (cf. Phase 24 §2.4 checklist, mirrored in §4.4).
2. **Unblocking input for (a2)** would be BMRespHyp($M$) *uniformly*
   for $M\le X^\theta$ *plus* a lift from mod-$\gcd(d_p,M)$ projections
   to mod-$d_p$ with loss factor $\varphi(d_p)/\varphi(g)$ recovered —
   i.e. full-modulus $a_p$ equidistribution over $P_k\cap$APs. Uniform
   BMResp alone is insufficient by the loss factor (§5.3).
3. **If formalising:** QSHyp as in §8 is a one-identity corollary of
   HT-AD (`Finset.sum_comm` over the pair finset + the Phase 24 norm
   argument); it adds a named repackaging, not analytic content, and
   would duplicate the AvgCharHyp experience (Phase 24: "the iff has no
   analytic content in either direction"). Recommended only if a later
   phase wants the q-side language for a genuinely new mechanism.
4. **Do not pursue:** absolute-per-$q$ bounds (heuristically false,
   §8), per-regime split as a *necessary* target (strictly stronger
   form, §8), or variance$\Rightarrow$first-moment derivations
   (refuted, §7.3).

## Appendix A. Sources

- Definitions: `Phase15HDBridge.lean:40-95,118-159` (base 4);
  `Phase9PrimePairConstruction.lean:40-41` ($P_k$).
- HT-AD, `err` form, AvgCharHyp equivalence: `phase24/PHASE24_AVGCHAR_AUDIT.md`
  §1–2 (identity ★4/S4, countermodels, size barriers).
- BMResp projections $a_p\bmod{\gcd(d_p,M)}$, Kummer-dependence failure:
  `phase28/PHASE28_FINAL_REPORT.md` §3, `PHASE28_RECURSION_LEDGER.md` R2.
- LSQ/second-moment insufficiency, $\nu\equiv0$ countermodel:
  `phase26/PHASE26_FINAL_REPORT.md` §3/6.
- Exact-order/$P_k$ density, fixed-$d$ finiteness, circularity of
  Chebotarev sets: `phase12/PHASE12_ANALYTIC_CONDITIONAL.md` §2, §4;
  `phase20/PHASE20_RECIPROCAL_ATTACK.md` §4–5.
- $\mathrm{Main}$/$S$ growth fits: `phase17`, `phase22` reports cited in
  Phase 24 §2.3.
- Computation: `research/phase29/computational/qside_split.py`
  (exit 0, 0 failures, reproduced in `qside_split_output.txt`);
  admissible-count cross-check vs Phase 28 `bmresp_bias_output.txt`.

## Appendix B. What is NOT proved here

Erdős 479 for any $k$; HT-AD/QSHyp in either splitting; divergence
$\mathrm{Main}\to\infty$; positive density of $P_k$ or of $P_k$ in APs;
any bound on $|\mathcal E_{\theta,X}|$ beyond $O(X^{2\theta})$; any
variance bound for the true (deterministic) sums; BMRespHyp at any
$M$. The rearrangement (2.2)–(2.3), singleton lemma §4.1, finiteness
§5.1, fixed-$q$ triviality §6, projection-loss algebra §5.3, and
QSHyp$\iff$HT-AD §8 are [PROVED] on paper (finite/elementary); all
size comparisons involving $N^{(b)}$, $\mathrm{Main}$ growth, or
exotic-$q$ rarity are [HEURISTIC] as labelled.
