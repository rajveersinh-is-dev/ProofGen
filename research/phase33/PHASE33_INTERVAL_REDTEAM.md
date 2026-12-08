# Phase 33 (S3) — Interval Character-Sum Red Team: dyadic intervals $(Y,2Y]$, $Y=X^\theta$, averaged over $d_p$

Scope: base-4 (`Four`) track audited in full (base-2 analogues are
token-identical). Deliverable: this file only. **No Lean files in the repo
were edited and no `lake build` was run** (per brief: no Lean edits; scratch
allowed). Scratch Lean lives outside the repo at
`C:\Users\davea\AppData\Local\Temp\opencode\phase33_s3_scratch.lean`
(importing `ProofGen.Erdos479.Phase32TopBlock`), run as
`lake env lean phase33_s3_scratch.lean` from the repo root: **exit 0**, no
errors/warnings. `#print axioms` on all four scratch theorems below:
`[propext, choice, Quot.sound]` only (`choice` = printer's display of
`Classical.choice`) — no `sorryAx`, no custom axioms. A probe file
(`phase33_s3_probe.lean`, `#check`s only) also compiled clean and confirmed
the lemma names used in §4 (`Nat.log_mono_right`,
`Finset.sum_fiberwise_of_maps_to`, `sq_sum_le_card_mul_sum_sq`,
`Nat.log_eq_of_pow_le_of_lt_pow`, `Nat.pow_log_le_self`,
`Nat.lt_pow_succ_log_self`). These are compile evidence for lemma
names/signatures/proof shapes, not project proof claims.

Notation: $P_k$ = `admissibleFourPrimes k`, $\mathtt{admLeFour}\ k\ X =
P_k\cap[0,X]$, $d_p=\mathtt{ordFour}\ p=\operatorname{ord}_p(4)$,
$\varphi_p=\varphi(d_p)$, $a_p$ = discrete log of $k$ base $4\bmod p$
($4^{a_p}\equiv k$, $\gcd(a_p,d_p)=1$), $\mathcal B_p=\mathtt{bigPrimeDivsFour}\ k\ p$
(primes $q\mid 4^p-k$, $q>p$, $q\nmid d_p$ — the last clause is redundant
since $d_p\le(p-1)/2<p<q$, Phase 29 (S1)), $\omega_p=|\mathcal B_p|$,
$\nu_p=\#\{q\in\mathcal B_p:q\equiv a_p\ (d_p)\}$,
$\mathrm{main}_p=\omega_p/\varphi_p$, $D_p=\nu_p-\mathrm{main}_p$,
$\mathrm{Main}(X)=\sum_{p\le X}\mathrm{main}_p$,
$T_p(\chi)=\mathtt{charSumFour}\ k\ p\ \chi=\sum_{q\in\mathcal B_p}\chi(q\bmod d_p)$.
HT-AD is $\sum_{p\le X}D_p=o(\mathrm{Main}(X))$ (`HTADFour`).
For an interval $I=(Y,2Y]$, $Y=X^\theta$ ($0<\theta<1$ unless stated):
$S_I(X)=\sum_{p\le X,\,d_p\in I}D_p$, $\mathrm{Main}_I(X)=\sum_{I}\mathrm{main}_p$,
$N_I(X)=\#\{p\le X:d_p\in I\}$, $\mathrm{Pairs}_I=\sum_{I}\mathrm{pairs}_p$.

## Verdict up front

| # | Item | Verdict |
|---|---|---|
| 1 | Swap $\chi$-sum over moduli $d\in(Y,2Y]$; triple sum over $(d,\chi,p,q)$ | **Algebra PASS** (Phase 24 identity + finite regrouping by $d$). **Analytic content BLOCKED**: the per-$(d,q)$ fibres $A_{d,q}=\{p:\mathrm{ord}_p=d,\ p\equiv\alpha_q\ (e_q)\}$ have expected size $\ll1$ (typically $0$ or $1$); the per-$(d,a,q)$ subsectors divide the *fixed* integer $\gcd(\Phi_d(4),4^a-k)$ and are finite per $(d,a)$ — exact order/$a_p$ is **not** a Chebotarev class in any fixed field (density-zero, Phase 29 §5.3 projection/index loss). No field gives a main term $\gg$ GRH error (§1, §3). |
| 2 | Main-term sizes; does per-interval $o(\cdot)$ suffice? | $\mathrm{Main}_I\asymp\Theta(1)$ per dyadic interval ($\mu$-scale, Phase 31 S1 plateau), share $\asymp1/\log_2X$ of $\mathrm{Main}\asymp\log X$; model fluctuation $\mathrm{sd}(S_I)\asymp\sqrt{\mathrm{Main}_I}=\Theta(1)$. **Per-interval absolute bounds needed for a triangle argument are heuristically FALSE**: need $|S_I|=o(1)$ uniformly (equivalently $\le\varepsilon\mathrm{Main}/\log_2X$) or $\sum_I|S_I|=o(\mathrm{Main})$; both fail heuristically ($\Theta(1)$ per block, $\sum_I|S_I|\asymp\mathrm{Main}$). Signed total $\sim\sqrt{\mathrm{Main}}=o(\mathrm{Main})$ is heuristically fine — that is HT-AD itself, not a per-interval consequence (§2). |
| 3 | Uniform GRH-effective Chebotarev over $d\le X^\theta$ | **BLOCKED by effective-Chebotarev uniformity** (§3). Standard GRH error per field $\ll\sqrt X\,(\log\Delta_L+n_L\log X)$ with $n_L\ge\varphi(d)\asymp Y$ for any field seeing the $d$-sector, against sector main terms $\ll1$: error/main $\to\infty$ for every $\theta>0$. Conductor $\ll X^{1/2-\varepsilon}$ ($\theta<1/2$) controls only the AP-mod-$e_q$ part, not the exact-order/$a_p$ sector. The only error shape that suffices is *signed* cancellation across $(d,\chi,q)$ totalling $o(\mathrm{Main})$ — restated HT-AD (§3.4). Top range $\theta\to1$ is Phase 29 Step B singleton regime (Phase 32), no averaging at all. |
| 4 | Lead's planned Lean pieces (interval defs, partition, interval CS) | **PASS as bookkeeping — compiled in scratch** (§4): half-open interval $=$ Phase 31 dyadic block exactly; $(Y,2Y]$ dyadic partition $+$ $\mathtt{exactOrdSumFour}\ k\ 1$ leftover (fiberwise over $\log_2(d_p-1)$); interval CS bound $\|S_I\|^2\le N_I\cdot\mathrm{Pairs}_I$ (token-identical to Phase 32); interval AvgChar identity (termwise Phase 24). **No new analytic Lean content** beyond Phase 31 partition/per-$d$ + Phase 32 CS pattern. The CS hypothesis it would feed is heuristically false for every $Y\to\infty$ (§4.2), by the Phase 26 barrier. |

**Boxed verdict: [BLOCKED by effective-Chebotarev uniformity].** The interval
attack reduces HT-AD to (a) a uniform effective-Chebotarev statement over
$d\le X^\theta$ whose standard GRH form is too weak by a polynomial factor
in every regime $\theta>0$ (and vacuous/false in absolute-value form), plus
(b) the top-block singleton regime $\theta\to1$ (Phase 29 Step B), which no
interval regrouping touches. §3.4 states the exact signed hypothesis that
*would* suffice, for calibration: it is HT-AD-strength, not a consequence of
standard GRH-Chebotarev. Do not present the interval decomposition as
progress toward HT-AD — like Phases 30/31/32 splits, it repartitions the
same first-moment cancellation.

---

## 1. The swap over $d\in(Y,2Y]$: algebra passes, sector counting does not

### 1.1 The identity and the regrouping [PROVED-LEAN pattern]

Per admissible $p$, orthogonality (Phase 24 (★4), `nuFour_sub_mainTermFour_eq`
in `Phase24AvgChar.lean:35`):

$$
((D_p:\mathbb R):\mathbb C)=\varphi_p^{-1}\sum_{\chi\ne1\ (\mathrm{mod}\ d_p)}
\chi(a_p^{-1})\,T_p(\chi),\qquad
T_p(\chi)=\sum_{q\in\mathcal B_p}\chi(q\bmod d_p).
$$

Summing over $p\le X$ with $d_p\in I$ and grouping by the value
$d=d_p$ (finite sum, `Finset.sum_fiberwise_of_maps_to` with
$g=\mathtt{ordFour}$ — dependent in $d$ because the character group
$\widehat{(\mathbb Z/d\mathbb Z)^\times}$ depends on $d$, formalizable with
`open Classical` for `Finset.univ.erase 1`, exactly as in
`AvgCharSumFour`, `Phase24AvgChar.lean:283–286`):

$$
S_I=\sum_{d\in I}\varphi(d)^{-1}\sum_{\chi\ne1\ (\mathrm{mod}\ d)}
\sum_{\substack{p\le X\\ d_p=d}}\chi(a_p^{-1})\,T_p(\chi)
=\sum_{d\in I}\varphi(d)^{-1}\sum_{\chi\ne1}\sum_{\substack{p\le X\\ d_p=d}}
\sum_{q\in\mathcal B_p}\chi(a_p^{-1}q\bmod d). \tag{1.1}
$$

This is the brief's triple sum over $(d,\chi,p,q)$. No analytic content has
been created: (1.1) is a finite rearrangement of $\sum_I D_p$, exactly as
`AvgCharHypFour $\iff$ HTADFour` (Phase 24 §1.2: "the iff has no analytic
content in either direction") and `QSHypFour $\iff$ HTADFour`
(Phase 29 §8). Whether it helps depends entirely on whether the inner
fibres are large enough to have asymptotics. They are not.

### 1.2 The $q$-side fibre at fixed $(d,q)$

Fix $d$ and a prime $q\nmid k$. Write $e=e_q=\operatorname{ord}_q(4)$ and,
when $k\in\langle4\rangle\bmod q$ exists, $\alpha_q\in[0,e)$ with
$4^{\alpha_q}\equiv k\pmod q$. Phase 29 (2.1) [PROVED]:

$$
q\mid4^p-k\iff p\equiv\alpha_q\pmod{e_q}. \tag{1.2}
$$

Swapping (1.1) to sum over $q$ first, the inner count at fixed $(d,\chi,q)$ is

$$
\mathfrak E_{d,\chi,q}(X):=\sum_{p\in A_{d,q}(X)}\chi(a_p^{-1}),
\qquad
A_{d,q}(X)=\{p\le X:p\in P_k,\ d_p=d,\ p\equiv\alpha_q\ (e_q),\ p<q\}, \tag{1.3}
$$

and $S_I=\sum_{d\in I}\varphi(d)^{-1}\sum_{\chi\ne1}\sum_q\chi(q)\,
\mathfrak E_{d,\chi,q}$ (with $\chi(q)=\chi(q\bmod d)$, $|\chi(q)|=1$ since
$q>p>d$ is coprime to $d$). The brief is correct that counting $A_{d,q}$
needs $P_k\cap\mathrm{AP}\cap\{\mathrm{ord}=d\}$. What the brief understates
is *how small* $A_{d,q}$ is, and that the $\{\mathrm{ord}=d\}$ condition is
not a Chebotarev condition at all:

**Finiteness per $(d,a)$ [PROVED].** Split $A_{d,q}$ further by the value
$a=a_p\in(\mathbb Z/d\mathbb Z)^\times$. Then $p$ satisfies

$$
\operatorname{ord}_p(4)=d\ \Longrightarrow\ p\mid\Phi_d(4),
\qquad
4^a\equiv k\pmod p\ \Longrightarrow\ p\mid4^a-k,
$$

(Phase 31 S1 §2.1: $\Phi_d(4)\equiv0\pmod p$ by separability of
$x^d-1\bmod p$; the second is the definition of $a_p$). Hence every
$p$ in the $(d,a,q)$ subsector divides the fixed integer
$G_{d,a}=\gcd(\Phi_d(4),\,4^a-k)$, and $|G_{d,a}|\le|4^a-k|\le4^d$.
For *fixed* $(d,a)$ the subsector is finite (indeed
$\#\{p:\operatorname{ord}_p(4)=d\}\le\omega(\Phi_d(4))\le\min(2d,\lfloor\varphi(d)\log5/\log2\rfloor)$,
Phase 31 S1 §2.2) and saturates as $X\to\infty$ — this is exactly the
Phase 31 per-$d$ free theorem (`exactOrdHypFour_of_tendsto_mainFour`,
proved in Lean). For $d\asymp Y=X^\theta$ growing, $G_{d,a}$ has size
$\exp(O(Y))$ and the subsector is $\{p\le X:p\mid G_{d,a},\ p\equiv\alpha_q\ (e_q)\}$:
the *small prime divisors of a huge varying integer*, not primes in a
Chebotarev class of density $\asymp X/\log X$. There is no asymptotic
main term in $X$ at fixed $(d,a,q)$ to which an error term could be
$o(\cdot)$ — the count is $O_{d,a}(1)$ and eventually constant.

**Why no finite field sees the sector [PRIOR, Phase 29 §5.3].** A
Chebotarev class has positive density; $\{\operatorname{ord}_p(4)=d\}$ at
fixed $d$ is finite, hence density zero, hence not a conjugacy class in
any finite extension. The fields $L_{d}=\mathbb Q(\zeta_d,4^{1/d},k^{1/d})$
see only projections: power-residue data mod $d$ determine $a_p$ only
modulo $\ell/\gcd(\ell,s_p)$ at prime level $\ell\mid d_p$
($s_p=(p-1)/d_p$ the index), and a hit $a_p\equiv q\ (d_p)$ projected to
$g=\gcd(d_p,e_q)$ has probability $1/\varphi(g)$ against the true
$1/\varphi(d_p)$ — the loss factor $\varphi(d_p)/\varphi(g)$ is unbounded
(Phase 29 §5.3, exact). Adding the AP condition $p\equiv\alpha_q\ (e_q)$
forces the compositum with $\mathbb Q(\zeta_{\mathrm{lcm}(d,e)})$: modulus
$\mathrm{lcm}(d,e)$ already reaches $\asymp X^{2\theta}$ in the
$e_q\le X^\theta$ ("exotic") regime and exceeds $X$ for generic $q$
($e_q\asymp q$, §3.5). Naming the field "$\mathbb Q(\zeta_d)(\cdots)$ per
$(d,q)$" therefore understates the obstruction twice: the exact-order
sector is not a class in it, and its degree/discriminant grow with $d$
(and $e$) while the sector count stays $\ll1$ (§1.3, §3.2).

### 1.3 Fibre sizes [HEURISTIC] (random model, Phase 31 S1 §3 premises)

Model premises (flagged heuristic throughout, as in Phases 27/31/32):
$\omega_p\approx\mu_p=\log(p\log4)-\log\log p$; admissible primes with
index $t_p=((p-1)/2)/d_p$ have densities $c_{k,t}>0$ with
$\sum_t t\,c_{k,t}<\infty$ (census $\mathbb E[t\mid\mathrm{adm}]\approx1.5$–$1.7$);
$1/\varphi$ equidistributes over $d$. For one dyadic interval
$I=(Y,2Y]$, $1\ll Y\ll X$ (the $\theta\to1$ truncation is §3.5):

| Quantity | Heuristic size | Source |
|---|---|---|
| $N_I$ (primes $p\le X$, $d_p\in I$) | $\asymp Y/\log Y$ | Phase 31 S1 §3.2: per fixed $t$, count $\approx 2tYc_{k,t}/\log Y$; census $N_j$ doubles per $j$ ✓ |
| $\#\{p:d_p=d\}$ for typical $d\in I$ | $\asymp 1/\log Y$ (mostly $0$ or $1$) | $N_I/\#I\asymp(Y/\log Y)/Y$ |
| $\sum_{p\in I}\omega_p$ (pairs $(p,q)$) | $\asymp Y$ | $N_I\cdot\log Y$ (dominant $p\asymp Y$) |
| $\sum_{p\in I}\mathrm{pairs}_p$ | $\asymp Y$ | $\mathrm{pairs}_p\approx\omega_p+\omega_p^2/\varphi_p$; second term sums to $O(\log Y)$ |
| $|A_{d,q}|$ for occurring $(d,q)$ | $0$ or $1$ typically; $\mathbb E|A_{d,q}|\ll1$ | pairs per $d\asymp1$ spread over $\asymp\log Y$ distinct private $q$'s per $p$ (Phase 29 regime (b) multiplicity $1$) |
| $\sum_{d\in I}\varphi(d)$ ($(d,\chi)$ pairs) | $\asymp Y^2$ | $\sum_{d\le Y}\varphi(d)\sim3Y^2/\pi^2$ |

The last two rows are the quantitative heart of the audit: the
$(d,\chi,q)$-indexed family has $\asymp Y^2$ characters (times the $q$'s),
each fibre has expected size $\ll1$, and the total signed sum to be
estimated is $\Theta(1)$ (§2). *Any* per-sector error bound that is
$\gg Y^{-2}\cdot o(1)$ in absolute value, summed absolutely, swamps the
target; standard GRH-Chebotarev errors are $\gg1$ per sector (§3).

---

## 2. Main-term sizes: $\Theta(1)$ per interval vs the $o(1)$ a triangle argument needs

### 2.1 Interval mass [COMPUTED $\mu$-model / HEURISTIC scale]

Phase 31 S1 §3 (census to $10^7$, $\mu$-model masses
$\mathrm{Main}_{\mu,j}=\sum_{\text{block }j}\mu_p/\varphi(d_p)$): for
$5\le j\le19$ the per-dyadic-block mass plateaus at a constant
$M_k^*>0$ ($M_{18}^*\approx0.55$, $M_{36}^*\approx1.11$), whence
$\mathrm{Main}_\mu(X)\approx M_k^*\log_2X\asymp\log X$ (the Phase 27 scale
premise, adopted throughout this programme; no unconditional
$\mathrm{Main}=O(\log X)$ is known — §6). One interval $(Y,2Y]$ is one
dyadic block (up to endpoints, §4.1), so for $1\ll Y\ll X$:

$$
\mathrm{Main}_I(X)\ \approx\ M_k^*=\Theta(1),\qquad
\frac{\mathrm{Main}_I}{\mathrm{Main}}\asymp\frac1{\log_2X}\asymp\frac{\log2}{\log X}.
$$

(The brief's "$c\cdot\mathrm{Main}/\log X$" and "$\mathrm{Main}/\log_2X$"
differ only by the constant $\log2$; both are $\Theta(1)$.)
Top intervals $Y\asymp X$ are truncated by $d_p\le(p-1)/2\le X/2$ and
$t_p=1$ forcing (§3.5, Phase 32): $\mathrm{Main}_{\text{top},\mu}=\Theta(1)$
($0.21$–$0.62$ at $10^6$–$10^7$), share $2$–$4\%$ — still one block's mass,
not $\asymp\mathrm{Main}$. There is no interval carrying a positive
*share* of Main; mass is equidistributed over $\approx\log_2X$ blocks.

### 2.2 Fluctuation scale and the three targets [HEURISTIC]

Model (M1) (Phase 29 §7.1, Phase 31 S1 §4.2): hits independent
Bernoulli$(1/\varphi_p)$ over pairs. Then
$\mathrm{Var}(S_I)\approx\mathrm{Main}_I-\sum_I\omega_p/\varphi_p^2\le\mathrm{Main}_I$,
$\mathrm{sd}(S_I)\asymp\sqrt{M_k^*}=\Theta(1)$, anti-concentrated:
$\Pr(|S_I|>\delta)\ge\rho(\delta,M_k^*)>0$ for fixed $\delta$ (Poisson
anti-concentration, Phase 31 S1 §4.2). Fixed intervals are worse:
$S_I(X)\to C_I\ne0$ eventually constant in general (Phase 31 S1 §4.1
exact constants $C=-1/2$ ($k{=}18,j{=}1$), $-3/4$ ($k{=}36,j{=}2$)).
Now distinguish the three statements the brief conflates:

1. **Per-interval $o(\mathrm{Main}_I)$** (i.e. $|S_I|=o(1)$): **heuristically
   FALSE**. $\mathrm{sd}(S_I)=\Theta(1)$ and fixed blocks converge to
   nonzero constants. This is the $o(\mathrm{Main}/\log X)=o(1)$ target in
   the brief — it indeed fails, exactly as the brief's reconciliation
   suspects.
2. **Uniform rate $\max_I|S_I|\le\varepsilon\mathrm{Main}/\log_2X$**
   ($\to\varepsilon M_k^*$): **heuristically FALSE**, same reason; this is
   `UniDyadicHypFour`, already audited false in Phase 31 S1 §4.3 in every
   regime (fixed: deterministic $C_j\ne0$; moving: $\Theta(1)$ fluctuation;
   max over $\approx\log_2X$ blocks $\sim\sqrt{2M_k^*\log\log X}\to\infty$
   against threshold $\to\varepsilon M_k^*$).
3. **Triangle over intervals** $\sum_I|S_I|=o(\mathrm{Main})$: **heuristically
   FALSE**. $\sum_I|S_I|\asymp(\log_2X)\cdot\sqrt{M_k^*}\asymp\mathrm{Main}/\sqrt{M_k^*}=\Theta(\mathrm{Main})$
   (Phase 31 S1 §5.3).

What *is* heuristically true is the **signed** statement:
$\mathrm{sd}(\sum_I S_I)\approx\sqrt{\sum_I\mathrm{Main}_I}=\sqrt{\mathrm{Main}}
=o(\mathrm{Main})$ — provided cross-interval covariances are negligible,
which is precisely HT-AD's content (Phase 31 S1 §4.3 end: "a proof must
work with the signed sum over all blocks together"). **Reconciliation of
the brief's arithmetic:** $\sum_{\text{blocks}}O(1)$ random signs
$\Rightarrow$ total $\sim\sqrt{\log X}$ is the *model prediction for the
signed sum*, not a bound obtainable from per-interval estimates. Any
proof that bounds intervals absolutely and sums loses the $\log X$
factor and needs the false rates (1)–(2). The brief's
"GRH-Chebotarev error per block $\ll\sqrt{\mathrm{mass}}\cdot\mathrm{polylog}$??"
conflates the model standard deviation $\sqrt{\mathrm{Main}_I}$ (size of the
true $S_I$) with a Chebotarev *error bound* (deviation from a main term).
Standard GRH errors are $\ll\sqrt X\cdot\mathrm{polylog}(\text{conductor})$ per
field (§3) — larger than $\sqrt{\mathrm{Main}_I}$ by a factor $\gg\sqrt X$,
before any summation over sectors. There is no regime in which the
per-block Chebotarev error is $\ll\sqrt{\mathrm{mass}}\cdot\mathrm{polylog}$
with $\mathrm{mass}=\Theta(1)$.

---

## 3. Effective-Chebotarev uniformity: BLOCKED

### 3.1 Reference form (standard GRH-effective Chebotarev)

For a Galois extension $L/\mathbb Q$ of degree $n_L$, discriminant
$\Delta_L$, conjugacy class $C$, GRH-effective Chebotarev
(Lagarias–Odlyzko; Murty's exposition) has the shape

$$
\pi_C(X;L/\mathbb Q)=\frac{|C|}{|G|}\,\mathrm{li}\,X
+O\!\Bigl(\sqrt X\,\bigl(\log|\Delta_L|+n_L\log X\bigr)\Bigr), \tag{3.1}
$$

up to routine variations (extra $\log$ factors, $\log|\Delta_L|$ vs
$\log|\mathfrak f_L|$ conventions). The error beats the main term only
when $\log|\Delta_L|+n_L\log X\ll\sqrt X\cdot(|C|/|G|)\cdot(\sqrt X/\log X)$
in relative terms — for a *fixed* field this is vacuous as $X\to\infty$;
uniformly in a growing family it is a genuine constraint. The brief's
"conductor $\ll X^{1/2-\varepsilon}$" is the Bombieri–Vinogradov/GRH-AP
corollary: for primes (all of them) in APs mod $m$, main $\asymp X/(\varphi(m)\log X)$,
error $\ll\sqrt X\log X$, so error $\ll$ main iff $\varphi(m)\ll\sqrt X/\mathrm{polylog}$.
We grant (3.1) optimistically below (smallest plausible $n_L,\log\Delta_L$);
the verdict only strengthens with realistic parameters.

### 3.2 Parameters for the sector fields

Any field $L_{d,e}$ in which the $(d,a,e,\alpha)$ sector of §1.2 is even
partially visible must contain $\mathbb Q(\zeta_{\mathrm{lcm}(d,e)})$
(AP mod $e$ and $p\bmod d$ conditions) and Kummer extensions for $4$ and
$k$ at exponent $d$. Optimistic lower bounds (granting the lead every
benefit):

- $n_{L}\ge\varphi(\mathrm{lcm}(d,e))\ge\varphi(d)\asymp Y$ for $d\in I$
  (the cyclotomic subfield alone);
- realistically $n_L\asymp d^2\varphi(\mathrm{lcm})$ up to $O(d^2e)$ from
  $4^{1/d},k^{1/d}$ (degree $\le d$ each over $\mathbb Q(\zeta_d,\zeta_e)$,
  typically $\asymp d$ each);
- $\log|\Delta_L|=O(n_L\log(de))$ optimistically (ramification only at
  primes $\le\max(d,e,4k)$), and $\ge c\,n_L\log d$ in realistic cases.

Grant the optimistic error per sector field

$$
\mathrm{Err}_{d,e}\ \ll\ \sqrt X\cdot Y\log X\qquad(d\in I,\ Y=X^\theta). \tag{3.2}
$$

### 3.3 Error vs main: no $\theta>0$ works

**(a) Per sector.** Main term for one $(d,a,e,\alpha)$ sector:
$\mathrm{li}\,X\cdot\delta_{d,a,e,\alpha}$ with density
$\delta_{d,a,e,\alpha}\le\Pr(\mathrm{ord}_p(4)=d,\ \mathrm{adm},\ a_p=a,\ p\equiv\alpha\ (e))$.
By §1.3 the expected sector count is $\ll1$ (total pairs per $d$ are
$\asymp1$, subdivided by $\varphi(d)$ values of $a$ and $\varphi(e)$
classes), i.e. $\mathrm{li}\,X\cdot\delta\ll1$, while (3.2) gives
$\mathrm{Err}\gg\sqrt X$. Error/main $\gg\sqrt X\to\infty$ for **every**
$\theta\ge0$. (At $\theta=0$, $d$ fixed, the sector is finite and handled
by enumeration, not by (3.1) — the asymptotic is vacuous.) Even granting
the *false* density $\delta\asymp1/\varphi(e)$ (dropping
$\{\mathrm{ord}=d\}\cap\mathrm{adm}\cap\{a_p=a\}$ entirely, i.e. pretending
the sector is a plain AP class), main $\asymp X^{1-\theta}/\log X$ against
optimistic error $\sqrt X\,Y\log X$ needs
$\tfrac12+\theta<1-\theta$, i.e. $\theta<1/4$ (with realistic
$n_L\asymp Y^2$: $\theta<1/6$). The conductor condition $\theta<1/2$ is
thus *necessary for the AP part alone* and insufficient the moment the
exact-order density loss ($\asymp1/(X/\log X)$ per $d$, §1.3) is included:
error beats the true sector main term for no $\theta>0$.

**(b) Aggregated over the interval, absolute values.** Summing (3.2)
absolutely over $d\in I$ ($\asymp Y$ fields), with
$\sum_{\chi\ne1}1/\varphi(d)\approx1$:

$$
\sum_{d\in I}\varphi(d)^{-1}\sum_{\chi\ne1}\mathrm{Err}_{d,\chi}
\ \ll\ Y\cdot\sqrt X\,Y\log X=\sqrt X\,Y^2\log X=X^{1/2+2\theta}\log X,
$$

against target $\mathrm{Main}_I=\Theta(1)$ (per interval) or
$o(\mathrm{Main})=o(\log X)$ (summed over intervals absolutely). Overshoot
by $X^{1/2+2\theta}$ — worse than useless, and worse than the
Cauchy–Schwarz barrier of §4.2. Summing instead over $(d,\chi,q)$ sectors
with the $1/\varphi(d)$ weight (§1.3): each occurring pair
$(p,q)$ contributes $\sum_{\chi\ne1}\varphi(d)^{-1}\cdot1\approx1$ to any
absolute-value majorant, giving the absolute majorant
$\sum_{p\in I}\omega_p\asymp Y=X^\theta\gg\mathrm{Main}_I$ already at the
level of *main-term-sized* errors $\asymp1$ per sector — before GRH's
$\sqrt X$ factor. **Absolute-value Chebotarev over sectors is
heuristically false as a route, independent of GRH:** it is the
$\mathtt{err}_p$ majorant of Phase 24 §2.2 ($\mathrm{err}_p\asymp\sqrt{\omega_p}\gg\sqrt{\mathrm{main}_p}$,
$\sum_{p\in I}\mathrm{err}_p\asymp Y/\sqrt{\log Y}\gg\mathrm{Main}_I$), now with
$d$ restricted to an interval. Restricting $d$ does not change the
per-$p$ $\chi$-cancellation deficit.

**(c) Regime table.**

| Regime | What Chebotarev would need | Status |
|---|---|---|
| $Y$ fixed ($\theta=0$) | Finite enumeration per $(d,a)$ | **Free** (Phase 31 per-$d$). Covers $o(1)$ mass; leaves all $d\to\infty$. |
| $0<\theta<1/4$ (optimistic) / $<1/6$ (realistic degree) | AP counts mod $e\le X^\theta$ with $\delta\asymp1/\varphi(e)$ | AP part OK under GRH, but sector density loss kills it (a); no exact-order sector asymptotic exists. |
| $1/4\le\theta<1/2$ | Conductor $<X^{1/2-\varepsilon}$ fails even for AP part with $n_L\ge\varphi(d)$ factor in (3.1) | BLOCKED already at AP level once degree counted. |
| $1/2\le\theta<1$ | Moduli $d,e$ beyond GRH-BV level $\sqrt X$ | BLOCKED; fibre sizes per $(d,q)$ still $\ll1$. |
| $\theta\to1$, $Y\asymp X/4$–$X/2$ | Top block: $d_p=(p-1)/2$, $t_p=1$, $d_p$ injective; $e_q>X$ fibres singletons | **Step B** (Phase 29 §4, Phase 32 §3): no averaging variable exists. §3.5. |

### 3.4 The exact hypothesis that would suffice (calibration) — and why it is HT-AD-strength

For the record, here is the precise statement that *would* yield HT-AD
via intervals, so the lead can see exactly what is being assumed:

**Hypothesis INT-CHEB (signed interval Chebotarev, calibration only).**
Write, for each dyadic interval $I_j=(2^j,2^{j+1}]$,
$S_{I_j}=\mathfrak M_{I_j}+\mathfrak E_{I_j}$ where $\mathfrak M$ is the sum
of per-$(d,\chi,q)$ Chebotarev main terms in (1.1)–(1.3)
($\mathfrak M=0$ on $\chi\ne1$ sectors under equidistribution, since
$\sum_{a\in(\mathbb Z/d)^\times}\chi(a^{-1})=0$). Assume

$$
\sum_{j}\mathfrak E_{I_j}(X)=o(\mathrm{Main}(X))
\qquad\text{with \emph{signed} summation over }(d,\chi,q), \tag{INT-CHEB}
$$

i.e. the errors in (3.1) over the family $\{L_{d,e}:d\in\bigcup I_j,\ e=e_q\}$
exhibit cancellation across fields/characters/divisors to $o(\mathrm{Main})$
in total. Then $\sum_j S_{I_j}=o(\mathrm{Main})$, and by the partition identity
(§4.1) this is HT-AD.

Three observations, each load-bearing:

1. **INT-CHEB is HT-AD restated.** By §4.1's partition identity,
   $\sum_j S_{I_j}=\sum_p D_p$ exactly (plus the $\mathrm{ord}=1$ term, which
   is $0$ since $\varphi(1)=1$ forces $\nu_p=\omega_p$). INT-CHEB says the
   signed total deviation is $o(\mathrm{Main})$ — the conclusion. No
   per-field statement (3.1) implies it: (3.1) controls each
   $\mathfrak E_{d,e}$ absolutely by $\sqrt X\,Y\log X$, and §3.3(b) shows
   the absolute sum overshoots by $X^{1/2+2\theta}$. The missing input is
   a *mean-value theorem over the family of fields* $L_{d,e}$ with a
   signed first-moment conclusion — Phase 24 §2.4's (MV-exp) restricted to
   intervals, with the same wrong-support/wrong-length/wrong-moment
   obstructions (coefficients $1\{q\in\mathcal B_p\}$ depend on the same
   $p$ indexing the modulus; support $q\mid4^p-k$ of length $\asymp4^X$;
   second moments cannot imply signed first moments, $\nu\equiv0$
   countermodel Phase 26).
2. **Per-interval absolute INT-CHEB is heuristically false.**
   $\max_j|\mathfrak E_{I_j}|=o(\mathrm{Main}/\log_2X)=o(1)$ would require the
   true $S_{I_j}$ itself to be $o(1)$ (§2.2(1)–(2): $\Theta(1)$ fluctuation,
   fixed-block constants $C_j\ne0$). Per-sector absolute INT-CHEB
   ($\sum_{d,\chi,q}\varphi(d)^{-1}|\text{error}_{d,\chi,q}|=o(\mathrm{Main}_I)$)
   is false by the $\asymp Y$ absolute majorant of §3.3(b).
3. **It is not "GRH-effective Chebotarev uniform in $d\le X^\theta$" in any
   standard sense.** Standard uniformity in (3.1) is an *upper bound*
   $\sqrt X(\log\Delta+n\log X)$ uniform in the field parameters. §3.3(a)
   shows this upper bound exceeds the sector main terms $\ll1$ for all
   $\theta>0$; no improvement in conductor hypotheses ($\theta<1/2$,
   $\theta<1/4$) repairs the density loss, because the loss is in the
   main term, not the error. A hypothesis with error
   $\ll Y^{-2}X^{-1/2}$ per sector (what absolute summation needs) is not
   a Chebotarev error shape at all — Chebotarev errors are $\gg1$ whenever
   the main term is $\ll1$ and $X$ is large.

### 3.5 Top range $\theta\to1$: singleton regime (inherited, not created)

For $d_p>X/4$ (Phase 32, [PROVED]): $t_p=1$ exactly, $p\in(X/2,X]$,
$d_p=(p-1)/2$ **injective** in $p$. The interval sum over $(X/4,X/2]$ is
$\sum_{p\in\mathrm{Top}}D_p$ with each modulus occurring once; grouping by
$d$ or $\chi\bmod d$ has singleton fibres, and the $\chi$-sum collapses by
orthogonality back to the single $D_p$ (Phase 32 §3.4(2)). On the $q$-side,
pairs with $e_q>X$ have $|A_q(X)|\le1$ with $p=\alpha_q$ forced
(Phase 29 §4.1 singleton lemma); heuristically almost all top pairs are of
this type, and the $(a)$-subset is Phase 29 Step A2 (projection loss
$\varphi(d_p)/\varphi(g)$ with $d_p\asymp X$). Dual modulus $e_q>X$ exceeds
dual length $X$ and the BV level $X^{1/2}$ by $>X^{1/2}$: there is no dual
sum. **The interval attack therefore reduces to uniform
GRH-Chebotarev over $d\le X^\theta$ (blocked, §3.3–3.4) plus the top-block
singleton regime (Phase 29 Step B) — still $\ge$ HT-AD strength in the top
range, as the brief anticipates.** Shrinking $\theta$ moves pairs between
regimes but does not change their nature (Phase 29 §10.4).

---

## 4. Lean audit: the lead's planned pieces are bookkeeping (compiled)

All statements below were compiled in scratch (§5) against the current
repo definitions (`dyadicSumFour`, `exactOrdSumFour` in
`Phase31Dyadic.lean:38,118`; `smallMovingSumFour`, `PairsSumSmallFour`,
`defectSqFour_term_le` chain in `Phase32TopBlock.lean`/`Phase26LSQ.lean`;
`AvgCharSumFour` in `Phase24AvgChar.lean:283`). Names in the scratch are
the recommended names; base-2 twins are token-identical and were not
compiled (as in Phase 31 S3).

### 4.1 Interval definitions and partition identity

```lean
noncomputable def intervalSumFour (k : ℤ) (Y X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => Y < ordFour p ∧ ordFour p ≤ 2 * Y),
    ((nuFour k p : ℝ) - mainTermFour k p)

noncomputable def intervalSumHOFour (k : ℤ) (Y X : ℕ) : ℝ :=  -- [Y, 2Y) form
  ∑ p ∈ (admLeFour k X).filter (fun p => Y ≤ ordFour p ∧ ordFour p < 2 * Y),
    ((nuFour k p : ℝ) - mainTermFour k p)
```

**Endpoint correction to the brief.** "Interval sums are unions of dyadic
blocks" is exact only for the half-open form: compiled
`intervalSumHOFour_two_pow_eq_dyadic : intervalSumHOFour k (2^j) X =
dyadicSumFour k j X` (via `Nat.log_eq_of_pow_le_of_lt_pow` one way,
`Nat.pow_log_le_self` + `Nat.lt_pow_succ_log_self` the other; admissibility
supplies $\mathrm{ordFour}\ p\ne0$). For $I=(Y,2Y]$ with $Y=2^j$,
$I$ is the dyadic block with endpoints transferred:
$\mathtt{intervalSumFour}\ k\ 2^j\ X=\mathtt{dyadicSumFour}\ k\ j\ X
-\mathtt{exactOrdSumFour}\ k\ 2^j\ X+\mathtt{exactOrdSumFour}\ k\ 2^{j+1}\ X$;
for general $Y$ not a power of $2$, $(Y,2Y]$ cuts dyadic blocks (partial
blocks $+$ endpoint exactOrd terms), it is not a union of whole blocks.
Either form partitions: compiled

```lean
theorem interval_partitionFour (k : ℤ) (X : ℕ) :
    nuSumFour k X - mainFour k X =
      exactOrdSumFour k 1 X +
        ∑ j ∈ Finset.range (Nat.log 2 X + 2), intervalSumFour k (2 ^ j) X
```

Proof shape: split off $\mathrm{ord}=1$ (`Finset.sum_filter_add_sum_filter_not`),
then `Finset.sum_fiberwise_of_maps_to` over
$g(p)=\log_2(\mathrm{ordFour}\ p-1)$ on $\{\mathrm{ord}\ne1\}$ (maps-to via
`ordFour_le_of_mem` : $\mathrm{ord}\le p-1$ divides, then
`Nat.log_mono_right`; block identification via
$\log_2(d-1)=j\iff2^j<d\le2^{j+1}$ for $d\ge2$). This is Phase 31's
`nuSumFour_sub_mainFour_eq_sum_dyadic` proof with $g(p)=\log_2(d_p-1)$ in
place of $\log_2 d_p$ and one extra exactOrd term. The half-open partition
is then a one-line corollary of Phase 31's identity via the compiled
equality above. **No new idea; ~50 lines.**

### 4.2 Interval Cauchy–Schwarz bound — new name, Phase 26/32 barrier applies verbatim

```lean
noncomputable def intervalPairsSumFour (k : ℤ) (Y X : ℕ) : ℝ := … -- filter (Y < ord ≤ 2Y), pairsCardFour

theorem intervalSumFour_sq_le (k : ℤ) (Y X : ℕ) :
    ‖intervalSumFour k Y X‖ ^ 2 ≤
      (card of interval filter : ℝ) * intervalPairsSumFour k Y X
```

Compiled token-identically to `smallMovingSumFour_sq_le`
(`Phase32TopBlock.lean:82–99`): `sq_sum_le_card_mul_sum_sq`, then
`defectSqFour_term_le` ($\lVert D_p\rVert^2\le\mathrm{pairs}_p$, Phase 26
corrected bound) termwise, `Complex.norm_real` conversion. The sqrt
transfer (`IntervalBoundHyp : (card_I · PairsSum_I) = o(Main²) ⇒ S_I = o(Main)`)
is Phase 32's `isLittleO_of_sq_le` pattern with the filter changed.

**The hypothesis is heuristically false for every $Y\to\infty$.**
§1.3 sizes: $N_I\asymp Y/\log Y$, $\mathrm{Pairs}_I\asymp Y$, so

$$
N_I\cdot\mathrm{Pairs}_I\asymp Y^2/\log Y,\qquad
\sqrt{N_I\mathrm{Pairs}_I}\asymp Y/\sqrt{\log Y}=X^\theta/\sqrt{\log X}.
$$

Against $\mathrm{Main}_I^2\asymp1$: overshoot $\asymp X^{2\theta}/\log X$.
Against $\mathrm{Main}^2\asymp(\log X)^2$: overshoot
$\asymp X^{2\theta}/(\log X)^{3/2}\to\infty$ for every fixed $\theta>0$.
Even the *ideal* CS bound $\sum_I|D_p|^2\approx\mathrm{Main}_I$ (not a bound —
Phase 26 §3 warning) gives $\sqrt{N_I\mathrm{Main}_I}\asymp\sqrt{Y/\log Y}\gg\mathrm{Main}$
for $\theta>0$. This is exactly Phase 32 S3 §2 / Phase 26's $\sqrt N$
loss, interval-restricted; $Y$ bounded is the only non-false case (finite,
free). **Formalizing `intervalSumFour_sq_le` + `IntervalBoundHyp` adds a
true implication with a heuristically false hypothesis — a calibration of
the CS route, not progress** (cf. `SmallMovingBoundHypFour` docstring
precedent, `Phase32TopBlock.lean:121–122`).

### 4.3 Interval averaged character sum and the $(d,\chi,p,q)$ swap in Lean

Compiled:

```lean
noncomputable def intervalAvgCharSumFour (k : ℤ) (Y X : ℕ) : ℂ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => Y < ordFour p ∧ ordFour p ≤ 2 * Y),
    (Nat.totient (ordFour p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ

theorem intervalAvgCharSumFour_eq (k : ℤ) (Y X : ℕ) :
    intervalAvgCharSumFour k Y X = ((intervalSumFour k Y X : ℝ) : ℂ)
```

Proof: `Complex.ofReal_sum` + `Finset.sum_congr` + termwise
`nuFour_sub_mainTermFour_eq` (Phase 24), restricted to the interval filter.
The further regrouping (1.1) by $d=\mathrm{ordFour}\ p$ is
`Finset.sum_fiberwise_of_maps_to` with target
`Finset.Icc (Y+1) (2*Y)`; expanding $T_p(\chi)$ is definitional
(`charSumFour`); the $q$-side fiberwise rearrangement is Phase 29's
`AvgCharDoubleSum*_eq_QSide` restricted to the interval filter. All finite
bookkeeping, no limits interchanged. One formalization note: the
$\chi$-sum is over a $d$-dependent type
(`DirichletCharacter ℂ (ordFour p)`), so the $d$-grouped form must be
stated with the sum over $d$ outside and `Finset.univ.erase (1 : …)` inside
each fibre (classical decidability) — exactly the shape of
`AvgCharSumFour`; there is no single `Finset` of pairs $(d,\chi)$ to sum
over without $\Sigma$-types. This is a typing inconvenience, not content.

### 4.4 Assessment: any new Lean content beyond Phase 31 + Phase 32?

**No analytic content.** The complete interval package is:

1. defs `intervalSumFour/Two`, `intervalPairsSumFour/Two` (+ HO variants) —
   filter predicates, memcpy of `dyadicSumFour`/`smallMovingSumFour`;
2. partition identity (§4.1) — corollary of Phase 31 fiberwise proof;
3. CS bound + sqrt transfer (§4.2) — token copies of Phase 32;
4. AvgChar identity (§4.3) — termwise restriction of Phase 24;
5. derivation theorems — *either* uniform-absolute interval bounds
   $\Rightarrow$ HT-AD (Phase 31 `HTADFour_of_UniDyadicHyp` pattern; hypothesis
   heuristically false, §2.2), *or* signed interval sum $=o(\mathrm{Main})$
   $\Rightarrow$ HT-AD (partition identity; hypothesis is HT-AD by §3.4(1)),
   *or* INT-CHEB (§3.4; same).

Per-$d$ free finiteness (Phase 31) already gives fixed-interval cases for
free given $\mathrm{Main}\to\infty$; growing intervals get nothing free.
A named `IntervalChebHypFour` would be the fifth repackaging in the
programme (AvgCharHyp Phase 24, QSHyp Phase 29, UniDyadicHyp Phase 31,
TopBlockHyp Phase 32 — each proved $\iff$ HT-AD or strictly stronger as a
form, each with all content in the hypothesis). Recommended only if the
lead wants the interval language for a genuinely new mechanism; labelled
exactly as §3.4 states, it must not be presented as weaker than HT-AD.

---

## 5. Scratch evidence log

- File: `C:\Users\davea\AppData\Local\Temp\opencode\phase33_s3_scratch.lean`
  (`module`, `public import ProofGen.Erdos479.Phase32TopBlock`,
  `namespace ScratchS3`). Contains, in order: `intervalSumFour`,
  `intervalSumHOFour`, `intervalPairsSumFour` (defs);
  `intervalSumHOFour_two_pow_eq_dyadic`, `intervalSumFour_sq_le`,
  `intervalAvgCharSumFour` (def) + `intervalAvgCharSumFour_eq`,
  `interval_partitionFour` (theorems).
- Command: `lake env lean "C:\Users\davea\AppData\Local\Temp\opencode\phase33_s3_scratch.lean"`
  → **exit 0**, no diagnostics except the four `#print axioms` outputs,
  each `[propext, choice, Quot.sound]`. (One intermediate failure, since
  fixed: an unannotated `Nat.log_mono_right` application left the base
  implicit unsynthesized; the annotated form in §4.1 compiles. Recorded
  here as the one real pitfall encountered.)
- Probe file (`phase33_s3_probe.lean`): `#check`s confirmed
  `Nat.log_mono_right`, `Finset.sum_fiberwise_of_maps_to`,
  `Finset.sum_filter_add_sum_filter_not`, `sq_sum_le_card_mul_sum_sq`,
  `Nat.log_eq_iff`, `Nat.pow_log_le_self`, `Nat.lt_pow_succ_log_self`,
  `Nat.log_eq_of_pow_le_of_lt_pow` (signatures as quoted in §4.1).

Not done here: full `lake build` (no repo Lean changed); base-2 analogues
(extrapolations, same token changes as Phase 31/32); any proof of
INT-CHEB, HT-AD, or $\mathrm{Main}\asymp\log X$.

## 6. Caveats and what is NOT proved

1. **Scale premise.** All "heuristically false" verdicts (uniform rate,
   CS hypothesis, absolute Chebotarev) are conditional on the programme's
   $\mathrm{Main}(X)\asymp c_k\log X$ premise (Phase 27 S2, Phase 31 S1 §3
   plateau census to $10^7$), which is unproved — no unconditional
   $\mathrm{Main}=O(\log X)$ exists in-repo (size bounds give
   $\mathrm{Main}\le\sum_p(p\log4/\log p)/\varphi_p$, useless). If
   $\mathrm{Main}\gg\log X$ held, block masses $\Lambda=\mathrm{Main}/\log X\to\infty$
   would rescue the uniform *rate* (Phase 31 S1 §4.3 table) — but not the
   per-sector Chebotarev error/main comparison of §3.3(a), whose main
   terms $\ll1$ are independent of the Main scale (they count prime
   divisors of $G_{d,a}$, §1.2). The BLOCKED verdict does not depend on
   the scale premise; the falsity verdicts do, and are labelled heuristic
   accordingly (same standing as Phases 31/32).
2. **GRH error shape.** (3.1) is stated in standard Lagarias–Odlyzko form;
   constants and secondary $\log$ factors vary by source. The audit grants
   optimistic $n_L,\log\Delta_L$ (§3.2) and still gets error $\gg$ main by
   $\sqrt X$ per sector; no source variation closes a polynomial gap.
   Unconditional effective Chebotarev is strictly worse.
3. **Model risk.** Fibre sizes (§1.3) use the Phase 31 $t_p$-density model;
   the *finiteness* per $(d,a)$ (§1.2), singleton lemma (§3.5), projection
   loss, and all Lean identities are [PROVED]. The verdict needs only:
   sector counts $O_{d,a}(1)$ (§1.2, proved) $+$ GRH errors $\gg1$ (§3.1,
   reference theorem) — the model sizes quantify how $\ll1$ the expected
   sector counts are.
4. **NOT proved here:** Erdős 479 for any $k$; HT-AD / INT-CHEB /
   IntervalBoundHyp (CS form, heuristically false); $\mathrm{Main}\to\infty$
   or $O(\log X)$; positive density of $P_k$ in APs; any effective
   Chebotarev statement uniform in $d$. HT-AD itself remains **open** and
   heuristically true conditional on $\mathrm{Main}\to\infty$ (signed
   fluctuation $\sqrt{\mathrm{Main}}$, §2.2) — BLOCKED is a verdict on this
   *route* (interval decomposition + per-field Chebotarev), not on HT-AD.

## 7. Recommendation

Do not pursue the interval/Chebotarev route as stated. If the lead
formalizes the interval package at all, formalize only §4.1–4.3 as
labelled bookkeeping (partition, CS bound with heuristically-false
docstring, AvgChar identity) and state INT-CHEB (§3.4) verbatim if a named
hypothesis is wanted, doc-labelled "signed interval Chebotarev —
equivalent to HT-AD given the partition identity; standard GRH-effective
Chebotarev (3.1) does **not** imply it (§3.3)". The genuinely missing
mathematics is a signed mean-value theorem over the *family*
$\{L_{d,e_q}\}$ (joint equidistribution of $(\alpha_q,q\bmod{d_{\alpha_q}})$,
Phase 29 (4.2)) — new input, not a uniformity upgrade of per-field
Chebotarev, and not obtainable by dyadic regrouping at any scale $\theta$.

Sources: Phase 24 (`PHASE24_AVGCHAR_AUDIT.md` §§1–2: (★4), MV-exp,
err-majorant falsity); Phase 26 (corrected $|D_p|^2\le\mathrm{pairs}_p$,
CS $\sqrt N$ barrier, $\nu\equiv0$ countermodel); Phase 29
(`PHASE29_QSIDE_ATTACK.md` §§2,4,5,7,8,10: (2.1), singleton lemma, Step
A2/B, projection loss, QSHyp$\iff$HT-AD); Phase 31
(`PHASE31_DYADIC_AUDIT.md` §§2–4: per-$d$ finiteness, $\Phi_d(4)$ bounds,
block-mass plateau, UniDyadicHyp falsity; `PHASE31_DYADIC_REDTEAM.md`
§§1–3: compiled partition/per-$d$ shapes); Phase 32
(`PHASE32_TOPBLOCK_AUDIT.md` §§1–3: $t_p=1$ top characterisation, injective
$d_p$; `PHASE32_SPLIT_REDTEAM.md` §§1–2: compiled CS/sqrt pieces, CSH
falsity magnitudes).
Files: this report is the sole deliverable,
`research/phase33/PHASE33_INTERVAL_REDTEAM.md`. Scratch files remain in the
temp dir above, uncommitted.
