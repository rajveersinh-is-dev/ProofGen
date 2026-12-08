# Phase 35 (S1) — Top-Regime Chebotarev Audit: Exact $t_p=1$ Filter, GRH Error Budget, Large Sieve

**Scope.** Base-4 track. Top block at cutoff $X$:
$\mathrm{Top}(X)=\{p\in\mathrm{admLeFour}\ k\ X:\mathrm{ord}_p(4)>X/4\}$
(Lean: filter $\neg\mathrm{ordFour}\ p\le X/4$ on `admLeFour k X`, with
$X/4$ **nat division**), $d_p=\mathrm{ord}_p(4)$, $h_p=(p-1)/2$, $t_p=h_p/d_p$.
Deliverable only: this file plus computation under
`research/phase35/computational/`. No Lean files were edited (the existing
`Phase35TopT1.lean` was inspected read-only; §1.7).

**Labels.** [PROVED] elementary/finite algebra. [COMPUTED] exact enumeration
in the delivered run. [HEURISTIC] random-model/Artin-type density or
$\mu$-model size reasoning (Phase 27/31/32 premises) — never used as a bound
in a [BLOCKED] verdict except where granting the route its extra main term
only strengthens the block (noted). [BLOCKED] the named route (GRH-effective
Chebotarev in the $t_p=1$ regime / large sieve over top primes, *even granting
GRH and optimistic degree/discriminant shapes*) cannot close the step;
**no impossibility claim for TopBlockHyp itself** — it remains heuristically
true (Phase 32/34).

**Computation.**
`research/phase35/computational/phase35_topregime_audit.py` (stdlib only),
output `phase35_topregime_audit.json`. Run:
`python research/phase35/computational/phase35_topregime_audit.py` —
exit $0$, `failures: []`, runtime $4.2$ s (brute-force pairs §1.6; budget
tables §2; large-sieve scales §3).

## 0. Verdict up front

| Question | Verdict |
|---|---|
| Exact filter: $\{p\in\mathrm{admLe}:\mathrm{ord}>X/4\}$ in $t_p=1$ form? | **[PROVED]** Equals $\{p\in\mathrm{admLe}:2\cdot\mathrm{ord}=p-1\ \wedge\ X<4\cdot\mathrm{ord}\}$ for **all** $X,p$ (ambient $p\le X$ essential). The sloppy annulus form $\{2\mathrm{ord}=p-1\ \wedge\ p>X/2\wedge p\le X\}$ is **false**: fails exactly at $X\in\{2p-2,2p-1\}$ per $t_p=1$ prime (e.g. $p=3,X=4$; adm-$36$ smallest $p=11,X=20,21$). Sharp form $2p>X+2$ is exact. **Recommended Lean predicate: `2 * ordFour p = p - 1 ∧ X < 4 * ordFour p`** (§1). |
| Brute force $X\le10^4$, $k=36$ | **[COMPUTED]** $495$ adm primes, $2{,}665{,}182$ $(p,X)$ pairs: mismatches vs Lean nat predicate $=0$ for $X<4d$, for the recommended predicate, and for both sharp forms; $470$ pairs ($470$ distinct $X$) for the sloppy form (§1.6). |
| GRH-Chebotarev in $t_p=1$ regime, $\ell\mid h$ up to $X/2$ ($\theta\to1$) | **[BLOCKED — error budget $X^{3/2+}$ even on the most favourable denominator]** Per-$\ell$ (realistic degree $\ell(\ell-1)$): $\mathrm{Err}_\ell/\mathrm{Main}_\ell\asymp\ell^3(\log X)^2/\sqrt X=X^{3\theta-1/2}(\log X)^2$ at $\ell=X^\theta$; at $\theta\to1$ this is $X^{5/2}(\log X)^2$ against the $\ell$-sector, $X^{3/2}(\log X)^2$ even against the whole $t_p=1$ annulus main. Summed over $\ell\le X/2$: absolute error $\asymp X^{7/2}$ realistic ($X^{5/2}$ optimistic-grant) vs main $\asymp X/\log X$. Truncation tradeoff: Chebotarev needs $\theta<1/6$ realistic ($<1/4$ optimistic), elementary large-$\ell$ tail needs $\theta>1/2$ — no window (§2). |
| UTCHyp1 ($t_p=1$-filtered character sum $=o(\mathrm{Main})$) | **[PROVED equivalence]** UTCHyp1 $\iff$ UTCHyp $\iff$ TopBlockHyp, by filter equality (§1) + the cast/orthogonality identity. **Zero weakening** — the $t_p=1$ reindexing is exact and gains no averaging (moduli $d_p=(p-1)/2$ injective). No per-$\ell$ Chebotarev error shape implies it (§2.6). |
| Large sieve over top primes, $\sum_{\rm top}\lvert\sum_{q\in\mathcal B_p}\chi_p(q)\rvert^2$ | **[BLOCKED — confirmed]** Moduli $d_p$ all distinct (one $p$ per modulus), coefficients $\mathbf 1\{q\mid4^p-k\}$ depend on the same $p$ that selects the modulus/character/twist — no fixed sequence $(a_n)$; support length $4^X$. Even granting an $L^2$ bound at natural scale, Cauchy–Schwarz overshoots by $\asymp X/(\log X)^{3/2}$ (§3). |
| Minimal sufficient input | UTCHyp1 itself (= TopBlockHyp in character form), **assumed, not derived**. Absolute-value/$L^2$/per-$\ell$ variants are strictly stronger or size-insufficient; do not substitute (§2.6, §4). |

**Bottom line:** the $t_p=1$ description of the top block is elementary,
exact, and division-free once written correctly — and that is all it is.
Identifying the filter by Chebotarev is redundant (algebra already does it),
and estimating the signed character sum over the filter by per-$\ell$
Chebotarev or by a large sieve fails on error-vs-main size at $\theta\to1$
before any summation subtlety.

---

## 1. Exact characterisation of the top filter [PROVED + COMPUTED]

### 1.1 Setup: three readings of "$\mathrm{ord}>X/4$" must be separated

For $p\in\mathrm{admLeFour}\ k\ X$ (`mem_admLeFour_iff`: $p\le X$ and
$p$ odd prime, $p\nmid k$, $\mathrm{ord}_p(k)=\mathrm{ord}_p(4)$),
$d:=\mathrm{ordFour}\ p=\mathrm{ord}_p(4)\ge1$. The Lean top filter
(`Phase32TopBlock.topMovingSumFour`) is
$\neg\, d\le X/4$ where the `/` is **nat division** (floor).
Prose sources (Phase 32/34) write $d>X/4$ over $\mathbb R$. Both are the same
predicate, by Lemma A below — but representations of the *right-hand side*
($p>X/2$ etc.) are not all the same, which is where the edge failures live.

Since $4^{(p-1)/2}=2^{p-1}\equiv1\pmod p$ for odd $p$, $d\mid h:=(p-1)/2$
(exact nat division, $p$ odd); write $h=td$, $t=t_p\in\mathbb Z_{\ge1}$.
$t_p=1\iff 2d=p-1$.

### 1.2 Lemma A (division-free form of the threshold) [PROVED]

For all $X,d\in\mathbb N$:
$$
d>X/4\ \text{(nat div)}\iff X<4d\iff (d:\mathbb R)>X/4\ \text{(real)}.
$$
*Proof.* Write $X=4q+r$, $q=X/4$ nat, $0\le r<4$.
($\Rightarrow$) $d>q$ gives $d\ge q+1$, so $4d\ge4q+4>4q+r=X$.
($\Leftarrow$) If $d\le q$ then $4d\le4q\le X$, contradiction.
The real equivalence is multiplication by $4$. ∎

Consequences: the Lean filter $\neg(d\le X/4)$ *is* $X<4d$ (no floor, no
remainder case-work); in particular $\le$ vs $<$ at the boundary is decided
by $X<4d$ vs $X\le4d-1$: $X=4d$ is **small**, not top.

### 1.3 Lemma B (recommended predicate is exact) [PROVED]

For $p\in\mathrm{admLeFour}\ k\ X$ (so $p\le X$, $p$ odd, $d\mid h$):
$$
d>X/4\iff \bigl(2d=p-1\ \wedge\ X<4d\bigr).
$$
*Proof.* ($\Leftarrow$) The second conjunct alone gives $d>X/4$ by Lemma A.
($\Rightarrow$) Lemma A gives $X<4d$. If $t\ge2$ then
$p-1=2h=2td\ge4d>X\ge p>p-1$, contradiction (chain in $\mathbb N$, no
division anywhere). Hence $t=1$, i.e. $2d=p-1$, and $X<4d$ holds. ∎

**Ambient hypothesis is load-bearing.** As a standalone predicate on primes
(without the ambient `admLeFour k X`, i.e. without $p\le X$),
$2d=p-1\wedge X<4d$ does **not** imply membership: $p=11$, $d=5$, $X=4$:
$2d=10=p-1$ and $4<20$ both true, but $p\notin\mathrm{admLeFour}(\cdot,4)$
[COMPUTED edge example, §1.6]. The equality is an equality of *filters on
the same finset* `admLeFour k X`, exactly as in Lean's
`Finset.filter_congr` pattern. The forward direction is the only place
$p\le X$ is used.

### 1.4 Sharp annulus forms are exact; the sloppy annulus form is not [PROVED]

Under $t_p=1$ ($2d=p-1$, so $4d=2p-2$):
$$
X<4d\iff X<2p-2\iff 2p>X+2\iff (p:\mathbb R)>X/2+1.
$$
The nat-division reading $p>X/2+1$ (i.e. $p>\lfloor X/2\rfloor+1$) is *also*
exact under $t_p=1$: $X\le2p-3\Rightarrow\lfloor X/2\rfloor\le p-2$; conversely
$p\ge\lfloor X/2\rfloor+2\Rightarrow2p\ge2\lfloor X/2\rfloor+4\ge X+3$.
(All four forms verified $0$ mismatches in §1.6, but each needs the parity/
floor step above except $X<4d$.)

The **sloppy** form drops the $+1$:
$\{2d=p-1\ \wedge\ p>X/2\ \wedge\ p\le X\}$ (in either real or nat reading;
for $t_p=1$ primes they coincide). Since $p>X/2\iff X<2p$ (real) while the
correct condition is $X<2p-2$, the sloppy form **strictly contains** the top
filter and differs precisely at
$$
X\in\{\,2p-2,\ 2p-1\,\}\qquad\text{for each }t_p=1\text{ prime }p\le X
$$
(boundary $X=4d=2p-2$ and $X=4d+1$). For $t_p\ge2$ both forms are false, so
these are all the failures. In particular the prose corollary
"$\mathrm{Top}(X)=\{p:X/2<p\le X,\ d_p=(p-1)/2\}$" (Phase 34 S1 §1.1
corollary wording) is **false as stated** at those two $X$ per $t_p=1$
prime; the Phase 32/34 *lemma* form $p>X/2+1$ (equivalently $2p>X+2$) is the
correct sharp statement. This is a wording-level correction, not a flaw in
the forcing argument ($t_p=1$ is correct).

### 1.5 Edge catalog [PROVED, instances COMPUTED]

| $(p,d)$ | $X$ | $t_p=1$ | $p>X/2$ | sharp $2p>X+2$ | $X<4d$ / top (nat=real) | note |
|---|---|---|---|---|---|---|
| $(3,1)$ | $4$ | ✓ ($2=2$) | ✓ ($3>2$) | ✗ ($6>6$) | ✗ ($4<4$, $\lfloor4/4\rfloor=1$) | brief's example; $p=3\nmid$ adm-$36$ ($3\mid36$), abstract/adm-$10$ prime |
| $(3,1)$ | $5$ | ✓ | ✓ | ✗ | ✗ | second boundary $X=2p-1$ |
| $(3,1)$ | $3$ | ✓ | ✓ | ✓ | ✓ | first top $X$ |
| $(5,2)$ | $8,9$ | ✓ | ✓ | ✗ | ✗ | $X=2p-2,2p-1$ |
| $(11,5)$ adm-$36$ | $20,21$ | ✓ | ✓ | ✗ | ✗ ($\lfloor20/4\rfloor=5$) | smallest adm-$36$ sloppy failures |
| $(11,5)$ adm-$36$ | $19$ | ✓ | ✓ | ✓ | ✓ | last top $X=4d-1$ |

General boundary: for $t_p=1$, $p$ is top at cutoff $X$ iff
$p\le X\le4d-1=2p-3$ — a window of length $d-1$ in $X$ (for fixed $p$);
the sloppy form extends it by exactly the two values $X=2p-2,2p-1$.
At $d=1$ ($p=3$) the window is the single $X=3$.

### 1.6 Brute force, $X\le10^4$, $k=36$ [COMPUTED]

Script enumerates $\mathrm{admLeFour}\ 36$ directly ($p\le10^4$: $495$
primes; $d\mid(p-1)/2$ verified for all $1228$ odd primes, $0$ failures) and
compares, for **every** pair $(p,X)$ with $p\in\mathrm{adm}$, $p\le X\le10^4$
($2{,}665{,}182$ pairs), the Lean predicate $d>X//4$ against:

| predicate | mismatch pairs | mismatch distinct $X$ |
|---|---:|---:|
| $X<4d$ (= Lemma A) | **0** | 0 |
| $2d=p-1\ \wedge\ X<4d$ (**recommended**) | **0** | 0 |
| $2d=p-1\ \wedge\ 2p>X+2$ (sharp, division-free) | **0** | 0 |
| $2d=p-1\ \wedge\ p>X//2+1$ (sharp, nat div) | **0** | 0 |
| $2d=p-1\ \wedge\ 2p>X$ (sloppy, real $p>X/2$) | $470$ | $470$ |
| $2d=p-1\ \wedge\ p>X//2$ (sloppy, nat) | $470$ | $470$ |

Sloppy failures are exactly $X\in\{2p-2,2p-1\}$ (two per adm $t_p=1$ prime
with $2p-1\le10^4$; smallest adm-$36$: $(p,X)=(11,20),(11,21),(13,24),
(13,25),(19,36),(19,37)$, all with sloppy $=$ true, top $=$ false).
Supplementary all-odd-primes check ($6{,}544{,}834$ pairs, no admissibility):
recommended and sharp predicates $0$ mismatches; sloppy $766$ pairs,
smallest $(3,4),(3,5),(5,8),(5,9),(7,12),(7,13)$ — as Lemma B predicts
(admissibility $p\nmid k$, $\mathrm{ord}_p(k)=d$ is irrelevant to the filter
algebra; only $p$ odd prime, $p\le X$, $d\mid h$ are used).
Census checkpoints (exact): $X=10^3$: adm $70$, top $29$ ($41.4\%$);
$X=10^4$: adm $495$, top $194$ ($39.2\%$), $\sum_{\rm top}1/\varphi(d_p)=0.08392$
(consistent with the Phase 32 $35$–$41\%$ count share and $\Theta(1)$ mass).

### 1.7 Recommendation for Lean (no edits made here)

Use, as a filter on the ambient finset `admLeFour k X`:
```lean
fun p => 2 * ordFour p = p - 1 ∧ X < 4 * ordFour p
```
i.e.
`(admLeFour k X).filter (fun p => 2 * ordFour p = p - 1 ∧ X < 4 * ordFour p)`.
Reasons: (i) exact for all $X,p$ including $X=4d$ boundary and $p=3,X=4$
(§1.3–1.5, §1.6); (ii) division-free — reverse direction is `omega` from
$X<4d$ alone (Lemma A), forward needs only the $t_p=1$ forcing lemma
($\ge2$ factor argument, §1.3), no floor/parity lemmas; (iii) $p\le X$ stays
in the ambient `admLeFour` (essential, §1.3 counterexample). Do **not** use
`p > X / 2` annulus forms in either division. The inspected
`ProofGen/Erdos479/Phase35TopT1.lean` (`filter_top_eq_t1Four`, lines 35–47)
already uses exactly this predicate against the current
`¬ ordFour p ≤ X / 4` filter; this audit independently confirms that choice
is the correct one. No $t_p$/$p>X/2+1$ reformulation changes any sum: every
form above marked exact defines the *same* finset at *every* $X$.

---

## 2. GRH-Chebotarev in the $t_p=1$ regime [BLOCKED]

Grant GRH-effective Chebotarev throughout (Lagarias–Odlyzko shape, task form):
for Galois $L/\mathbb Q$ of degree $n_L$, discriminant $\Delta_L$, class $C$,
$$
\pi_C(X;L/\mathbb Q)=\frac{|C|}{|G|}\,\mathrm{li}\,X
+O\!\Bigl(\sqrt X\bigl(\log|\Delta_L|+n_L\log X\bigr)\Bigr). \tag{2.1}
$$
We grant the route its best case (counting only $\{t_p=1\}$ among all primes,
before admissibility $\mathrm{ord}_p(k)=h$ and before $a_p$; §2.7) and show
it still fails. Constants suppressed $=1$ in numerics, as Phase 34.

### 2.1 Frobenius encoding of maximality [PROVED]

Let $h=(p-1)/2$, $d=\mathrm{ord}_p(4)\mid h$. Then
$$
d=h\iff\forall\ \text{prime }\ell\mid h:\quad
4^{h/\ell}\not\equiv1\pmod p. \tag{2.2}
$$
($\Leftarrow$) if $d<h$, pick prime $\ell\mid h/d$; then $\ell\mid h$ and
$d\mid h/\ell$, so $4^{h/\ell}=1$. ($\Rightarrow$) $4^{h/\ell}=1$ forces
$d\mid h/\ell<h$. ∎

For **odd** prime $\ell$: maximality at $\ell$ (only required if $\ell\mid h$)
is the Frobenius condition in $L_\ell=\mathbb Q(\zeta_{2\ell},4^{1/\ell})$:
$p$ splits in $\mathbb Q(\zeta_{2\ell})$ iff $p\equiv1\pmod{2\ell}$ iff
$\ell\mid h$; given that, $4^{1/\ell}$ splits above $p$ iff $4$ is an
$\ell$-th power mod $p$ iff $4^{(p-1)/\ell}=1$ iff $4^{h/\ell}=1$ (squaring is
injective on elements of odd order $\ell$). Degree [PROVED, Phase 34 S1 §2.1]:
$[\mathbb Q(\zeta_{2\ell}):\mathbb Q]=\ell-1$ and
$[L_\ell:\mathbb Q(\zeta_{2\ell})]=\ell$ — the latter since $\alpha^\ell=4$
would give $N(\alpha)^\ell=4^{\ell-1}$, impossible over $\mathbb Q$ by
$\ell$-adic valuation ($\ell\nmid2(\ell-1)$) — so
$$
n_{L_\ell}=\ell(\ell-1)\asymp\ell^2\qquad(\ell\ \text{odd}). \tag{2.3}
$$
The favourable Frobenius set ($a=1$ in cyclotomic quotient, Kummer component
$\ne0$) is a single conjugacy class of size $\ell-1$ in a group of order
$\ell(\ell-1)$: density $1/\ell$.

**$\ell=2$ caveat [PROVED].** $4^{1/2}=2\in\mathbb Q$: the literal $L_2$ sees
nothing. The $\ell=2$ condition (only if $2\mid h$, i.e. $p\equiv1\pmod4$) is
$4^{h/2}=2^h\equiv(2/p)=-1$, i.e. $p\equiv5\pmod8$ — Frobenius in
$\mathbb Q(\zeta_8)$, degree $4$. Sector density (good at $2$: $p\not\equiv1
\pmod8$) $=3/4$ in the maximality sense below. Bookkeeping only; the
obstruction is at large odd $\ell$.

### 2.2 Sector mains — and a scale correction to the brief [PROVED for fixed $\ell$ under (2.1); HEURISTIC for simultaneous]

Three distinct mains must not be conflated:

(a) **Per-$\ell$ sector, all primes:** $S_\ell(X)=\{p\le X:\ell\mid h,\,
4^{h/\ell}\ne1\ \mathrm{mod}\ p\}$, density $1/\ell$ (§2.1):
$\mathrm{Main}_\ell^{\rm all}\asymp X/(\ell\log X)$.
Annulus version $p\in(X/2,X]$: $\mathrm{Main}_\ell^{\rm ann}\asymp
X/(2\ell\log X)$ (since $\pi(X)-\pi(X/2)\sim X/(2\log X)$).

(b) **Simultaneous $t_p=1$ sector (annulus):** heuristic local factors
$1-\Pr[\text{bad at }\ell]$ with $\Pr[\text{bad at odd }\ell]
=\Pr[\ell\mid h]\cdot\Pr[\text{Kummer trivial}]
=\frac1{\ell-1}\cdot\frac1\ell=\frac1{\ell(\ell-1)}$, and bad-at-$2$
probability $\Pr[p\equiv1\ (8)]=1/4$. Independence product
$$
c_4=\frac34\prod_{\ell\ \mathrm{odd}}\Bigl(1-\frac1{\ell(\ell-1)}\Bigr)
\approx0.5609\quad\text{[HEURISTIC; computed product to }10^6\text{],}
$$
(compare the plain Artin constant $\prod_\ell(1-\frac1{\ell(\ell-1)})
\approx0.3740$; the $\ell=2$ factor is $3/4$ here, not $1/2$, by §2.1).
Hence $\#\{p\in(X/2,X]:t_p=1\}\approx c_4\,(\pi(X)-\pi(X/2))
\approx c_4 X/(2\log X)$ [HEURISTIC]. Finite check [COMPUTED]:
all-odd-prime $t_p=1$ fraction at $10^4$ is $703/1228=0.572$.

**Correction.** The brief's "~$c\cdot\pi(X)/\log X$" cannot be the $t_p=1$
sector count: $\pi(X)\sim X/\log X$ already, so $c\pi(X)/\log X\sim
cX/(\log X)^2$ undershoots (b) by a full $\log X$. The correct candidate
scales are $c_4\pi(X)$ (cumulative) / $c_4X/(2\log X)$ (annulus) as above —
or, for a **specified** $\ell=X^\theta$, (a)'s $X/(\ell\log X)$, which at
$\theta\to1$ is $O(1/\log X)\ll1$: the per-$\ell$ sector at the top end
contains at most $O(1)$ primes (for $\ell=h$ it determines $p=2h+1$).
Nothing below depends on the precise $c_4$: replacing it by the trivial
upper bound $1$ (all annulus primes) leaves every blow-up intact.

(c) **Character-sum target scale (different problem):** TopBlockHyp wants
$\sum_{\rm top}D_p=o(\mathrm{Main})$, $\mathrm{Main}\asymp\log X$ heuristically
($\mu$-model, Phase 27/31/32), $\mathrm{Main}_{\rm top}=\Theta(1)$.
§2.3–2.5 already fail against the *counting* mains (a)/(b) $\asymp X/\log X$;
against (c) any $\sqrt X$-scale Chebotarev error is absurd on its face, and
knowing the $t_p=1$ *count* exactly would still say nothing about
$T_p(\chi)$, $\nu_p$ (§2.7).

### 2.3 Per-$\ell$ error budget [BLOCKED]

Task-granted realistic form from (2.1)–(2.3)
($\log|\Delta_{L_\ell}|$ absorbed at the same order; any extra logs worsen):
$$
\mathrm{Err}_\ell^{\rm real}\ll\sqrt X\,\ell^2\log X,
\qquad\text{optimistic grant: }\mathrm{Err}_\ell^{\rm opt}\ll\sqrt X\,\ell\log X
$$
(optimistic = pretending $n_L\lesssim\ell$, counting only the relative
Kummer degree; granted below for contradiction). Ratios (constants suppressed;
$\ell=X^\theta$):

| $\theta$ | $\mathrm{Err}^{\rm opt}/\mathrm{Main}_\ell^{\rm all}$ | $\mathrm{Err}^{\rm real}/\mathrm{Main}_\ell^{\rm all}$ | $\mathrm{Err}^{\rm real}/\mathrm{Main}_{t_1}^{\rm ann}$ |
|---|---|---|---|
| fixed $\ell$ ($\theta=0$) | $\asymp(\log X)^2/\sqrt X\to0$ ✓ | $\to0$ ✓ | $\to0$ ✓ |
| $1/6$ | $X^{-1/6}(\log X)^2\to0$ | $(\log X)^2\to\infty$ | $X^{-1/6}(\log X)^2\to0^*$ |
| $1/4$ | $(\log X)^2\to\infty$ | $X^{1/4}(\log X)^2$ | $(\log X)^2\to\infty$ |
| $1/2$ | $X^{1/2}(\log X)^2$ | $X(\log X)^2$ | $X^{1/2}(\log X)^2$ |
| $3/4$ | $X(\log X)^2$ | $X^{5/4}(\log X)^2$ | $X(\log X)^2$ |
| $\to1$ ($\ell\sim X/2$) | $X^{3/2}(\log X)^2$ | $X^{5/2}(\log X)^2$ | $X^{3/2}(\log X)^2$ |

Formulas: $\mathrm{Err}^{\rm real}/\mathrm{Main}_\ell^{\rm all}
\asymp\ell^3(\log X)^2/\sqrt X=X^{3\theta-1/2}(\log X)^2$;
$\mathrm{Err}^{\rm opt}/\mathrm{Main}_\ell^{\rm all}
\asymp X^{2\theta-1/2}(\log X)^2$; suppressing sector density,
$\mathrm{Err}^{\rm real}/\mathrm{Main}_{t_1}^{\rm ann}
\asymp\ell^2(\log X)^2/\sqrt X=X^{2\theta-1/2}(\log X)^2$ ($^*$at $\theta=1/6$
this last column is against the *total* $t_1$ main, not the $\ell$-sector —
the honest per-sector ratio already diverges there).
**Break-evens:** per-sector Chebotarev needs $\theta<1/4$ optimistic,
$\theta<1/6$ realistic. Top needs $\ell\mid h$ up to $h\asymp X/2$, i.e.
$\theta\to1$ — maximality is an intersection over *all* $\ell\mid h$
($h$ prime, or $h=2q$, $q\asymp X/4$, occur), there is no fixed $\ell$.

Numerics at $X=10^6$ (constants $=1$, delivered script; $\mathrm{Main}_{t_1}^{\rm ann}$
heuristic $c_4X/(2\log X)\approx2.03\times10^4$):

| $\ell$ | $\mathrm{Main}_\ell^{\rm all}$ | $\mathrm{Err}^{\rm opt}/\mathrm{Main}_\ell$ | $\mathrm{Err}^{\rm real}/\mathrm{Main}_\ell$ | $\mathrm{Err}^{\rm real}/\mathrm{Main}_{t_1}^{\rm ann}$ |
|---:|---:|---:|---:|---:|
| $10\ (X^{1/6})$ | $7238$ | $19.1$ | $191$ | $68.1$ |
| $31.6\ (X^{1/4})$ | $2289$ | $191$ | $6.04\times10^3$ | $681$ |
| $1000\ (X^{1/2})$ | $72.4$ | $1.91\times10^5$ | $1.91\times10^8$ | $6.81\times10^5$ |
| $5\times10^5\ (=X/2)$ | $0.145$ | $4.77\times10^{10}$ | $2.39\times10^{16}$ | $1.70\times10^{11}$ |

At $\ell=X/2$ the sector main is $\ll1$ while $\mathrm{Err}^{\rm opt}
\approx6.9\times10^9$ already. (Phase 34 S1 §2.3 table printed the
$\theta\to1$ realistic exponent as $X^2$; substituting its own formulas
gives $X^{5/2}$, as here — the verdict only strengthens.)

### 2.4 Summation over $\ell\le X/2$; why no union bound exists [BLOCKED]

Maximality (2.2) is $\bigcap_{\ell}\{\text{good at }\ell\}$ over the
$p$-dependent set $\{\ell:\ell\mid h_p\}$. There are two ways to assemble
per-$\ell$ counts, both fatal:

**Union bound over primes $\ell\le X/2$.** Absolute summation of §2.3 errors
(exact prime sums at $X=10^6$, $\sum_{\ell\le5\cdot10^5}\ell=9.914\times10^9$,
$\sum\ell^2=3.260\times10^{15}$ [COMPUTED]):
$$
\sum_{\ell\le X/2}\mathrm{Err}^{\rm opt}_\ell\asymp X^{5/2},
\qquad
\sum_{\ell\le X/2}\mathrm{Err}^{\rm real}_\ell\asymp X^{7/2}
\qquad\text{vs main }\asymp X/\log X.
$$
At $X=10^6$: $\sum\mathrm{Err}^{\rm opt}=1.37\times10^{14}$
($1.89\times10^9\times$ the $X/\log X$ scale; $6.75\times10^9\times$ the
heuristic $t_1$ annulus main); $\sum\mathrm{Err}^{\rm real}=4.50\times10^{19}$
($6.22\times10^{14}\times$; $2.22\times10^{15}\times$). The summed Chebotarev
error exceeds even the *trivial* bound $\pi(X)$ by orders of magnitude: the
union bound via (2.1) carries zero information about
$\#\{t_p=1\}$. The obstruction is uniformity: (2.1) is a per-field statement,
and uniformity over $\ell\le X/2$ fields of degree up to $\asymp X^2$ with
absolute errors is precisely what fails.

**Inclusion–exclusion over subsets.** Joint bad events for $S\subset\{\ell\}$
live in $\mathbb Q(\zeta_{2d_S},4^{1/d_S})$, $d_S=\prod_{\ell\in S}\ell$,
degree $\asymp d_S\varphi(2d_S)$, error $\gg\sqrt X\,d_S\log X$ per subset,
summed over squarefree $d_S\le X/2$ — strictly worse than the prime-only sum.
For a *single* $p$ the simultaneous condition is one field of degree
$\asymp h^2\asymp X^2/4$ with sector count $1$ (fixed $h$ determines $p$)
against error $\gg X^{5/2}$.

### 2.5 Truncation tradeoff: no $\theta$ works [BLOCKED]

Impose only conditions $\ell\le Y=X^\theta$ (Chebotarev-feasible side) and
bound the untreated large-$\ell$ tail elementarily. If $p\in(X/2,X]$ fails
maximality only via some $\ell>Y$, then $t_p$ is divisible by $\ell$, so
$d=\mathrm{ord}_p(4)\le X/(2Y)=:D$ and $p\mid\Phi_d(4)$; by the Phase 31 bound
$\#\{p:\mathrm{ord}_p(4)=d\}\le\omega(\Phi_d(4))\le\varphi(d)\log5/\log2$
[PROVED there], tail $\le\sum_{d\le D}\varphi(d)\frac{\log5}{\log2}
\asymp D^2=X^2/(4Y^2)$, ratio to main $\asymp X^{1-2\theta}\log X$:
tail $\ll$ main needs $\theta>1/2$ (at $\theta=1/2$ ratio $\asymp\log X$).

Cumulative Chebotarev error to $Y$ (exact prime sums at $X=10^6$ [COMPUTED];
$\sum_{\ell\le Y}\mathrm{Err}^{\rm opt}\asymp\sqrt X\,Y^2$,
$\sum\mathrm{Err}^{\rm real}\asymp\sqrt X\,Y^3$):

| $\theta$ ($X=10^6$) | cum. opt / main | cum. real / main | tail / main |
|---|---:|---:|---:|
| $1/6$ | $3.24$ | $16.6$ | $24{,}377$ |
| $1/4$ | $30.5$ | $641$ | $2{,}438$ |
| $1/2$ | $14{,}530$ | $9.42\times10^6$ | $2.44$ |
| $3/4$ | $9.63\times10^6$ | $1.99\times10^{11}$ | $0.00244$ |

Asymptotically cumulative/main $\asymp X^{2\theta-1/2}\log X$ (optimistic) resp.
$X^{3\theta-1/2}\log X$ (realistic): needs $\theta<1/4$ resp. $<1/6$.
**No $\theta$ satisfies both horns** ($\theta\le1/4\Rightarrow$ tail
$\gg$ main; $\theta>1/4\Rightarrow$ cumulative error $\gg$ main), even
density-suppressed and optimistic. This is the $t_p=1$ specialization of
Phase 34 S1 §2.4, with the realistic break-even sharpened to $1/6$.

### 2.6 UTCHyp1 $\equiv$ TopBlockHyp: no weakening [PROVED]

Let $\mathrm{TopT1CharSum}_k(X)$ be the character sum over the $t_p=1$ filter
of §1.3 with the *same* summand $\varphi_p^{-1}\sum_{\chi\ne1}\chi(a_p^{-1})
T_p(\chi)$ as Phase 34's top character sum, and
UTCHyp1$(k)$: $\mathrm{TopT1CharSum}_k=o(\mathrm{Main}_k)$ in $\mathbb C$-norm.
Per-prime orthogonality [PROVED, Phase 24/34 Lean `cast_topMovingSumFour_eq`]
gives, for every $X$,
$$
\sum_{p\in\mathrm{top}}\varphi_p^{-1}\sum_{\chi\ne1}\chi(a_p^{-1})T_p(\chi)
=\bigl((\textstyle\sum_{\rm top}D_p:\mathbb R):\mathbb C\bigr),
$$
and §1.3 (filter equality, every $X$, finite sums) identifies the $t_p=1$
index set with the top index set term-by-term. Hence the functions are
*equal*, norms are preserved by the real cast, and
$$
\mathrm{UTCHyp1}(k)\iff\mathrm{UTCHyp}(k)\iff\mathrm{TopBlockHyp}(k).
$$
No hypothesis is weakened, strengthened, or averaged: the $t_p=1$ language
adds no cancellation (moduli are injective in $p$, §3) and removes none.
Consequently §2.3–2.5 do not "almost prove" UTCHyp1 with a weaker error
shape: any proof via (2.1) must pass through absolute per-field errors that
already exceed the counting main, let alone the $o(\mathrm{Main})$ target.
Stronger absolute/per-$\chi$ variants are heuristically false at natural
scale (Parseval RMS $|T_p(\chi)|\approx\sqrt{\omega_p}$ vs needed gain
$\sqrt{\varphi_p}$; Phase 24 §2.2–2.3, Phase 34 §5) — do not substitute them.

### 2.7 Even a perfect $t_p=1$ count would not estimate the sum [BLOCKED]

Three layers above maximality are untouched by $L_\ell$ for base $4$:
admissibility $\mathrm{ord}_p(k)=h$ (same shape, fields
$\mathbb Q(\zeta_{2\ell},k^{1/\ell})$, §2.3 errors again), the discrete log
$a_p$ ($4^{a_p}\equiv k$), and the $q$-side
$T_p(\chi)=\sum_{q\mid4^p-k}\chi(q)$ — a second Chebotarev problem with
$e_q>X$ singleton fibres (Phase 29/32 [PROVED conditional], Phase 34 §3).
Chebotarev in $L_\ell$ at best * recounts* the filter, which §1 proves
elementarily and exactly. Counting $\#\{t_p=1\}$ is neither necessary nor
sufficient for $\sum_{\rm top}D_p=o(\mathrm{Main})$.

> **[BLOCKED — Chebotarev route at $\theta=1$].** Error budget $X^{3/2}(\log X)^2$
> (realistic vs $t_1$ main; $X^{5/2}(\log X)^2$ vs own $\ell$-sector;
> optimistic already $X^{3/2}$ vs own sector), summed $X^{5/2}$–$X^{7/2}$,
> no truncation window. UTCHyp1 $\equiv$ TopBlockHyp — assumed, not derived.

---

## 3. Large sieve over top primes [BLOCKED — confirmed, Phase 34 S1 §4 pattern]

Standard shape (fixed sequence $a_n$, $n\le N$, moduli $d\le Q$):
$$
\sum_{d\le Q}\sum_{\chi\bmod d}\Bigl|\sum_{n\le N}a_n\chi(n)\Bigr|^2
\ll (N+Q^2)\sum_n|a_n|^2. \tag{3.1}
$$
Attempted instantiation: $p\in\mathrm{Top}(X)$, $d_p=(p-1)/2$,
$T_p(\chi)=\sum_{q\in\mathcal B_p}\chi(q)$,
$\mathcal B_p=\{q\ \mathrm{prime}:q\mid4^p-k,\ q>p,\ q\nmid d_p\}$ —
i.e. estimate $\sum_{\rm top}\sum_{\chi\bmod d_p}|T_p(\chi)|^2$ (or a chosen
$\chi_p$ per $p$; the argument below covers both readings).

**Failure 1 — no fixed sequence (shape).** Matching (3.1) forces
$a_q=\mathbf 1\{q\in\mathcal B_p\}$ with $p$ the *same index* that selects
the modulus $d_p$, the character $\chi$, and the twist $a_p$ in
$\chi(a_p^{-1})T_p(\chi)$. There is no sequence $(a_n)$ independent of
$(d,\chi)$. Reindexing by $d$ on the top block ($p=2d+1$, bijection by §1.3)
only makes it explicit: $a_q^{(d)}=\mathbf 1\{q\mid4^{2d+1}-k\}$ still
depends on the modulus $d$ itself. Distinctness of the $d_p$ is not by
itself fatal to (3.1) in general (one sequence across many moduli is normal);
here distinctness is fatal *in combination*: each modulus carries exactly
one $p$, hence exactly one coefficient sequence, so the $\sum_{d\le Q}$
averaging in (3.1) runs over singleton groups with *different* sequences —
the inequality has nothing to act on. Fixing any $a_q$ independent of $p$
produces sums $\sum_q a_q\chi(q)$ that equal no $T_p(\chi)$.

**Failure 2 — length $4^X$.** $\mathrm{supp}\,T_p$ is $q\mid4^p-k$,
$q\le4^p-k<4^X$ ($p\le X$; top $p>X/2$ so length $\asymp4^p$ is genuinely
exponential in the cutoff). The $(N+Q^2)$ factor in (3.1) is $\asymp4^X$
($\log_{10}4^X=X\log_{10}4\approx6.02\times10^5$ at $X=10^6$ [COMPUTED]) against
target scales $\sum_{p,\chi}|T_p(\chi)|^2$ of heuristic order $X^2$ and
$\mathrm{Main}^2\asymp(\log X)^2$: vacuous by an exponential factor, before
any coefficient count. Truncating $q\le Q=X^{O(1)}$ does not fix the shape
(coefficients still $p$-dependent) and estimates the wrong (truncated) sum —
missing-$q$ bias scale exceeds the truncated top ratio by $77$–$328\times$
at the Phase 32 corner (Phase 34 §6).

**Failure 3 — $L^2$ at natural scale does not give the signed sum [PROVED identity].**
For fixed $p$, orthogonality (Parseval) gives
$\sum_{\chi\bmod d_p}|T_p(\chi)|^2=\varphi_p\cdot\mathrm{pairs}_p
\ge\varphi_p\omega_p$ *exactly*: the $L^2$ quantity is pinned at its natural
scale $\sum_{\rm top}\varphi_p\omega_p$, heuristically $\asymp X^2$
($\omega_p\approx\mu_p\asymp\log X$, $\varphi_p\asymp X$,
$\#\mathrm{top}\asymp X/\log X$; exact census $\sum_{\rm top}1/\varphi_p
=0.0839$ at $X=10^4$ [COMPUTED], heuristic scale $1/\log X$). Discarding
phases $\chi(a_p^{-1})$ and applying Cauchy–Schwarz,
$$
\Bigl|\sum_{\rm top}D_p\Bigr|^2\le
\Bigl(\sum_{\rm top}\varphi_p^{-1}\Bigr)
\Bigl(\sum_{p,\chi\ne1}|T_p(\chi)|^2\Bigr)\asymp\frac1{\log X}\cdot X^2,
\quad\text{i.e.}\quad
\frac{\text{CS bound}}{\mathrm{Main}}\asymp\frac{X}{(\log X)^{3/2}}\to\infty
$$
[HEURISTIC scales]: $358$ at $X=10^4$, $19{,}474$ at $10^6$,
$1.26\times10^6$ at $10^8$ (constants suppressed [COMPUTED from formula]).
Cancellation must occur in the phases $\chi(a_p^{-1})$ across $\chi$ and
across $p$ with signs intact; a second-moment bound cannot supply it, and
any $L^2$ bound $o(X^2)$ would contradict Parseval at heuristic pairs scale.

**Workarounds, each failing the same shape:** dyadic sub-blocking by
$d_p$-size (sequence still varies within every block, one $p$ per $d$);
grouping by induced conductor $m\mid d_p$ (inner sum still over the
$p$-dependent set $\mathcal B_p$, and restricting to fixed conductor loses
the hit class $a_p\bmod d_p$ — projection loss $\varphi(d_p)/\varphi(g)$,
Phase 29 §5.3); choosing one $\chi_p$ per $p$ (choice itself $p$-dependent,
further from (3.1)); fixed-modulus BV/BDH variance (modulus $\asymp X/2$
grows with the summation index and occurs once).

> **[BLOCKED].** Coefficients depend on $p$; moduli singleton; length $4^X$;
> CS/$L^2$ overshoot $\asymp X/(\log X)^{3/2}$. A large-sieve variant that
> applied here would have to encode UTCHyp1 (§2.6) itself. Confirms
> Phase 34 S1 §4 in the $t_p=1$ regime.

*Remark (absolute vs signed).* On top, $\mathrm{main}_p\ll1$ for large $X$
(Phase 32 S1 §2), so $\sum_{\rm top}|D_p|\le|\sum_{\rm top}D_p|
+2\mathrm{Main}_{\rm top}$: absolute and signed differ by
$2\mathrm{Main}_{\rm top}=\Theta(1)$ heuristically. This does not help:
the absolute version needs $\sum_{\rm top}\nu_p=o(\mathrm{Main})$ against
trivial bound $\sum_{\rm top}\omega_p\asymp X$ — again UTCHyp1-strength.

---

## 4. Consolidated verdict and Lean recommendation

1. **Filter (use this):**
   `(admLeFour k X).filter (fun p => 2 * ordFour p = p - 1 ∧ X < 4 * ordFour p)`
   — exact at every $X$ (Lemma B), division-free, $0$ mismatches in
   $2.67$M brute-force pairs (§1.6). Never `p > X / 2` annulus forms
   (fail at $X=2p-2,2p-1$; $470$ adm-$36$ pairs $\le10^4$).
2. **Hypothesis:** UTCHyp1 $\equiv$ TopBlockHyp [PROVED, §2.6]. Keep the
   signed character form with phases $\chi(a_p^{-1})$ intact; do not
   replace by absolute, $L^2$, per-$\chi$, or per-$\ell$ variants.
3. **Routes closed:** per-$\ell$ GRH Chebotarev at $\theta\to1$
   (error/main $\ge X^{3/2}(\log X)^2$ on every denominator; summed
   $X^{5/2}$–$X^{7/2}$; no truncation window §2.3–2.5) and large sieve over
   distinct top moduli (no fixed sequence, length $4^X$, CS overshoot
   $X/(\log X)^{3/2}$ §3) are **[BLOCKED]** in the $t_p=1$ regime, even
   granting GRH + optimistic shapes. TopBlockHyp remains heuristically
   true and open; this audit blocks the named routes, not the statement.

## 5. What is NOT proved here

Erdős 479 for any $k$; HT-AD / TopBlockHyp / UTCHyp1; $\mathrm{Main}\to\infty$
or $\mathrm{Main}=O(\log X)$ (the $o(\mathrm{Main})$ target's scale is the
Phase 27/31 $\mu$-model premise); the Artin-type density $c_4$ and any
$t_1$-sector count beyond fixed-$\ell$ Chebotarev-under-GRH (§2.2);
any proportion of top pairs with $e_q>X$. Chebotarev error shapes are
*granted* (GRH-effective form (2.1)); unconditionally they worsen.
No Lean file was edited and no `lake build` claim is made (mandate: no
Lean edits by S1); §1.7 only records the predicate recommendation and its
agreement with the read-only-inspected `Phase35TopT1.lean`.

## 6. Files / reproducibility

* Script: `research/phase35/computational/phase35_topregime_audit.py`
  (stdlib only; brute force part 1, budget/density/tradeoff part 2,
  large-sieve scales part 3; exit $\ne0$ iff a hard check fails).
* Data: `research/phase35/computational/phase35_topregime_audit.json`.
* Command: `python research/phase35/computational/phase35_topregime_audit.py`
  — exit $0$, `failures: []`, runtime $4.2$ s.
* Sources: Phase 32 S1 (`PHASE32_TOPBLOCK_AUDIT.md` §§1–3,5 — $t_p=1$
  forcing, $35$–$41\%$ count / $2.2$–$3.7\%$ $\mu$-mass census, singleton
  regime) and S2 (`PHASE32_TOPBLOCK.md` §§1,5,6 — sharp $p>X/2+1$ form,
  bias scales); Phase 34 S1 (`PHASE34_TOPBLOCK_AUDIT.md` §§1–5 — character
  form, $L_\ell$ degree/Frobenius, $\theta$ budget, large-sieve shape,
  UTCHyp $\equiv$ TopBlockHyp; §2.3 $\theta\to1$ realistic exponent
  corrected here to $X^{5/2}$); Phase 24 §1 (orthogonality identity
  $\chi(a_p^{-1})$); Phase 29 §§2,4,5 (q-side singleton/projection);
  Phase 31 S1 ($\omega(\Phi_d(4))$ tail bound, $\mu$-model);
  Lean (read-only): `Phase32TopBlock.lean` (nat-div filter),
  `Phase34TopChar.lean` (`ordFour_eq_half_of_gt`, cast identity),
  `Phase35TopT1.lean` (`filter_top_eq_t1Four`, UTCHyp1Four).
