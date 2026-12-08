# Phase 20 (S3) — Reciprocal Divergence Attack: the Small-Order Subsequence

## Verdict (up front)

**[NEEDS-CHEBOREV]** — with a qualification that matters: *finite-level*
Chebotarev alone would not finish this either. What is needed is a positive
lower-density theorem for the admissible set $P_k$ obtained from Chebotarev
for the Kummer extensions $\mathbb Q(\zeta_{\ell^e}, a^{1/\ell^e}, k^{1/\ell^e})$
for **all** primes $\ell$ and exponents $e$, plus a tail bound over large
$\ell$ (an Artin-type sieve). No such input exists in Mathlib today (there is
no Chebotarev theorem at all, §7), so inside Lean the divergence statement is
at present **open**. The small-order attack as posed is dead:

- fixed exact order $d_p=d$, $d_p\le D$, $d_p\mid D$: **finite** — proved (§3);
- $d_p\le p^\alpha$: computationally saturating/negligible (§6, Table 2);
  $d_p$ prime: sparse, and its index-2 subcase is safe-prime territory (§5);
- a fixed arithmetic progression inside $P_k$: computationally refuted for all
  tested moduli/classes, and the finite-level obstruction is structural (§4).

What *does* work, and is formalizable now, is the reduction chain

$$
\text{dyadic lower density of }P_k
\;\Longrightarrow\;
\sum_{p\in P_k}\frac1p=\infty
\;\Longrightarrow\;
\sum_{p\in P_k}\frac1{\varphi(d_p)}=\infty
\;\Longrightarrow\;
\mathrm{Main}\to\infty
$$

(the last arrow is Phase 18, already formalized). The middle arrow is the
elementary bound $\varphi(d_p)\le d_p\le (p-1)/2$ (§2). The first arrow is
the missing analytic input. Data to $X=10^6$ strongly support positive
density $\approx 0.19$–$0.40$ (§6), but no elementary or Mathlib-available
proof of it was found.

Finite data headline (recomputed independently in this phase; counts and
$S(10^6)$ match Phase 17/18 exactly for all ten tracks, §6.1):
$S(X)=\sum_{p\in P_k,\,p\le X}1/\varphi(d_p)$ has last-segment log-log slope
$\approx0.95$–$1.00$ for nine tracks ($1.98$ for $k=36$), while the
small-order pieces contribute almost nothing to that slope: prime order
$0.02$–$0.15$, order $\le p^{3/4}$ at most $0.11$, order $\le\sqrt p$ exactly
$0$. The divergence is driven by **bounded index** $(p-1)/d_p\le 10$
($94$–$98\%$ of $S(10^6)$) — i.e. by *large* order, the opposite end from the
proposed attack. Bounded index is Artin-type territory (§5.3).

---

## 1. Setup and notation

For base $4$ (even $k$) and base $2$ (odd $k$) write $a\in\{4,2\}$ and

- $d_p=\operatorname{ord}_p(a)$ (`ordFour` / `ordTwo` in Lean);
- $P_k=\{p\text{ odd prime},\ p\nmid k:\ \operatorname{ord}_p(k)=\operatorname{ord}_p(a)\}$
  (`admissibleFourPrimes` in
  `ProofGen/Erdos479/Phase9PrimePairConstruction.lean:40`,
  `admissibleTwoPrimes` in `ProofGen/Erdos479/Phase15OddSupply.lean:112`);
- $S_k(X)=\sum_{p\in P_k,\,p\le X}1/\varphi(d_p)$
  (`sumInvTotientFour` in `Phase15HDBridge.lean:519`,
  `sumInvTotientTwo` in `Phase16HDBridgeTwo.lean:643`);
- $R_k(X)=\sum_{p\in P_k,\,p\le X}1/p$.

Phase 18 formalized: eventual $\omega(p)\ge1$ plus $S_k(X)\to\infty$ implies
$\mathrm{Main}(X)\to\infty$ in both tracks
(`tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient`,
`Phase15HDBridge.lean:600`; base-2 twin at `Phase16HDBridgeTwo.lean:724`).
This note attacks only the remaining input $S_k(X)\to\infty$.

Two reformulations used below. In the cyclic group $\mathbb F_p^\times$,
$p\in P_k$ iff $\langle k\rangle=\langle a\rangle$ (both are the unique
subgroup of order $d_p$), iff $k\equiv a^{t}\pmod p$ for some $t$ with
$\gcd(t,d_p)=1$ (the discrete log is a unit mod $d_p$;
`discLogFour_coprime`, `Phase15HDBridge.lean:143`). Also $d_p\mid p-1$ always,
and for $a=4$, $d_p\mid(p-1)/2$ (`orderOf_four_dvd_half`,
`Phase12SupplyEquivalence.lean:42`, since $4^{(p-1)/2}=2^{p-1}=1$).

## 2. The elementary reduction (formalizable now)

Since $\varphi(d_p)\le d_p$ (`Nat.totient_le`) and $d_p$ is positive:

- base $4$: $\varphi(d_p)\le (p-1)/2$, hence
  $\dfrac1{\varphi(d_p)}\ge\dfrac{2}{p-1}>\dfrac2p$;
- base $2$: $\varphi(d_p)\le p-1$, hence $\dfrac1{\varphi(d_p)}\ge\dfrac1{p-1}$.

Consequently $\sum_{P_k}1/p=\infty$ (i.e. $R_k(X)\to\infty$) implies
$S_k(X)\to\infty$, in both tracks, with room to spare: numerically the lower
sums $\sum 2/(p-1)$ (base 4) have log-log slope $2\cdot(\text{density})$
($0.39$–$0.80$) and $\sum1/(p-1)$ (base 2) has slope equal to the density
($0.22$–$0.28$), versus $S$-slope $\approx1$. So this reduction loses only a
constant factor $\approx2$–$5$; it is not the bottleneck. The bottleneck is
divergence of $R_k$ itself, i.e. positive density of $P_k$ (§4–§5).

Formalizable lemma statements (proposed names; none of these are in the
codebase yet — this phase makes no Lean edits):

```lean
theorem two_div_sub_one_le_invTotientFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    2 / ((p : ℝ) - 1) ≤ invTotientFour k p
-- proof: Nat.totient_le, orderOf_four_dvd_half, Nat.le_of_dvd,
--        ordFour_pos_of_mem_admFour, inv_anti₀.  (~30 lines)

theorem one_div_sub_one_le_invTotientTwo {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleTwoPrimes k) :
    1 / ((p : ℝ) - 1) ≤ invTotientTwo k p
-- proof: ZMod.orderOf_dvd_card_sub_one : ordTwo p ∣ p - 1.  (~20 lines)

theorem sum_two_div_sub_one_le_sumInvTotientFour (k : ℤ) (X : ℕ) :
    (∑ p ∈ admLeFour k X, (2 : ℝ) / ((p : ℝ) - 1)) ≤ sumInvTotientFour k X

theorem tendsto_sumInvTotientFour_of_tendsto_sum_two_div_sub_one {k : ℤ}
    (h : Filter.Tendsto (fun X => ∑ p ∈ admLeFour k X, (2:ℝ)/((p:ℝ)-1))
          Filter.atTop Filter.atTop) :
    Filter.Tendsto (sumInvTotientFour k) Filter.atTop Filter.atTop
-- Filter.tendsto_atTop_mono + sum_two_div_sub_one_le_sumInvTotientFour.
-- base-2 twins analogous.
```

From a density hypothesis to $\sum_{P_k}1/p$ divergence, the cleanest
Lean target is a **dyadic** lower bound, avoiding any Dirichlet-density API:

```lean
theorem tendsto_sumInvTotientFour_of_dyadic_lower_bound {k : ℤ} {c : ℝ}
    (hc : 0 < c)
    (hdyad : ∃ J₀ : ℕ, ∀ j ≥ J₀,
      c * (2 ^ j / j : ℝ) ≤
        (((admLeFour k (2 ^ (j + 1))) \ (admLeFour k (2 ^ j))).card : ℝ)) :
    Filter.Tendsto (sumInvTotientFour k) Filter.atTop Filter.atTop
```

Proof sketch: on the block $(2^j,2^{j+1}]$ each term $2/(p-1)\ge 2/2^{j+1}$,
so the block contributes $\ge c/(2j)$-ish; summing blocks and using
non-summability of $1/j$ (`not_summable_one_div_natCast`,
Mathlib `Analysis/PSeries.lean:355`) gives divergence. The dyadic hypothesis
would follow from a natural-density lower bound
$\#\{p\in P_k:p\le X\}\ge cX/\log X$ for large $X$ together with the PNT upper
bound $\pi(X)\sim X/\log X$ (`Nat.isEquivalent_primeCounting`,
Mathlib `NumberTheory/LSeries/WeakPNT.lean:143`). This packaging is
formalizable now; it does not prove the density hypothesis.

## 3. Fixed and bounded exact order: finite (dead end, proved)

For fixed $d\ge1$, $\{p:\operatorname{ord}_p(a)=d\}\subseteq
\{p:p\mid a^d-1\}$ is finite. Quantitatively already in the codebase
(`prime_le_two_pow_orderOf_four_add_one`, `Phase9ReciprocalOrders.lean:449`):
$p\le 2^{d_p}+1$ for base $4$, so $d_p\ge\log_2(p-1)$ and $\{d_p\le D\}$ is
contained in primes $\le 2^D+1$. Hence, formalizably,

```lean
theorem finite_admissibleFourPrimes_ordFour_le {k : ℤ} {D : ℕ} :
    {p ∈ admissibleFourPrimes k | ordFour p ≤ D}.Finite
-- subset of Finset.range (2^D + 2) via prime_le_two_pow_orderOf_four_add_one.
```

Corollaries: the subsequences $d_p=d$ (any fixed $d$), $d_p\le D$,
$d_p\mid D$ (any fixed $D$) contribute a bounded amount to $S_k$ and can
never diverge. A crude count: $\#\{p:\operatorname{ord}_p(4)=d\}\le
\omega(4^d-1)\le 2d$ (each distinct prime factor is $\ge2$), so
$\#\{d_p\le D\}=O(D^2)$ and the contribution is
$\le\sum_{d\le D}2d/\varphi(d)<\infty$ for fixed $D$.

Data check (§6): at $X=10^6$ the counts with $d_p\mid720$ are $1$–$5$ per
track; with $d_p\le100$ they are $7$–$22$. Their apparent share of
$S_k(10^6)$ ($50$–$70\%$ for $d_p\le100$) is an artifact of a few tiny primes
with $1/\varphi(d_p)\in\{1,\tfrac12,\dots\}$ (e.g. $p=3$, $d_p=1$ contributes
$1$); the total over *all* such primes is bounded by the lemma above.

## 4. The $\sum 1/p$ route and why no fixed progression works

By §2 it suffices to prove $R_k(X)\to\infty$. Classically this follows from
positive Dirichlet density (Landau: if $\sum_{P_k}1/p$ converged then
$\sum_{P_k}p^{-s}$ stays bounded as $s\to1^+$ while
$\sum_{\text{all }p}p^{-s}\to\infty$) or, elementarily, from positive natural
lower density among primes via dyadic blocks (§2). So the real question is:

> Does $P_k$ have positive lower density (among primes), and can that be
> proved with available tools?

### 4.1 Fixed AP inside $P_k$: would suffice, but does not exist (evidence)

If for some fixed modulus $M$ and coprime residue $a$ every large prime
$p\equiv a\pmod M$ lay in $P_k$, then Mathlib's PNT in arithmetic
progressions (`Nat.isEquivalent_card_prime_modEq`, `WeakPNT.lean:166`) would
give $\gg 2^j/j$ such primes in dyadic blocks and §2 would finish. This is
the only route that the AP API can service — and it is false:

- Computationally (§6, Table 3): for every track, every
  $M\in\{3,5,8,12,16,20,24,30,60\}$ and every coprime residue class with
  $\ge20$ primes $\le10^6$, the admissible fraction is $<1$ — in fact the
  maximum over classes is $\approx0.45$ for $M=60$ in nine tracks
  ($0.90$ for $k=36$), and $\le0.83$ for $M=24$. E.g. the best class overall,
  $k=36$, $p\equiv59\pmod{60}$, still has $483$ non-admissible primes
  $\le10^6$ out of $4917$. So no tested class is even eventually contained
  in $P_k$ up to $10^6$.
- Structurally: a congruence $p\equiv a\pmod M$ is only the cyclotomic part
  of the Frobenius condition. It controls finitely many power-residue
  symbols (e.g. Legendre symbols when $M$ is a multiple of $4k$), hence only
  finitely many prime levels $\ell$ of the condition
  $\operatorname{ord}_p(k)=\operatorname{ord}_p(a)$. Admissibility is the
  conjunction over **all** $\ell$ (§5.1); at any new level $\ell$ a positive
  proportion of the class fails (Chebotarev in
  $\mathbb Q(\zeta_{M\ell},a^{1/\ell},k^{1/\ell})$ — a statement about
  mathematics, not a Lean theorem; see §7). The best-class fractions
  $\to1$ as more levels are fixed is exactly this phenomenon: fixing levels
  $\ell\le y$ leaves failure probability $\asymp\sum_{\ell>y}O(1/\ell^2)$
  from the unfixed levels. We do not claim a proved theorem "no AP works
  for any $M$" — proving that for all $M$ is itself Chebotarev-level — but
  there is no candidate AP, and the finite-level obstruction explains why
  none should be expected.

### 4.2 The Phase 9 quantitative variant also fails

Phase 9 (`admissibleFourPrimes_infinite`) produces, for each bound $B$, an
admissible prime $>B$ using a modulus $M(B)$ that grows with $B$
($q\equiv-1\pmod{M(B)}$, then a prime divisor $p$ of $4^q-k$ with
$p\not\equiv1\pmod q$). Infinitude alone never implies reciprocal
divergence (an infinite set can have convergent reciprocal sum). Fixing the
modulus to the $k$-dependent part $M_0\mid\prod_{r\mid1-4k}r^{v_r+1}(r-1)$
still works to produce, for every large prime $q\equiv-1\pmod{M_0}$, an
admissible prime divisor $p\mid4^q-k$ with $q\nmid p-1$ — but only
$O(\log X)$ such assignments exist with $p\le X$ (since $p\le4^q$), each
contributing $\ge2/(p-1)$ with $p$ possibly $\asymp4^q$. Bounding the
distinct $p$ produced, or their average size, is a smooth-values/sieve
problem for $4^q-k$; no counting lower bound $\gg X/\log X$ comes out of this
construction. Dead end for divergence (it remains the proof of infinitude).

## 5. What the density proof would actually require

### 5.1 Local (level-$\ell$) decomposition

Write $N=p-1$, $4=g^u$, $k=g^v$ for a generator $g$ of $\mathbb F_p^\times$.
Then $\operatorname{ord}_p(4)=N/\gcd(N,u)$ and
$\operatorname{ord}_p(k)=N/\gcd(N,v)$, so admissibility is
$\gcd(N,u)=\gcd(N,v)$, i.e. for every prime $\ell$:
$\min(v_\ell(N),v_\ell(u))=\min(v_\ell(N),v_\ell(v))$.
The level-$\ell$ condition depends only on Frobenius in
$\mathbb Q(\zeta_{\ell^e},4^{1/\ell^e},k^{1/\ell^e})$ for all $e$ (power
residue symbols of $4$ and $k$). If $\ell\nmid N$ the level-$\ell$ condition
is automatic. Heuristically, for random $p\equiv1\pmod\ell$ the symbols
$u,v\bmod\ell$ are near-uniform, so level-$\ell$ failure has density
$\asymp\frac1\ell\cdot\frac2\ell=\frac2{\ell^2}$; hence
$\prod_\ell(1-O(1/\ell^2))>0$ and $P_k$ should have positive density — the
usual Artin-style product heuristic, with entanglement corrections at
$\ell=2$ (and when $k$ is a power of $2$ times a unit, etc.). This is a
heuristic, not a theorem available here.

### 5.2 The rigorous route (not in Mathlib)

A proof of positive lower density would combine:

1. **Finite levels** $\ell\le y$, $e$ truncated: Chebotarev density theorem
   in the finite Kummer extensions
   $\mathbb Q(\zeta_{\ell^e},a^{1/\ell^e},k^{1/\ell^e})$, giving a positive
   density $\delta_y$ for the set where all levels $\le y$ match
   (the $e$-tail handled by AP counting, PNT-AP being in Mathlib);
2. **Tail** $\ell>y$: an upper bound $\le\varepsilon_y\to0$ for primes
   failing at some large level — sieve/Bombieri–Vinogradov-type input for
   Frobenius sets in Kummer extensions, or GRH (Hooley's conditional proof
   of Artin's conjecture is the model).

Then $\liminf \#P_k(X)/\pi(X)\ge\delta_y(1-\varepsilon_y)>0$ for large $y$,
and §2 finishes. Step 1 alone (finite Chebotarev) is insufficient, by the
obstruction in §4.1: every finite-level condition admits a positive-density
set of primes satisfying it but failing at a fresh level $\ell$.

### 5.3 The bounded-index subsequence is Artin-type, not elementary

Data (§6) show $S_k$ is carried by primes of bounded index
$j=(p-1)/d_p$ ($j\le10$: $94$–$98\%$ of $S_k(10^6)$; last-segment slopes
$0.79$–$1.63$ vs $\approx1$ total). But for fixed $j$ the condition
$\operatorname{ord}_p(a)=\operatorname{ord}_p(k)=(p-1)/j$ is a maximal-order
(Artin-type) condition: for base $4$, $j=2$ means $4$ and $k$ both generate
the quadratic-residue subgroup. Positive density/infinitude for such
fixed-pair maximal-order conditions is the content of Artin's primitive
root conjecture (open in general; proved under GRH by Hooley, and
unconditionally only in averaged/joint forms). So replacing "$P_k$" by its
bounded-index part does not make the problem elementary; it only changes
which Artin-type input is needed. (Unconditional results of Erdős–Murata
type give many primes with $\operatorname{ord}_p(a)$ *large* for a single
$a$; simultaneous equality for the pair $(a,k)$ is the extra difficulty.)

### 5.4 Prime order: safe primes

If $d_p=\ell$ is prime and the index is $2$ (base $4$), then
$p=2\ell+1$ is a safe prime, $\operatorname{ord}_p(4)=\ell$ automatically
($4$ is a square mod $p$, $4\not\equiv1$), and admissibility is
$(k/p)=1$ (Euler's criterion, $p>|k-1|$). Hence divergence over this
sub-subsequence would in particular prove infinitely many safe primes with a
Legendre condition — infinitude of safe primes is a classical **open
problem**, and Hardy–Littlewood heuristics predict
$\sum_{\text{safe }p}1/p<\infty$ anyway (count $\sim C x/(\log x)^2$).
Computationally the whole prime-order piece has last-segment slope
$0.02$–$0.15$ (§6). Dead end.

### 5.5 One admissible prime per exact order $d$: the cyclotomic gcd test

Admissible primes of exact order $d$ with $p\nmid d$ are exactly the common
prime divisors of $\Phi_d(a)$ and $\Phi_d(k)$ (both $a,k$ primitive $d$-th
roots in $\mathbb F_p$; cf. Mathlib `isRoot_cyclotomic_iff`,
`RingTheory/Polynomial/Cyclotomic/Roots.lean:98`, needing $d\ne0$ in
`ZMod p`). So "one per $d$" would require
$\gcd(\Phi_d(a),\Phi_d(k))$ to have a prime factor $\nmid dak$ for a
reciprocal-divergent set of $d$'s. Computed for $d\le60$ (§6, Table 4):
$\gcd>1$ for only $8$–$16$ of $60$ values per track, and a verified good
prime exists for only $5$–$15$ values of $d$ (mostly the safe-prime pattern
$p=2d+1$, e.g. $d=41$, $p=83$; $d=43$, $p=431$). For most $d$ there is *no*
admissible prime of order $d$ at all. There is no theorem guaranteeing good
primes for many $d$, and generating them is equivalent to the original
problem grouped by $d$.

## 6. Computational evidence

Script and data (this phase, standard library only, runtime $4.9$ s):

- `research/phase20/computational/phase20_reciprocal_attack.py`
- `research/phase20/computational/phase20_reciprocal_attack.json`

Method: sieve to $10^6$; $\operatorname{ord}_p(a)$ by reducing $p-1$ over
its factorization (`pow(a,·,p)`); admissible iff
$\operatorname{ord}_p(k)=\operatorname{ord}_p(a)$, $p\nmid k$. Cyclotomic
values by the Möbius product over $\mathbb Q$ (exact); $\gcd$ factored by
trial division (all $\gcd$'s for $d\le60$ are $\le31621$, fully factored).

### 6.1 Cross-validation against Phase 17/18

For all ten tracks the recomputed admissible counts at $X=10^6$ match
Phases 17/18 **exactly**, and $S(10^6)$ matches to $<5\times10^{-7}$
(the reports quote $6$ decimal places). Checkpoints
$10^3,10^4,5\cdot10^4,10^5,2\cdot10^5,5\cdot10^5,10^6$ are stored in the JSON.

### 6.2 Density, $R_k$, $S_k$ at $X=10^6$ (Table 1)

$\pi(10^6)=78498$; $\sum_{p\le10^6}1/p=2.887328$. Slopes are against
$\log\log X$ over the seven checkpoints.

| $a$ | $k$ | $\#P_k$ | density | $R_k(10^6)$ | lower sum | $S_k(10^6)$ | $R$-slope | $S$-slope |
|---|---|---|---|---|---|---|---|---|
| 4 | 18 | 15296 | 0.195 | 0.435 | 0.923 | 1.662 | 0.194 | 0.919 |
| 4 | 36 | 31267 | 0.398 | 0.795 | 1.635 | 3.258 | 0.398 | 1.895 |
| 4 | 10 | 17139 | 0.218 | 0.688 | 1.725 | 2.658 | 0.219 | 1.012 |
| 4 | −30 | 16887 | 0.215 | 0.475 | 0.983 | 2.090 | 0.208 | 0.935 |
| 4 | −6 | 17452 | 0.222 | 0.590 | 1.300 | 2.364 | 0.223 | 0.940 |
| 2 | −3 | 22164 | 0.282 | 0.857 | 0.943 | 2.531 | 0.283 | 0.952 |
| 2 | 5 | 21420 | 0.273 | 0.707 | 0.876 | 2.244 | 0.273 | 0.973 |
| 2 | 9 | 17603 | 0.224 | 0.531 | 0.561 | 1.937 | 0.222 | 0.953 |
| 2 | 27 | 19448 | 0.248 | 0.634 | 0.690 | 1.984 | 0.237 | 0.883 |
| 2 | −7 | 21247 | 0.271 | 1.015 | 1.241 | 3.065 | 0.267 | 1.000 |

Densities are stable from $X=10^4$ to $10^6$ (movement $\lesssim0.01$–$0.03$),
and $R_k(X)/\log\log X$ is likewise stable; last-segment ($5\cdot10^5\to10^6$)
$S$-slopes are $0.95$–$1.00$ for nine tracks and $1.98$ for $k=36$
($k=36$ is the dense outlier in every table). This is finite evidence for
positive density, not a proof; fits span only $\log\log X\in[1.93,2.63]$.

### 6.3 Subsequence contributions (Tables 2–3)

Last-segment slopes of $S$-contributions (per unit $\log\log X$,
$5\cdot10^5\to10^6$), summarised over the ten tracks:

| subsequence | last-segment $S$-slope | verdict from data |
|---|---|---|
| all of $P_k$ | 0.95–1.00 (1.98 for $k=36$) | — |
| $d_p$ prime | 0.02–0.15 | negligible growth |
| $d_p$ prime power | 0.02–0.15 | negligible growth |
| $d_p\le p^{3/4}$ | 0.02–0.11 | saturating (dominated by tiny $p$) |
| $d_p\le p^{1/2}$ | 0 (count $0$–$2$, only $p\le5$) | empty |
| index $(p-1)/d_p\le10$ | 0.79–1.63 | carries $S$ |

At $X=10^6$: index $\le2$ already accounts for $50$–$90\%$ of $S_k$,
index $\le10$ for $94$–$98\%$; $d_p\le p^{0.9}$ for $55$–$85\%$ (but with
vanishing increments). Conditioning explains the skew: given index $j$,
$k$ lies in the subgroup $\langle a\rangle$ with probability $\sim1/j$, so
admissibility strongly favors small index, i.e. $d_p$ proportional to $p$.
**The small-order direction is the wrong end of the distribution.**

Best fixed-AP classes (fraction of primes in the class that are admissible,
$p\le10^6$; all $\ge20$-prime coprime classes tested, none equal to $1$):

| track | best $M=24$ class | best $M=60$ class |
|---|---|---|
| $a{=}4,k{=}18$ | $23$: 8098/9845 = 0.823 | 0.453 |
| $a{=}4,k{=}36$ | $23$: 8128/9845 = 0.826 | $59$: 4434/4917 = 0.902 |
| $a{=}4,k{=}10$ | $11$: 0.452 | 0.454 |
| $a{=}4,k{=}-30$ | $23$: 0.449 | 0.451 |
| $a{=}4,k{=}-6$ | $11$: 8097/9809 = 0.825 | 0.451 |
| $a{=}2,k{=}-3$ | $5$: 8142/9791 = 0.832 | 0.454 |
| $a{=}2,k{=}5$ | $5$: 0.452 | 0.454 |
| $a{=}2,k{=}9$ | $23$: 8197/9845 = 0.833 | 0.455 |
| $a{=}2,k{=}27$ | $23$: 8197/9845 = 0.833 | 0.455 |
| $a{=}2,k{=}-7$ | $5$: 0.434 | 0.456 |

The $0.83$ classes are exactly those where $p\bmod24$ forces the relevant
Legendre symbols $(k/p)=1$ etc.; even there $\approx17\%$ of primes fail at
higher levels. Full class tables are in the JSON (`ap_moduli`).

### 6.4 Cyclotomic gcds, $d\le60$ (Table 4)

| track | $\#\{d:\gcd>1\}$ | good $d$ (verified adm. prime of order $d$) |
|---|---|---|
| $4,18$ | 8 | 3, 11, 23, 34, 35, 43, 51 |
| $4,36$ | 16 | 5, 6, 9, 11, 23, 29, 30, 33, 35, 39, 41, 43, 48, 51, 53 |
| $4,10$ | 10 | 1, 6, 32, 33, 35, 41, 53 |
| $4,-30$ | 10 | 4, 5, 11, 14, 23, 29, 39, 46, 47 |
| $4,-6$ | 10 | 2, 5, 29, 39, 41, 51, 53 |
| $2,-3$ | 10 | 3, 4, 10, 28, 39, 48, 52, 58 |
| $2,5$ | 8 | 2, 20, 36, 39, 52 |
| $2,9$ | 8 | 3, 8, 11, 23, 35, 39, 43 |
| $2,27$ | 10 | 4, 11, 14, 23, 25, 28, 35, 43, 52 |
| $2,-7$ | 13 | 2, 4, 11, 12, 35, 39, 52, 58, 60 |

Typical $\gcd$ is $1$ or a single prime $\equiv1\pmod d$ with small quotient
$(p-1)/d$ (often $2$: $p=2d+1$). E.g. $a=4,k=10$:
$\gcd_d>1$ only for $d\in\{1,3,6,9,27,32,33,35,41,53\}$ with values
$3,3,13,3,3,641,67,71,83,107$.

## 7. Mathlib reality check

Searched `.lake/packages/mathlib/Mathlib` (mathlib rev `fc4f59e577fe`,
Lean `v4.36.0`) for `Chebotarev`, `HasDirichletDensity`, `Mertens`,
`Landau`, density-of-primes statements. Findings:

| needed input | status in Mathlib |
|---|---|
| Chebotarev density theorem | **absent** — zero hits in `Mathlib/**/*.lean`; only a wishlist entry (`docs/1000.yaml`, Q1425529, no `decl`) |
| Dirichlet density for rational primes | **absent as a theorem**. `NumberTheory/NumberField/DirichletDensity.lean` *defines* `HasDirichletDensity`/`dirichletDensity` for sets of prime ideals of a number field and proves only: empty set has density $0$, finite-set zeta bound, $0\le\delta\le1$. No density computation for any nonempty set, no bridge to $\sum_{p\in P_k}1/p$ |
| Landau lemma ($\delta>0\Rightarrow\sum1/p$ diverges) | no named lemma found; dyadic bypass in §2 avoids it |
| Natural density among primes | no API (only unrelated Schnirelmann density); must be stated via $\liminf$ of counts |
| Finite Kummer–Dedekind splitting criterion | present (`NumberTheory/KummerDedekind.lean`, `NumberField/Ideal/KummerDedekind.lean`) — but no counting/density of Frobenius conditions |
| Dirichlet theorem on AP + PNT in AP | **present and strong**: `Nat.isEquivalent_card_prime_modEq` and `Chebyshev.tendsto_sum_log_prime_modEq_div_atTop` (`NumberTheory/LSeries/WeakPNT.lean:108,166`); `ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div` (`PrimesInAP.lean:379`) |
| $\sum_{\text{all }p}1/p=\infty$ | present: `not_summable_one_div_on_primes` (`NumberTheory/SumPrimeReciprocals.lean:102`) — useless for a proper subset alone |
| Mertens $\sum_{p\le x}1/p\sim\log\log x$ | no named theorem (grep finds only a comment); derivable from PNT, and only lower bounds are needed (dyadic) |
| Bang–Zsigmondy (project-local) | `exists_prime_orderOf_two_eq` (`ProofGen/Erdos479/NegTwoPow.lean:76`) for $2$ homogeneous only; yields $\operatorname{ord}_p(2)=N$ but says nothing about $\operatorname{ord}_p(k)$ |
| Cyclotomic prime-divisor orders | present (`isRoot_cyclotomic_iff`, `PrimesCongruentOne.lean` technique) — useful for §5.5 formulation, not existence |

In particular, the two Mathlib assets that *look* relevant — PNT-AP and the
number-field Dirichlet-density definitions — do not apply: PNT-AP needs an
AP contained in $P_k$ (§4.1, refuted), and the Dirichlet-density file
computes no densities and has no Chebotarev input behind it.

## 8. Best rigorous route available, and honest status

**Available now (formalizable, no new analytic input):**

1. The reduction lemmas of §2 ($\varphi(d_p)$ bound $\Rightarrow$ density
   $\Rightarrow$ divergence), including the dyadic packaging. This refines
   Phase 18's hypothesis: $S_k\to\infty$ would follow from the named dyadic
   lower-bound hypothesis on $P_k$.
2. The finiteness certificates of §3 (fixed-order subsequences contribute
   boundedly) — useful negative results preventing wasted effort.

**Not available (the actual mathematical content):** positive lower density
of $P_k$. The credible proof is Chebotarev in Kummer extensions at all
levels $\ell^e$ plus a large-$\ell$ tail bound (§5.2) — a research-level
analytic number theory input, comparable in difficulty to unconditional
Artin-type density results, and absent from Mathlib at every step
(Chebotarev, densities, Landau). The bounded-index strengthening (§5.3) is
Artin-hard; the prime-order strengthening (§5.4) contains safe primes.

**Verdict: [NEEDS-CHEBOREV]** (finite Chebotarev + tail; operationally open
in Lean today). Not [PROVABLE-NOW]: every elementary sub-route examined —
fixed order, fixed divisor, $d_p\le p^\alpha$, prime order, fixed AP,
quantitative Phase 9 — is either proved finite, computationally saturating,
or reduces to an open problem (safe primes / Artin). Not [OPEN] as a
mathematical statement about $\sum_{P_k}1/\varphi(d_p)=\infty$ in the sense
of expected truth: all evidence (density stability, log-log slopes $\approx1$
with $R^2>0.99$, level-product heuristic $\prod_\ell(1-O(1/\ell^2))>0$)
points to divergence; what is open is a proof within current Lean/Mathlib
reach.

### What is not proved here

- Divergence of $\sum_{P_k}1/p$ or $\sum_{P_k}1/\varphi(d_p)$ for any $k$
  (finite evidence only).
- Positive density of $P_k$, of its bounded-index part, or of any explicit
  infinite subfamily with $\sum1/\varphi(d_p)=\infty$.
- A theorem that no fixed AP is contained in $P_k$ for all moduli
  (refuted computationally for the tested moduli; structural argument in
  §4.1 is heuristic/Chebotarev-level).
- Any Lean statement: this phase produced analysis, formalizable lemma
  *statements* (§2–§3), and computation only. No Lean files were edited.

### Files

- This report: `research/phase20/PHASE20_RECIPROCAL_ATTACK.md`
- Script: `research/phase20/computational/phase20_reciprocal_attack.py`
  (stdlib only; deterministic; $4.9$ s wall)
- Data: `research/phase20/computational/phase20_reciprocal_attack.json`
  (per-track checkpoints, fits, subsequence contributions, AP class tables,
  cyclotomic gcd rows)
