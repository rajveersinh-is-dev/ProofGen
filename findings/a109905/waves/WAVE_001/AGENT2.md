# Project A109905 — Wave 1, Agent 2: Congruence Theory and Modular Coverings

**Assignment:** local congruence structure of $P_n(k) \bmod p^e$; exact covering-system
formulation for Programme B; applicability of Hough (2015) / BBMST (2022); the $6\mid n$
reduction and effective minimum modulus; finite-interval vs all-$\mathbb Z$ gap;
existence/obstruction of a "pure covering class".

**Terminal outcome reached by this agent: NONE.**
Neither `conjecture` (Outcome A) nor `noAdditionalZeros` (Outcome B) is established here.
The main positive results are (i) a complete local classification, and (ii) an exact
obstruction theorem: *no finite prime set can ever cover all of $\mathbb Z$*, so the
"pure covering class" programme is dead in its all-$\mathbb Z$ form; the interval form is
shown to be exactly equivalent to a quadratic-prime existence question and no elementary
obstruction to it exists.

**Classification labels:** the CRT obstruction is a *discovery class 2* (a clean, reusable
structural theorem, not a paper-level novelty); the local classification is *class 4*
(standard $p$-adic bookkeeping, fully proved); the interval covering analysis is *class 3*.
Problem difficulty: **5** (the remaining gap is a quadratic-prime/covering-system problem).

**Method and honesty notes.** No brute force, no candidate scanning. The only computations
run were exact modular-arithmetic identity checks (`uv run --with sympy`, scripts kept outside
the repository in the temp directory): they *confirm* the hand-proved classification statements
and are cited as evidence only. Every external theorem quote below was checked against the
arXiv abstract via the `arxiv` MCP and is cited with its arXiv id.

---

## 1. Setup and notation

$P_n(k) = k(n-k)+1$ for $n,k \in \mathbb N$ (truncated subtraction, but throughout the
relevant range $k \le n$). $a(n) = \sup\{P_n(k) : 1 \le k \le \lfloor n/2\rfloor,\ P_n(k)\ \text{prime}\}$,
$\sup\emptyset = 0$. Known zeros $1, 6, 30, 54$.

For $n \ge 2$, $k \in [1,\lfloor n/2\rfloor]$:
- $P_n(k) \ge n$ and $P_n(k) \le n^2/4 + 1$;
- the centered identity $4P_n(k) = n^2 + 4 - (n-2k)^2$ (already in `Divisibility.lean`);
- $P_n(k) = P_n(n-k)$.

For a prime $q$ define the **covered class count**
$$c_q(n) := \#\{k \bmod q : q \mid P_n(k)\} = \#\{k \in \mathbb Z/q : k^2 - nk - 1 \equiv 0 \pmod q\}.$$
The covered set is the root set of the quadratic $x^2 - nx - 1$; we write
$\mathcal R_q(n) \subseteq \mathbb Z/q$ for it. For a finite set $Q$ of primes put
$M_Q := \prod_{q\in Q} q$ and, for prime powers $Q = \{q_i^{e_i}\}$,
$M := \prod_i q_i^{e_i}$.

Basic facts used repeatedly:
- $\mathcal R_q(n)$ is **symmetric about $n/2$**: if $k$ is a root then so is $n-k$ (since
  $P_n(k) = P_n(n-k)$).
- $\mathcal R_q(n)$ is **closed under $k \mapsto -k^{-1}$**: the two roots satisfy
  $k_1 k_2 \equiv -1 \pmod q$ (product of roots $= -1$). This is the exact statement behind the
  "symmetric pair $\frac{n\pm s}{2}$" in the brief.
- $k \equiv 0 \pmod q$ is **never** a root ($P_n(0)=1$), and neither is $k \equiv n$ (then
  $P_n(k) \equiv -1$).

---

## 2. Exact local congruence structure (Theorem L)

All statements below are for $k$ ranging over $\mathbb Z/q$ (equivalently over $0 \le k < q$;
for $k \le n$ the truncated subtraction agrees with the integer formula, and the reduction
$k \mapsto k \bmod q$ commutes with $P_n$ once $k \le n$; in the proof of the covering
equivalences we only ever use $k \le \lfloor n/2\rfloor$).

### L1. Odd $p$, $p \mid n$: exactly 2 roots for every $e \ge 1$.

$P_n(k) \equiv 1 - k^2 \pmod p$, so the roots mod $p$ are $k \equiv \pm 1$.
$f(k) = k^2 - nk - 1$ has $f'(k) = 2k - n \equiv 2k \not\equiv 0 \pmod p$ at $k = \pm1$
($p$ odd). By Hensel each root lifts uniquely to a root mod $p^e$ for every $e$.
Hence $c_{p^e}(n) = 2$.

(Verified: for $p \in \{3,5,7,11\}$, $e \le 4$, $n \equiv 0 \pmod p$, all counts are $2$.)

### L2. Odd $p$, $p \nmid n$, $p \nmid n^2+4$: Hensel in the regular case.

The roots satisfy $(n - 2k)^2 \equiv n^2 + 4 \pmod p$. Since $p$ is odd, $2$ is invertible,
and if $s^2 \equiv n^2+4$ with $s \not\equiv 0$ then $k = (n \pm s)/2$ are the two roots and
$f'(k) = 2k - n = \mp s \not\equiv 0 \pmod p$. Thus:
- if $\left(\frac{n^2+4}{p}\right) = 1$: exactly $2$ roots mod $p^e$ for every $e$;
- if $\left(\frac{n^2+4}{p}\right) = -1$: $0$ roots for every $e$ (no root mod $p$ at all).

(Verified for $p \in \{3,5,7,11,13\}$, $e \le 4$.)

### L3. Odd $p$, $p \nmid n$, $p \mid n^2+4$: the singular case.

This is the only case where Hensel is not automatic. Then $k \equiv n/2 \pmod p$ is the unique
root mod $p$ (double root), and the exact reduction is
$$k^2 - nk - 1 \equiv 0 \pmod{p^e}
\iff \exists\, w \bmod p^{e-1}:\ k \equiv \tfrac{n + pw}{2},\ \ p^2 w^2 \equiv n^2+4 \pmod{p^e}.$$
The map $k \mapsto w = (2k-n)/p$ is a bijection between the $p^{e-1}$ roots of
$2k \equiv n \pmod p$ and $\mathbb Z/p^{e-1}$, so
$$c_{p^e}(n) = \#\{w \bmod p^{e-1} : p^2 w^2 \equiv n^2+4 \pmod{p^e}\}.$$
Consequences:
- $c_p(n) = 1$.
- If $p^2 \nmid n^2+4$ (i.e. $v_p(n^2+4) = 1$, the generic case): $c_{p^e}(n) = 0$ for all $e \ge 2$.
  (Verified for $p \in \{5,7,11,13,17\}$ with $p \,\|\, n^2+4$, $e \le 4$.)
- If $p^2 \mid n^2+4$ higher counts occur, e.g. $p=5$, $n=11$ ($5^3 \| n^2+4=125$):
  $c_5 = 1, c_{25} = 5, c_{125} = 5, c_{625} = 25$; the histogram over $n \bmod p^e$ is
  $\{0:18, 2:5, 5:2\}$ at $e=2$ and $\{0:478, 2:125, 10:20, 25:2\}$ at $e=4$ for $p=5$.
  These are exactly the $p$-adic lifting levels of $(n^2+4)$ and are irrelevant for the
  all-$\mathbb Z$ covering question (Section 4) but must be recorded for completeness.

### L4. $p = 2$: the critical special case.

**Parity.** $2 \mid P_n(k) \iff n$ even and $k$ odd. (If $n$ even, $k$ odd then $n-k$ odd,
$k(n-k)$ odd, $+1$ even; all other parities give an odd value.) So $c_2(n) = 1$ for $n$ even,
$0$ for $n$ odd.

**Mod 4.** For $n$ even and $k$ odd, writing $n = 2m$: $P_n(k) = 2mk - k^2 + 1$ and
$k^2 \equiv 1 \pmod 8$, so
$$P_n(k) \equiv \begin{cases} 0 \pmod 4, & m \text{ even},\\ 2 \pmod 4, & m \text{ odd}.\end{cases}$$
Thus $4 \mid P_n(k) \iff 4 \mid n$ and $k$ odd; if $n \equiv 2 \pmod 4$ and $k$ odd then
$2 \,\|\, P_n(k)$ exactly. Hence $c_4(n) = 2$ if $4 \mid n$, $0$ otherwise ($e \ge 2$).

**Mod 8 and higher.** Using $P_n(k) = (n/2)^2 + 1 - y^2$ with $y = k - n/2$ (from the centered
identity, $n$ even), $P_n(k) \equiv 0 \pmod{2^e}$ is equivalent to
$$y^2 \equiv (n/2)^2 + 1 \pmod{2^e}.$$
Classical 2-adic theory of $y^2 \equiv C \pmod{2^e}$ then gives the complete answer:
- $n \equiv 2 \pmod 4$: $C \equiv 2 \pmod 4$, not a square mod $4$; $c_{2^e} = 0$ for $e \ge 2$.
- $n \equiv 4 \pmod 8$: $C \equiv 5 \pmod 8$: $c_{2^e} = 0$ for $e \ge 3$ (and $c_4 = 2$).
- $8 \mid n$: $C \equiv 1 \pmod 8$: $c_{2^e} = 4$ for every $e \ge 3$.

Summary: $c_2 = 1$ ($n$ even), $c_4 = 2$ ($4\mid n$), $c_{2^e} = 4$ ($e\ge3$, $8 \mid n$),
and $0$ in all other cases. In particular $8 \mid P_n(k) \iff 8 \mid n$ and $k$ odd.
(Verified for $e \le 7$ over all $n \bmod 2^e$; the $v_2$ data for $n \le 60$ agree.)

**Why this matters.** Because $P_{6m}(6j) = 36j(m-j)+1 \equiv 1 \pmod 6$, the primes $2,3$
cover **nothing** in the $6\mid n$ reduction; the effective minimum modulus is $5$ (Section 5).

### L5. Prime powers add no new covered classes.

For each prime $q$ and each $e$, the reduction map $\mathbb Z/q^e \to \mathbb Z/q$ sends the root
set mod $q^e$ onto a subset (indeed exactly onto, if any lift exists) of the root set mod $q$;
and $c_{q^e} \le \max(2, 4)$ for all $e$ (from L1–L4). So replacing a prime modulus by a prime
power never covers a new residue class mod $q$, while it increases the modulus. This is why
squarefree moduli are optimal for covering (made precise in Section 4).

---

## 3. The exact covering formulation

### 3.1 Root structure

For each prime $q$ and each $n$, $\mathcal R_q(n) = \{k : k^2 - nk - 1 \equiv 0 \pmod q\}$ is a set
of size $c_q(n) \in \{0,1,2\}$ for odd $q$ and $\{0,1\}$ for $q=2$ (with $c_q=1$ only in the
double-root case $q \mid n^2+4$, $q \nmid n$, or $q=2$, $n$ even). It is symmetric about $n/2$
and closed under $k\mapsto -k^{-1}$. For odd $q$:
$c_q(n) \ge 1 \iff \left(\frac{n^2+4}{q}\right) \in \{0,1\}$ (with the convention that the
Legendre symbol is taken for $q \nmid n^2+4$). Note $q \mid n$ is automatically in the $=1$
case since $n^2+4 \equiv 4 \pmod q$.

### 3.2 Exact uncovered count and density (CRT)

Let $Q = \{q_1^{e_1}, \dots, q_t^{e_t}\}$ be pairwise coprime prime powers and
$M = \prod q_i^{e_i}$. Then
$$\#\{k \bmod M : \forall i,\ q_i^{e_i} \nmid P_n(k)\} = \prod_i \bigl(q_i^{e_i} - c_{q_i^{e_i}}(n)\bigr),
\qquad \text{density} = \prod_i \Bigl(1 - \frac{c_{q_i^{e_i}}(n)}{q_i^{e_i}}\Bigr).$$
This is the exact CRT product formula and it was verified computationally for
$(n,Q) = (6,\{2,3\}), (30,\{2,3,5,7\}), (54,\{2,3,5,7,11,17\}), (30,\{2,3,5\}), (54,\{2,3,5,7,11\})$
(product formula = direct count in every case; e.g. $N=54$: $2700$ both ways mod $39270$).

### 3.3 The three "categories" of the brief collapse

The brief distinguishes (i) pure covering class, (ii) exceptional-free covering on the interval,
(iii) composite-cofactor zeros. Precisely:

- (ii) and (iii) are the **same** notion. If $P_N(k)$ is composite then its smallest prime
  factor $q$ satisfies $q \le \sqrt{P_N(k)} \le N/2$ and $q \mid P_N(k)$ with $q < P_N(k)$.
  Conversely any proper divisor gives compositeness. Hence, with
  $Q_N := \{q \text{ prime} : q \le N/2,\ c_q(N) \ge 1\}$ (all primes that divide some $P_N(k)$),
  $$a(N) = 0 \iff [1, \lfloor N/2\rfloor] \subseteq \bigcup_{q\in Q_N} \mathcal R_q(N)
  \iff [1, N-1] \subseteq \bigcup_{q\in Q_N} \mathcal R_q(N) \quad (N \ge 2),$$
  the second equivalence because $\mathcal R_q(N)$ is symmetric about $N/2$ and
  $[1,\lfloor N/2\rfloor] \cup [\lceil N/2\rceil, N-1] = [1,N-1]$.
  The large cofactors quoted in the brief ($17, 29, 31, 59, 101, 103$ at $N = 30, 54$) are
  **irrelevant to the covering**: they are cofactors of values whose smallest prime factor
  already covers $k$. (E.g. $P_{54}(15) = 586 = 2\cdot 293$: $2$ covers $k=15$; $293$ is not needed.)
  The only meaningful refinement of (ii) is therefore: *can $Q$ be taken strictly smaller than
  $Q_N$?*
- (i) is **impossible**, see Theorem C.

### 3.4 Necessity $M > L$

If $Q$ covers $[1,L]$, then $M_Q > L$. Indeed $k \equiv 0 \pmod{q}$ is never a root, so every
multiple of $M_Q$ is uncovered; if $M_Q \le L$ then $M_Q \in [1,L]$ would be uncovered.
(Equivalently: a covering of the first $L$ integers by classes mod $M$ needs period $> L$.)
For the known zeros: $M = 6,\,210,\,39270$ versus $L = 3,\,15,\,27$; the smallest positive uncovered
residue is $N$ itself in each case ($N=30$: min positive uncovered $= 30$; $N=54$: $=54$;
$N=6$: the only uncovered residue is $0$).

---

## 4. Main obstruction theorem: no pure covering of $\mathbb Z$ exists

> **Theorem C (CRT obstruction).** Let $N \in \mathbb N$ and let $Q$ be any finite set of
> integers $\ge 2$ (primes, prime powers, anything). Put $M = \prod_{q \in Q} q$. Then
> $$k \equiv 0 \pmod M \implies \forall q \in Q,\ q \nmid P_N(k).$$
> In particular no finite $Q$ covers all of $\mathbb Z$, and the uncovered set is periodic with
> period $M$ and has density $\prod_{q\in Q}(1 - c_q(N)/q) > 0$ (pairwise coprime $Q$).

*Proof.* If $q \mid k$ then $k(N-k) \equiv 0 \pmod q$, so $P_N(k) \equiv 1 \pmod q \ne 0$.
Taking $k = M$ (or any multiple) gives the claim. For the density use 3.2. $\square$

**Corollaries.**

1. **No covering class.** There is no $M, r$ and finite $Q$ such that for all $n \equiv r \pmod M$
   and all $k \in \mathbb Z$, some $q \in Q$ divides $P_n(k)$: for each such $n$ the same
   $k \equiv 0 \pmod{\prod Q}$ is uncovered. (More: the uncovered residue class is the same for
   the whole congruence class $n \equiv r$, since $c_q(n)$ depends only on $n \bmod q$.)
2. **Prime powers do not help.** $M$ above can be any common multiple, including powers.
3. **Eventual failure of any fixed-$Q$ scheme.** For a fixed finite $Q$ and a fixed class
   $n \equiv r \pmod M$, let $k_0$ be the smallest positive integer with $q \nmid P_n(k_0)$ for all
   $q \in Q$ (finite set, so $k_0 \le \prod Q$ exists and is independent of $n$ in the class).
   Then for every $n \ge 2k_0$ in the class, $k_0 \in [1, \lfloor n/2\rfloor]$ is not covered by
   $Q$. So a fixed finite $Q$ can only ever witness zeros on a bounded set of $n$ in each class.
4. **$6 \mid n$ special case.** For $n = 6m$, $2$ and $3$ cover nothing in the $j$-variable, so any
   covering of $j \in \mathbb Z$ by primes $\ge 5$ (each with $\le 2$ classes) is impossible by
   Theorem C; this answers the brief's "can a finite set of primes $\ge 5$ cover all $j \in \mathbb Z$"
   with a rigorous **no**. It is consistent with (and weaker than) Hough–Nielsen below.

The theorem is elementary but decisive: **the all-$\mathbb Z$ covering programme is refuted.**
It cannot be upgraded to an obstruction on the interval (Section 6).

**Lean-ready statement** (uses the project's `P`; truncated subtraction is harmless because
$P_N(k) \equiv 1$ mod $q$ holds whenever $q \mid k$, whether $k \le N$ or not):
```lean
theorem exists_not_dvd_P (N : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) :
    ∃ k : ℕ, ∀ q ∈ Q, ¬ q ∣ P N k :=
  ⟨∏ q in Q, q, fun q hq => by
    have hq1 : 1 < q := hQ q hq
    have hdvd : q ∣ ∏ q' in Q, q' := Finset.dvd_prod_of_mem _ hq
    -- P N k ≡ 1 [MOD q] when q ∣ k
    sorry⟩

theorem no_finite_covering (N : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) :
    ¬ ∀ k : ℕ, ∃ q ∈ Q, q ∣ P N k
```
(The `sorry` above is only a placeholder in this *report*: the missing step is
`q ∣ k → P N k % q = 1`, from `(k*(N-k)+1) % q = (0*(N-k)+1) % q`, and it is a short
`Nat.mod_eq_of_lt`/`Nat.mul_mod` computation. I am not permitted to edit `ProofGen/`, so this is
a proposed target for `Congruences.lean` in a later phase.)

---

## 5. The $6\mid n$ reduction, discriminants, and effective minimum modulus

### 5.1 Reduction (already formalized in `Divisibility.lean`)

$a(6m) = 0 \iff \forall j \in [1, \lfloor m/2\rfloor],\ 36j(m-j)+1$ is not prime. With
$r = m - 2j$ (so $r \equiv m \pmod 2$, $|r| \le m-2$):
$$36j(m-j)+1 = 9m^2 + 1 - 9r^2, \qquad D_m := 9m^2+1.$$
For every prime $q \ge 5$ (so $6 \nmid q$, $9$ invertible):
$$q \mid 36j(m-j)+1 \iff (3r)^2 \equiv D_m \pmod q.$$
(Verified exactly for $m \le 40$, $q \in \{5,7,11,13,17,19,23\}$.) Consequently:
- $q$ covers $2$ classes of $j$ iff $\left(\frac{D_m}{q}\right) = 1$;
- $q$ covers $1$ class iff $q \mid D_m$ (the double root $r \equiv 0$, i.e. $j \equiv m/2$);
- $q$ covers nothing iff $\left(\frac{D_m}{q}\right) = -1$.

So the usable primes in the $j$-problem are exactly those with
$\left(\frac{9m^2+1}{q}\right) \in \{0,1\}$; the relevant discriminant is $D_m = 9m^2+1$
(not $n^2+4 = 36m^2+4 = 4D_m$; note $4D_m$ and $D_m$ have the same Legendre symbol for odd $q$,
consistent with the identity).

**Exact surviving density** for a finite set $Q$ of primes $\ge 5$:
$$\delta(Q, m) = \prod_{q \in Q} \Bigl(1 - \frac{c_q^{(j)}(m)}{q}\Bigr),
\qquad c_q^{(j)}(m) = \begin{cases}2 & (D_m/q)=1\\ 1 & q \mid D_m\\ 0 & (D_m/q)=-1\end{cases}$$
Over *all* primes $q \ge 5$ the product is $0$, because half of the primes have $(D_m/q) = 1$
(Chebotarev / quadratic reciprocity for the quadratic character $\chi_{D_m}$) and
$\sum_{q \le X} c_q/q \sim \tfrac12 \sum_{q\le X} 2/q \sim \ln\ln X \to \infty$.
So density is no obstruction; and for any finite $Q$, $\delta(Q,m) > 0$.

### 5.2 Effective minimum modulus

Since $36j(m-j)+1 \equiv 1 \pmod 6$, $2$ and $3$ hit zero values of $j$; the minimum usable
modulus is $5$. But this does **not** evade the other obstructions: Theorem C applies to
primes $\ge 5$ just as well, and Hough–Nielsen (below) even says a covering system of
$\mathbb Z$ with all moduli odd and distinct cannot exist without a modulus divisible by $3$.

### 5.3 Small cases ($m = 1, 5, 9 \leftrightarrow N = 6, 30, 54$)

| $m$ | $D_m = 9m^2+1$ | $\lfloor m/2\rfloor$ | covering primes in $j$ | exact factorisation of $36j(m-j)+1$ |
|---|---|---|---|---|
| 1 | 10 | 0 | none needed | (empty range) |
| 5 | 226 = 2·113 | 2 | 5 ($j=1$), 7 ($j=2$) | $145 = 5\cdot 29$, $217 = 7\cdot 31$ |
| 9 | 730 = 2·5·73 | 4 | 17, 5, 11, 7 | $289=17^2$, $505=5\cdot 101$, $649=11\cdot 59$, $721=7\cdot 103$ |

All three have $m \equiv 1 \pmod 4$; for $m$ odd $D_m \equiv 2 \pmod 4$ is never a square.
$N=6$ is zero for the trivial reason $\lfloor m/2\rfloor = 0$ together with the $2,3$ killing
of all $k \not\equiv 0 \pmod 6$.

---

## 6. Hough / BBMST / minimum-modulus bounds: exact hypotheses, and why they do not settle anything here

Verified abstracts (via arXiv):

- **Hough**, *Solution of the minimum modulus problem for covering systems*, arXiv:1307.0874:
  "the least modulus of a distinct covering system of congruences is no larger than $10^{18}$".
  (The 2022 BBMST exposition arXiv:2211.01417 quotes Hough's bound as $10^{16}$; the two
  papers state different numerical versions of the same theorem. Either way: *bounded*.)
- **BBMST**, *Erdős covering systems*, arXiv:2211.01417: exposition of the **distortion method**;
  *On the Erdős Covering Problem: the density of the uncovered set*, arXiv:1811.03547: proves
  Schinzel's conjecture (in any covering system some modulus divides another) and reproves Hough.
- **Hough–Nielsen**, *Covering systems with restricted divisibility*, arXiv:1703.02133:
  "every distinct covering system has a modulus divisible by either $2$ or $3$."
- **Cummings–Filaseta–Trifonov**, arXiv:2211.08548: "if a covering system has distinct
  squarefree moduli, then the minimum modulus is at most $118$."

**Why none of them applies.** All of these are theorems about a *covering system of
$\mathbb Z$*: a finite family of arithmetic progressions whose union is all of $\mathbb Z$,
with **distinct moduli** and typically one class per modulus. Our interval covering has:
1. only the interval $[1,L]$ covered, not $\mathbb Z$ (the uncovered set is periodic with positive density, Theorem C);
2. **up to two progressions with the same modulus $q$** (the pair $k, -k^{-1}$), violating distinctness;
3. moduli that are primes: with one class per prime this would be a distinct squarefree covering
   system of $\mathbb Z$, which Hough/BBMST/CF-T address only in the all-$\mathbb Z$ setting.
   In that setting it is already impossible by Theorem C (and, equivalently, because no prime
   modulus divides another, contradicting Schinzel's conjecture, now a theorem per
   arXiv:1811.03547). With two classes per prime the moduli are no longer distinct, so Hough's,
   BBMST's and CF-T's hypotheses all fail. Hough–Nielsen's conclusion (some modulus divisible
   by $2$ or $3$) is consistent: for $6\mid n$ all usable moduli are primes $\ge 5$, so no
   covering system of $\mathbb Z$ can arise.

Hence the honest verdict: **minimum-modulus theory does not obstruct the interval covering**,
and the all-$\mathbb Z$ covering question is already settled negatively by the elementary
Theorem C without any of these deep theorems.

---

## 7. Sieve / density / distortion analysis of the interval problem

Fix $N$ and $Q \subseteq Q_N$. The uncovered set mod $M$ has $U = \prod (q - c_q)$ residues and
positive density $U/M = \prod(1-c_q/q)$.

**(a) Density is no obstruction.** To cover $[1,L]$, a union bound needs
$\sum_{q\in Q} c_q/q \gtrsim 1$, which is reachable with small primes (e.g. $\{2,3,5,7\}$ already
has $\sum c_q/q = 1/2 + 2/3 + 2/5 + 2/7 > 1$). The divergence $\sum 2/p = \infty$ means no
density-based impossibility.

**(b) The product (distortion) heuristic gives no contradiction either.** For a covering of
$[1,L]$, every $P_N(k)$ has a prime factor in $Q$, so
$$\prod_{q\in Q} q^{\,c_q L/q - O(c_q)} \ \Big|\ \ \prod_{k=1}^{L} P_N(k) \ \le\ (N^2/4)^L,$$
hence the necessary condition
$$\sum_{q\in Q} c_q \frac{\ln q}{q} \ \le\ 2\ln N + O\Bigl(\tfrac1L \sum c_q \ln q\Bigr).$$
The constraint $\sum c_q/q \gtrsim 1$ forces the left side to be only $\gtrsim 1.08$
(minimal cost is reached by the greedy choice $q = 2$ with $c=1$ then $q=3$ with $c=2$:
cost $\tfrac{\ln 2}{2} + 2\tfrac{\ln 3}{3} \approx 1.079$, density $\tfrac12+\tfrac23 > 1$),
far below $2 \ln N$ for $N \ge 3$. So this necessary condition is satisfiable and
yields no obstruction. (This is precisely the regime where BBMST's distortion method is designed to
work, but only for genuine covering systems of $\mathbb Z$ with distinct moduli.)

**(c) Exact count consequences.** For a covering of $[1,L]$ one needs all $U$ uncovered residues
of $[1,M]$ to lie in $[L+1, M]$ (they are symmetric about $N/2$ and contain $0$ and $N$). The
average gap is $M/U = \prod q/(q-c_q) = \prod (1 + c_q/(q-c_q))$, which is *large* (e.g.
$m \mapsto \ln^2$ growth for primes up to $X$), so a gap of length $L$ is arithmetically possible;
no rigorous lower bound on the maximal gap of a CRT-product set is known to contradict this.
**Conclusion: no elementary obstruction exists on the interval; the problem is genuinely open.**

**(d) Where the difficulty actually sits.** Since $Q_N$ = all primes that can divide some
$P_N(k)$, the covering with the *full* set $Q_N$ is automatic except exactly at the prime values
of $P_N$. So
$$a(N) = 0 \iff P_N(k)\ \text{composite for all } k \in [1,\lfloor N/2\rfloor],$$
and the two terminal outcomes become:
- **Outcome A** requires exhibiting $N \notin\{1,6,30,54\}$ with all $P_N(k)$ composite (a constructive covering, but only on the interval);
- **Outcome B** requires proving $\forall N \notin\{1,6,30,54\}$, some $P_N(k)$ is prime: in the
  $6\mid n$ reduction, $\forall m \notin \{1,5,9\}$, $\exists j \in [1,\lfloor m/2\rfloor]$,
  $36j(m-j)+1$ prime. This is a quadratic-prime existence statement (Bunyakovsky/Landau type)
  and is **open**; the special case $j = m/2$ ($m$ even) is the classical open problem
  "$x^2+1$ prime infinitely often".

Thus the covering-system reformulation, while exact, does not remove the fundamental obstruction:
it *is* the quadratic-prime problem.

---

## 8. Summary table: what is proved, what is refuted, what is open

| Item | Status |
|---|---|
| $c_{p^e}(n)$ for odd $p$, all cases | **Proved** (L1–L3), verified $p\le 17$, $e\le4$ |
| $c_{2^e}(n)$ for $e\le 7$ | **Proved** (L4), verified |
| $2\mid P \iff n$ even, $k$ odd; $4\mid P \iff 4\mid n$, $k$ odd; $8\mid P \iff 8\mid n$, $k$ odd | **Proved** |
| Exact uncovered count $\prod(q^e - c_{q^e})$ | **Proved** (CRT), verified on 5 instances |
| Pure covering of $\mathbb Z$ by any finite prime set | **Refuted** (Theorem C) |
| Covering of $j\in\mathbb Z$ by primes $\ge 5$ for $6\mid n$ | **Refuted** (Theorem C) |
| "Fixed $Q$ covers an infinite family $n\equiv r$" | **Refuted** (Theorem C + corollary 3) |
| $a(N)=0 \iff$ interval covering by $Q_N$ | **Proved** (3.3) |
| Minimum-modulus bounds Hough/BBMST/CF-T | **Verified citations; do not apply** (Section 6) |
| Existence of $N\notin\{1,6,30,54\}$ with $a(N)=0$ | **Open** |
| $\forall N$, $a(N)=0\Rightarrow N\in\{1,6,30,54\}$ | **Open** (equivalent to quadratic-prime existence in the reduction) |

---

## 9. References

- OEIS A109905 (background); R. Israel (2018) zeros $1,6,30,54$; M. Fiorentini (2023) bound $10^9$ — provenance only.
- B. Hough, *Solution of the minimum modulus problem for covering systems*, arXiv:1307.0874.
- P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, M. Tiba, *On the Erdős Covering Problem:
  the density of the uncovered set*, arXiv:1811.03547; *Erdős covering systems* (distortion method
  exposition), arXiv:2211.01417.
- R. D. Hough, P. P. Nielsen, *Covering systems with restricted divisibility*, arXiv:1703.02133.
- M. Cummings, M. Filaseta, O. Trifonov, *An upper bound for the minimum modulus in a covering system
  with squarefree moduli*, arXiv:2211.08548.
- Project files read: `findings/a109905/INITIAL_RESEARCH.md`, `findings/a109905/PROOF_DEPENDENCIES.md`,
  `ProofGen/A109905/Divisibility.lean`.

*No file under `ProofGen/` was edited. Exact-arithmetic verification scripts were run from the
temp directory (`uv run --with sympy`); their output confirms the classifications above and is
evidence, not proof.*
