# Project A109905 — Wave 2, Agent 2: Interval Covering Theory & the Scaling Obstruction

**Assignment:** exact theory of symmetric-pair interval coverings; Erdős–Rankin vs A109905
scaling; generalized Jacobsthal function $g_2(M;A)$; min-cover lower bound on $z(N)=\min\max Q$;
constructive evaluation of Programme B.

**Terminal outcome reached here: NONE.** Neither `conjecture` nor `noAdditionalZeros` is decided.
What this report delivers is a set of **rigorous necessary conditions** on any covering set
(including a new *unconditional* one, §2.1), the **exact reduction of a covering to a long gap**
of a two-class-per-prime Jacobsthal set (§2.3), the **precise conditional threshold theorem**
(§4), and the **exact scaling obstruction** that separates Erdős–Rankin from A109905 (§3).

**Labels.** Problem difficulty **5**. Discovery class: scaling obstruction §3 = **2**
(clean structural theorem, reusable); unconditional modulus bound §2.1 = **2**;
threshold theorem §4 = **3** (conditional on an analytic sieve input);
$g_2$ sieve bound = **3** (open). Every claim below is tagged
**PROVED** (elementary, checkable line by line), **CANDIDATE** (exact statement, incomplete route),
**BARRIER** (proves a route cannot conclude), or **CITATION** (external theorem, quoted).

**Honesty notes.** No brute force, no scanning for $a(n)=0$, no Monte-Carlo. Only exact
arithmetic was used. External results are quoted with their source and marked
**unverified** where I could not re-check them (Iwaniec 1978 is a Demonstratio Math. paper,
not on arXiv). Definitions match `ProofGen/A109905/Statement.lean` (`P n k = k*(n-k)+1`).

---

## 0. Notation (consistent with Wave 1 / Agent 4)

For $N \ge 2$ even and $k \in [1, N/2]$ set $d := N-2k$. This is a bijection onto

$$D_N = \{d : 0 \le d \le N-2,\ d \equiv N \pmod 2\}, \qquad |D_N| = N/2 .$$

Centered identity (`BasicLemmas.four_mul_P_int`): $4P_N(k) = N^2+4-d^2$. Put
$A := N^2+4$. For a prime $q$ the covered residues are

$$E_q(N) = \{d \bmod q : d^2 \equiv A \pmod q\},\qquad
|E_q(N)| = \rho_A(q) := \begin{cases} 1+\left(\tfrac{A}{q}\right), & q \nmid A,\ q \text{ odd},\\ 1, & q\mid A \text{ (squarefree part)},\\ \dots & q=2.\end{cases}$$

For odd $q \nmid A$: $\rho_A(q)=2$ if $A$ is a QR mod $q$, $0$ otherwise. A finite prime set
$Q$ **covers** if every $d \in D_N$ lies in some $E_q(N)$, $q\in Q$; this is exactly
$a(N)=0$ (Wave 1 master dictionary). Write $M := \prod_{q\in Q} q$, $r := |Q|$, $z := \max Q$.

Because $k \mapsto d$ is a bijection, we work in $d$-space throughout.

---

## 1. Why the density argument cannot be the whole story (recap)

The naive "surviving fraction" argument: survivors have density
$\prod_{q\in Q}(1-\rho_A(q)/q) \asymp 1/(\log z)^2 > 0$, so "one expects survivors".
Agent 4 (Wave 1) refuted the sufficiency of this as a formal barrier: a positive-density set
may still avoid the finite interval $D_N$. The correct object is therefore **not** a density
but a **gap** (Jacobsthal) quantity. This report makes that precise.

---

## 2. Rigorous necessary conditions on a covering set

### 2.1 Unconditional: $M \ge N/2$ (PROVED)

In one full period mod $M$ the survivors are, by CRT, exactly
$\prod_{q\in Q}\bigl(q-\rho_A(q)\bigr) = M\prod_{q\in Q}\bigl(1-\rho_A(q)/q\bigr)$ integers.
Since $\rho_A(q) \le 2 < q$ for every odd prime and $\rho_A(2)\le 1 < 2$, the product is $>0$.

Counting survivors in $[1, N/2]$ (which is $k$-space, i.e. $d \in D_N$):

$$\#\mathrm{Surv}_Q(N) \;\ge\; \Bigl(\tfrac{N}{2M}-1\Bigr)\, M\!\!\prod_{q\in Q}\Bigl(1-\tfrac{\rho_A(q)}{q}\Bigr)
\;=\; \Bigl(\tfrac N2 - M\Bigr)\prod_{q\in Q}\Bigl(1-\tfrac{\rho_A(q)}{q}\Bigr).$$

Covering means $\#\mathrm{Surv}_Q(N)=0$, so the right side must be $\le 0$, giving

$$\boxed{\;M = \prod_{q\in Q} q \;\ge\; \frac N2\;}\qquad\text{(no hypothesis on $N \bmod q$).}\tag{2.1}$$

This is the first-moment bound the brief asks for. It is **independent of the CRT choices**
(any $\rho_A(q) \le 2$) and hence robust. It is consistent with, and complementary to,
Agent 4's lcm barrier $\operatorname{lcm}(Q\cup\{2\}) > N$.

### 2.2 Consequences of (2.1): $z \gg \log N$ and $r \gg \log N/\log\log N$ (PROVED)

$M \le \prod_{i\le r} p_i = e^{(1+o(1))\,r\log r}$ (primorial, $p_i$ the $i$-th prime), so

$$e^{(1+o(1)) r\log r} \ge N/2 \;\Longrightarrow\;
r \;\ge\; (1-o(1))\,\frac{\log N}{\log\log N}.\tag{2.2}$$

Also $M \le z^{r}$ and, more sharply, $M \le \prod_{q\le z} q = e^{\theta(z)}$ with
$\theta(z)\sim z$, so $\theta(z)\ge \log(N/2)$ forces

$$z \;\ge\; (1-o(1))\,\log N.\tag{2.3}$$

(2.3) is exactly Agent 4's $\max Q \ge (1+o(1))\log N$, here re-derived from $M\ge N/2$ alone.
Both (2.2), (2.3) are **unconditional**.

### 2.3 The gap reduction (PROVED modulo parity bookkeeping)

**Claim.** If $Q$ covers $D_N$ ($N$ even), then the two-class Jacobsthal set
$\{d : \gcd(d^2-A,M)=1\}$ has no element in $D_N$, hence a run of $N/2$ consecutive *even*
integers all fail the coprimality test. Writing $d=2e$, $m:=N/2$, the odd part $M_{\rm odd}$ and
$A' := m^2+1$ (since for odd $q$, $q\mid d^2-A \iff e^2 \equiv m^2+1 \pmod q$), this is

$$\boxed{\;m = \tfrac N2 \;\le\; g_2\bigl(M_{\rm odd};\, m^2+1\bigr), \qquad
g_2(M;A) := \max\text{ gap between } e \text{ with } \gcd(e^2-A, M)=1.\;}\tag{2.4}$$

*Proof sketch.* All $d\in D_N$ are covered, i.e. bad. $D_N$ is the $m$ consecutive even integers
$0,2,\dots,N-2$; in $e$-coordinates $e=0,\dots,m-1$. The even-good $e$-set is periodic mod
$M_{\rm odd}$ (odd part suffices; $2$ never makes an even $d$ coprime when $A$ even). A maximal
gap containing $[0,m-1]$ has length $\ge m$. $\square$ (The remaining detail is that a gap may
straddle a period boundary; since the set is periodic the same run repeats, so a run of length
$m\ge 1$ somewhere exists.)

Consequently **any** upper bound $g_2(M;A) \le \Phi(\omega(M))$ becomes a covering obstruction.

---

## 3. The scaling obstruction: Erdős–Rankin vs A109905 (PROVED / BARRIER)

### 3.1 The Erdős–Rankin mechanism

To build $L$ consecutive composites, choose for each prime $q \le y$ a residue $x_q \bmod q$
such that one fixed element of the run is $\equiv 0 \pmod q$. CRT gives $x \bmod P(y)\#$,
$P(y)\# = e^{(1+o(1))y}$. The target length $L$ is a **free parameter**, independent of the
modulus; one takes $y$ with $e^y \gg L$, feasibility $L \le$ (number of primes $\le y$) $\sim y/\log y$.
The offset $x$ and the length $L$ are decoupled: growing the modulus does **not** grow $L$.

### 3.2 A109905 couples modulus and length

Here $A = N^2+4$ depends on $N$, and the local data $\left(\tfrac{A}{q}\right)$ is a function of
$N \bmod q$. To *force* $q$ to cover two classes (the "optimal CRT choice"
$\left(\tfrac{A}{q}\right)=+1$) one may impose $N \equiv 0 \pmod q$, because then
$A \equiv 4 \pmod q$ and $\left(\tfrac{4}{q}\right)=+1$. Doing this for every $q$ in a set $S$
gives $M_S \mid N$ and hence $M_S \le N$:

**Horn I ("$q\mid N$" control).** If every $q\in Q$ divides $N$, then $M\mid N$.
Then $\omega(M)\le \log M/\log 2 \le \log N/\log 2$, so from (2.4) and any bound
$g_2 \le C_0\, r^{C}$,

$$N/2 \;\le\; g_2(M_{\rm odd}; m^2+1) \;\le\; C_0\Bigl(\tfrac{\log N}{\log 2}\Bigr)^{C}
\;\Longrightarrow\; N \;\le\; 2C_0\Bigl(\tfrac{\log N}{\log 2}\Bigr)^{C},$$

false for $N \gg_C 1$. **BARRIER:** the "make every $q\mid N$" strategy covers no large $N$.
(Intuition: gaining CRT control by multiplying $N$ multiplies the interval length $L=N/2$
by the same factor, so $L$ and the modulus $M$ grow in lockstep and the gap never overtakes $L$.)

**Horn II ("nonzero residue" control).** If instead $N\not\equiv 0$ is fixed mod each $q$ to
get $\left(\tfrac{A}{q}\right)=+1$, the congruences for distinct $q$ combine; for a generic
choice the admissible classes mod $M$ have total count $\prod_q |\{N \bmod q : (A/q)=+1\}| =
\prod_q \frac{q-1}{2} = M\,2^{-r}\prod(1-1/q)$. The least admissible $N$ is therefore typically
$\sim 2^{r}$ (times $\log z$ from the $1-1/q$ factor). But then the interval is
$L=N/2 \sim 2^{r-1}\log z$, while $g_2 \le C_0 r^{C}$, and $2^{r}\log z \gg r^{C}$ for
$r \gg 1$: the interval is far longer than the largest gap. **CANDIDATE/BARRIER (heuristic
size of least solution):** nonzero-residue CRT is exponentially wasteful, so it also fails to
give a short-enough interval.

**Conclusion (§3).** In Erdős–Rankin the modulus is decoupled from the length; in A109905 the
object $A=N^2+4$ ties them: the only cheap way to force a prime to be "active" is $q\mid N$,
which caps $r \le \log_2 N$ and kills the gap argument (Horn I, rigorous given a
$g_2\le r^{C}$ bound); the alternative keeps $r$ large but makes the least $N$ exponentially
large in $r$ (Horn II). This is the structural reason Programme B cannot be run like
Erdős–Rankin.

---

## 4. Generalized Jacobsthal function $g_2$: what is known / provable / open

### 4.1 Dimension 1 (classical Jacobsthal $g(M)$)

- **CITATION.** Iwaniec (1978), *On the problem of Jacobsthal*, Demonstratio Math. **11**,
  225–231: $g(M)\ll(\omega(M)\log\omega(M))^{2}$ (equivalently $\ll r^2\log^2 r$).
  *Marked unverified*: not on arXiv; quoted as in the brief. The trivial bound is
  $g(M)\le 2^{\omega(M)}$ (Kanold), which already gives $r \ge \log_2 M$.

### 4.2 Dimension 2 (our $g_2(M;A)$, two classes per prime)

- **PROVED (large-prime lemma).** If every prime $q\mid M$ satisfies $q > 2r$, $r=\omega(M)$,
  then in any block of $2r+1$ consecutive integers each $q$ rules out at most $2$ residues, so
  at most $2r$ are bad and $g_2(M;A)\le 2r+1$. (Useful corollary: a covering set cannot consist
  only of primes $>2r$; some $q\le 2r$ is required.)
- **CANDIDATE (trivial bound, analogue of Kanold).** $g_2(M;A)\le 3^{r}$ is the expected
  analogue of Kanold's $g(M)\le 2^r=\dots$ (each of the $r$ primes contributes at most two
  forbidden classes, and an induction over primes suggests a factor $\le 3$ per prime).
  I state it as **CANDIDATE, not proved here**. *If* it holds, feeding (2.4): $N/2\le 3^{r}$,
  $r\ge\log_3(N/2)$, hence $z\ge \log_3(N/2)\gg\log N$. (The $\log N$ bound itself is already
  unconditional from §2.2 and needs no gap input.)
- **CANDIDATE (the sieve input).** Combinatorial-sieve (dimension $\kappa=2$, Rosser–Iwaniec /
  Selberg) applied to the set $\{d: \gcd(d^2-A,M)=1\}$ is *expected* to give
  $$g_2(M;A)\;\ll\; r^{C}\qquad\text{for an absolute } C\ (\text{plausibly } C=2+\varepsilon).$$
  I do **not** claim this is proved in the literature in this exact form; the dimension-2 sieve
  is standard but extracting the *maximal gap* (not the count in a long interval) requires the
  same extra averaging as Iwaniec's dimension-1 proof. Marked **CANDIDATE, not proved.**

---

## 5. Master threshold theorem (PROVED, conditional on a gap bound)

**Theorem 5.1.** Assume $g_2(M;A)\le C_0\,r^{C}$ for constants $C_0,C\ge1$ and all squarefree
$M$, $r=\omega(M)$. If $Q$ covers $D_N$ then, with $r=|Q|$, $z=\max Q$,

$$\frac N2 \le C_0\,r^{C}\;\Longrightarrow\;
r \;\ge\; \Bigl(\frac{N}{2C_0}\Bigr)^{1/C}
\quad\text{and}\quad
z \;\ge\; r \;\ge\; \Bigl(\frac{N}{2C_0}\Bigr)^{1/C}.$$

More sharply, using $r\le\pi(z)\le z$: $z^{C}\ge N/(2C_0)$, i.e. $\boxed{z \gtrsim N^{1/C}}$.

| $g_2$ bound | consequence for a zero $N$ |
|---|---|
| $3^{r}$ (candidate, Kanold-type) | $z\gg\log N$ |
| $r^2\log^2 r$ (Iwaniec-type, **CANDIDATE**) | $z\gg \sqrt{N}/\log N$ |
| $r^{2+\varepsilon}$ (**CANDIDATE**) | $z\gg N^{1/(2+\varepsilon)}$ |
| $r^{10}$ (**CANDIDATE**) | $z\gg N^{1/10}$ |

**Check of the exponent.** With $g_2\ll r^2\log^2 r$ and $r\le z/\log z$:
$N\lesssim (z/\log z)^2\log^2(z/\log z)\asymp z^2$, so $z\gtrsim\sqrt N$. (The brief's
"$N^{1/2-\varepsilon}$ just below $N/2$" should read *just below $\sqrt N$*: since
$z\le N/2$ trivially, $z\gg\sqrt N$ is a genuine $\sqrt N$-scale statement, not an $N/2$-scale one.)

---

## 6. Exact survivor count with optimal CRT (PROVED)

With all $\left(\tfrac{A}{q}\right)=+1$ ($q$ odd, $q\nmid A$), $\rho_A(q)=2$ and per period

$$\#\mathrm{Surv}_{\text{per}} = \prod_{q\in Q}(q-2) = M\prod_{q\in Q}\Bigl(1-\frac2q\Bigr)
= M\,\frac{c+o(1)}{(\log z)^2},\quad c = 4e^{-2\gamma}\prod_{p>2}\Bigl(1-\tfrac1{(p-1)^2}\Bigr).$$

By Mertens $\prod_{p\le z}(1-2/p)\sim c/(\log z)^2$. In $[1,N/2]$ this is
$\bigl(\tfrac N2-M\bigr)\prod(1-2/q)$ (as in §2.1): the *optimal* local choice does not change
$M\ge N/2$ but it does minimise the survivor *density*, which is precisely why the density route
is blind to the covering question (Wave 1, Agent 4). The gap (2.4), not the density, decides it.

---

## 7. Programme B under the bound: $N = 10^9$

Suppose a zero $N>10^9$ is to be constructed. (2.1) already forces $M\ge N/2 = 5\times10^{8}$.
Under the optimistic $g_2\ll r^2$ (i.e. $C=2$, $C_0=1$):

$$r \ge \sqrt{N/2} = \sqrt{5\times10^{8}} \approx 22{,}361,\qquad
z \ge p_r \approx r\log r \approx 22{,}361\cdot 10.0 \approx 2.2\times10^{5}.$$

Under the more realistic $r^2\log^2 r$ (solve $r\log r = \sqrt{N/2} = 22{,}361$):

$$r \gtrsim 2{,}800,\qquad z \gtrsim p_{2800}\approx 2800\cdot 8.0 \approx 2.2\times10^{4}.$$

Either way a zero at $N=10^9$ requires a covering with $|Q|\gg 10^{3}$–$10^{4}$ primes and
modulus $M\ge 5\times10^8$: the covering is a genuinely large, structured object, not a small
local certificate. Combined with the finiteness of the known zeros $\{1,6,30,54\}$, this is
consistent with (but does not prove) Programme A (`noAdditionalZeros`), and shows Programme B
(`conjecture`) cannot be attacked by a small CRT certificate.

---

## 8. Lean-ready target statements (statements only; proofs are the research targets)

Using the project namespace and `P n k = k*(n-k)+1` from `Statement.lean`.

```lean
namespace ProofGen.A109905

open Finset

/-- Maximal gap of the two-class Jacobsthal set `{e : gcd(e*e - A, M) = 1}`. -/
def g2 (M A : ℕ) : ℕ :=
  sSup { L : ℕ | ∃ d, ∀ e, d ≤ e → e < d + L → ¬ Nat.Coprime (e * e - A) M }

/-- (2.1) Unconditional scaling barrier: a covering prime set has product at least `N/2`. -/
theorem prod_covering_primes_ge (N : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime)
    (hcov : ∀ k, 1 ≤ k → k ≤ N / 2 → ∃ q ∈ Q, q ∣ P N k) :
    N / 2 ≤ ∏ q ∈ Q, q

/-- (2.3) Hence the largest covering prime is at least on the order of `log N`. -/
theorem max_covering_prime_lower_bound (N : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime)
    (hcov : ∀ k, 1 ≤ k → k ≤ N / 2 → ∃ q ∈ Q, q ∣ P N k) :
    ∃ C : ℝ, 0 < C ∧ C * Real.log N ≤ (Q.sup id : ℝ)

/-- (2.4) A covering forces a long gap of the two-class Jacobsthal set. -/
theorem covering_implies_g2_ge (N : ℕ) (hN : 2 ≤ N) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime)
    (hcov : ∀ k, 1 ≤ k → k ≤ N / 2 → ∃ q ∈ Q, q ∣ P N k) :
    N / 2 ≤ g2 ((∏ q ∈ Q, q).oddPart) ((N / 2) ^ 2 + 1)

/-- (5.1) Conditional threshold: a polynomial gap bound forces `max Q ≳ N^{1/C}`. -/
theorem max_covering_prime_ge_rpow (C C₀ : ℕ) (hC : 0 < C) (hC₀ : 0 < C₀)
    (hgap : ∀ M A, g2 M A ≤ C₀ * (M.factorization id).support.card ^ C)
    (N : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hcov : ∀ k, 1 ≤ k → k ≤ N / 2 → ∃ q ∈ Q, q ∣ P N k) :
    (N : ℝ) ^ ((1 : ℝ) / C) ≤ (2 * C₀ : ℝ) ^ ((1 : ℝ) / C) * (Q.sup id : ℝ)

end ProofGen.A109905
```

Notes: `Nat.oddPart`, `Nat.factorization`, `Finset.sup` exist in Mathlib; `g2`'s `sSup`
over a `Set ℕ` needs `Nat.sSup`/`ConditionallyCompleteLattice` glue (a `Finset`-max version is
more Lean-friendly and equivalent for the bound). These are **targets**, not compiled proofs;
no `sorry` is committed to `ProofGen/` (this file lives under `findings/`).

---

## 9. Summary (3 lines)

1. **Unconditional:** any covering set for $D_N$ has $\prod_{q\in Q}q\ge N/2$, hence
   $\max Q\gg\log N$ and $|Q|\gg\log N/\log\log N$ (§2.1–2.2).
2. **Exact reduction:** a covering is equivalent to a gap $N/2\le g_2(M_{\rm odd};(N/2)^2+1)$;
   any polynomial gap bound $g_2\ll r^C$ would upgrade this to $\max Q\gg N^{1/C}$
   (e.g. $\gg\sqrt N$ for the Iwaniec-type $r^2\log^2 r$, still a CANDIDATE) (§2.3, §4, §5).
3. **Scaling obstruction:** unlike Erdős–Rankin, A109905 ties $A=N^2+4$ to $N$; forcing
   $\left(\tfrac{A}{q}\right)=+1$ via $q\mid N$ forces $M\mid N$ (so $r\le\log_2 N$) and is
   rigorously dead for large $N$, while nonzero residues make the least $N$ exponentially large
   in $r$ (§3).

*Status: OPEN. Nothing here resolves `conjecture` or `noAdditionalZeros`; all conditional claims are labelled with their hypothesis ($g_2\le C_0 r^C$).*
