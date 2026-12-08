# Phase 19 (S3) — $abc \Rightarrow$ Eventual Non-Smoothness of $4^p-k$: Complete Paper Proof and Lean Outline

**Scope.** Deliverable is this paper proof only. No project Lean files were
edited. Small scratch snippets (outside the repo, §7) were compiled this
session to verify lemma names/signatures and five helper lemmas; that is
**not** a project `lake build`, and no project theorem is claimed proved
here. $abc$ itself is assumed, never proved or weakened.

**Inputs read first:** Phase 18 audit
`research/phase18/PHASE18_ABC_FEASIBILITY.md` §2.5 and §4 (steps 1–8),
Phase 17 theory note `research/phase17/PHASE17_SMOOTH_VALUES_THEORY.md`
§2.5 (lines 286–320), and project definitions
`admissibleFourPrimes` (`ProofGen/Erdos479/Phase9PrimePairConstruction.lean:40-41`),
`omegaFour`/`bigPrimeDivsFour`
(`ProofGen/Erdos479/Phase15HDBridge.lean:57-61`),
`omegaFour_eq_zero_iff_smooth` (`Phase15HDBridge.lean:457-474`,
signature re-read this session).

Tags used throughout: `[PROVED paper]` = mathematically proved in §2–§4
on paper; `[NEEDS Lean: X]` = in Lean this step needs lemma/module `X`
(all names re-`#check`-verified this session unless stated §7);
`[COMPILED-SCRATCH]` = snippet compiled with `lake env lean` on a temp
file outside the repo (exit 0), not a project build.

## 0. Verdict and exact $k$-range

**Theorem (paper, conditional on $abc$).** Let $k\in\mathbb Z$, $k\ne0$ be
fixed. Assume
$$(ABC)\qquad \forall\varepsilon>0\ \exists C\ \forall\,a,b,c\in\mathbb Z_{>0},
\ a+b=c,\ \gcd(a,b)=1:\quad c\le C\,\mathrm{rad}(abc)^{1+\varepsilon},$$
where $\mathrm{rad}(n)=\prod_{q\mid n}q$ (product of distinct prime
divisors, $\mathrm{rad}(1)=1$). Then there exists $P_0$ (depending on $k$
and on the $abc$ constant at $\varepsilon=1/10$) such that for **every
prime $p\ge P_0$**, $4^p-k$ has a prime divisor $q>p$; equivalently
$P^+(4^p-k)>p$ where $P^+$ is the largest prime factor.

| Case | Verdict | Sign triple used |
|---|---|---|
| $k>0$ even | `[PROVED paper]` cond. $ABC$ | $(4^p-k,\ k,\ 4^p)$ |
| $k<0$ even | `[PROVED paper]` cond. $ABC$ | $(4^p,\ \|k\|,\ 4^p+\|k\|)$ |
| $k>0$ odd | `[PROVED paper]` cond. $ABC$ | same as $k>0$ even |
| $k<0$ odd | `[PROVED paper]` cond. $ABC$ | same as $k<0$ even |
| $k=0$ | **False** (counterexample §2.8) | — |

So the exact range is **all fixed $k\ne0$**, both signs, both parities.
Evenness is never used; neither is primality of $p$ (the proof gives the
stronger statement for all integers $n\ge P_0$, §2.9), nor admissibility
$p\in P_k$ (§2.7). The Phase 17 §2.5 sketch divided by $g=2^{v_2(k)}$ and
hence tracked $2$-adic valuations; the Phase 18 §4 gcd-division trick
supersedes it: divide by $g=\gcd(a_0,b_0)$ for the unreduced triple below.
No property of $g$ beyond $g\mid a_0$, $g\mid b_0$, $0<g\le|k|$ is used, so
parity never enters. (Mathematically $g$ is in fact a power of $2$, but
that is not needed and must not be proved in Lean.)

A usable integer-power form is isolated in §3:
$$AbcPow10:\quad \exists C_0\in\mathbb N,\ 0<C_0,\ \forall a,b,c\in\mathbb N,
\ 0<a\to0<b\to a+b=c\to\gcd(a,b)=1\to c^{10}\le C_0\,\mathrm{rad}(abc)^{11},$$
and §3 proves on paper $AbcPow10\Rightarrow$ the theorem above, and
$(ABC)\Rightarrow AbcPow10$. **Hardest Lean step (forecast, §5.10):**
the gcd-divided-triple + radical-monotonicity interface (paper steps
4–6), not the $\theta$-bound, which is settled API.

## 1. Preliminaries

Fix $k\ne0$, $K:=|k|\in\mathbb Z_{>0}$, $F_p:=4^p$, $N_p:=4^p-k\in\mathbb Z$,
$\bar N_p:=|N_p|\in\mathbb Z_{>0,\ eventually}$ (subscript dropped when
$p$ is fixed). $\mathrm{rad}(n)$ for $n\ge1$ is $\prod_{q\mid n,\,q\text{
prime}}q$ ($\mathrm{rad}(1)=1$). $\mathrm{primorial}(p):=
\prod_{q\le p}q$ over primes $q$; $\theta(p):=\log\mathrm{primorial}(p)
=\sum_{q\le p}\log q$. $N_p$ is **$p$-smooth** if every prime divisor
$q$ of $N_p$ satisfies $q\le p$; its negation is
$\exists q$ prime, $q\mid N_p$, $q>p$, i.e. $P^+(N_p)>p$ once
$|N_p|>1$ (so $P^+$ is defined). `[PROVED paper]` (definitions)

Two analytic inputs, both standard theorems (not conjectures):

- **(PNT, Chebyshev form)** $\theta(x)\sim x$ as $x\to\infty$. Hence for
  every fixed $c>1$, $\theta(p)\le cp$ for all large $p$. We use $c=6/5$.
  `[PROVED paper, citing PNT]` — the elementary bound
  $\theta(x)\le(\log4)x$ does **not** suffice: after multiplication by
  $(1+\varepsilon)$ no margin remains (Phase 18 §1.1).
- **(log 4 lower bound)** $\log4=2\log2>2(0.6931471803)=1.3862943606$,
  in particular $\log4>1.32$ with margin $>0.066$. `[PROVED paper]`;
  `[NEEDS Lean: Real.log_four_eq, Real.log_two_gt_d9]`.

## 2. Paper proof from $(ABC)$

Take $\varepsilon=1/10$ in $(ABC)$ and fix $C$; replacing $C$ by
$\max(C,1)$ we may assume $C\ge1>0$. `[PROVED paper]`

**Step 1 — eventual non-triviality.** For $4^p>K+1$ (true for all large
$p$, e.g. $p\ge K+2$: $4^p\ge2^p>p\ge K+2$), $\bar N_p\ge F_p-K>1$, so
$N_p\ne0$, $|N_p|>1$, $P^+(N_p)$ is defined, and in the case $k>0$ below
$F_p-K>0$. Prime-ness of $p$ is irrelevant; assume only $p\ge1$.
`[PROVED paper]`; `[NEEDS Lean: Nat.lt_two_pow_self ($n<2^n$),
Nat.pow_le_pow_left]`.

**Step 2 — smoothness gives a radical bound.** Suppose, for
contradiction, $N_p$ is $p$-smooth. Then
$\mathrm{rad}(\bar N_p)\mid\mathrm{primorial}(p)$: indeed
$\mathrm{rad}(\bar N_p)=\prod_{q\mid\bar N_p}q$ is a product over a subset
of the primes $\le p$ (distinct primes), hence divides
$\prod_{q\le p}q$. Consequently $\mathrm{rad}(\bar N_p)\le
\mathrm{primorial}(p)=e^{\theta(p)}$. `[PROVED paper]`;
`[NEEDS Lean: Nat.radical_dvd_iff, primeFactors_primorial,
Nat.mem_primeFactors, Nat.mem_primesLE]` (compiled helper §5.2).

**Step 3 — the positive triple (sign split).** This is the only place the
sign of $k$ matters. Write $\bar N_p=|4^p-k|$.

- *Case $k>0$:* $(a_0,b_0,c_0):=(F_p-K,\ K,\ F_p)$. Then
  $a_0+b_0=c_0$, $a_0=\bar N_p>0$ by Step 1, $b_0=K>0$, $c_0=4^p$.
  (Here $N_p=F_p-k>0$, so $N_p=a_0$.)
- *Case $k<0$:* $(a_0,b_0,c_0):=(F_p,\ K,\ F_p+K)$. Then
  $a_0+b_0=c_0$, $a_0=4^p>0$, $b_0=K>0$, and
  $c_0=F_p+K=4^p-k=N_p=\bar N_p$ (since $|k|=-k$).

Unified properties in both cases `[PROVED paper]`:
**(T1)** $a_0,b_0>0$, $a_0+b_0=c_0$; **(T2)** $c_0\ge4^p$;
**(T3)** $\{a_0,c_0\}=\{F_p,\bar N_p\}$ as a set (one term is $4^p$, the
other is $\bar N_p$); **(T4)** $b_0=K$.
`[NEEDS Lean: Nat.sub_add_cancel (case $k>0$: $(F-K)+K=F$),
Nat.le_add_right (case $k<0$), and the natAbs identities §5.3]`.

**Step 4 — divide by the gcd.** Let $g:=\gcd(a_0,b_0)>0$,
$a:=a_0/g$, $b:=b_0/g$, $c:=c_0/g$. Then $a,b>0$;
$\gcd(a,b)=1$; $g\mid c_0$ (as $g\mid a_0,b_0$ and $c_0=a_0+b_0$), so
$a+b=c$; and $g\le b_0=K$, whence $c\cdot K\ge c_0\ge4^p$, i.e.
$c\ge4^p/K$ in $\mathbb R$. `[PROVED paper]`;
`[NEEDS Lean: Nat.coprime_div_gcd_div_gcd, Nat.gcd_dvd_left/right,
Nat.gcd_pos_of_pos_left, Nat.div_pos, Nat.gcd_le_right (needs $0<b_0$),
Nat.add_div_of_dvd_right, Nat.mul_div_cancel']`.

**Step 5 — radical of the undivided triple.** By (T3),
$\mathrm{rad}(a_0b_0c_0)\le\mathrm{rad}(a_0)\mathrm{rad}(b_0)
\mathrm{rad}(c_0)$: the radical of a product is the product over the
*union* of prime-divisor sets, which divides the product of the three
radicals. The three factors are bounded by
$\mathrm{rad}(F_p)=2$ (as $p\ge1$, $4^p=2^{2p}$ has the single prime
divisor $2$), $\mathrm{rad}(K)\le K$ (each prime exponent in $K$ is
$\ge1$; $K=1$ gives $\mathrm{rad}=1$), and Step 2's
$\mathrm{rad}(\bar N_p)\le\mathrm{primorial}(p)$. Hence
$\mathrm{rad}(a_0b_0c_0)\le2K\cdot\mathrm{primorial}(p)$.
`[PROVED paper]`; `[NEEDS Lean: UniqueFactorizationMonoid.radical_mul_dvd
(twice), Nat.radical_eq_prod_primeFactors + Nat.primeFactors_prime_pow
for $\mathrm{rad}(4^p)=2$, Nat.radical_le_self_iff for
$\mathrm{rad}(K)\le K$]`.

**Step 6 — radical after division.** $a\mid a_0$ etc. give
$\mathrm{rad}(a)\mid\mathrm{rad}(a_0)$ etc., and again by Step 5's
divisibility $\mathrm{rad}(abc)\mid\mathrm{rad}(a)\mathrm{rad}(b)
\mathrm{rad}(c)$. Chaining divisibilities,
$\mathrm{rad}(abc)\le2K\cdot\mathrm{primorial}(p)$ (all terms $\ge1$).
`[PROVED paper]`; `[NEEDS Lean: UniqueFactorizationMonoid.radical_mul_dvd,
radical_dvd_radical ($a\mid b\to b\ne0\to\mathrm{rad}\,a\mid
\mathrm{rad}\,b$), Nat.le_of_dvd, Nat.radical_pos]`. Note coprimality is
needed only to *apply* $abc$; the radical bound needs none.

**Step 7 — apply $abc$ and take logs.** $(a,b,c)$ is a coprime positive
triple with $a+b=c$, so by $(ABC)$ at $\varepsilon=1/10$ and Step 6
(monotonicity of $x\mapsto x^{11/10}$ on $\mathbb R_{\ge0}$):
$$4^p/K\ \le\ c\ \le\ C\,(2K\cdot\mathrm{primorial}(p))^{11/10}.$$
With Step 4's $\log c\ge p\log4-\log K$ and
$\log\mathrm{primorial}(p)=\theta(p)$:
$$p\log4-\log K\ \le\ \log C+\tfrac{11}{10}\bigl(\log2+\log K+\theta(p)\bigr).$$
`[PROVED paper]`; `[NEEDS Lean (real route): Real.rpow_le_rpow,
Real.log_le_log, Real.log_pow, Real.log_mul]` — not recommended, §3.

**Step 8 — the margin closes.** By PNT with $c=6/5$,
$\theta(p)\le\frac65p$ for $p\ge P_\theta$. Insert in Step 7:
$p\log4-\log K\le\log C+\frac{11}{10}\log(2K)+\frac{66}{50}p$, i.e.
$$p\,\delta_0\ \le\ A_0:=\log C+\tfrac{11}{10}\log2+\tfrac{21}{10}\log K,
\qquad \delta_0:=\log4-\tfrac{33}{25}.$$
Now $\frac65\cdot\frac{11}{10}=\frac{66}{50}=\frac{33}{25}=1.32<\log4$:
this is exactly the required inequality $(1+\varepsilon)c<\log4$ for
$\varepsilon=1/10$, $c=6/5$, and $\delta_0>1.3862943606-1.32>0.066>0$
by §1. $A_0$ is a fixed real depending only on $k$ and $C$. Choose
$P_1$ with $(P_1:\mathbb R)>A_0/\delta_0$ (Archimedean property); then
$p\ge P_1\Rightarrow p\delta_0>A_0$, contradiction. `[PROVED paper]`;
`[NEEDS Lean: eventually $\theta(p)\le\frac65p$ (§5.1),
Real.log_four_eq + Real.log_two_gt_d9 + linarith for $\delta_0>0$,
exists_nat_gt]`.

Taking $P_0$ larger than $P_\theta$, $P_1$, the Step 1 threshold, and $1$
gives: for all $p\ge P_0$, $N_p$ is not $p$-smooth, i.e. some prime
$q\mid N_p$ has $q>p$. $\square$ `[PROVED paper, conditional on $(ABC)$]`

**Remarks.**

- **2.7 Admissibility.** `[PROVED paper]` Nowhere above was $p$ assumed
  prime, let alone $p\in P_k:=\texttt{admissibleFourPrimes}\ k$ (project
  def., Phase 9 file line 40: odd prime $p\nmid k$ with
  $\mathrm{orderOf}(k)=\mathrm{orderOf}(4)$ in $(\mathbb Z/p)^\times$).
  The conclusion therefore holds for **all** large primes $p$, and
  a fortiori restricts to $p\in P_k$. Admissibility becomes relevant
  only downstream: the project lemma `omegaFour_eq_zero_iff_smooth`
  (`Phase15HDBridge.lean:457-474`) has hypothesis
  `hp : p ∈ admissibleFourPrimes k` and converts
  “no prime divisor $q>p$” $\iff$ `omegaFour k p = 0`. Contrapositively
  with the theorem above (plus `not_dvd_ordFour_of_gt`, line 444: $q>p$
  automatically satisfies $q\nmid\mathrm{ordFour}\,p$, so such $q$ lies
  in `bigPrimeDivsFour`), one gets the corollary
  $\exists P_0\,\forall p\ge P_0,\ p\in P_k\Rightarrow0<
  \texttt{omegaFour}\ k\ p$. `[CONDITIONAL on $(ABC)$; Lean bridge
  §5.4]`
- **2.8 Sharpness in $k$ and base.** `[PROVED paper]` $k=0$ is a genuine
  counterexample: $4^p$ is $2$-smooth, $P^+=2\le p$ for $p\ge2$; the
  proof breaks at Step 3 ($K=0$: no positive triple, $g=0$). Base $4$
  is essential to *this* argument: it needs $(1+\varepsilon)c<\log(\text{base})$
  with some $c>1$ (PNT-optimal $\theta$-coefficient $1$); for base $2$,
  $\log2\approx0.693<1$, and the primorial bound outgrows $2^p$ — the
  argument gives nothing. ($abc$ remains sufficient, not known
  necessary, for this one family; no reduction is claimed.)
- **2.9 Stronger form.** `[PROVED paper]` Primality of $p$ was never
  used: the identical proof yields
  $\exists P_0\,\forall n\ge P_0\,\exists q$ prime, $q>n$, $q\mid4^n-k$.
  In Lean, state/prove this all-$n$ version first, then specialize.

## 3. The Lean-friendly hypothesis $AbcPow10$

**Recommended exact statement** (identical to Phase 18 §3.2; namespace
trap: the radical is `UniqueFactorizationMonoid.radical`, there is no
`Nat.radical` definition — §5.2):

```lean
/-- The ε = 1/10 instance of abc in integer-power form. -/
def AbcPow10 : Prop :=
  ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 10 ≤ C₀ * (UniqueFactorizationMonoid.radical (a * b * c)) ^ 11
```

**Assessment — which form is easiest to *use*?** `[PROVED paper]` (design
judgement; name checks `[COMPILED-SCRATCH]` §7)

| Form | Application in main proof | Verdict |
|---|---|---|
| **V1 (recommended):** $\mathbb N$, $c^{10}\le C_0\mathrm{rad}^{11}$ | Direct `ℕ` inequality; monotonicity by `Nat.pow_le_pow_left`/`mul_le_mul`; one cast to $\mathbb R$ only for the final log step. No `rpow` anywhere. $0<C_0$ discharges `Real.log_mul` side goals via `Nat.cast_ne_zero`. | Easiest to use. |
| V2: $\mathbb R$ with $\mathrm{rad}^{11/10}$ (`Real.rpow`) | Every use needs `Real.rpow_le_rpow` + positivity side goals; raising to powers needs `Real.rpow_mul`. | Faithful but friction at the point of use. |
| V3: hybrid $\mathbb N$-constant with `rpow` exponent | Combines both frictions. | Avoid. |

V1 is strictly weaker than full $(ABC)$ (one instance), so a theorem
conditional on V1 is the *stronger* formalization result. The bridge
$(ABC)\Rightarrow V1$ below quarantines all `rpow` work in one optional
lemma. `[PROVED paper]` (comparison)

**Theorem (paper).** $AbcPow10\Rightarrow\exists P_0\,\forall n\ge P_0$
(in particular every prime $p\ge P_0$), $\exists q$ prime, $q>n$,
$q\mid4^n-k$, for every fixed $k\ne0$.

*Proof.* Steps 1–6 of §2 verbatim (they use no form of $abc$). Apply
$AbcPow10$ to $(a,b,c)$ from Step 4 and use Step 6:
$(c)^{10}\le C_0\,\mathrm{rad}(abc)^{11}\le C_0(2K\cdot
\mathrm{primorial}(p))^{11}$ in $\mathbb N$. Cast to $\mathbb R$ and take
$\log$ (`Real.log_le_log`, `Real.log_pow`, `Real.log_mul`; positivity
from $0<C_0$, $K\ge1$, $c>0$, $\mathrm{primorial}(p)>0$), with Step 4 in
the form $4^p\le cK$ so $\log c\ge p\log4-\log K$, and
$\theta(p)\le\frac65p$ for $p\ge P_\theta$ from PNT:
$10(p\log4-\log K)\le\log C_0+11(\log2+\log K)+\frac{66}{5}p$, i.e.
$p\delta\le A$ with
$$\delta:=10\log4-\tfrac{66}{5}>10(1.3862943606)-13.2
=0.662943606>0,\qquad A:=\log C_0+11\log2+21\log K$$
($10\cdot\frac65\cdot11=132$, and $11\log K+10\log K=21\log K$;
$\delta=10\delta_0$ for §2's $\delta_0$). Choose $P_1\in\mathbb N$ with
$(P_1:\mathbb R)>A/\delta$ (`exists_nat_gt`); for $p\ge\max(P_1,P_\theta)$
plus the Step 1 threshold this contradicts smoothness. $\square$
`[PROVED paper]`; `[NEEDS Lean: §5.1 theta lemma, Nat.cast_le/
exact_mod_cast, Real.log_pow/log_mul/log_le_log, Real.log_four_eq +
Real.log_two_gt_d9, exists_nat_gt]`

**Bridge $(ABC)\Rightarrow AbcPow10$ (paper).** `[PROVED paper]`
Apply $(ABC)$ at $\varepsilon=1/10$; put $C_1=\max(C,1)$; choose
$C_0\in\mathbb N$ with $(C_0:\mathbb R)>C_1^{10}$ (Archimedean /
`exists_nat_gt`). For a coprime triple, $c\le C_1 R^{11/10}$ with
$R=\mathrm{rad}(abc)\ge1$; raising to the 10th power (monotone on
$\mathbb R_{\ge0}$) and using $(R^{11/10})^{10}=R^{11}$ for $R\ge0$
(`Real.rpow_natCast` + `Real.rpow_mul`: $(R^{11/10})^{(10:\mathbb R)}
=R^{(11/10)\cdot10}$) gives $c^{10}\le C_1^{10}R^{11}\le C_0R^{11}$ in
$\mathbb R$, hence in $\mathbb N$ by casting. $\approx$25–40 lines;
optional — the main theorem should hypothesize $AbcPow10$ directly.
`[NEEDS Lean: Real.rpow_natCast, Real.rpow_mul, Real.rpow_le_rpow,
exists_nat_gt]` (Conversely $AbcPow10\Rightarrow(ABC)_{1/10}$ over
$\mathbb R$ by 10th roots; not needed downstream.)

## 4. Lean statements proposed (for a future module, not edited here)

```lean
def AbcConjecture : Prop :=            -- fidelity only; §3 bridge view
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

theorem exists_prime_gt_dvd_four_pow_sub_of_abcPow10 {k : ℤ} (hk : k ≠ 0)
    (habc : AbcPow10) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p.Prime →
      ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (4 : ℤ) ^ p - k

theorem omegaFour_pos_eventually_of_abcPow10 {k : ℤ} (hk : k ≠ 0)
    (habc : AbcPow10) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes k →
      0 < omegaFour k p
```

Recommended decomposition: prove the all-$n$ non-smoothness theorem
(no primality, no admissibility) first; derive both statements above as
corollaries (second via §5.4). `[PROVED paper]` (design)

## 5. Lean-proof outline: every step mapped to named lemmas

Imports (Phase 18 §6): `Mathlib.NumberTheory.LSeries.WeakPNT`,
`Mathlib.RingTheory.Radical.NatInt`,
`Mathlib.Analysis.Complex.ExponentialBounds`, plus the project bridge
module. All Mathlib names below were `#check`-verified this session
(§7); signatures quoted are the elaborated ones.

### 5.1 PNT $\theta$-bound (paper Step 8 input) `[COMPILED-SCRATCH]`

Use the $\mathbb N$-form avoiding floors:
`Nat.tendsto_log_primorial_div_atTop :
Tendsto (fun n => Real.log ↑(primorial n) / ↑n) atTop (𝓝 1)`
(`WeakPNT.lean`); `primorial` is root-namespace (`Primorial.lean:37`).
(The $\theta$-form `Chebyshev.theta_eq_log_primorial :
θ x = log ↑(primorial ⌊x⌋₊)` exists but the floor is pure friction
here; `Chebyshev.theta_le_log4_mul_x` is the borderline elementary
bound and must not be used.) The following compiled verbatim (exit 0):

```lean
theorem eventually_log_primorial_le : ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
    Real.log (primorial p) ≤ (6 / 5) * (p : ℝ) := by
  have h := Nat.tendsto_log_primorial_div_atTop.eventually_lt_const
    (show (1 : ℝ) < 6 / 5 by norm_num)
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp (h.and (Filter.eventually_gt_atTop 0))
  refine ⟨max P 1, fun p hp => ?_⟩
  obtain ⟨hdiv, hp0⟩ := hP p (le_trans (le_max_left P 1) hp)
  have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  exact ((div_lt_iff₀ hp0R).mp hdiv).le
```

Lemmas: `Filter.Tendsto.eventually_lt_const` (`v<u → Tendsto f l (𝓝 v)
→ ∀ᶠ a in l, f a < u`), `Filter.eventually_atTop`, `div_lt_iff₀`.
`[PROVED paper]` for the math; `[COMPILED-SCRATCH]` for this code.

### 5.2 Radical helpers `[COMPILED-SCRATCH]`

Name trap: write `UniqueFactorizationMonoid.radical n` in full. Verified
API: `Nat.radical_eq_prod_primeFactors`, `Nat.radical_pos`,
`Nat.radical_le_self_iff : radical n ≤ n ↔ n ≠ 0`,
`Nat.radical_dvd_iff (hk : k ≠ 0) : radical n ∣ k ↔
n.primeFactors ⊆ k.primeFactors`, `Nat.mem_primeFactors`,
`primeFactors_primorial : (primorial n).primeFactors = n.primesLE`,
`primorial_pos`, `primorial_ne_zero`, `Nat.le_of_dvd` (needs `Nat.`
prefix absent `open Nat`).

```lean
theorem radical_four_pow {p : ℕ} (hp : p ≠ 0) :
    UniqueFactorizationMonoid.radical ((4 : ℕ) ^ p) = 2 := by
  have h4 : (4 : ℕ) ^ p = 2 ^ (2 * p) := by
    rw [pow_mul]; norm_num
  rw [Nat.radical_eq_prod_primeFactors, h4,
    Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
  simp

theorem radical_le_primorial_of_subset {n p : ℕ}
    (h : n.primeFactors ⊆ Nat.primesLE p) :
    UniqueFactorizationMonoid.radical n ≤ primorial p := by
  apply Nat.le_of_dvd (primorial_pos p)
  rw [Nat.radical_dvd_iff (primorial_ne_zero p), primeFactors_primorial]
  exact h
```

(`Nat.primeFactors_prime_pow` takes `Nat.Prime`, not `_root_.Prime`.)
Both compiled verbatim (exit 0) together with §5.1. `[COMPILED-SCRATCH]`

### 5.3 Sign cases / natAbs helpers (paper Steps 1, 3) `[COMPILED-SCRATCH]`

```lean
theorem natAbs_four_pow_sub_of_nonneg {k : ℤ} {p : ℕ} (hk : 0 ≤ k)
    (hK : k.natAbs ≤ 4 ^ p) :
    ((4 : ℤ) ^ p - k).natAbs = 4 ^ p - k.natAbs := by
  have hcast : ((4 : ℤ) ^ p - k) = ((4 ^ p - k.natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sub hK]
    push_cast
    rw [abs_of_nonneg hk]
  rw [hcast, Int.natAbs_natCast]

theorem natAbs_four_pow_sub_of_neg {k : ℤ} {p : ℕ} (hk : k < 0) :
    ((4 : ℤ) ^ p - k).natAbs = 4 ^ p + k.natAbs := by
  have hcast : ((4 : ℤ) ^ p - k) = ((4 ^ p + k.natAbs : ℕ) : ℤ) := by
    push_cast
    rw [abs_of_neg hk]
    ring
  rw [hcast, Int.natAbs_natCast]
```

Both compiled (exit 0). One real friction point found and fixed in
scratch: after `push_cast`, `↑k.natAbs` is already displayed as `|k|`,
so rewrite `abs_of_nonneg`/`abs_of_neg` — a second
`Int.natCast_natAbs` rewrite fails. (Phase 18 flagged this whole area
R1; with these two helpers proved, residual risk is assembly glue, not
the cast identities.) Discharging `hK` for large $p$: `Nat.lt_two_pow_self`,
`Nat.pow_le_pow_left`. $N\ne0$ then from `natAbs_four_pow_sub_*` +
positivity. `[COMPILED-SCRATCH]` helpers; `[NEEDS Lean]` assembly.

### 5.4 Smoothness $\Rightarrow$ subset $\Rightarrow$ $\omega>0$ (paper Steps 2, §2.7 remark)

New helper (all-$p$ version, no admissibility): from
`hsmooth : ∀ q, q.Prime → (q:ℤ) ∣ (4:ℤ)^p - k → q ≤ p`, conclude
`((4:ℤ)^p - k).natAbs.primeFactors ⊆ Nat.primesLE p` via
`Nat.mem_primeFactors`, `Nat.mem_primesLE : p ∈ n.primesLE ↔ p ≤ n ∧
p.Prime`, and `(q:ℤ)∣N ↔ q∣N.natAbs` via `Int.natAbs_dvd_natAbs`
(`a.natAbs ∣ b.natAbs ↔ a ∣ b`) with `Int.natAbs_natCast`
(project usage of the simp form `Int.natCast_dvd`:
`Phase15HDBridge.lean:154`). Contrapositive direction (existence of
$q>p$ from failure of smoothness) is classical `push_neg` on paper;
in Lean prove the theorem by `by_contra` + `push_neg`.
`[NEEDS Lean: Int.natAbs_dvd_natAbs, Int.natAbs_natCast,
Nat.mem_primeFactors, Nat.mem_primesLE]` — names verified, glue to write.

$\omega$-corollary only: project lemmas (already in repo, read this
session) `omegaFour_eq_zero_iff_smooth`
(`hp : p ∈ admissibleFourPrimes k`, `hN : (4:ℤ)^p - k ≠ 0`;
`hN` discharged by §5.3 thresholds — without it the equivalence is
false, cf. $p=3,k=64$ red-team in Phase 17/18),
`not_dvd_ordFour_of_gt` (line 444), `mem_bigPrimeDivsFour_iff`
(line 149: `q ∈ bigPrimeDivsFour k p ↔ q.Prime ∧ p < q ∧ ¬q ∣ ordFour p
∧ (q:ℤ) ∣ (4:ℤ)^p - k`, needs `hN`), then `Finset.card_pos.mpr ⟨q, _⟩`
with `omegaFour` unfolded (`Phase15HDBridge.lean:460-474` pattern),
`Nat.pos_of_ne_zero`. `[NEEDS Lean: project lemmas above]`

### 5.5 Divided triple and lower bound (paper Steps 3–4)

Verified signatures (note positivity side-arguments): 
`Nat.coprime_div_gcd_div_gcd : 0 < m.gcd n → (m/m.gcd n).Coprime
(n/m.gcd n)`; `Nat.gcd_pos_of_pos_left (n) : 0 < m → 0 < m.gcd n`;
`Nat.gcd_le_right (m) : 0 < n → m.gcd n ≤ n` (and `gcd_le_left`);
`Nat.div_pos : b ≤ a → 0 < b → 0 < a/b` (implicit args — expect
`exact?`-style fixes, Phase 18 R4);
`Nat.add_div_of_dvd_right : c ∣ a → (a+b)/c = a/c + b/c` (one divisibility
suffices: rewrite with $a_0+b_0=c_0$);
`Nat.mul_div_cancel' : n ∣ m → n * (m/n) = m` (for $c\cdot g=c_0$).
Recommended helper: one lemma packaging
`0<a ∧ 0<b ∧ a+b=c ∧ Coprime a b ∧ 4^p ≤ c * K` (ℕ form avoids
`Real.log_div`: cast `4^p ≤ c*K` to ℝ, then `Real.log_le_log`,
`Real.log_pow`, `Real.log_mul` give $\log c\ge p\log4-\log K$).
`[NEEDS Lean: lemma names above; ~60–80 lines glue (Phase 18 est.)]`

### 5.6 Radical of divided triple (paper Steps 5–6)

Verified: `UniqueFactorizationMonoid.radical_mul_dvd :
radical (a*b) ∣ radical a * radical b` (unconditional — no
`IsRelPrime`/`Nat.Coprime` conversion needed, and no `radical_mul`
equality needed); `radical_dvd_radical : a ∣ b → b ≠ 0 → radical a ∣
radical b`; `Nat.le_of_dvd`, `Nat.radical_pos`, `mul_le_mul`, `gcongr`.
Chain: `radical (a*b*c) ∣ radical a * radical b * radical c ∣
radical a₀ * radical b₀ * radical c₀ ≤ 2*K*primorial p` (last step by
case on sign, §5.2/§5.3 helpers; mind associativity `(a*b)*c`).
`[NEEDS Lean: names above; divisibility-chain glue]`

### 5.7 Apply AbcPow10 (paper §3)

`obtain ⟨C₀, hC₀, hC₀le⟩ := habc`; apply to `(a,b,c)` from §5.5;
monotonicity in ℕ: `Nat.pow_le_pow_left : n ≤ m → ∀ i, n^i ≤ m^i`,
`mul_le_mul`. No casts, no `rpow`. `[NEEDS Lean: Nat.pow_le_pow_left,
mul_le_mul]`

### 5.8 Log contradiction (paper §3, Step 8)

Cast §5.7's inequality (`Nat.cast_le`/`exact_mod_cast`, `Nat.cast_pow`,
`Nat.cast_mul` via `push_cast`); then `Real.log_le_log`
($0<x\to x\le y\to\log x\le\log y$), `Real.log_pow`
($\log(x^n)=n\log x$), `Real.log_mul` (side goals `≠0` from
`Nat.cast_ne_zero`, `primorial_ne_zero`, $K>0$); insert §5.1 and §5.5:
goal becomes $p\delta\le A$ form. $\delta>0$:
`Real.log_four_eq : log 4 = 2 * log 2`,
`Real.log_two_gt_d9 : 0.6931471803 < log 2`, `linarith`.
Threshold $P_1$ from `exists_nat_gt : ∃ n:ℕ, x < ↑n`.
`[NEEDS Lean: names above; positivity side-goal bookkeeping]`

### 5.9 Assembly of $P_0$

$P_0:=\max(P_1,\max(P_\theta,\max(K{+}2,1)))$ (thresholds: §5.8, §5.1,
Step 1 via $4^p>K+1$, $\mathrm{rad}(4^p)$ needs $p\ge1$). Same max-pattern
as §5.1's compiled `max P 1`. `[PROVED paper]` (choice); glue `[NEEDS
Lean: omega]` (all several `le_max_*`/`le_trans`).

### 5.10 Hardest step — forecast

**Steps 5.5+5.6 interface (divided triple certificates feeding the
radical divisibility chain)** is the single most likely hard step in
Lean `[PROVED paper]` as an assessment, not a theorem: it is ~100
lines of small, interacting side goals (positivity of $g$, $a$, $b$;
$g\mid c_0$; $a+b=c$ through `Nat.add_div_of_dvd_right`; $b\ne0$
arguments to `radical_dvd_radical`; associativity of `a*b*c`; implicit
arguments of `Nat.div_pos`/`gcd_le_*`). Errors will be elaboration-level,
not mathematical. By contrast: the $\theta$-bound, radical-of-$4^p$,
radical-under-smoothness, and (new this session) both natAbs sign
identities are already `[COMPILED-SCRATCH]`; the log chain (§5.8) is
mechanical once §5.5 returns the ℕ form $4^p\le cK$. Residual risks:
`WeakPNT` import wall-time in `lake build` (oleans prebuilt; scratch
imports succeeded this session — budget, not blocker), and core-lemma
argument order (§5.5). Phase 18's R1 (sign-case translation) is
downgraded accordingly; its R3/R4 stand.

Est. total (unchanged from Phase 18): 250–400 lines for the main
conditional theorem over $AbcPow10$, +25–40 optional for the §3 bridge.
`[PROVED paper]` (estimate, following Phase 18 §5 table minus the now
compiled §5.3 helpers)

## 6. What is *not* claimed

$abc$ is open and assumed. The $\theta(p)\le\frac65p$ eventual bound
rests on PNT (in Mathlib), not on the borderline elementary
$\theta\le(\log4)x$ bound. No project Lean theorem is proved by this
note; §5 is an outline with five `[COMPILED-SCRATCH]` helpers, to be
implemented and verified by a full project build in a later phase
(lemma order §5.1 → §5.2 → §5.3 → §5.4 → §5.5/5.6 helpers → main theorem).

**Postscript (discovered after drafting, read-only).** A sibling file
`ProofGen/Erdos479/Phase19ABC.lean` (287 lines, untracked at time of
writing) already exists in the repo: its `AbcPow10` (lines 40–43) is
*identical* to §3's recommended statement (with
`open UniqueFactorizationMonoid`, hence unqualified `radical`), and it
contains `radical_four_pow`, a smoothness variant of §5.2's radical
bound, an exp-form of §5.1 (`exists_primorial_le_exp`), and
`omegaFour_pos_eventually_of_abcPow10` (line 102) matching §4's second
statement. This note makes no claim about that file's build status
(no project build was run by S3); the congruence is recorded so the
lead does not create a duplicate module.

## 7. Verification log (this session)

- **Reads:** Phase 18 file in full (§2.5/§4 at lines 286–398 of the
  audit's numbering as cited); Phase 17 §2.5 (lines 286–320);
  `Phase15HDBridge.lean` lines 50–119, 145–174, 440–519 (project
  signatures quoted in §5.4); `Phase9PrimePairConstruction.lean`
  lines 36–41 (`admissibleFourPrimes`).
- **Scratch 1** (`lake env lean`, temp file outside repo, imports
  `WeakPNT`, `Radical.NatInt`, `ExponentialBounds`, `Primorial`):
  `#check` of 48 names — all resolved with the signatures quoted in
  §5 (theta/primorial, radical API, gcd/div API, log API incl.
  `Real.log_four_eq`, `Real.log_two_gt_d9`, `exists_nat_gt`, rpow trio
  `Real.rpow_natCast/rpow_mul/rpow_le_rpow`, `Int.natAbs_dvd_natAbs`,
  etc.). Exit 0 after stripping a UTF-8 BOM from the file (tooling
  artifact, not a Lean error).
- **Scratch 2:** §5.1 + §5.2 helpers + both §5.3 natAbs helpers.
  First run: exit 1, exactly the two `push_cast`/`|k|` rewrite errors
  described in §5.3. After replacing the failing rewrites with
  `abs_of_nonneg`/`abs_of_neg`: **exit 0**, no errors. These five
  snippets are quoted verbatim in §5.1–§5.3.
- **Scratch 3:** `#check` of `Nat.pow_le_pow_left`, `pow_le_pow_left₀`,
  `Nat.sub_add_cancel`, `Nat.cast_sub`, `Finset.prod_dvd_prod_of_subset`,
  `abs_of_nonneg/neg`, `Nat.pos_of_ne_zero`, `Nat.cast_ne_zero`,
  `Nat.cast_le`, `mul_le_mul`, `Nat.le_add_right`, `Finset.card_pos` —
  all resolved as quoted. One deliberately probed non-existent name
  (`Real.rpow_pow_natCast`) unknown, as expected; it is **not** used
  anywhere above (the §3 bridge uses `rpow_natCast`+`rpow_mul`).
- No web search used. No project files edited; scratch files live in
  the session temp directory and are not part of the repo.
