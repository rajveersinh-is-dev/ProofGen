# Phase 19 (S5) — Red-Team Audit: $abc \Rightarrow$ eventual non-smoothness

**Scope.** Sole deliverable of this audit. No Lean files were edited and **no
`lake build` was run** (per assignment), so this is not an AGENTS.md §3
verification sign-off for any Lean theorem. Mathematical/logical audit of the
design in `research/phase18/PHASE18_ABC_FEASIBILITY.md` §§2–3 (radical API §2,
$abc$ statements §3), with the application sketch in its §4 read because that
is where the §§2–3 definitions are actually applied to the triple
$(4^p,|k|,N_p)$. Project definitions were inspected at source
(`Phase15HDBridge.lean:57-61,104-106,457-474,519-609`;
`Phase9PrimePairConstruction.lean:40-41`) and the Mathlib radical conventions
at `.lake/packages/mathlib/Mathlib/RingTheory/Radical/{Basic,NatInt}.lean`.
Finite evidence below is Python only (exact integer/factor arithmetic modeling
the definitions); it is not Lean verification, and the scratch-compile claims
in Phase 18 §7 were not re-run.

**Verdict meanings.** `CONFIRMED` = statement as written is mathematically
true (conditional on `AbcPow10` where stated) and the cited proof route is
sound, modulo formalization. `FALSE`/`UNSUPPORTED`/`SCOPE ERROR` are used for
the labelled variants/overclaims they attach to. Counts in the table count
the 18 primary rows once each; dropped-hypothesis variants mentioned in the
evidence are not double-counted.

## Executive summary

**Counts: 12 CONFIRMED, 2 SCOPE ERROR, 2 UNSUPPORTED, 2 FALSE, 0 CIRCULAR**
(18 rows).

**Top finding (coprimality trap).** The naive triple
$(4^p,|k|,N_p)$ — equivalently $(N_{nat},K,F)$ up to order — is **never**
coprime for even $k\ne0$: $2\mid 4^p$ and $2\mid K$, so
$\gcd(4^p,K)\ge2$ for *every* even $k$, i.e. for the entire target class.
Applying `AbcPow10` (§3.2 of Phase 18) to the undivided triple is therefore
invalid (its `Nat.Coprime a b` hypothesis fails), and no radical estimate can
rescue that application, because coprimality is a hypothesis of $abc$ itself,
not a proof convenience: $abc$ without coprimality is false
($a=b=2^{n-1},\ c=2^n$, $\operatorname{rad}(abc)=2$, $c\to\infty$).
Crucially, Phase 18 §4 steps 3–5 already contain the correct fix, and §§2–3
flag the key design point (§2.2: `radical_mul_dvd` is unconditional; coprimality
is needed *only* to apply $abc$): **divide all three terms by
$g=\gcd(X,Y)$** (details and constants in §2 below). With that division the
leading constants are unchanged: the loss is only the fixed-$k$ term
$\log K$ already budgeted in Phase 18's $A=\log C_0+11\log2+21\log K$.

| # | Audited statement | Verdict |
|---|---|---|
| R1 | Apply `AbcPow10` to the undivided triple $(4^p,K,N_p)$ for even $k$ | **SCOPE ERROR** |
| R2 | Phase 18 §4 fix: divide $(X,Y,Z)$ by $g=\gcd(X,Y)$ over all sign cases | **CONFIRMED** |
| R3 | Radical bound $\operatorname{rad}(X'Y'Z')\le\operatorname{rad}X\operatorname{rad}Y\operatorname{rad}Z$ unconditional | **CONFIRMED** |
| R4 | Constants: $(6/5)(1+1/10)=33/25<\log4$; $\delta=10\log4-66/5\approx0.663>0$ | **CONFIRMED** |
| R5 | $\theta$: eventual *upper* bound $\log(\mathrm{primorial}\,p)\le\frac65p$ from PNT | **CONFIRMED** |
| R6 | Sign-split triples ($k>0$: $(F{-}K,K,F)$; $k<0$: $(F,K,F{+}K)$) | **CONFIRMED** |
| R7 | Thresholds exclude $N=0$ ($4^p=k$), small $p$, smooth small cases ($\mathtt{hN}$, $p\ge K{+}1$) | **CONFIRMED** |
| R8 | Odd $k$ at base $4$ included in the theorem | **CONFIRMED** |
| R9 | Base-$2$ analogue of the argument ($2^p-k$, $\omega_{Two}$) | **FALSE** |
| R10 | `AbcPow10` quantifiers: $\exists C_0\,\forall a\,b\,c$, coprime only in $a,b$, $0<C_0$ | **CONFIRMED** |
| R11 | Bridge `AbcConjecture → AbcPow10` quantifier/rpow sketch (§3.4) | **CONFIRMED** (informal) |
| R12 | $\exists P_0\forall p\ge P_0,\ p$ admissible $\Rightarrow 0<\omegaFour\ k\ p$ (§4 shape) | **CONFIRMED** |
| R13 | Same $\omegaFour\ge1$ for all large odd primes, *via §4 as written* | **UNSUPPORTED** |
| R14 | $\omegaFour\ k\ p\ge1$ for all large integers $p$ (no primality) | **FALSE** |
| R15 | Core non-smoothness $P^+(4^p-k)>p$ for all large integers $p$ (no $\omega$ filter) | **CONFIRMED** |
| R16 | $abc\Rightarrow$ `Tendsto (mainFour k)` via Phase 15 packaging, no extra input | **UNSUPPORTED** |
| R17 | $abc\Rightarrow$ `HDPrimeHalf k` (both clauses) | **SCOPE ERROR** |
| R18 | Circularity in the planned chain (with inputs labelled) | **CONFIRMED** (none found) |

## 2. Coprimality and radical factorization (R1–R3)

### R1 — Naive triple: SCOPE ERROR

For even $k\ne0$ and any $p\ge1$, $\gcd(4^p,K)\ge2$ where $K=|k|$. In both sign
cases the undivided triple has a common factor in its first two summands:
$k>0$: $\gcd(F-K,K)=\gcd(F,K)\ge2$; $k<0$: $\gcd(F,K)\ge2$. `AbcPow10`
requires `Nat.Coprime a b` (Phase 18 §3.2, line 240), so the hypothesis cannot
be discharged. Python evidence: for every even $k\in[-60,60]\setminus0$ and
$p\in\{3,5,7\}$ (180 cases) $\gcd(4^p,|k|)\ge2$; for every odd $k$ in the same
range $\gcd=1$ (180 cases, which is why R8 holds).

The trap is specifically about *applying* $abc$, not about bounding the
radical: $abc$ without coprimality is false (powers of two, §0 above), so
"just use $\operatorname{rad}(abc)\le\operatorname{rad}a\operatorname{rad}b
\operatorname{rad}c$-style bounds" does not waive the precondition.

### The exact fix (Phase 18 §4 steps 3–5) — R2 CONFIRMED

Write $F=4^p$ (in $\mathbb N$), $K=k.natAbs>0$, and prove $K<F$ first
(threshold $p\ge K+1$, see R7). Set

- $k>0$: $(X,Y,Z)=(F-K,\ K,\ F)$, so $N_{nat}=X$;
- $k<0$: $(X,Y,Z)=(F,\ K,\ F+K)$, so $N_{nat}=Z$,

in both cases $X>0$, $Y=K>0$, $X+Y=Z$, $F\le Z$ (equality iff $k>0$).
Put $g=\gcd(X,Y)>0$ and $(X',Y',Z')=(X/g,Y/g,Z/g)$. Then:

1. $X',Y'>0$ (`Nat.gcd_le_left/right` with $X,Y>0$, `Nat.div_pos`);
2. $X'+Y'=Z'$ ($g\mid X+Y=Z$);
3. `Nat.Coprime X' Y'` (`Nat.coprime_div_gcd_div_gcd`) — this is exactly the
   `AbcPow10` precondition; pairwise coprimality then follows from the sum;
4. $Z'\cdot g=Z$ and $g\le Y=K$, hence $F\le Z\le KZ'$, i.e.
   $\log Z'\ge p\log4-\log K$;
5. $\operatorname{rad}(X'Y'Z')\mid\operatorname{rad}X'\operatorname{rad}Y'
   \operatorname{rad}Z'\mid\operatorname{rad}X\operatorname{rad}Y
   \operatorname{rad}Z\le 2\cdot K\cdot\mathrm{primorial}\,p$ under the
   smoothness assumption (R3 below);
6. apply `AbcPow10` to $(X',Y',Z')$.

**Constants do not change.** Leading coefficients are untouched:
$10\log4\,p$ on the left vs $11\cdot\frac65p$ on the right (R4). The division
costs only fixed-$k$ constants: $g\le K$ contributes $10\log K$ and
$\operatorname{rad}K\le K$ contributes $11\log K$ — together the
$21\log K$ in $A$ — plus $11\log2$ from $\operatorname{rad}(4^p)=2$ and
$\log C_0$. Since $k$ is fixed before $P_0$ is chosen, $A$ is a finite
constant and $P_1>A/\delta$ exists. The alternative Phase 17 §2.5 division by
$g_0=2^{v_2(k)}$ also works for large $p$ (then $v_2(N_p)=v_2(k)$ and all
three terms are pairwise coprime after dividing by $g_0\le K$), with identical
constant accounting, but it needs extra $2$-adic valuation lemmas; the
$\gcd(X,Y)$ version needs none and is the right formalization choice. Note
$g=\gcd(F,K)=2^{\min(2p,v_2(K))}$ mathematically, but the proof never needs
this identification.

Python structural check of the divided triple: 240 cases
($0<|k|\le40$, $p\in\{3,5,7\}$): positivity, sum, coprimality,
$F\le Z'\cdot K$, and $\operatorname{rad}(X'Y'Z')\le
\operatorname{rad}X\operatorname{rad}Y\operatorname{rad}Z$ in all 240;
in the 10 $p$-smooth cases among them also
$\operatorname{rad}(X'Y'Z')\le2K\cdot\mathrm{primorial}\,p$.

### R3 — Radical bound direction CONFIRMED

`UniqueFactorizationMonoid.radical_mul_dvd`
(`Radical/Basic.lean:333`, inspected): $\operatorname{rad}(a b)\mid
\operatorname{rad}a\cdot\operatorname{rad}b$ **unconditionally** — correct
direction for an upper bound on $\operatorname{rad}(abc)$. Equality
(`radical_mul`, `Basic.lean:317`) needs `IsRelPrime`; claiming equality for
the *undivided* triple is false, e.g. $(X,Y,Z)=(54,10,64)$:
$\operatorname{rad}(XYZ)=30$ but
$\operatorname{rad}X\operatorname{rad}Y\operatorname{rad}Z=120$.
Phase 18 §2.2 states this design point correctly (lines 169–174): divisibility
suffices on the radical side; coprimality is only the $abc$ precondition.
(After division the triple is pairwise coprime, so equality holds there too,
but the proof rightly uses only $\mid$/$\le$.) Also confirmed from source:
$\operatorname{rad}0=1$ (`Basic.lean:146`), $\operatorname{rad}n=
\prod_{q\in n.\mathrm{primeFactors}}q$ (`NatInt.lean:50`),
$0<\operatorname{rad}n$ for all $n$ (`NatInt.lean:53`), and
$\operatorname{rad}n\le n\iff n\ne0$ (`NatInt.lean:69`) — see R7 for why the
$0$-convention does not rescue the degenerate case. The primorial bound
$\operatorname{rad}(N_{nat})\le\mathrm{primorial}\,p$ under smoothness
(Phase 18 §2.3, `radical_dvd_iff` + `primeFactors_primorial`) is sound, as is
$\operatorname{rad}(4^p)=2$ for $p\ne0$ (false at $p=0$: $\operatorname{rad}1=1$;
the $p\ne0$ side condition is discharged by $P_0\ge1$/admissibility $2<p$).

## 3. Constants and $\theta$ (R4, R5, R9)

### R4 — Margin CONFIRMED

$(6/5)(1+1/10)=(6/5)(11/10)=33/25=1.32<\log4=1.3862943611\ldots$, margin
$0.0662943611\ldots$ In the $\times10$ form used by `AbcPow10`:
$\delta=10\log4-66/5=0.6629436111\ldots>0$; Phase 18's derivation from
`Real.log_two_gt_d9` ($0.6931471803<\log2$, doubled to $1.3862943606<\log4$,
giving $\delta>0.662943606$) has the correct direction (a *lower* bound on
$\log2$ lower-bounds $\delta$). The $A$-arithmetic also checks:
$10(p\log4-\log K)\le\log C_0+11(\log2+\log K)+\frac{66}{5}p$ rearranges to
$p\delta\le A$ with $A=\log C_0+11\log2+21\log K$ ($11\log K$ from the radical
side, $10\log K$ from $Z'\ge F/K$). No factor-of-$(1+\varepsilon)$ slip: the
$11/10$ is already absorbed into the integer exponents $10$/$11$.

### R5 — Theta direction and form CONFIRMED

What is needed is an **upper** bound $\log(\mathrm{primorial}\,p)\le\frac65p$
eventually, and that is exactly what
`Nat.tendsto_log_primorial_div_atTop` ($\log(\mathrm{primorial}\,n)/n\to1$)
gives via `eventually_lt_const` at $6/5$ (Phase 18 §1.3; the argument is
correct as written, including the $p>0$ guard for `div_lt_iff₀`).
A lower bound on $\theta$ would be useless here — the proof never needs one.
Phase 18 §1.1 is also right that the elementary
$\theta(x)\le(\log4)x$ (`theta_le_log4_mul_x`) is exactly borderline and fails
after the $(1+\varepsilon)$ factor. Python sanity (not proof):
$\log(\mathrm{primorial}\,p)/p\le0.903$ for all $p\le100$
(max at $p=73$: $0.9024$).

### R9 — Base-2 analogue FALSE

Transplanting to $2^p-k$ ($\omega_{Two}$, `HDPrimeHalfTwo`) reverses every
inequality: $\log2=0.6931\ldots<1<(1+\varepsilon)\cdot1$ for all
$\varepsilon>0$, and with the §1.3 constant $(6/5)(11/10)=1.32>\log2$.
So $abc$ applied to the base-2 triple gives $2^p\le C\,e^{(1+\varepsilon)p}$-type
bounds with the wrong direction and no contradiction for any $\varepsilon>0$.
(Precision note: this falsifies the *argument/inequality* $(6/5)(1+\varepsilon)
<\log2$ and any claim that this route yields base-2 non-smoothness; it does not
disprove the material implication $abc\Rightarrow P^+(2^p-k)>p$, which this
route simply cannot reach.)

## 4. Signs, ranges, degenerate and small cases (R6–R8)

### R6 — Sign-split triples CONFIRMED, with one ordering trap

$k>0$: $(X,Y,Z)=(F-K,K,F)$, $N_{nat}=F-K=X$ via `Nat.cast_sub` — valid only
after $K\le F$ is proved (R7); in $\mathbb N$, $F-K$ truncates to $0$ if
$K>F$, so the cast identity must come *after* the threshold lemma.
$k<0$: $(X,Y,Z)=(F,K,F+K)$, $N=F-(-K)=F+K=Z$ as a positive integer, no
truncation issue; $F\le Z$ is `Nat.le_add_right`. In both cases $F\le Z$,
$Z>0$, and the smooth term is $X$ resp. $Z$ — the radical bound
$\operatorname{rad}X\operatorname{rad}Y\operatorname{rad}Z\le2K\cdot
\mathrm{primorial}\,p$ follows in each case (the $k>0$ case needs one
commutative rearrangement of the three factors, as Phase 18 notes).

### R7 — Degenerate $4^p=k$ / $N=0$ and small $p$ CONFIRMED as planned

Realizable failures of the dropped-threshold variants: $(p,k)=(3,64)$ is
admissible with $4^3-64=0$; `primeFactors 0 = ∅`, so $\omegaFour=0$ and
$\operatorname{rad}0=1$ (Mathlib convention, `Basic.lean:146`). The smoothness
equivalence `omegaFour_eq_zero_iff_smooth` (`Phase15HDBridge.lean:457-459`) is
**false** without its `hN : (4:ℤ)^p-k\ne0` hypothesis: at $(3,64)$ the left
side holds ($\omega=0$) but every prime divides $0$, so $q\le3$ fails at
$q=5$. Likewise $(3,10)$ ($4^3-10=54=2\cdot3^3$, smooth, admissible,
$\omega=0$) and $(3,-32)$ ($96=2^5\cdot3$) show the *eventual* threshold is
essential; a Python scan found 24 admissible $\omega=0$ cases with
$p\le13$, $|k|\le80$.

Phase 18 §4 step 1 discharges all of this before it is needed:
$p\ge K+1\Rightarrow K<p<2^p\le4^p$ (`Nat.lt_two_pow_self`), hence $K<F$,
$X>0$, and $N\ne0$ in both sign cases — three guards that the
$\operatorname{rad}0=1$ convention cannot substitute for (the $abc$ triple
needs $X>0$; `radical_le_self_iff` fails at $0$; the smoothness lemma needs
`hN`). Small cases $p=0,1,2$: $p=0$ breaks $\operatorname{rad}(4^p)=2$
(R3); $p=2$ is never admissible ($2<p$ fails) and has `ordFour 2 = 0` junk
(see R14); all are excluded by $P_0\ge1$ plus admissibility in the stated
theorem. Dropping `hk : k ≠ 0` is also fatal ($k=0$: $4^p$ is $2$-smooth,
$\omega=0$, and $Y=K=0$ violates $0<b$ in `AbcPow10`).

### R8 — Odd $k$ at base 4 CONFIRMED

The theorem is stated for all $k\ne0$ and the proof never uses parity of $k$:
odd $K$ even simplifies matters ($\gcd(4^p,K)=1$, so $g=1$ in the $k<0$ case
and $g=\gcd(F-K,K)=\gcd(F,K)=1$ for $k>0$). This includes $k=\pm1$, where
`admissibleFourPrimes k` is finite (`Phase9PrimePairConstruction.lean:383-461`):
the eventual statement is then vacuous for large $p$ and the proof by
contradiction still goes through for any hypothetical admissible $p\ge P_0$.
No scope problem — but see R13/R16 for what does *not* follow for such $k$.

## 5. `AbcPow10` quantifiers (R10, R11)

### R10 — Statement shape CONFIRMED

`AbcPow10` (Phase 18 §3.2): $\exists C_0{:}\mathbb N,\ 0<C_0\land\forall a\,b\,c,
\ 0<a\to0<b\to a+b=c\to\mathrm{Coprime}\ a\,b\to
c^{10}\le C_0\cdot\operatorname{rad}(a b c)^{11}$.

- **Order is correct and load-bearing:** $C_0$ is quantified *before* the
  triples (uniform in $a,b,c$), matching $abc$'s $\forall\varepsilon\,
  \exists C\,\forall$ triples. The swapped order $\forall$ triples
  $\exists C_0$ would be trivially satisfiable per-triple and useless (the
  threshold $P_1>A/\delta$ would depend on the triple itself — circular).
- $0<c$ need not be assumed: $c=a+b$ with $a,b>0$. Pairwise coprimality beyond
  `Coprime a b` need not be assumed: for $a+b=c$,
  $\gcd(a,c)=\gcd(a,b)$ and $\gcd(b,c)=\gcd(a,b)$.
- $0<C_0$ is logically redundant (a witness with $C_0=0$ is impossible since
  admissible triples exist, e.g. $(1,1,2)$) but harmless and convenient for
  `Real.log_mul` side conditions. No weakening/strengthening issue.
- Fixing $\varepsilon=1/10$ inside the definition is legitimate: this is the
  single-$\varepsilon$ instance of $abc$, so `AbcPow10` is weaker than
  `AbcConjecture` and a theorem conditional on it is the stronger
  formalization result, as Phase 18 §3.3 says. The main theorem's binders
  $\{k\}(hk)(habc):\exists P_0\ldots$ also have the right order: $P_0$ may
  depend on the fixed $k$ and on $\langle C_0,h_{C_0}\rangle$ unpacked from
  `habc` inside the proof.

The full form (§3.1) likewise has the standard quantifier order
$\forall\varepsilon>0\,\exists C\,\forall$ triples, with `(·)^{1+ε}` read as
`Real.rpow` and $C\in\mathbb R$ unrestricted (any witness must in fact be
positive, by evaluating at $(1,1,2)$; the bridge's `max(C,1)` handles this).

### R11 — Bridge sketch CONFIRMED (informal)

`AbcConjecture → AbcPow10` at $\varepsilon=1/10$: take $C_1=\max(C,1)$,
$C_0\in\mathbb N$ with $(C_0:\mathbb R)>C_1^{10}$ (`exists_nat_gt`), raise
$c\le C_1 R^{11/10}$ to the 10th power (monotone on nonnegatives;
$(R^{11/10})^{10}=R^{11}$ for $R\ge0$ via `Real.rpow_mul`/`rpow_natCast`),
then use $C_1^{10}R^{11}\le C_0R^{11}$. One detail the sketch elides but which
is available: multiplying the strict inequality $C_1^{10}<(C_0:\mathbb R)$ by
$R^{11}$ needs $R^{11}\ge0$ (true; $R$ is a cast) and gives $\le$ after
multiplication — and $R=\operatorname{rad}(abc)\ge1$ always
(`Nat.radical_pos`, including $R=1$ cases). Quantifier flow is correct.
This bridge is explicitly *not* compiled in Phase 18; the recommendation to
assume `AbcPow10` directly in the main theorem avoids the only fiddly
`rpow` step and is endorsed.

## 6. Admissibility scope (R12–R15)

### R12 — Stated theorem shape CONFIRMED

$\exists P_0\,\forall p\ge P_0,\ p\in\mathrm{admissibleFourPrimes}\,k
\Rightarrow0<\omegaFour\ k\ p$ is the right shape: it is exactly what the
Phase 15 packaging consumes (after the benign conversion $B_0:=P_0$:
$p>B_0\Rightarrow p\ge P_0$; using $B_0=P_0-1$ in $\mathbb N$ also works but
$B_0:=P_0$ avoids the subtraction edge — a conversion step to make explicit,
not a quantifier error). Admissibility enters the proof only through
`omegaFour_eq_zero_iff_smooth`, whose filter-redundancy step
(`not_dvd_ordFour_of_gt`: $\mathrm{ord}_p(4)\mid(p-1)/2<p<q$) needs it.

### R15 — Non-smoothness needs no admissibility CONFIRMED

Steps 1–8 of Phase 18 §4 prove more than R12 in one direction: for fixed
$k\ne0$ and **all** sufficiently large integers $p$ (prime or not),
$P^+(4^p-k)>p$. Nothing in the primorial bound, the triple construction, or
the log contradiction uses primality or the order-equality admissibility
condition; only the translation "non-smooth $\Rightarrow\omegaFour\ge1$"
does.

### R13 — All large odd primes, via §4 as written UNSUPPORTED

Mathematically the stronger statement is also true under $abc$: for odd prime
$p$, `orderOf_four_dvd_half` (`Phase12SupplyEquivalence.lean:42-54`, needs
only $p$ prime, $p\ne2$) gives $\mathrm{ord}_p(4)\mid(p-1)/2<p<q$, so the
$q\nmid d_p$ filter in `bigPrimeDivsFour` is redundant and R15 yields
$\omegaFour\ge1$ for all large odd primes. But §4 as written routes through
`omegaFour_eq_zero_iff_smooth`, which demands full admissibility
($p\nmid k$ and $\mathrm{orderOf}\,k=\mathrm{orderOf}\,4$ are unused by the
abc argument). So the all-odd-primes version needs a new smoothness helper
with hypotheses ($p$ prime, $2<p$, $N\ne0$) — a small, worthwhile addition,
but it is not proved by the plan as written. (The prime $p=2$ must stay
excluded: `ordFour 2 = 0`, see R14.)

### R14 — All large integers $p$ FALSE for $\omegaFour$

For every even $p>1$, $\omegaFour\ k\ p=0$ identically: if
$(4:\mathrm{ZMod}\,p)^n=1$ for some $n\ge1$ then $p\mid4^n-1$, impossible for
even $p$ and odd $4^n-1$; hence `orderOf (4 : ZMod p) = 0` (junk convention),
every $q$ divides $0$, and the filter in `bigPrimeDivsFour`
(`Phase15HDBridge.lean:57-58`) deletes everything. Concrete: $p=4,k=10$,
$4^4-10=246=2\cdot3\cdot41$ has the prime factor $41>4$, yet
$\omegaFour\ 10\ 4=0$. Python modeled check: no $n\le200$ with
$4^n\equiv1\pmod p$ for $p\in\{2,4,6,8,10,12,20,30\}$, modeled
$\omegaFour\ 10\ p=0$ in each case (including $p=12$, where $4^{12}-10$ has
prime factors $37,311>12$ — all filtered). So no $P_0$ can work without a
primality/oddness restriction. (For odd composite $p$ the filter is again
redundant since $\gcd(4,p)=1$ gives $0<\mathrm{ord}_p(4)\mid\varphi(p)<p<q$;
even $p$ is the sole junk regime.)

## 7. Downstream HD chain and circularity (R16–R18)

The existing packaging (`Phase15HDBridge.lean:600-609`) proves, in Lean,
$$\big[\forall p>B_0\ \text{admissible},\ \omegaFour\ k\ p\ge1\big]\ +\ 
\big[\textstyle\sum_{p\le X,\,p\ \mathrm{adm}}1/\varphi(d_p)\to\infty\big]
\ \Rightarrow\ \mathrm{mainFour}\ k\to\infty,$$
via `sumInvTotientFour_le_mainFour_add_prefix` (lines 552–596). And
`HDPrimeHalf k` (`Phase15HDBridge.lean:104-106`) is the conjunction of that
divergence with the independent clause
$\exists X_0\forall X\ge X_0,\ \mathrm{errSumFour}\ k\ X\le\frac12\,
\mathrm{mainFour}\ k\ X$.

### R16 — $abc\Rightarrow$ divergence, alone UNSUPPORTED

Conditional on `AbcPow10`, R12 supplies the first bracket; the second —
divergence of $S(X)=\sum 1/\varphi(d_p)$ over admissible $p$ (`hS`) — is a
separate analytic input about the distribution of orders $d_p$, which no
step of the abc argument touches. It is essential, not decorative:
$\omega\ge1$ gives $S\le M+\text{const}$ (the wrong direction to conclude
$M\to\infty$), and concretely for $k=1$ admissibles are finite
(`Phase9PrimePairConstruction.lean:395-408`), $S$ and $M$ are eventually
constant, R12 holds vacuously, yet `Tendsto mainFour` is false. The reverse
route ($hS$ from $M\to\infty$) would also be unsupported: $\omega$ has no
upper bound, so $M=\sum\omega/\varphi$ diverging does not imply $S$
diverges.

### R17 — $abc\Rightarrow$ `HDPrimeHalf` SCOPE ERROR

Full overclaim, two missing inputs: `hS` (R16) and the error-half clause.
Nothing in $abc$ controls the character sums defining `errFour`; the
orthogonality bound gives $\mathrm{main}-\mathrm{err}\le\nu$, which does not
imply $\mathrm{err}\le\frac12\mathrm{main}$. To Phase 18's credit, its §4
target (lines 283–287) claims only R12 and never packages `HDPrimeHalf`; the
scope error arises only if a downstream write-up upgrades R12 to `HDPrimeHalf`
without adding `hS` and the err-half clause as explicit hypotheses.

### R18 — No circularity when inputs are labelled CONFIRMED

`AbcPow10` is an explicit hypothesis (not derived from the conclusion, and
not $abc$-equivalent — it is strictly the $\varepsilon=1/10$ instance);
$hS$ and the err-half clause, if added, must remain explicit hypotheses of
their theorems. The tempting loop — assume `HDPrimeHalf` (which contains
$M\to\infty$) to get $hS$, then claim $abc\Rightarrow$ `HDPrimeHalf` — would
be circular and is the one packaging move to avoid.

## 8. Python evidence summary (finite checks only)

| Check | Range/model | Result |
|---|---|---|
| Constants | exact fractions/`math.log` | $(6/5)(11/10)=33/25=1.32<\log4$; $\delta=0.6629436111\ldots$; base-2 margin negative ($1.32>\log2$) |
| $\theta$ sanity | $p\le100$ | $\log\mathrm{primorial}(p)/p\le0.9024$ (max at $p=73$) |
| Naive gcd | even/odd $k$, $\|k\|\le60$, $p\in\{3,5,7\}$ | even: $\gcd(4^p,\|k\|)\ge2$ in 180/180; odd: $=1$ in 180/180 |
| Divided triple | $0<\|k\|\le40$, $p\in\{3,5,7\}$ | 240/240 structural checks pass; 10 smooth cases satisfy the $2K\cdot\mathrm{primorial}$ bound |
| Degenerate/smooth | named cases + scan $p\le13,\|k\|\le80$ | $(3,64)$: $N=0$, $\omega=0$; $(3,10),(3,-32)$ smooth, $\omega=0$; 24 admissible $\omega=0$ cases |
| Even-$p$ junk | $p\in\{2,4,6,8,10,12,20,30\}$ | no $4^n\equiv1\;(n\le200)$; modeled $\omegaFour\ 10\ p=0$ throughout (e.g. $p=4$: factor $41>4$ filtered) |
| Radical equality trap | $(54,10,64)$ | $\operatorname{rad}(XYZ)=30<120=\prod\operatorname{rad}$ |

## 9. Bottom line — what must be respected in formalization

1. **Divide the triple by $g=\gcd(X,Y)$ (all three terms) before applying
   `AbcPow10`** — the undivided triple is never coprime for even $k$ (R1/R2).
   Constants are unchanged apart from the already-budgeted fixed-$k$ term
   $21\log K$ in $A$.
2. Prove $K<4^p$ (threshold $p\ge K+1$) **before** `Nat.cast_sub`, $X>0$, and
   the `hN` needed by `omegaFour_eq_zero_iff_smooth`; keep $p\ne0$ for
   $\operatorname{rad}(4^p)=2$ (R6/R7/R3).
3. Keep the quantifier shapes exactly: $\exists C_0\forall$ triples in
   `AbcPow10`; $\exists P_0\forall p\ge P_0$ admissible in the main theorem;
   convert to the packaging's $p>B_0$ form with $B_0:=P_0$ downstream
   (R10/R12).
4. Do **not** claim: $\omegaFour\ge1$ for all large integers $p$ (even-$p$
   junk, R14), for $p=2$, or any base-2 analogue from this argument (R9).
   The all-odd-primes strengthening (R13) is true under $abc$ but needs its
   own smoothness helper — optional, not free.
5. Do **not** claim `HDPrimeHalf` or main-term divergence from $abc$ alone:
   add $hS$ (`Tendsto sumInvTotientFour`) for the divergence clause and the
   err-half estimate as separate explicit inputs (R16–R18). Phase 18 §4's
   stated target (R12) is correctly scoped and, with fix 1–2 respected,
   sound.
