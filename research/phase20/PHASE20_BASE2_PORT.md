# Phase 20 (S2) — Base-2 Port Audit: `omegaFour_pos_eventually_of_abcPow10` $\to$ `omegaTwo_pos_eventually_of_abcPow10`

**Deliverable.** This audit only. No repo `.lean` files were written or edited.
Scratch checks were stdin-only (§8).

**Inputs read.**

- `ProofGen/Erdos479/Phase19ABC.lean` (299 lines; main theorem
  `omegaFour_pos_eventually_of_abcPow10`, lines 102–297).
- `ProofGen/Erdos479/Phase16HDBridgeTwo.lean` (736 lines; `ordTwo` line 168,
  `bigPrimeDivsTwo` lines 177–178, `omegaTwo` line 181,
  `mem_bigPrimeDivsTwo_iff` lines 265–275, `not_dvd_ordTwo_of_gt`
  lines 565–575, `omegaTwo_eq_zero_iff_smooth` lines 580–597).
- `admissibleTwoPrimes` is **not** defined in the Phase 16 file: it is
  `ProofGen/Erdos479/Phase15OddSupply.lean:112-114`, imported via
  `Phase16OddInfinitude.lean:3` (`public import ...Phase15OddSupply`), which
  `Phase16HDBridgeTwo.lean:3` imports.
- Base-4 counterparts for comparison: `admissibleFourPrimes`
  (`Phase9PrimePairConstruction.lean:40-41`), `bigPrimeDivsFour`/`omegaFour`
  (`Phase15HDBridge.lean:57-61`), `omegaFour_eq_zero_iff_smooth`
  (`Phase15HDBridge.lean:457-459`).

## 0. Verdict

> **Verdict: CONSTANT-FAILURE.**
> The direct port of `Phase19ABC.lean` from base $4$ to base $2$ is
> **not portable**. Every mechanical step ports verbatim (§4), but the
> closing constant has the wrong sign:
> $$\delta_2 := 10\log 2-\tfrac{66}{5} = 6.9315\ldots-13.2 = -6.2685\ldots < 0
> \qquad\text{vs.}\qquad
> \delta_4 := 10\log 4-\tfrac{66}{5} = +0.6629\ldots > 0.$$
> The Lean line `have hδ : 0 < 10 * Real.log 2 - 66 / 5` is **false**
> (scratch-proved negation, §8), and the final contradiction collapses:
> the ported proof derives only $p\,\delta_2 \le A$ with $\delta_2<0$,
> which holds trivially for all large $p$.
>
> No choice of $\varepsilon\ge 0$ in abc and no sharpening of the
> primorial bound $\theta(p)\le cp$ can rescue this route: the route
> needs $(1+\varepsilon)c < \log 2 \approx 0.6931$, but PNT forces
> $c>1$ for every eventually-valid bound and abc forces $1+\varepsilon>1$,
> so the left side exceeds $1>\log 2$ (§5–§6). Even the idealised limits
> $\varepsilon\to0^+$, $c\to1^+$ fail by a margin of $\approx 0.307$.
>
> **Status of the proposition itself** (distinct from the port):
> `omegaTwo_pos_eventually_of_abcPow10` is **not proved and not refuted**
> by this audit. Standard abc applied to the triple
> $(2^p,|k|,|2^p-k|)$ is *provably insufficient at the level of the
> inequalities used* — the abc lower bound on $\log\mathrm{rad}(N)$,
> $\frac{\log 2}{1+\varepsilon}p$, is strictly below the trivial upper
> bound $\log N \approx (\log 2)p$ for every $\varepsilon>0$, so a
> squarefree $p$-smooth $N\approx 2^p$ satisfies every inequality in the
> Phase 19 chain (§6.3). The statement is heuristically true (§7.1), so
> as a proposition it is classified **NEEDS-DIFFERENT-ARGUMENT**, but the
> *port* — the assigned task — is a **CONSTANT-FAILURE**. Do not claim
> `omegaTwo_pos_eventually_of_abcPow10` from `AbcPow10`.

Downstream consequence: `tendsto_mainTwo_of_eventually_omegaTwo_pos_of_tendsto_sumInvTotient`
(`Phase16HDBridgeTwo.lean:724-733`) assumes eventual `0 < omegaTwo k p`.
Unlike base 4, that hypothesis **cannot** be discharged by the Phase 19
abc argument. The base-2 HD′ chain must obtain `omegaTwo ≥ 1` eventually
from some other source, or carry it as an explicit hypothesis.

## 1. Exact Phase 16 (base-2) definitions and lemmas

```lean
-- Phase15OddSupply.lean:112-114
def admissibleTwoPrimes (k : ℤ) : Set ℕ :=
  { p : ℕ | p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ k ∧
      orderOf (k : ZMod p) = orderOf (2 : ZMod p) }

-- Phase16HDBridgeTwo.lean:168, 177-178, 181
noncomputable def ordTwo (p : ℕ) : ℕ := orderOf (2 : ZMod p)
noncomputable def bigPrimeDivsTwo (k : ℤ) (p : ℕ) : Finset ℕ :=
  (((2 : ℤ) ^ p - k).natAbs.primeFactors).filter fun q => p < q ∧ ¬ q ∣ ordTwo p
noncomputable def omegaTwo (k : ℤ) (p : ℕ) : ℕ := (bigPrimeDivsTwo k p).card
```

Key smoothness equivalence (`Phase16HDBridgeTwo.lean:580-597`; note its
docstring at lines 577–579 still says `$4^p\ne k$`/`$4^p-k$` — a cosmetic
copy-paste slip; the **statement** is base 2 and is what must be used):

```lean
theorem omegaTwo_eq_zero_iff_smooth {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k)
    (hN : (2 : ℤ) ^ p - k ≠ 0) :
    omegaTwo k p = 0 ↔ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (2 : ℤ) ^ p - k → q ≤ p
```

Supporting lemmas, signatures verified in file:
`mem_bigPrimeDivsTwo_iff` (265–275, needs `hN`), and the redundancy lemma
`not_dvd_ordTwo_of_gt` (565–575): for admissible $p$ and $q>p$,
$\neg q\mid\mathrm{ordTwo}\,p$, since
$0<\mathrm{ordTwo}\,p\mid p-1<p<q$. Hence the filter `¬ q ∣ ordTwo p` in
`bigPrimeDivsTwo` removes nothing on the range $q>p$, and
`omegaTwo k p = 0` is *exactly* $p$-smoothness of $2^p-k$ — there is no
loophole via the reduced count (§7.3). (Base-4 analogue:
`not_dvd_ordFour_of_gt`, `Phase15HDBridge.lean:444-452`, with the stronger
$\mathrm{ordFour}\,p\mid(p-1)/2$; unused by the abc proof except through
the smoothness equivalence.)

## 2. Base-4 proof inventory (`Phase19ABC.lean`)

| # | Ingredient | Lines | Base-dependent? |
|---|---|---|---|
| I1 | `AbcPow10`: $\exists C_0>0,\ \forall$ coprime $a,b>0$, $a+b=c$: $c^{10}\le C_0\,\mathrm{rad}(abc)^{11}$ | 40–43 | No (this is abc at $\varepsilon=1/10$) |
| I2 | `radical_four_pow`: $\mathrm{rad}(4^p)=2$ ($p\ne0$), via $4^p=2^{2p}$ + `Nat.primeFactors_prime_pow` | 46–52 | **Yes** |
| I3 | `radical_le_primorial_of_smooth`: $n\ne0$, all prime factors $\le p$ $\Rightarrow$ $\mathrm{rad}\,n\le\mathrm{primorial}\,p$ | 55–62 | No |
| I4 | `exists_primorial_le_exp`: eventually $(\mathrm{primorial}\,p:\mathbb R)\le\exp(\frac65 p)$, from `Nat.tendsto_log_primorial_div_atTop` (PNT, limit $1$) | 66–87 | No (the constant $6/5$ is chosen to fit base 4; see §5) |
| I5 | $\delta_4=10\log4-66/5>0$ via `Real.log_two_gt_d9` + `Real.log_four_eq` | 112–115 | **Yes — fatal** |
| I6 | Threshold $K=p$ bound: $K<4^p$ via $K<p<2^p\le4^p$; $F:=4^p$; $N:=4^p-k\ne0$ | 124–137 | Yes (mechanical) |
| I7 | Smoothness from $\omega=0$: `omegaFour_eq_zero_iff_smooth` | 142–143 | Yes (lemma name/base) |
| I8 | Sign-case triple $(X,Y,Z)$, $X+Y=Z$, $Y=K$, $F\le Z$, $\mathrm{rad}X\,\mathrm{rad}Y\,\mathrm{rad}Z\le2K\cdot\mathrm{primorial}\,p$: $k\ge0$: $(F-K,K,F)$, $N_{\mathrm{nat}}=F-K$; $k<0$: $(F,K,F+K)$, $N_{\mathrm{nat}}=F+K$ | 156–198 | Yes (mechanical; uses I2) |
| I9 | Divide by $g=\gcd(X,Y)$: coprime $X',Y',Z'$, $X'+Y'=Z'$, $F\le Z'\cdot K$ (since $g\le K$), $\mathrm{rad}(X'Y'Z')\le2K\cdot\mathrm{primorial}\,p$ | 199–245 | No |
| I10 | Apply `AbcPow10`, cast to $\mathbb R$: $(Z')^{10}\le C_0(2K\cdot\mathrm{primorial}\,p)^{11}$ | 246–254 | No |
| I11 | Log inequalities: $10\log Z'\le\log C_0+11(\log2+\log K)+11\log(\mathrm{primorial}\,p)$ and $10(p\log4-\log K)\le10\log Z'$ | 265–283 | Yes ($\log4$) |
| I12 | $\log(\mathrm{primorial}\,p)\le\frac65p$; combine to $p\,\delta_4\le A:=\log C_0+11\log2+21\log K$; contradict $p>A/\delta_4$ (`exists_nat_gt`, `div_lt_iff₀`) | 284–297 | **Yes — fatal** |

Here $K=k.\mathrm{natAbs}$ (line 109), $\theta(p):=\log(\mathrm{primorial}\,p)
=\sum_{q\le p}\log q$. The proof outline in the file (lines 97–101) states
the mechanism exactly: $10\log Z'\le\log C_0+11(\log2+\log K+\log\mathrm{primorial}\,p)$
vs. $\log Z'\ge p\log4-\log K$, closed by $\delta_4>0$.

## 3. Mechanical port table (assuming constants worked)

Legend: ✓ ports verbatim (modulo the displayed rename); ✗ false/blocked.

| Base-4 ingredient | Base-2 replacement | Status |
|---|---|---|
| Import `Phase15HDBridge` (line 3) | Import `Phase16HDBridgeTwo`. Keep Mathlib imports (`WeakPNT`, `Primorial`, `Radical.NatInt`, `ExponentialBounds`). Reuse `AbcPow10`, `radical_le_primorial_of_smooth`, `exists_primorial_le_exp` from `Phase19ABC` (import it; do **not** redefine `AbcPow10` — duplicate definition) | ✓ |
| `radical_four_pow` (I2) | `radical_two_pow {p} (hp : p ≠ 0) : radical ((2:ℕ)^p) = 2`, by `Nat.radical_eq_prod_primeFactors` + `Nat.primeFactors_prime_pow hp Nat.prime_two` + `simp` (no $4^p=2^{2p}$ step). **Value is still $2$**, so the factor `2 * K * primorial p` and the term `11 * Real.log 2` in $A$ (lines 116, 266) are unchanged — that `log 2` is $\log\mathrm{rad}(2^p)$, not $\log(\text{base})$; do not confuse them in the port | ✓ (scratch-verified, §8) |
| `exists_primorial_le_exp` (I4) | Unchanged as a statement ($\frac65$ bound). Its *use* is where base 2 dies (§5) | ✓ statement / ✗ use |
| `hδ` (I5) | Would need `0 < 10 * Real.log 2 - 66/5`. **False**: `Real.log_two_lt_d9 : log 2 < 0.6931471808` gives $10\log2-66/5 < 6.932-13.2<0$ by `linarith`. The base-4 proof used the *lower* bound `log_two_gt_d9` plus $\log4=2\log2$; no lower bound on $\log2$ can beat $13.2/10$ | ✗ **fatal** |
| $K<4^p$ (I6) | $K<2^p$ directly: $K<p$ (from $K+1\le p$) then `Nat.lt_two_pow_self`. Simpler (drop `Nat.pow_le_pow_left` step) | ✓ |
| $F:=4^p$, `hN : (4:ℤ)^p-k≠0` | $F:=2^p$, `hN : (2:ℤ)^p-k≠0`, same proof | ✓ |
| `omegaFour_eq_zero_iff_smooth hpAdm hN` (I7) | `omegaTwo_eq_zero_iff_smooth hpAdm hN` with `hpAdm : p ∈ admissibleTwoPrimes k` (Phase16:580). Identical signature shape | ✓ |
| admissible set | `admissibleFourPrimes` (orderOf $4$) → `admissibleTwoPrimes` (orderOf $2$, Phase15OddSupply:112–114). Used only through I7 in both bases | ✓ |
| Triple cases (I8) | $k\ge0$: $(2^p-K,\,K,\,2^p)$, $N_{\mathrm{nat}}=2^p-K$, i.e. the $2^p-k$ case ($k\ge0$). $k<0$: $(2^p,\,K,\,2^p+K)$, $N_{\mathrm{nat}}=2^p+K=2^p-\lvert k\rvert$ in absolute value, i.e. the $2^p+\lvert k\rvert$ case. Same `Nat.cast_sub`/`push_cast`/`abs_of_nonneg`/`abs_of_neg` glue with $4\to2$; `radical_two_pow` in both branches | ✓ |
| gcd division, abc application (I9–I10) | Unchanged (abstract $X,Y,Z$) | ✓ |
| `hlog2`: $10(p\log4-\log K)\le10\log Z'$ (I11) | $10(p\log2-\log K)\le10\log Z'$ via `Real.log_pow` on $(2:\mathbb R)^p$. True, but now the *wrong size* vs. $11\cdot\frac65p$ | ✓ derivation / ✗ closing power |
| Combine + contradict (I12) | Derives $p\,\delta_2\le A$ (true, vacuous: LHS $\to-\infty$). Final steps `hp_gt : A/δ₂ < p` via `exists_nat_gt (A/δ₂)` and `(div_lt_iff₀ hδpos).mp` require $0<\delta_2$; with $\delta_2<0$ they cannot produce $p\delta_2>A$. `linarith` at line 297 has no contradiction to find | ✗ **fatal** |
| Theorem name/statement | `omegaTwo_pos_eventually_of_abcPow10 {k} (hk : k ≠ 0) (habc : AbcPow10) : ∃ P₀, ∀ p ≥ P₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p` | statement well-formed; proof ✗ |

So the port is mechanical everywhere except exactly the two places
where $\log(\text{base})$ must beat $(1+\varepsilon)\cdot(\theta\text{-coefficient})$:
the positivity of $\delta$ (I5) and the final division (I12). Everything
in between — triple, gcd division, radical monotonicity, abc application,
both log inequalities — compiles in principle and yields a true but
useless bound $p\,\delta_2\le A$.

## 4. The constant computation (rigorous)

### 4.1 Phase 19 constants, base 2

With $\theta(p)\le cp$ eventually ($c=6/5$ in the file) and
`AbcPow10` ($c^{10}\le C_0\mathrm{rad}^{11}$, i.e. abc exponent
$\alpha=11/10=1+\varepsilon$, $\varepsilon=1/10$), the ported chain gives
$$10\bigl(p\log 2-\log K\bigr)\;\le\;\log C_0+11(\log2+\log K)+11\theta(p)
\;\le\; A + 11c\,p,$$
i.e. $p\,(10\log2-11c)\le A$. Closing requires
$$\delta(c):=10\log2-11c>0\quad\Longleftrightarrow\quad c<\tfrac{10}{11}\log2=0.63013\ldots$$
With the file's $c=6/5$: $\delta_2=10\log2-66/5=-6.2685\ldots<0$. ✗

### 4.2 General $\varepsilon$ and $c$: the condition $(1+\varepsilon)c<\log b$

In normalised form (divide by $p$, let $b$ be the base, $\alpha=1+\varepsilon$
the abc exponent in $c\le C\,\mathrm{rad}^{\alpha}$, $c$ the eventual
$\theta$-coefficient): the argument closes iff
$$(1+\varepsilon)\,c \;<\; \log b.$$
Base 4, Phase 19 constants: $1.1\times1.2=1.32 < \log4=1.38629\ldots$ ✓
(margin $0.0663$; $\times10$: $\delta_4=0.6629$).
Base 2, same constants: $1.32 < \log2=0.69315\ldots$ ✗✗ (deficit $0.6269$).

Required values for base 2 — each impossible:

- fixed $c=6/5$: need $1+\varepsilon<\log2/(6/5)=0.57762\ldots$, i.e.
  $\varepsilon<-0.4224$. Impossible for $\varepsilon\ge0$ (even
  $\varepsilon=0$ gives $6/5=1.2>0.6931$).
- fixed $\varepsilon=1/10$: need $c<\log2/1.1=0.63013\ldots<1$. Impossible
  by PNT (§6.1).
- ideal limits $\varepsilon\to0^+$, $c\to1^+$: need $1<\log2=0.6931\ldots$.
  False with margin $1-\log2=0.3069$. **No form of abc with exponent
  $\alpha\ge1$ suffices, even with a perfect primorial bound.**

Numerics (scratch, §8; $\log2=0.6931471805599453$):

| Quantity | Value |
|---|---|
| $10\log4-66/5$ (base 4, $\delta_4$) | $+0.6629436112$ |
| $10\log2-66/5$ (base 2, $\delta_2$) | $-6.2685281944$ |
| $(11/10)(6/5)$ | $1.32$ |
| $\log2/(6/5)$ (max allowed $1+\varepsilon$ at $c=6/5$) | $0.5776226505$ |
| $\log2/(11/10)$ (max allowed $c$ at $\varepsilon=1/10$) | $0.6301338005$ |
| abc lower-bound exponent $\frac{\log2}{1+\varepsilon}$, $\varepsilon=1/10$ | $0.6301338005$ |
| $e^{1.1}$ (base threshold at $\varepsilon=1/10$, sharp $c=1$) | $3.0041660239$ |

**Correction to a tempting misreading.** The number $0.5776$ is
$\log2/(6/5)$ — the threshold for $1+\varepsilon$ at $c=6/5$ — *not* the
abc lower-bound exponent. The abc lower bound on
$\frac1p\log\mathrm{rad}$ is $\frac{\log2}{1+\varepsilon}=0.6301$ at
$\varepsilon=1/10$. Both numbers $<1$; the conclusion is unchanged, but
$0.6301$ is the correct lower-bound exponent in §6.3.

General base criterion: $\log b>(1+\varepsilon)c$. With Phase 19 constants
($1.32$): $b>e^{1.32}=3.74\ldots$ — base $4$ is the smallest integer base
that works. With sharp constants ($\varepsilon=1/10$, $c\to1^+$):
$b>e^{1.1}=3.004\ldots$ — base $3$ still (barely) fails,
$\log3=1.0986<1.1$, and base $2$ fails by a wide margin for *every*
$\varepsilon\ge0$.

## 5. Why no sharpening within abc saves base 2

### 5.1 PNT forbids $c<1$ (and $c=1$ would still fail)

`Nat.tendsto_log_primorial_div_atTop` (used at `Phase19ABC.lean:68`) says
$\theta(p)/p\to1$. Hence every eventually-valid $c$ satisfies $c\ge1$ in
the limit sense: if $\theta(p)\le cp$ eventually with $c<1$, choose
$c'$ with $c<c'<1$; eventually $\theta(p)/p>c'$ (dual of the
`eventually_le_const` used at line 71; `Filter.Tendsto.eventually_ge_const`,
generated by `@[to_dual]` at Mathlib `Topology/Order/OrderClosed.lean:241`),
contradicting $\theta(p)/p\le c$ for arbitrarily large $p$.
Sharper explicit estimates ($\theta(x)\le(1+o(1))x$, Rosser–Schoenfeld
type $\theta(x)<1.0001x$) only give $c\approx1$, never $c<0.6302$.
And even $c=1$ needs $1+\varepsilon<\log2<1$: impossible. ∎

### 5.2 Smaller $\varepsilon$ does not help

abc with arbitrary $\varepsilon>0$ has exponent $\alpha=1+\varepsilon>1$.
Needed: $\alpha<\log2/c\le\log2=0.6931\ldots$ (using $c\ge1$), resp.
$\alpha<0.5776$ at the file's $c=6/5$. This is not a weaker/stronger
choice of $\varepsilon$ inside abc; it is an exponent $\alpha<1$, outside
the abc scale entirely (§5.4).

### 5.3 Inequality-level consistency: abc + smoothness is not contradictory for base 2

Suppose $N_p:=|2^p-k|$ is $p$-smooth. Two upper bounds on
$\log\mathrm{rad}(N_p)$ are available: primorial,
$\log\mathrm{rad}(N_p)\le\theta(p)\approx p$; and the trivial
$\mathrm{rad}(N_p)\le N_p$, i.e. $\log\mathrm{rad}(N_p)\lesssim(\log2)p
=0.6931p$ (the trivial bound is *stronger* for base 2 — the primorial
bound $e^{p}$ is not sharp here since $\mathrm{rad}(N_p)\le N_p\approx
e^{0.693p}<e^{p}$). abc (any $\varepsilon>0$) applied to the divided
triple gives the lower bound
$\log\mathrm{rad}\gtrsim\frac{\log2}{1+\varepsilon}p-\text{(const)}$,
e.g. $0.6301p$ at $\varepsilon=1/10$. The interval
$[\,0.6301p,\;0.6931p\,]$ for $\log\mathrm{rad}(N_p)$ is nonempty and
wide; a squarefree $p$-smooth $N_p\approx2^p$ (radical $=N_p$ itself)
satisfies abc, smoothness, and $N_p=2^p-k$ size constraints
simultaneously *as inequalities*. (This refutes the proof strategy, not
the proposition: it shows no argument using only these bounds can close.
See §7 for why actual smooth values are nevertheless heuristically
nonexistent.) For base 4 the same comparison is
$[\log4/1.1,\ \theta\text{-coeff}]=[1.260,\ 1.2]$ — lower bound *above*
upper bound, contradiction. The entire difference is
$\log4/1.1=1.260>1.2\ge\theta(p)/p$ eventually, vs.
$\log2/1.1=0.630<1\le\theta(p)/p$ eventually.

### 5.4 What stronger input *would* suffice (precisely)

Any **one** of the following would close the argument; none is abc:

1. **Super-abc exponent for this triple family:** a hypothesis
   $Z'\le C\,\mathrm{rad}(X'Y'Z')^{\alpha}$ with
   $\alpha<\log2/c$ for some eventually-valid $c>1$ — concretely
   $\alpha<0.6302$ with sharp $c\to1^+$, $\alpha<0.5776$ with $c=6/5$;
   e.g. integer form $c^{10}\le C_0\mathrm{rad}^{5}$ ($\alpha=1/2$) with
   the file's $c=6/5$ ($0.5\times1.2=0.6<0.6931$ ✓), or $c^{10}\le
   C_0\mathrm{rad}^{6}$ ($\alpha=0.6$) with $c=11/10$ ($0.66<0.6931$ ✓).
   Such $\alpha<1$ hypotheses are strictly stronger than the abc
   conjecture (which asserts $\alpha=1+\varepsilon$ for every
   $\varepsilon>0$ and nothing with $\alpha<1$), are not consequences of
   abc, and for this family are essentially the desired lower bound
   $\mathrm{rad}(N_p)\gtrsim2^{p/\alpha}>e^{p}$ restated — near-circular
   as a route to `omegaTwo > 0`.
2. **A non-primorial radical bound for smooth values:** e.g.
   $\mathrm{rad}(N_p)\le\exp(c'p)$ under $p$-smoothness with
   $c'<0.6302$ (at $\varepsilon=1/10$). Since $\log N_p\approx0.6931p$,
   this requires smooth $N_p$ to be highly non-squarefree
   ($\sum_q(e_q-1)\log q\gtrsim0.06p$). Smoothness alone cannot give it:
   $\mathrm{primorial}\,p$ itself is $p$-smooth with
   $\mathrm{rad}=e^{\theta(p)}$, and subsets of primes $\le p$ have
   log-products dense in $[0,\theta(p)]$. Any such bound must exploit
   that $N_p=2^p-k$, i.e. it *is* a smooth-values theorem (§7).
3. **An unconditional/deeper theorem** that $P^+(2^p-k)>p$ eventually
   (largest prime factor of shifted exponential sequences), proved by
   methods other than abc + primorial (§7.2–7.3). This is the only
   non-circular route, and it is a different theorem, not a port.

## 6. Is the base-2 statement true? What else could prove it?

### 6.1 Heuristic: yes, expected true (but that is not a proof)

For random $N\approx2^p$, $\Pr[N\text{ is }p\text{-smooth}]
=\psi(2^p,p)/2^p\approx\rho(u_p)$ (Dickman), with
$u_p=\frac{p\log2}{\log p}\to\infty$. Since
$\rho(u)=\exp(-u\log u\,(1+o(1)))$ decays faster than any power of $p$,
$\sum_{p}\rho(u_p)$ over admissible $p$ converges: expected number of
counterexamples per fixed $k$ is finite. So
`omegaTwo_pos_eventually...` is heuristically true — likely even
unconditionally — but the heuristic uses the *distribution* of prime
divisors, not just $\mathrm{rad}(N)\le\mathrm{primorial}\,p$, and
converting it to a proof is a hard smooth-values problem. In
particular abc is the wrong tool at base 2: it sees only
$\mathrm{rad}(N)\ge e^{0.63p}$, while smoothness heuristically fails
because a typical smooth $N$ would need $\theta(p)\approx p$ worth of
distinct prime factors dividing one specific number $2^p-k$.

### 6.2 Special cases that *do* work elementarily (and why they don't generalise)

- $k=1$ (Mersenne): $2^p-1$, $p$ prime $>2$, has a primitive prime
  divisor $q\equiv1\pmod p$ (Bang–Zsigmondy), so $q>p$. But
  `admissibleTwoPrimes 1 = ∅` in effect
  ($\mathrm{orderOf}(1)=1\ne\mathrm{orderOf}(2)$), and more generally the
  admissible set is infinite iff $k\notin\{-1,0,1\}$
  (`Phase16OddInfinitude.lean:372-373`), so this case is downstream-vacuous.
- $k=2^m$ ($m$ fixed, $p>m$): $2^p-2^m=2^m(2^{p-m}-1)$; a primitive prime
  divisor of $2^{p-m}-1$ has order $p-m$, hence is $\equiv1\pmod{p-m}$
  and $\ge2(p-m)+1>p$ once $p>2m-1$ (Zsigmondy exceptions
  $p-m\in\{1,6\}$ are bounded in $p$). Similarly for $k=-2^m$ via
  $2^{p-m}+1$. So pure powers of two are (paper-level) elementary.
- General fixed $k$: $2^p-k$ is **not** a Lucas/Lehmer term
  $\alpha^p-\beta^p$ (that forces $k=\beta^p$ for all $p$, i.e. $k=1$),
  so Bilu–Hanrot–Voutier/Zsigmondy primitive-divisor theorems do not
  apply. $S$-unit / subspace methods for $2^p-\prod_{q\le p}q^{e_q}=k$
  face $|S|\sim p/\log p$ growing with $p$; no such result is in Mathlib,
  and none is a port of Phase 19.

### 6.3 Order/admissibility arguments: assessed, insufficient

- The `¬ q ∣ ordTwo p` filter in `bigPrimeDivsTwo` is redundant for
  $q>p$ (`not_dvd_ordTwo_of_gt`, §1), so `omegaTwo` counts exactly the
  prime divisors $>p$: no extra leverage, and no loophole.
- Admissibility is a condition **mod $p$**
  ($\mathrm{orderOf}(k)=\mathrm{orderOf}(2)$ in $(\mathbb Z/p)^\times$);
  smoothness is about prime divisors **mod $q$**. If $q\mid2^p-k$,
  $q\le p$, then $2^p\equiv k\pmod q$ determines $p$ modulo
  $\mathrm{ord}_q(2)\mid q-1<p$ (for odd $q\nmid k$; odd $q\mid k$ and
  $q\mid2^p-k$ would force $q\mid2^p$). Collecting these congruences
  (plus liftings mod $q^{e_q}$) is genuine extra structure, but it is a
  system of congruences modulo numbers $<p$ — a priori satisfiable by
  suitable primes $p$ (CRT/Dirichlet heuristics) — and yields no uniform
  bound $\mathrm{rad}(N_p)\le e^{c'p}$, $c'<0.63$, by any elementary
  counting. Turning it into a proof is again the smooth-values problem.
- Cheap exclusions ($q=p\Rightarrow p\mid k-2$ by Fermat
  ($2^p\equiv2\pmod p$); odd $q\mid k\Rightarrow q\nmid N_p$; parity)
  remove only $O(\log p)$ resp. $O_k(1)$ from $\log\mathrm{rad}$ —
  negligible against the $0.57p$ deficit at $c=6/5$
  ($(11/10)(6/5)-\log2$ per unit $p$ in normalised form: $1.32-0.693$).

## 7. Lean-specific fatal lines and scratch verification

If the mechanical port were attempted, it would fail at exactly:

1. `Phase19ABC.lean:112-115` → `have hδ : (0:ℝ) < 10 * Real.log 2 - 66/5`.
   **False statement.** Scratch (stdin, exit 0, no output):
   `Not ((0:Real) < 10 * Real.log 2 - 66/5)` proved by
   `Real.log_two_lt_d9` (`log 2 < 0.6931471808`, Mathlib
   `Analysis/Complex/ExponentialBounds.lean:89`) + `linarith`.
   (The base-4 line uses `log_two_gt_d9` (line 86) and `log_four_eq`
   (line 110); for base 2 there is no analogue — $\log2<0.7$ is the truth.)
2. `Phase19ABC.lean:117, 288-297` → threshold $P_1$ from
   `exists_nat_gt (A / δ₂)` and `(div_lt_iff₀ hδpos).mp`: `div_lt_iff₀`
   requires $0<\delta_2$; the step has no valid replacement, and the
   derived $p\delta_2\le A$ is consistent for all $p$. The final
   `linarith` cannot close.

Scratch-verified positives (stdin, exit 0): the negation above, and
`radical_two_pow_scratch : radical ((2:Nat)^p) = 2` for `p ≠ 0` via
`Nat.radical_eq_prod_primeFactors` + `Nat.primeFactors_prime_pow` +
`simp` — i.e. ingredient I2 ports cleanly, as §3 states. Numeric constants
in §4.2 were computed with Python (`math.log`); values quoted to 10 d.p.
No `lake build` was run (no `.lean` files changed; this is an audit).

## 8. Recommendation

1. **Do not port** `omegaFour_pos_eventually_of_abcPow10` to base 2 under
   `AbcPow10`. The statement `omegaTwo_pos_eventually_of_abcPow10` must
   not be claimed as an abc corollary; the Phase 19 paper proof itself
   already flags this (`research/phase19/PHASE19_ABC_PROOF.md` §2.8:
   base 4 is essential to the argument; for base 2, $\log2<1$ and the
   primorial bound outgrows $2^p$).
2. If a base-2 conditional is wanted, state the stronger hypothesis
   explicitly (e.g. an $\alpha<0.63$ super-abc form for the relevant
   triples, §5.4.1) and label it as **strictly stronger than abc**, not
   as `AbcPow10` — or, preferably, keep eventual `0 < omegaTwo k p` as a
   named open hypothesis/interface in the base-2 HD′ chain (as
   `HDPrimeHalfTwo` already is), to be discharged by a future
   smooth-values result (§5.4.3), not by abc.
3. The base-4 route is unaffected: $\delta_4>0$ with margin, and base 4
   is the smallest integer base for which $(1+\varepsilon)c<\log b$ can
   hold with $\varepsilon=1/10$ and any eventually-valid $c\ge1$
   ($\log4/1.1=1.260>1$; $\log2/1.1=0.630<1$).

**Final verdict restated: CONSTANT-FAILURE** for the port
($\delta_2=10\log2-66/5\approx-6.27<0$; no $\varepsilon\ge0$, no $c<1$,
and no $\alpha\ge1$ abc exponent can fix it); the base-2 proposition
itself is heuristically true but **NEEDS-DIFFERENT-ARGUMENT** — a
smooth-values theorem for $2^p-k$, not an abc corollary via
$\mathrm{rad}(N)\le\mathrm{primorial}\,p$.
