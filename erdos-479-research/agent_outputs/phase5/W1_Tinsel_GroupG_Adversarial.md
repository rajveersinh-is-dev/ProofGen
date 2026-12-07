# Adversarial Referee Audit — Erdős 479, Phase 5 / Group G

**Tag convention.** `[PROVED]` = follows mathematically or is a Lean declaration as asserted in `SHARED_CONTEXT.md` (with its full hypotheses). `[REFUTED]` = the claim *as paraphrased in the context* is false, usually because hypotheses were dropped in the gloss. `[OPEN]` = not determined by the supplied context (reverse implication, missing definition/statement, or the remaining infinitude problem). `[CONJECTURED]` = extrapolation beyond what is proved/computed.

**Headline verdict.** The formal implication `erdos_479_reduced_to_weakened` is **[PROVED]** as a Lean implication, but its advertised meaning — a *reduction to weakened hypotheses* — is **[REFUTED]**: the premise is logically equivalent to the target. No supplied theorem proves the seeded or analytic hypotheses for all remaining $k$; that remains **[OPEN]**.

---

## 1. Exact logical relationships

Write $I(k):=$ `(solutionSet k).Infinite`.

| Claim | Tag | Reason |
|---|---|---|
| `solutionSet k = A k` for $k\neq 1$ | **[PROVED]** | For $n>0$, $\mathbb Z$-congruence mod $n$ is divisibility. The only mismatch at $k=1$ is $n=0$: $0\in$ `solutionSet 1` but $0\notin A(1)$ since $A$ is defined on $\mathbb N_{>0}$. |
| Solved cases $k\in\{0,-1\}\cup\{\pm 2^i:i\ge1\}$ infinite | **[PROVED]** (asserted Lean) | As stated. |
| `H_multi_pair_iff_solutionSet_infinite`: $H_{\text{multi}}(k)\leftrightarrow I(k)$ for $k\neq1$ | **[PROVED]** (asserted Lean) | The restriction $k\neq1$ is essential; do not drop it. |
| `H_analytic ↔ H_pair` | **[PROVED]** (asserted) | Equivalence of the two analytic formulations. |
| $H_{\text{analytic}}\Rightarrow H_{\text{analytic\_anchored}}\Rightarrow I(k)$ | **[PROVED]** (asserted chain) | One direction only. |
| $H_{\text{seeded}}(k)\Rightarrow I(k)$ | **[PROVED]** | Directly from the definition: $P\neq\varnothing$, $P\subseteq A(k)$, every $n\in P$ has a proper multiple $nQ\in P$, $Q>1$. Iterating gives a strictly increasing sequence in $P$, so $P$ (hence $A(k)=$ `solutionSet` for $k\neq1$) is infinite. In fact $H_{\text{seeded}}$ is equivalent to existence of an infinite proper-divisibility chain in $A(k)$. |
| $I(k)\Rightarrow H_{\text{analytic\_anchored}}(k)$ | **[OPEN]** | No such implication is supplied. |
| $I(k)\Rightarrow H_{\text{analytic}}(k)$ / $H_{\text{pair}}$ | **[OPEN]** | No reverse arrow supplied. |
| $H_{\text{analytic\_anchored}}\Rightarrow H_{\text{analytic}}$ | **[OPEN]** | Not stated. |
| $H_{\text{seeded}}\Rightarrow H_{\text{analytic\_anchored}}$, $H_{\text{analytic}}\Rightarrow H_{\text{seeded}}$ | **[OPEN]** | No supplied path either way. |
| $I(k)\Rightarrow H_{\text{seeded}}(k)$ in general | **[REFUTED]** | Counterexamples in the context itself: `not_H_adjoin_zero` ($k=0$) and `not_H_adjoin_neg_two_pow_pow` ($k=-2^{2^a}$), where $I(k)$ is true (solved cases) but $H_{\text{seeded}}$ is false. |
| $I(k)\Rightarrow H_{\text{seeded}}(k)$ for $k\in K_{\text{remaining}}$ | **[OPEN]** | The general counterexamples are removed from $K_{\text{remaining}}$, but no implication is proved there. |
| $H_{\text{pair}}(k)\Rightarrow H_{\text{multi}}(k)$ | **[PROVED]** | Via $H_{\text{pair}}\leftrightarrow H_{\text{analytic}}\Rightarrow H_{\text{anchored}}\Rightarrow I\leftrightarrow H_{\text{multi}}$ ($k\neq1$). Reverse: **[OPEN]**. |

So the supplied graph is
$$H_{\text{analytic}}\iff H_{\text{pair}}\;\Rightarrow\;H_{\text{anchored}}\;\Rightarrow\;I\iff H_{\text{multi}},\qquad H_{\text{seeded}}\Rightarrow I\iff H_{\text{multi}}.$$

### The “reduction” is circular — **[PROVED] equivalence, [REFUTED] as a weakening**

For $k\in K_{\text{remaining}}$ (so $k\neq1$), let $R(k)$ be the disjunction $H_{\text{seeded}}\lor H_{\text{multi}}\lor H_{\text{anchored}}$.

- $R(k)\Rightarrow I(k)$: each disjunct implies $I$ (seeded by the chain argument; multi by the iff; anchored by the chain). **[PROVED]**
- $I(k)\Rightarrow R(k)$: $I\Rightarrow H_{\text{multi}}\Rightarrow R$. **[PROVED]**

Hence $R(k)\leftrightarrow I(k)$ pointwise, so $(\forall k\in K_{\text{remaining}},\,R(k))$ is logically equivalent to the target `Erdos479Statement` (using the solved cases outside $K_{\text{remaining}}$). The theorem is formally correct but **[REFUTED]** as a “reduction to weakened hypotheses”: including a disjunct equivalent to the conclusion destroys any weakening. A genuine reduction would need $(\forall k\in K_{\text{remaining}},\,H_{\text{seeded}}(k)\lor H_{\text{anchored}}(k))$, which is **[OPEN]** — nowhere supplied.

Two further cautions: (i) the definitions of `H_multi_pair`, `H_pair`, `H_analytic`, `H_analytic_anchored` are **not reproduced** in the context, so nothing beyond the listed implications can be audited — **[OPEN]**; (ii) `not_H_pair_zero` already refutes “$H_{\text{pair}}$ holds for all $k$” — **[REFUTED]** in general, **[OPEN]** on $K_{\text{remaining}}$.

---

## 2. Shorthand glosses that are false as written (dropped hypotheses)

The context’s parenthetical paraphrases omit hypotheses. The following glosses, read literally, are **[REFUTED]**; the underlying Lean theorems presumably carry the missing hypotheses, whose exact form is **[OPEN]** from the context alone.

- **`adjoin_odd_prime_pow_boost_iff` gloss** — **[REFUTED]**. Take $M=1$, $a=0$, $p=7$, $e=1$, $k=4$. LHS: $7\in A(4)$? $7\nmid 2^7-4=124$. RHS: $4^7\equiv4\pmod 1$ (trivial) and $7\mid 4^6-1=4095$. RHS true, LHS false. Base-membership ($Mp^a\in A(k)$) and $a\ge1$ are indispensable and unstated.
- **`adjoin_two_pow_boost_iff` gloss** — **[REFUTED]**. Take $m=5$, $a=0$, $e=1$, $k=4$. LHS: $10\in A(4)$ since $10\mid1020$. RHS requires $4^2\equiv4\pmod5$, i.e. $1\equiv4$, false. The hypothesis $2^am\in A(k)$ (false here: $5\nmid 28$) is missing.
- **`two_pow_mul_prod_prime_pow_mem_A_iff` gloss** — **[REFUTED if $e_p=0$ allowed]**. $a=0$, $P=\{7\}$, $e_7=0$, $k=4$: LHS $1\in A(4)$; RHS imposes $2\equiv4\pmod7$. Positivity $e_p\ge1$ and $P$ a Finset of *odd* primes must be explicit. (Under those hypotheses the statement itself is **[PROVED]** — it is the prime-power boost applied prime-by-prime plus CRT.)
- **`odd_prime_pow_dvd_two_pow_mul_sub_iff`** — **[PROVED]** as a mathematical statement for odd prime $p$, $e\ge1$ (the induction via $Y^p-k=(Y^p-k^p)+k(k^{p-1}-1)$ works); the context omits the ambient hypotheses on $M$.
- **`orderOf_k_eq_orderOf_two_div_gcd_of_mem_A` gloss** — **[REFUTED without $n\in A(k)$]**. $n=3$, $k=1$: $\operatorname{ord}_3(2)/\gcd(\operatorname{ord}_3(2),3)=2\neq1=\operatorname{ord}_3(1)$. With $n\in A(k)$ it is **[PROVED]** (cyclic subgroup generated by $2$ in $(\mathbb Z/m)^\times$, $m=\operatorname{oddPart}n$).
- **`pow_modEq_self_mem_A_iff_orderOf`** — **[PROVED]** only with $n\in A(k)$, $Q\ge1$; the proof secretly uses that odd primes dividing $n$ do not divide $k$, and that the 2-part congruence is automatic. Both follow from $n\in A(k)$ but are not in the gloss.
- **`adjoin_two_primes_iff` gloss** — **[OPEN]** as stated: distinctness of $p_1,p_2$, oddness, and coprimality to $n$ are not recorded; for $p_1=p_2$ the RHS drops the needed $p^2\mid k^{p-1}-1$ type condition.
- **`adjoin_coprime_iff`** — **[PROVED]** under $n\in A(k)$, $\gcd(n,Q)=1$, $Q\ge1$; $Q=0$ is degenerate and must be excluded.
- **Local lemmas** (`odd_of_mem_A_of_odd`, `two_pow_dvd_k_of_mem_A`, `not_dvd_of_mem_A_of_odd_prime_dvd_k`, `prime_mem_A_iff`) — **[PROVED]**, relying on $A(k)\subseteq\mathbb N_{>0}$ from §1 (with $n=0$ allowed, `two_pow_dvd_k_of_mem_A` would fail at $k=1$).
- **`exists_gt_one_mem_A`**: $4700063497=19\cdot47\cdot5263229\in A(3)$ — **[PROVED]** (arithmetic checks: $19\cdot47=893$, $893\cdot5263229=4700063497$). It shows $k=3$ has a composite solution despite having *no* prime solution — relevant below. It does **not** imply infinitude.
- **`not_T3_of_two_pow_gt_natAbs`** — **[PROVED]**, and the exclusion $k\neq-1$ is sharp: $n=4$, $k=-1$, $p=17\mid2^4+1$, $\operatorname{ord}_{17}(2)=8=2^4$.

---

## 3. Finiteness / obstruction glosses

- **`finite_mem_A_of_bounded_index_outside_support`** — gloss **[REFUTED]**, repaired core **[PROVED]**, exact Lean statement **[OPEN]**. As glossed (“$\operatorname{ord}_p(2)/\gcd(\operatorname{ord}_p(2),Q-1)\le C$ on outside primes”), take $Q=1$: then $\gcd(\operatorname{ord}_p(2),0)=\operatorname{ord}_p(2)$, the ratio is $1$ for every $p$, yet $A(2)$ is infinite (every prime $p\mid2^p-2$). The argument only works if $Q>1$ is **fixed**, $C$ and the support $S$ are **fixed before** $n$ (uniformity!), and the bound is applied to prime divisors of solutions: then $\operatorname{ord}_p(2)=\gcd\cdot\text{ratio}\le(Q-1)C$, so only finitely many such primes occur. If $C$ is allowed to depend on $p$ or $n$, the hypothesis is vacuous. The same $Q=1$ degeneracy infects `finite_mem_A_of_order_aligned_outside_support` ($\operatorname{ord}_p(2)\mid0$ always) and `finite_mem_A_of_equal_order_outside_support` if the common order is not fixed uniformly. Exact quantifier order: **[OPEN]**.
- **`exponential_factor_small_remainder_obstruction` / `mersenne_fermat_multiple_not_mem_A`** — gloss **[REFUTED]**. Counterexample 1: $u=3$, $k=2$, $n=7$: $|k|+1=3<2^{2}=4$, $2^3-1=7\mid7$, and $7\in A(2)$ since $7\mid126$. Counterexample 2: $u=6$, $k=8$, $n=63$: $|k|+1=9<32$, $63\mid2^{63}-8$ (mod $7$: $1-8\equiv0$; mod $9$: $8-8=0$), so $63\in A(8)$ and $2^6-1=63\mid63$. Size alone cannot obstruct: if $k$ is a small power of $2$, the congruence $2^n\equiv k\pmod{2^u-1}$ can hold *exactly*, with $2^r-k=0$. A hypothesis such as $u\mid n$ (forcing $2^n\equiv1$, hence $m\mid k-1$, contradicting size unless $k=1$) is presumably present in Lean but absent here. Underlying declaration: **[OPEN]** until the full statement is produced.
- **`finite_mem_A_of_geometric_progression`** — gloss **[REFUTED]**. $k=0$, $M=1$, $b=2$: $2^t\in A(0)$ for all $t$, infinite. Also $b=1$ is degenerate. Needs $b>1$, $M>0$, and exclusions on $k$ (at least $k\neq0$; $k=-1$ with $M=b=3$ is another infinite family). Exact form: **[OPEN]**.
- **`finite_mem_A_of_linear_order_dvd_iff`** — gloss **[REFUTED if $A=B=0$ allowed]**: then $\operatorname{ord}\mid0$ always, and $A(2)$ is infinite. Needs $(A,B)$ fixed, not both zero (presumably $A\neq0$), plus $k$-exclusions. **[OPEN]** exact form; same for the `_v2_gcd` variant.
- **`finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le`** — gloss **[REFUTED as stated]**: with $k=0$, $d=0$, $R=0$, every $n=2^t\in A(0)$ has $\omega_O(n)=0$ and $\operatorname{ord}_1(2)=1\mid0$, yet $A(0)$ is infinite. Exclusions (at minimum $k\neq0$, and care with $d=0$ and the tower cases $k=2^{2^a}$ where $\omega_O=2$ infinitude is separately asserted) are missing. **[OPEN]** exact form.
- **`orderOf_two_dvd_oddPart_pow_imp_eq_one`** ($\operatorname{ord}_m(2)\mid m^d\Rightarrow m=1$, $m$ odd) — **[PROVED]** as a mathematical statement (smallest-prime-factor argument); edges $m=1$, $d=0$ are fine. Oddness is essential.
- **`finite_fixed_cofactor_prime_of_not_two_pow`** — **[PROVED]** under its stated exclusion, and the exclusion is sharp: $k=2$, $M=1$ gives *all* primes. But note the exclusion $k\neq2^i$ for **positive** $2^i$ only; sharpening/necessity in negative cases is **[OPEN]** from the gloss.
- **`finite_mem_A_of_primeFactors_subset`** — **[PROVED]** only read as: prime factors contained in a *fixed finite* set, $k\notin\{-1,0,1\}$ (exponents bounded via $p^e\mid k^{p-1}-1\neq0$). The gloss omits “fixed finite”.
- **`insideCofactor_le_max`**, **`two_primes_gt_of_infinite_subset_A`**, **`unbounded_orderOf_k_mod_oddPart_of_infinite`**, **`finite_odd_of_bounded_fraction_order`**, **`orderOf_two_pow_sub_lower_bound`**, **`oddPart_minFac_dvd_of_orderOf_two_dvd_mul_pow`**, **`finite_mem_A_lt_two_large_order_primes`** and `..._two_primes` — **[OPEN]**: only names/parentheses are given; quantifiers (what $S$ is, whether “two primes $>B$” means one element with two prime factors $>B$ for every $B$, uniformity in $B$) cannot be audited. The declarations are asserted **[PROVED]** by the context’s “verified” heading, but that heading itself (119 declarations, toolchain versions) is **[OPEN]** from the supplied material alone.
- **`A_le_one_infinite_iff`** and **`A_two_pow_two_pow_omegaO_eq_two`** — **[PROVED]** (asserted); note consistency: for $k=2^{2^a}$, infinitude already occurs at $\omega_O\le1$, and separately at $\omega_O=2$; no contradiction with `two_pow_mul_odd_gt_one_not_mem_neg_two_pow`, which concerns the *negative* tower.
- **`two_stage_crt_repair_compat_iff`** — **[PROVED]**, including the degenerate moduli $d_0=0$ or $D_1=0$ under Lean’s `[MOD 0]` (= equality) semantics; $\gcd(Q_1,d_0)=1$ is exactly what makes $Q_1\equiv1$ modulo the gcd equivalent to $Q_1^{-1}\equiv1$.
- **`A_inter_omegaO_eq_one_empty_iff`** ($k\in\{0,1,3,6\}$) — **[PROVED]** (asserted). Emptiness for $k=6$ coexists with “$\ge2$ solutions” for even $k$ below: those solutions must have $\omega_O\neq1$. Existence of an $\omega_O=1$ element for other $k$ implies nothing about infinitude or seeding.

---

## 4. The flagged Phase-4 themes

### 4.1 “$2/3$ of $\mathbb Z$” — **[PROVED] as density, with encoding caveat**

The classes “$k$ even, $k\neq0$” (density $1/2$) and “$k\equiv5\pmod6$” (density $1/6$) are disjoint (parity), giving density $2/3$; excluding the single point $k=0$ does not affect density. **[PROVED]** elementary arithmetic, *given* the two-solution theorems `even_ne_zero_exists_two_gt_one_mem_A` and `mod_six_eq_five_exists_two_gt_one_mem_A`, which are **[PROVED]** (asserted Lean). Caveats: (i) the exact Lean predicate for “mod six $=5$” (Int congruence vs `natAbs`) is not reproduced — **[OPEN]**; under a `natAbs` encoding the negative class flips sign, density unchanged but the intersection with the gap analysis changes. (ii) “Two solutions $>1$” implies neither a divisibility pair nor infinitude: the zero-pair list in §3 contains $k=5$ and $k=6$, which are in the $2/3$ classes yet have no divisibility pair $\le200{,}000$ — the inference “$\ge2$ solutions $\Rightarrow$ seeded/chain” is **[REFUTED]**.

### 4.2 Prime-power gap boundary — **[PROVED] for prime solutions, [REFUTED] for actual multiplicity**

Clean invariant: distinct prime solutions are exactly the distinct prime divisors of $2-k$ (`prime_mem_A_iff`). Hence $\ge2$ distinct prime solutions are guaranteed iff $2-k$ has $\ge2$ distinct prime factors. The hard subcases among $k\equiv1,3\pmod6$ are exactly those with $\le1$ distinct prime factor of $2-k$: $|2-k|=p^m$ **or** $|2-k|=1$, i.e. $k=3$ (and $k=1$, excluded from the target). The context’s “prime-power” phrasing misses $k=3$ — **[REFUTED]** as a complete boundary statement; the corrected version is **[PROVED]**.

But as a boundary for *actual* multiplicity it is **[REFUTED]** by the context’s own data: $37$ of the $51$ prime-power cases have $\ge2$ solutions $\le10^6$ (e.g. $k=7$: $[5,25,1727]$; $k=43$: $[41,55,\dots]$; $k=-87$: $[35,89,\dots]$), the second solution typically composite. Conversely, “only one solution $\le10^6$” for the listed $14$ values is a bounded computation — **[PROVED]** as reported — while “no second solution ever” is **[OPEN]** (no one should infer it: $k=3$’s smallest solution $>1$ is $4.7\times10^9$, showing thresholds can be enormous). Count check: $37+14=51$; $k=3$ is *additional* to the $51$ (since $|2-3|=1$ is not $p^m$ with $m\ge1$) — the context’s “plus $k=3$” must be read that way, and the definition must fix $m\ge1$ explicitly. **[PROVED]** arithmetic of the count, **[OPEN]** reproducibility (no code supplied).

### 4.3 Capelli / $B'(k)$ — **[OPEN] (unsupported in the supplied context)**

Neither “Capelli” nor “$B'(k)$” is defined or stated anywhere in `SHARED_CONTEXT.md`. Any Phase-4 claim invoking them is therefore **unsupported by this record**. For the record: classical Capelli irreducibility of $X^n-a$ over $\mathbb Q$ is **[PROVED]** mathematics, but it has teeth exactly at the exceptional cases ($a$ a $p$-th power for $p\mid n$; $a\in-4\mathbb Q^4$ when $4\mid n$), and over finite fields $\mathbb F_p$ the “$p$-th power” condition is modulo $p$ and characteristic dividing $n$ degenerates the derivative — so any transfer to prime divisors/order conditions needs those hypotheses spelled out. If $B'(k)$ is *defined* as the set of primes where the bounded-index condition fails, then finiteness of $B'(k)$ is the whole content and must be proved independently, otherwise the obstruction is circular. All of this is **[OPEN]** until a definition and statement are supplied.

### 4.4 Bounded-index outside support — see §3

Repaired core **[PROVED]** ($Q>1$ fixed, uniform $C$, fixed support $S$, bound applied to prime divisors of members of $A(k)$); gloss as written **[REFUTED]** by $Q=1$, $k=2$; exact Lean quantifiers **[OPEN]**.

### 4.5 Mixed LTE transfer — statement **[PROVED]** (asserted), advertised application **[REFUTED]**

`even_or_odd_power_transfer_mem_A` and `odd_prime_pow_transfer_mem_A` are implications whose conclusion lands in $A(c^m)$ / $A(c^{p^r})$, **not** in $A(c)$. To prove infinitude for a given target $k$ one would need $c^m=k$ in integers — possible only for perfect powers $k$ (with sign constraints), and iteration only produces further perfect powers $c^{m_1m_2\cdots}$. Hence transfer cannot, by itself, address arbitrary $k\in K_{\text{remaining}}$: the inference “transfer $\Rightarrow$ progress on all remaining $k$” is **[REFUTED]**. Statement-level fine print that must be retained: $t=1$ is allowed ($1\in A(c)$) but then the odd-prime hypothesis usually fails unless $m=1$; for $c=0$ and odd $m>1$ the hypotheses are vacuous ($p\nmid0$ is false, $p\nmid1$ with $p-1\mid m$ impossible for odd $m$); for odd $p\mid t$ with $t\in A(c)$, $t>0$, one automatically has $p\nmid c$ (else $p\mid2^t$), so that disjunct is not independent. These are **[PROVED]** observations from the stated hypotheses.

---

## 5. Computational data (§3 of the context)

- “Zero divisibility pairs $\le200{,}000$” for the $21$ listed $k$; longest chains $\le10^6$ for $k=-24,10,14,17,18,-19$; “$37$ have $\ge2$ solutions, $14$ have one $\le10^6$” — each is a finite enumeration claim, **[PROVED]** *as reported*, but **[OPEN]** for reproducibility: no code, algorithm, or hash is supplied, and the counts are not Lean-verified.
- Inference “zero pairs $\Rightarrow$ $H_{\text{seeded}}$ false for those $k$” — **[REFUTED]**. A seeded chain could begin above $200{,}000$, or jump from $\le200{,}000$ to $>200{,}000$ in one step. Note also $k=5,6$ in the zero-pair list provably have $\ge2$ solutions (incomparable ones).
- Inference “a long finite chain $\Rightarrow$ $H_{\text{seeded}}$” — **[REFUTED]**. Seeding requires an outgoing proper multiple for *every* element of an infinite $P$, in particular for the top element of the observed chain; finite data never supplies this.
- Selection effect worth flagging: every listed longest-chain example lies in the already-covered $2/3$ classes ($-24,10,14,18$ even; $17,-19\equiv5\pmod6$). The data therefore say nothing about chains for the hard residues $k\equiv1,3\pmod6$ beyond pairs such as $5\mid25$ ($k=7$). Any extrapolation “chains exist, so seeding holds” for remaining $k$ is **[CONJECTURED]** at best.
- “$14$ singleton cases have no second solution” — **[OPEN]**; “they have a second solution $>10^6$” — **[CONJECTURED]** (plausible by analogy with $k=3$ and the $37$ cases, unproved for each listed $k$).

---

## 6. Bottom line / required repairs

1. **`erdos_479_reduced_to_weakened`**: **[PROVED]** formal implication; **[REFUTED]** as a reduction. Restate as an equivalence, or prove the stronger premise $\forall k\in K_{\text{remaining}}\,(H_{\text{seeded}}\lor H_{\text{anchored}})$ — currently **[OPEN]**.
2. **Definitions missing**: `H_multi_pair`, `H_pair`, `H_analytic`, `H_analytic_anchored`, Capelli’s $B'(k)$ — all **[OPEN]**; no claim depending on their internal structure can be tagged **[PROVED]** from this context.
3. **Restore dropped hypotheses** in every gloss: base membership and $a\ge1$ in the boost lemmas, $e_p\ge1$ and odd distinct primes in the product formula, $Q>1$ + uniformity + fixed support in bounded-index/aligned theorems, $b>1$ and $k$-exclusions in the geometric-progression theorem, $(A,B)\neq(0,0)$ in the linear-order theorems, $k$-exclusions in the $\omega_O$ finiteness theorem, and whatever excludes the §3 counterexamples ($u=3,k=2,n=7$; $u=6,k=8,n=63$) from the exponential-factor obstruction. As written those glosses are **[REFUTED]**.
4. **Multiplicity narrative**: replace “prime-power gap” by “$\le1$ distinct prime factor of $2-k$” (including $k=3$) — **[PROVED]** for prime solutions; actual second solutions in the gap regime are **[OPEN]** case-by-case, and the $2/3$ two-solution theorems are **[PROVED]** but imply neither chains nor infinitude.
5. **Transfer lemmas**: **[PROVED]** as implications into $A(c^m)$; **[REFUTED]** as a route to arbitrary fixed $k$.
6. **Remaining infinitude** for each $k\in K_{\text{remaining}}$: **[OPEN]**. Finite computations (zero pairs, chains, singleton counts) are **[PROVED]** only as bounded reports and support at most **[CONJECTURED]** heuristics about seeding and second solutions.
