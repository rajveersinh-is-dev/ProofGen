Inspecting your Phase 6, 8, and 9 files to test only extensions that advance infinitude / unbounded X(n) — no disconnected helpers.
Phase 6 collapses the dichotomy to unbounded `outsideOrderIndex`; Phase 8 pinning is conditional on a preseed. Now checking definitions and prior conditional branches to see which can be eliminated, not merely restated.
Pinning for `M=2p` turns out equivalent to the reciprocal condition (since `p≡1 mod ord_p(4)`), so it adds no new restriction there. Checking the prime-pair supply route and its remaining branches next.
Computation hit a print-size issue on huge bounds (not a math failure); fixing the script to report only digit counts.
Brute force confirms the proposed e=1 adjoin criterion (158,040 cases, no mismatches) and the k=6 pair sits in the `a_q=p` branch. Testing whether the naive e>1 extension fails, to delimit the criterion honestly.
Found a clean e>1 obstruction by hand (`M=1,p=3,k=5,e=2`: naive conditions hold but `9∉A₅`), so the slow search is unnecessary. Checking one more pair example for the growth dichotomy before writing up.
# Programme D — Structural Theorem Research: Erdős Problem 479

## (1) Precise research question

Can any of the following genuinely advance infinitude of
$A_k=\{n>0:n\mid 2^n-k\}$ (equivalently unboundedness of $X(n)$), rather than
merely reformulating known conditionals?

1. Stronger lower bounds on $X(n)=\mathtt{outsideOrderIndex}\ n$, or new
   restrictions on $\operatorname{ord}_{\mathrm{oddPart}\,n}(k)$;
2. Combining `preseed_cofactor_residue_pinning` with the growth bound
   $p\le 2^{\operatorname{ord}_p(4)}+1$;
3. Weakening reciprocal-pair divisibilities $p\mid 4^q-k$, $q\mid 4^p-k$ to
   pure order-divisibility conditions;
4. Eliminating conditional branches in earlier reductions
   ($H_{\mathrm{adjoin}}\lor H_{\mathrm{pair}}$, fixed-seed adjoining,
   Wieferich branch, $p<q$ ordering, $e=1$ vs $e>1$, even/odd anchor).

**Answer in one line:** No unconditional infinitude for remaining $k$ is
obtained. One genuine strengthening is found: the order identity inside
pinning holds *unconditionally*, yielding an exact $e=1$ preseed-adjoining
criterion. Everything else is either already exact in the files, equivalent
to the existing prime-supply gap, or refuted below by explicit
counterexamples. No disconnected helper lemmas are proposed.

## (2) Definitions and assumptions used

As in the inspected files (`Statement.lean:30-35`,
`OrderLiftingAndShift.lean:101-115`):

- $A_k=\{n\in\mathbb N:0<n\land (n:\mathbb Z)\mid 2^n-k\}$;
  $\mathtt{solutionSet}\ k=A_k$ for $k\ne1$.
- $\mathrm{oddPart}\ n=n/2^{v_2(n)}$;
  $\Lambda(n)=\operatorname{lcm}_{p\mid\mathrm{oddPart}\,n}\operatorname{ord}_p(2)$
  (`oddPrimeOrderLcm`, empty lcm $=1$);
  $X(n)=\Lambda(n)/\gcd(\Lambda(n),n)$ (`outsideOrderIndex`).
- $d_p=\operatorname{ord}_p(4)$ for odd primes $p$;
  $a_p$ denotes, when it exists, the unique $a<d_p$ with $4^a\equiv k\pmod p$.

Assumptions are stated per claim. The quantitative bound in §3.1 needs
$k\notin\{-1,0,1\}$ (i.e. $|k|\ge2$). Pinning/adjoining needs $M\ge1$, $p$
prime, $p\nmid 2M$, $e\ge1$. Reciprocal pairs need distinct odd primes.

Existing exact inputs used (file/line):

- Phase 6: $\operatorname{ord}_{\mathrm{oddPart}\,n}(k)=X(n)$ for $n\in A_k$
  (`Phase6LiftingDichotomy.lean:168-169`);
  $\mathrm{oddPart}\,n\mid k^{X(n)}-1$ (`:294-300`);
  finiteness for $X(n)\le B$ and
  $(A_k).\mathrm{Infinite}\iff X$ unbounded on $A_k$ (`:303-361`);
  LTE formula $\operatorname{ord}_{p^e}(2)$
  (`:507-509`); exponent cap $e\le v_p(k^{\operatorname{ord}_p k}-1)$
  (`:699-720`); odd-$k$ parity exclusion (`:726-754`).
- Phase 5: $\operatorname{ord}_{p^e}(k)=\operatorname{ord}_p(k)$ for
  $p^e\mid n\in A_k$ (`OrderLiftingAndShift.lean:40-44`).
- Phase 8 preseed: $Mp^e\in A_k\Rightarrow$
  $\operatorname{ord}_q(k)\mid X(M)$ for odd $q\mid M$,
  $\mathrm{oddPart}\,M\mid k^{X(M)}-1$, $2^{v_2(M)}\mid k$, $p\mid2^M-k$
  (`Phase8SeedAndObstructions.lean:90-95`), and finiteness of such $Mp^e$
  with $X(M)\le B$ when $k\ne2^i$ for all $i$ (`:208-211`).
- Phase 9 pinning: $\operatorname{ord}_{\mathrm{oddPart}\,M}(2^M)=X(M)$ and
  $p^e\equiv r\pmod{X(M)}$ for every $r$ with $(2^M)^r\equiv k$
  (`Phase9DirectSeed.lean:610-614`).
- Phase 9 orders: $r\mid4^x-k\iff \neg r\mid k\land
  \operatorname{ord}_r(k)\mid d_r\land\exists a<d_r,\,4^a\equiv k,\,
  x\equiv a\pmod{d_r}$ (`Phase9ReciprocalOrders.lean:352-357`);
  $p\le2^{d_p}+1$ (`:449-450`); smaller/larger prime order formulas
  (`:391-394`, `:479-488`).
- Prime supply: `admissibleFourPrimes` infinite for $k\notin\{-1,0,1\}$
  and `ReciprocalFourPrimeSupply` definition/equivalence for $k\ne4^i$
  (`Phase9PrimePairConstruction.lean:40-41,111-112,468-472,505-507`);
  Bang-based $k=4$ case (`:557-558`).
- Reductions to be branch-tested: $H_{\mathrm{adjoin}}\lor H_{\mathrm{pair}}$
  (`ClosingReductions.lean:138-147`), $H_{\mathrm{adjoin}}$
  (`MultiPrimeExtensions.lean:377-380`), $H_{\mathrm{pair}}$
  (`ClosingReductions.lean:72-76`).

## (3) Complete mathematical argument or explicit failed attempt

### 3.1 Item (1): lower bounds on $X(n)$ / restrictions on $\operatorname{ord}_{\mathrm{oddPart}\,n}(k)$

**No stronger restriction exists at the level of $\mathrm{oddPart}$:**
Phase 6 already gives the *equality*
$\operatorname{ord}_{\mathrm{oddPart}\,n}(k)=X(n)=
\operatorname{lcm}_p \operatorname{ord}_p(k)$ for $n\in A_k$, and per prime
$\operatorname{ord}_p(k)=d_p^{(2)}/\gcd(d_p^{(2)},n)$ where
$d_p^{(2)}=\operatorname{ord}_p(2)$. Prime powers add nothing new:
$\operatorname{ord}_{p^e}(k)=\operatorname{ord}_p(k)$ (Phase 5), so the only
prime-power restriction is the already-formalized cap
$e\le v_p(k^{\operatorname{ord}_p(k)}-1)$ (Phase 6), which is finite for
fixed $k,p$ but gives no uniform bound.

**One genuine quantitative sharpening (necessary only).** For
$n\in A_k$, $k\notin\{-1,0,1\}$:

$$\mathrm{oddPart}\,n\ \le\ |k|^{X(n)}+1,\qquad
2^{v_2(n)}\le |k|,\qquad\text{hence}\qquad
n\le |k|\bigl(|k|^{X(n)}+1\bigr).$$

*Proof.* $\mathrm{oddPart}\,n\mid k^{X(n)}-1$ in $\mathbb Z$ (Phase 6),
$k^{X(n)}-1\ne0$ since $|k|\ge2$, $X(n)\ge1$, and
$|k^{X(n)}-1|\le|k|^{X(n)}+1$. The $2$-part divides $k$
(`two_pow_dvd_k_of_mem_A`, used in Phase 6 finiteness). ∎

This improves the product bound $\prod_{C\le B}|k^C-1|$ inside
`finite_mem_A_of_outsideOrderIndex_le` to $|k|(|k|^B+1)$ for $X(n)\le B$,
as an *inline* replacement in that proof. It is purely necessary: it
restates finiteness of bounded-$X$ sets and cannot manufacture elements
of $A_k$. Coefficient $1$ in the logarithm is best possible as a general
inequality: for $k=2$ and Mersenne prime $p=2^d-1$, $p\in A_2$,
$X(p)=\operatorname{ord}_p(2)=d=\log_2(p+1)$, saturating
$p\le2^{X(p)}+1$. For arbitrary $n$ no bound $X(n)\ge f(n)\to\infty$ is
possible: $X(2^a)=1$; $X(21)=2$ ($\Lambda=\mathrm{lcm}(2,3)=6$,
$\gcd(6,21)=3$); $X(903)=2$ ($\Lambda=\mathrm{lcm}(2,3,14)=42$,
$\gcd(42,903)=21$). For actual remaining-$k$ solutions $X(n)$ is typically
enormous compared with $\log n$ (computed: $k=9$, $n=2228071\in A_9$,
$X(n)=524248$; $k=27$, $n=174934013$, $X(n)=7287800$), so the logarithmic
necessary bound is far from characterizing solutions.

**Verdict (1):** exact restrictions already present; quantitative bound
sharpened but non-sufficient. No infinitude advance.

### 3.2 Item (2): pinning $+$ growth $p\le2^{\operatorname{ord}_p(4)}+1$

*Failed attempt, made explicit.* Let $p<q$ be an anchored reciprocal pair
for even $k$: $p\mid4^q-k$, $q\mid4^p-k$. By the exact discrete-log iff
(Phase 9), with $d_p=\operatorname{ord}_p(4)$, $d_q=\operatorname{ord}_q(4)$:

$$q\equiv a_p\pmod{d_p},\qquad p\equiv a_q\pmod{d_q}
\qquad(a_p<d_p,\ a_q<d_q).$$

Pinning with preseed $M=2q$ (adjoin $p$) says
$p\equiv r\pmod{X(2q)}$ where $(4^q)^r\equiv k\pmod q$ and
$X(2q)=d_q$. Since $d_q\mid q-1$, $q\equiv1\pmod{d_q}$, this is
*equivalent* to $p\equiv a_q\pmod{d_q}$; similarly $M=2p$ pinning is
equivalent to $q\equiv a_p\pmod{d_p}$ because $p\equiv1\pmod{d_p}$.
Pinning adds no new congruence for reciprocal pairs.

Growth gives only $d_p\ge\log_2(p-1)$, $d_q\ge\log_2(q-1)$ (sharp:
Fermat primes $3,5,17,257,65537$ attain $p=2^{d_p}+1$). Combining yields
only the dichotomy, from $p\equiv a_q\pmod{d_q}$, $a_q<d_q$:

- **Case $d_q\le p$:** then $q\le2^{d_q}+1\le2^p+1$.
- **Case $d_q>p$:** then $a_q=p$ exactly, i.e. $4^p\equiv k\pmod q$ with
  discrete log precisely $p$, and
  $\operatorname{ord}_q(k)=d_q/\gcd(d_q,p)$.

Both cases occur: $(p,q,k)=(239,263,12)$ has $d_q=131\le239$,
$a_q=108\equiv239\pmod{131}$ (Case 1);
$(p,q,k)=(211,15667,6)$ has $d_p=105$, $a_p=22$,
$d_q=7833>211$, $a_q=211=p$ (Case 2, $6611474=2pq\in A_6$).
Neither case contradicts nor constructs pairs; Case 2 is the statement
that $q\mid4^p-k$ is a *primitive* divisor with exact discrete log $p$,
which for non-homogeneous $4^p-k$ ($k$ not a power of $4$) is precisely
the unproved prime-supply condition. For fixed preseed $M$ the situation
is even starker: pinning plus $p\mid2^M-k$ confines $p$ to the finitely
many prime divisors of the fixed integer $2^M-k$.

**Verdict (2):** pinning $+$ growth is equivalent to the pair conditions
plus logarithmic modulus bounds. Circular as a construction; no descent,
no contradiction, no existence.

### 3.3 Item (3): weakening reciprocal pairs to order-divisibility

The exact weakening available is already formalized: for odd prime $r$,
$r\mid4^x-k$ iff $\neg r\mid k$, $\operatorname{ord}_r(k)\mid d_r$
(subgroup membership $k\in\langle4\rangle$), and $x\equiv a_r\pmod{d_r}$
for the canonical discrete log $a_r$ (Phase 9
`four_pow_sub_dvd_iff_discreteLog`). The congruence cannot be dropped:

**Counterexample to order-only weakening.** Take $r=7$, $k=2$, $x=13$.
Then $d_7=\operatorname{ord}_7(4)=3$, $a_7=2$ ($4^2\equiv2\pmod7$),
$\operatorname{ord}_7(k)=3\mid d_7$, and
$\operatorname{ord}_7(4^{13})=3=\operatorname{ord}_7(k)$ since
$13\equiv1\pmod3$. All order-equality/divisibility data match those of a
true divisibility, yet $4^{13}\equiv4\not\equiv2\pmod7$, i.e.
$7\nmid4^{13}-2$. Same-order elements of $\langle4\rangle$ differ by a
unit power; the residue class of the exponent modulo $d_r$ is essential.

Moreover for the specific shape $2pq$ with $k$ even and distinct odd
primes $p,q$, the pair conditions are *necessary and sufficient* for
$2pq\in A_k$: sufficiency is `reciprocalTwo_mem_A`; necessity follows by
Frobenius mod $p$ and mod $q$ ($(2^{2q})^p\equiv2^{2q}\pmod p$). So
"$2pq\in A_k$" cannot be weakened either. Infinitude in general does not
require this shape (e.g. $167716=4\cdot23\cdot1823\in A_{12}$ uses anchor
$4$; odd-$k$ solutions use base $2$ pairs), but that is a different
construction problem, not a weakening of the pair predicate.

**Verdict (3):** order-divisibility plus canonical congruences is exact
but equivalent; pure order conditions are strictly weaker and false as
sufficient conditions (counterexample above).

### 3.4 Item (4): eliminating conditional branches

| Branch | Verdict |
|---|---|
| Phase 5 Wieferich alternative | Already eliminated in Phase 6 by the exact identity $\operatorname{ord}_{\mathrm{oddPart}\,n}(k)=X(n)$ + finiteness. No further content. |
| Fixed-seed adjoining ($M$ fixed, $Mp^e\in A_k$, $k\ne2^i$) | Cannot be iterated: preseed forces $p\mid2^M-k$, a finite set; formalized as `finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`. Dead ends are concrete (§4). Seed must grow. |
| $H_{\mathrm{adjoin}}(k)\lor H_{\mathrm{pair}}(k)$ for $K_{\mathrm{remaining}}$ | **Not eliminated.** §3.2–3.3 show both are the same bottleneck: a prime divisor of $2^M-k$ (resp. $4^p-k$) in a prescribed residue class modulo $X(M)$ (resp. $d_p$), for *growing* $M$ (resp. $p$). |
| $k=4^i$ exception in supply equivalence | Already discharged: Bang gives `ReciprocalTwoHypothesis 4`, and $k=2^{2i}$ infinitude is in `SpecialCases`. Irrelevant to remaining $k$. |
| $p<q$ vs $q<p$ ordering | Eliminated by definition of `ReciprocalFourPrimeSupply` (smaller prime named $p$). No mathematical content gained. |
| `admissibleFourPrimes` supply of smaller primes | The branch "no admissible $p$" is eliminated unconditionally (Dirichlet; Phase 9). The remaining branch is exactly: prime divisor $q>p$ of $4^p-k$ with $q\equiv a_p\pmod{d_p}$. |
| Even anchor $2^a$ vs odd (base-2) pairs | Genuine parity split for *constructions* ($2\in A_k$ iff $k$ even), although the adjoin criterion in §6 is parity-unified. |
| $e=1$ vs $e>1$ | **Not eliminated.** Frobenius $a^p\equiv a$ works only mod $p$. Counterexample §4. |

**One branch genuinely eliminated (new):** the hypothesis $Mp^e\in A_k$
in the first conjunct of `preseed_cofactor_residue_pinning` is
superfluous. Inspection of its proof (`Phase9DirectSeed.lean:646-792`)
shows both divisibilities proving
$\operatorname{ord}_{\mathrm{oddPart}\,M}(2^M)=X(M)$ are unconditional in
$M$ (the $h2Mpe$ block is unused for `hord_eq`); alternatively the LTE
formula plus `lcm_div_gcd_eq` gives it directly, the $p$-part cancelling
because $v_p(M)=e$ exceeds $v_p(\operatorname{ord}_{p^e}2)=\max(0,e-\beta_p)$.
This unlocks the *sufficiency* direction of the adjoin criterion in §6.

## (4) Counterexamples and edge cases examined

- **Arbitrary-$n$ lower bounds fail:** $X(2^a)=1$, $X(21)=2$, $X(903)=2$ (§3.1).
  Bound sharpness: Mersenne primes for $k=2$ saturate
  $\mathrm{oddPart}\le|k|^X+1$; $|k|\ge2$ is essential ($k=-1$, $n=3\in A_{-1}$,
  $X(3)=2$, $3\not\le1^2+1$).
- **Growth bound sharp:** $p=3,5,17,257,65537$ give
  $p=2^{\operatorname{ord}_p(4)}+1$; no stronger general bound exists.
- **Both growth dichotomy cases occur:** $(239,263;k{=}12)$ Case 1,
  $(211,15667;k{=}6)$ Case 2 (§3.2).
- **Order-only weakening false:** $(r,k,x)=(7,2,13)$ (§3.3).
- **Dead-end seeds = pinning failures** (Phase 8 examples, recomputed):
  $k=-26,M=7$: $X=3$, forced $r\equiv1\pmod3$, only candidate
  $11\mid2^7+26=154$ has $11\equiv2\pmod3$.
  $k=18,M=14$: $X=3$, $r\equiv1$, candidate $167\mid2^{14}-18$,
  $167\equiv2\pmod3$.
  $k=53,M=15$: $X=4$, $r\equiv1\pmod4$, candidate $727$,
  $727\equiv3\pmod4$.
  $k=12$, $M=2,4$: $X=1$ (vacuous pinning) but $2^M-12\in\{-8,4\}$ has no
  odd prime divisor $\nmid M$; $M=5$: candidate $5\mid M$ excluded.
  Pinning is sharp in each case, not an artifact.
- **$e>1$ sufficiency fails:** $M=1$, $p=3$, $e=2$, $k=5$ satisfy the naive
  conditions ($1\mid k$, $X(1)=1$ vacuous, $3\mid2^1-5$) yet
  $9\notin A_5$ since $2^9-5=507=3\cdot169$ is not divisible by $9$.
  Hence the §6 criterion is stated only for $e=1$.
- **Degenerate preseeds:** $M=1$ or $M=2^a$ gives $\mathrm{oddPart}\,M=1$,
  $X(M)=1$; pinning is vacuous ($\bmod\,1$) and the real condition is
  $p\mid2^M-k$ resp. $2^a\mid k$. $p=3$ gives $d_p=1$; congruences mod $1$
  are vacuous and the pair condition collapses to $k\equiv1\pmod3$.
  $p=q$ is excluded throughout: $p\mid4^p-k$ forces $p\mid k-4$, finite.
  $r\mid k$ must be excluded in discrete-log criteria ($\operatorname{ord}$
  of $0$ in `ZMod p` is $0$ in Lean, breaking divisibility formulations);
  in adjoin criteria $p\mid2^M-k$ with $p$ odd already implies $\neg p\mid k$.
- **$k=-1,0,1$:** pinning hypotheses are vacuous or impossible except when
  $\mathrm{oddPart}\,M=1$; finiteness statements correctly exclude them.

## (5) Sources consulted

Inspected files (no new literature was needed; no web search performed):

- `ProofGen/Erdos479/Statement.lean` — definitions, `solutionSet_eq_A`.
- `ProofGen/Erdos479/OrderLiftingAndShift.lean` — $X,\Lambda$ definitions,
  prime-power order equality.
- `ProofGen/Erdos479/Phase6LiftingDichotomy.lean` — exact collapse,
  finiteness/unboundedness iff, LTE order formula, exponent cap, parity exclusion.
- `ProofGen/Erdos479/Phase8SeedAndObstructions.lean` — preseed theorem,
  preseed finiteness, anchored pairs, dead-end examples, smaller-prime collapse.
- `ProofGen/Erdos479/Phase9DirectSeed.lean` — witnesses, $T_k$ criterion,
  $k=-6$ refutation, `preseed_cofactor_residue_pinning` (proof inspected for
  hypothesis-usage).
- `ProofGen/Erdos479/Phase9ReciprocalOrders.lean` — discrete-log iff,
  growth bound, larger/smaller order formulas.
- `ProofGen/Erdos479/Phase9PrimePairConstruction.lean` — admissible primes,
  `ReciprocalFourPrimeSupply`, Bang case $k=4$.
- `ProofGen/Erdos479/ClosingReductions.lean`,
  `MultiPrimeExtensions.lean`, `SpecialCases.lean` — reduction branches
  tested in §3.4.

Mathlib results as used in those files: `orderOf_pow'`,
`ZMod.orderOf_dvd_card_sub_one`, `ZMod.pow_card`,
`Nat.exists_prime_gt_modEq_one` and
`Nat.forall_exists_prime_gt_and_zmodEq` (Dirichlet), and
`exists_prime_orderOf_two_eq` (Bang–Zsigmondy) for $k=4$.

Computational check (exploratory, not a Lean proof): a Python script
(`%TEMP%/opencode/erdos479_d_check.py`) recomputing $X(n)$, dead-end
pinning residues, the $k=6$ pair data ($d_{211}=105,a_{211}=22$;
$d_{15667}=7833,a_{15667}=211$), known-solution $X(n)$ values, and a brute
test of the §6 adjoin criterion for $k\in[-30,30]$, $M\le60$, primes
$p<200$, $p\nmid M$: **158040 cases, 0 mismatches**.

## (6) Lean declarations or computational artifacts proposed

Only declarations on the main chain are proposed. The first is an
extraction of an unconditional sub-proof already inside pinning; the
second is its direct application. The quantitative bound of §3.1 is
*not* proposed as a standalone lemma (necessary-only; disconnected from
construction) — at most an inline strengthening of the bound inside the
existing finiteness proof.

```lean
/-- Unconditional order identity (first conjunct of
    `preseed_cofactor_residue_pinning` with the superfluous hypothesis
    `M * p^e ∈ A k` removed; proof = the `ho_dvd_pow` + `hlcm_ord`
    blocks of Phase9DirectSeed:646-792, or LTE + `lcm_div_gcd_eq`). -/
theorem orderOf_two_pow_mod_oddPart_eq_outsideOrderIndex {M : ℕ} (hM : 1 ≤ M) :
    orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M

/-- Exact squarefree preseed adjoining (e = 1 only; e > 1 fails, §4).
    Necessity: `preseed_cofactor_orderOf_k_dvd_outsideOrderIndex`.
    Sufficiency: CRT over pairwise coprime `2^(v₂M)`, `oddPart M`, `p`,
    using the unconditional identity above for the middle factor
    (`pow_mod_orderOf`) and `ZMod.pow_card` Frobenius for `p`. -/
theorem preseed_adjoin_prime_iff {k : ℤ} {M p : ℕ}
    (hM : 1 ≤ M) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : ¬ p ∣ M) :
    M * p ∈ A k ↔
      (((2 ^ M.factorization 2 : ℕ) : ℤ) ∣ k) ∧
      (∃ r : ℕ, (2 : ZMod (oddPart M)) ^ (M * r) = (k : ZMod (oddPart M)) ∧
        p ≡ r [MOD outsideOrderIndex M]) ∧
      ((p : ℤ) ∣ (2 : ℤ) ^ M - k)
```

This is the sharp form of the bottleneck: adjoining a new prime to a
preseed $M$ is *equivalent* to (i) the 2-part condition, (ii) existence of
the discrete log $r$ modulo $\mathrm{oddPart}\,M$ with $p$ in its pinned
class, and (iii) $p\mid2^M-k$. Specializing $M=2p$ and $M=2q$ recovers the
reciprocal-pair order/congruence formulation already available from
`reciprocalTwo_mem_A` and `four_pow_sub_dvd_iff_discreteLog`; no separate
pair lemma is proposed.

Computational artifact: the Python brute-force/test script described in
§5 (dead-end tables, pair dichotomy data, 158040-case adjoin-iff test).
These statements are **proposed, not formalized or build-verified here**;
no files were edited and no `lake build` was run for them.

## (7) Remaining gaps

1. **The core existence gap is untouched.** For infinitely many preseeds
   $M$ (with $2^{v_2(M)}\mid k$ and discrete log $r_M$ existing), one needs
   a prime divisor $p\nmid2M$ of $2^M-k$ with $p\equiv r_M\pmod{X(M)}$.
   For fixed $M$ this is finite ($p\mid2^M-k$); for growing $M$ it is
   equivalent to $H_{\mathrm{adjoin}}$/$H_{\mathrm{pair}}$. Dirichlet
   supplies primes in an arithmetic progression but not prime divisors of
   a fixed $2^M-k$; controlling discrete logs $a_p,a_q$ for prime divisors
   of $4^p-k$ is analytic/algebraic input (Chebotarev-type) not present
   in the files.
2. **Prime powers:** $e>1$ adjoining needs a Hensel/LTE lift of
   $p\mid2^M-k$ to $p^e\mid(2^M)^{p^e}-k$ plus higher congruences; pinning
   mod $X(M)$ does not control the $p^e$ factor (§4 counterexample).
   Composite $M$ also needs $r_M$ modulo prime powers $q^f$, not only primes.
3. **Odd $k$:** the base-2 analogue of the supply problem (Track F pairs)
   has the same gap with $d_p^{(2)}$ in place of $d_p^{(4)}$.
4. No stronger lower bound on $X(n)$ beyond §3.1's logarithmic necessary
   bound is possible in general (sharpness examples), and $X(n)$-growth
   alone is necessary, not sufficient, for membership.

## (8) Candid confidence assessment

- **High confidence (≈95%)** in the exact identities, the equivalence of
  pinning with pair conditions for $M=2p,2q$, the growth dichotomy with
  both cases realized, the order-only counterexample $(7,2,13)$, the
  $e>1$ counterexample $(M,p,e,k)=(1,3,2,5)$, and the dead-end pinning
  computations — these are elementary order arguments, independently
  recomputed.
- **Medium-high confidence (≈85–90%)** that `preseed_adjoin_prime_iff` is
  correct as stated (complete CRT proof sketch; 158040 brute cases with
  no mismatch) and formalizable by reusing the existing pinning/preseed
  proof blocks, though the CRT assembly in Lean is tedious.
- **Low confidence (<10%)** that pinning $+$ growth, or any weakening
  examined here, yields infinitude for remaining $k$ without new analytic
  input: every attempt reduced exactly to the known prime-supply
  statement. The honest advance is reformulation sharpness (unconditional
  order identity; exact adjoin criterion; pinpointing that dead ends are
  pinning failures), not progress toward existence.
- Existing file theorems are cited as inspected (not re-built in this
  session); proposed declarations in §6 are unproved proposals.
