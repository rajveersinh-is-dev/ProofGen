# Track F (Perspectives 6 & 8) — Analytic NT & Dynamical Systems mod Composite Integers

Independent approach to Erdős Problem 479 for
$K_{\mathrm{remaining}}=\mathbb Z\setminus(\{0,-1,1\}\cup\{\pm2^i:i\ge1\})$,
**without** using any Phase 5 reduction (`ReductionAudit`, `OrderLiftingAndShift`,
`TransferAndMultiplicity` are not imported). The Lean module
`ProofGen/Erdos479/TrackFAnalyticDynamics.lean` imports only the baseline
`ProofGen/Erdos479/Statement.lean` (definitions of `A k` / `solutionSet k`).

**Headline:** unconditional infinitude for a $k\in K_{\mathrm{remaining}}$ is
**not** proved here, and no candidate orbit is proved infinite. What is proved
(in Lean, standard axioms) is an exact separation: all elementary algebra is
isolated in unconditional iffs/implications, and the entire analytic content is
isolated in two explicit prime-existence hypotheses (§1). The dynamical map
$T_k(n)=2^n-k$ is refuted as a universal recurrence by kernel-checked
counterexamples (§3), and §4 identifies the precise analytic obstruction.

---

## 1. Exact theorem targets

Fix $k\in\mathbb Z$ and $A(k)=\{n>0:n\mid 2^n-k\}$
(`ProofGen.Erdos479.A`). Two sufficient analytic hypotheses, each a statement
purely about primes dividing exponential values (neither mentions $A(k)$,
hence neither is a restatement of infinitude):

**(H-pair)** (`TrackFPairHypothesis k`, Lean `def`):
$$\forall B\ \exists p>B\ \exists q,\ p,q\text{ distinct primes},\
q\mid 2^p-k,\ p\mid 2^q-k.$$

**(H-dyn)** (`TrackFDynStepHypothesis k`, Lean `def`): for every $m\in A(k)$
with `(k : ZMod m)` a unit, there is a prime $p\nmid m$ with $p\mid 2^m-k$,
$\operatorname{ord}_m(k)\mid p-1$ (i.e. $p\equiv1\pmod{\operatorname{ord}_m(k)}$),
and `(k : ZMod (m*p))` again a unit.

**Conditional theorems (proved in Lean).**

- `trackF_infinite_of_pairHypothesis : TrackFPairHypothesis k → (A k).Infinite`
  and `trackF_solutionSet_infinite_of_pairHypothesis (hk : k ≠ 1) :
  TrackFPairHypothesis k → (solutionSet k).Infinite`.
- `trackF_infinite_of_dynStepHypothesis : m₀ ∈ A k → IsUnit (k : ZMod m₀) →
  TrackFDynStepHypothesis k → (A k).Infinite` (seed at one $m_0$ suffices).

**Unconditional dynamical criterion (proved in Lean).** For
$(m:\mathbb Z)=2^n-k$, $n\le m$, $\gcd(2,m)=1$:

- `trackF_tk_mem_iff_pow_eq_one : m ∈ A k ↔ (2 : ZMod m)^(m-n) = 1`.
- `trackF_orderOf_two_dvd_sub_of_prime_dvd`: if moreover $m\in A(k)$ and $p$ is
  an odd prime with $p\mid m$, then $\operatorname{ord}_p(2)\mid m-n$.
- `trackF_tk_prime_image_not_mem`: if $m=2^n-k$ is prime, $m\ne2$, $k\ne2$,
  $1\le n\le m$ and $|k-2|<m$, then $m\notin A(k)$.
- `trackF_prime_dvd_two_sub_k` / `trackF_finite_prime_mem_A`: prime
  $p\in A(k)$ forces $p\mid 2-k$; for $k\ne2$ prime solutions are finite.

Neither (H-pair) nor (H-dyn) is claimed necessary (infinitude could in
principle come from prime-power or $\ge3$-prime families), and neither is
claimed true for any specific $k\in K_{\mathrm{remaining}}$.

## 2. Mathematical derivation and exact assumptions

**Pair reduction.** Mod $q$: $2^{pq}=(2^p)^q\equiv k^q\equiv k$ (FLT,
`ZMod.pow_card`), using $q\mid2^p-k$. Mod $p$ symmetrically. Distinct primes
are coprime, so $pq\mid2^{pq}-k$, i.e. $pq\in A(k)$
(`trackF_pair_mem_A`). Unbounded pairs give unbounded elements of $A(k)$
(`Set.infinite_of_forall_exists_gt`). Reformulation: for odd prime $p\nmid k$
with $k\in\langle2\rangle\bmod p$, let $d=\operatorname{ord}_p(2)$ and
$2^r\equiv k\pmod p$; then $p\mid2^q-k\iff q\equiv r\pmod d$. So (H-pair) is:
arbitrarily large $p$ having **a prime divisor $q\ne p$ of $2^p-k$** in the
single residue class $r\bmod d$.

**One-prime step.** For $m\in A(k)$ and a prime $p\nmid m$,
`trackF_mem_mul_prime_iff` (assuming `(k : ZMod m)` is a unit, used only to
cancel $k$ from $k^p\equiv k\pmod m$):
$$mp\in A(k)\iff p\mid2^m-k\ \text{and}\ \operatorname{ord}_m(k)\mid p-1.$$
Forward: mod $m$, $k^p\equiv(2^m)^p=2^{mp}\equiv k$, cancel the unit $k$ to get
$k^{p-1}\equiv1$; mod $p$, $2^{mp}=(2^p)^m\equiv2^m\equiv k$ by FLT.
Backward: the two congruences glue by coprimality. Iteration to infinitude is
pure induction on $t$ in
`trackF_infinite_of_dynStepHypothesis` (each step multiplies by $p\ge2$).
*Remark on the unit assumption:* for odd $m\in A(k)$ it is automatic
mathematically ($ \ell\mid m,\ \ell\mid k\Rightarrow \ell\mid2^m$, impossible),
but it is kept explicit in Lean rather than hidden.

**$T_k$ step.** $m=2^n-k$ satisfies $2^n\equiv k\pmod m$ by definition, so
$m\in A(k)\iff2^m\equiv2^n\pmod m\iff2^{m-n}\equiv1\pmod m$ when $2$ is a unit
mod $m$ (cancel $2^n$). Modulo an odd prime $p\mid m$ this yields
$\operatorname{ord}_p(2)\mid m-n$. If $m$ itself is prime, also
$\operatorname{ord}_m(2)\mid m-1$, hence $\operatorname{ord}_m(2)\mid n-1$,
so $k\equiv2^n\equiv2\pmod m$, i.e. $m\mid k-2$ — impossible for large $m$
unless $k=2$. This is the prime-image obstruction.

**Descent remark (mathematical, not Lean).** $T_k$ does not descend to
$\mathbb Z/M\mathbb Z$: $2^n\bmod M$ depends on $n\bmod\operatorname{ord}_M(2)$,
so the correct finite state is $n\bmod\operatorname{lcm}(M,\operatorname{ord}_M(2))$
($M$ odd). E.g. $M=7$, $k=9$: $1\equiv8\pmod7$ but
$T_9(1)=-7\equiv0$, $T_9(8)=247\equiv2\pmod7$.

## 3. Counterexample checks for candidate recurrences

Kernel-checked in Lean (`trackF_tk_counterexample_nine`,
`trackF_tk_positive_example`):

- $7\in A(9)$ but $T_9(7)=119\notin A(9)$: $7\mid119$ and
  $\operatorname{ord}_7(2)=3\nmid112=119-7$. **Universal $T_k$-preservation is false.**
- $5\in A(7)$ and $T_7(5)=25\in A(7)$: the exact criterion can hold sporadically.

Bounded computation (`erdos-479-research/research/computations/phase6_scripts/trackF_probe.py`,
output `trackF_probe.json`; $A(k)$ searched to $5000$, $T_k$ tested for
$n\in A(k)$, $n\le30$; **not** Lean-checked, claims limited to those bounds):

| $k$ | $n\in A(k)$ | $T_k(n)$ | in $A(k)$? | reason (first failing prime) |
|---|---|---|---|---|
| $-3$ | $5$ | $35$ | No | $\operatorname{ord}_5(2)=4\nmid30$ |
| $13$ | $11$ | $2035$ | No | $\operatorname{ord}_{11}(2)=10\nmid2024$ |
| $17$ | $5$ | $15$ | No | $\operatorname{ord}_5(2)=4\nmid10$ |
| $-5$ | $7$ | $133$ | **Yes** | then $T_{-5}(133)\notin A(-5)$: $251\mid2^{133}+5$, $\operatorname{ord}_{251}(2)=50$ |
| $-6$ | $10$ | $1030$ | **Yes** | then $T_{-6}(1030)\notin A(-6)$: $\operatorname{ord}_{103}(2)=51\nmid 2^{1030}+6-1030$ |
| $-19$ | $9$ | $531$ | **Yes** | then $T_{-19}(531)\notin A(-19)$: $\operatorname{ord}_{53}(2)=52$ |

Also the distinct-prime order conditions are **not sufficient** at prime
powers / the 2-part: e.g. $k=-20$, $n=12$, $T_{-20}(12)=4116=2^2\cdot3\cdot7^3$
passes $\operatorname{ord}_p(2)\mid m-n$ for $p=3,7$ yet $4116\notin A(-20)$
(probe). The exact criterion must be read modulo $m$ itself (prime powers),
as in `trackF_tk_mem_iff_pow_eq_one`. Exceptional small orbit:
$T_5(3)=3$ is a genuine fixed point (consistent with $|k-2|=m$, the boundary
case of the prime-image obstruction); it yields no infinite family.

## 4. Precise obstruction to unconditional infinitude

1. **Primes and fixed order profiles are finite.** Prime $n$ needs $p\mid2-k$
   (proved). If $\operatorname{ord}_p(2)\mid D$ with $D$ fixed then
   $p\mid2^D-1$; if $\operatorname{ind}_p(k)=r$ fixed then $p\mid2^r-k$. Any
   infinite construction must use primes with **unbounded** order and discrete
   log — so no fixed-modulus/fixed-field theorem can suffice.
2. **Bombieri–Vinogradov / Dirichlet do not give the needed prime.** At a seed
   $m$, (H-dyn) needs a prime divisor **of the single integer $2^m-k$** lying
   in the class $1\bmod\operatorname{ord}_m(k)$ (resp. a prime divisor of
   $2^p-k$ in class $r\bmod\operatorname{ord}_p(2)$). BV/Dirichlet produce
   primes in an AP in intervals; they do not force $p\mid2^m-k$. Heuristically
   $2^m-k$ has $\asymp\log m$ distinct prime factors (random-integer model for
   numbers of size $2^m$) while $\operatorname{ord}_m(k)$ can be $\asymp m$ —
   expected number in the target class per seed is $\ll1$; even summed over
   seeds this is a thin equidistribution statement for prime divisors of
   exponential values, with no known unconditional (or GRH) proof at the
   required uniformity.
3. **Chebotarev controls fixed power-residue conditions, not exact order/log.**
   In a fixed Kummer field $\mathbb Q(\zeta_D,2^{1/D},k^{1/D})$ Chebotarev
   (even under GRH) prescribes Frobenius in that fixed extension — power
   residue symbols for fixed $D$. What is needed is exact
   $\operatorname{ind}_p(k)\equiv m\pmod{\operatorname{ord}_p(2)}$ with
   $\operatorname{ord}_p(2)$ unbounded and $p\mid2^m-k$; letting $D$ grow with
   $m$ makes the field degree grow ($\gg D$) and effective error terms
   overwhelm the divisor count $\omega(2^m-k)=O(m)$ in the needed range.
   Deriving (H-pair)/(H-dyn) from GRH-Chebotarev uniformly is therefore open,
   and GRH for Dirichlet $L$-functions alone is insufficient for the same
   reason as BV.
4. **Dynamically**, a $T_k$-orbit staying in $A(k)$ needs
   $(2\bmod m_{t+1})^{\,m_{t+1}-m_t}=1$ at every step (tower-level-2 condition
   on all prime powers dividing $2^{m_t}-k$), cannot pass through a large
   prime image (proved), and fails already at step 1 or 2 in every computed
   $K_{\mathrm{remaining}}$ case above except the tiny $k=5,7$ examples whose
   continuation is untested/infeasible beyond $25\to33554425$ ($k=7$).
   Hence $T_k$ iteration alone cannot prove infinitude for any
   $k\in K_{\mathrm{remaining}}$ with current knowledge.

## 5. Concrete Lean 4 formalization (implemented status)

Implemented in `ProofGen/Erdos479/TrackFAnalyticDynamics.lean` (imports only
`Statement`; no Phase 5 module):

```lean
def TrackFPairHypothesis (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    (q : ℤ) ∣ (2 : ℤ) ^ p - k ∧ (p : ℤ) ∣ (2 : ℤ) ^ q - k

def TrackFGoodStep (k : ℤ) (m p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ m ∧ (p : ℤ) ∣ (2 : ℤ) ^ m - k ∧ orderOf (k : ZMod m) ∣ p - 1

theorem trackF_tk_mem_iff_pow_eq_one ... : m ∈ A k ↔ (2 : ZMod m) ^ (m - n) = 1
theorem trackF_mem_mul_prime_iff ... : m * p ∈ A k ↔ TrackFGoodStep k m p
theorem trackF_infinite_of_pairHypothesis : TrackFPairHypothesis k → (A k).Infinite
theorem trackF_infinite_of_dynStepHypothesis : ... → TrackFDynStepHypothesis k → (A k).Infinite
theorem trackF_tk_counterexample_nine : 7 ∈ A 9 ∧ 119 ∉ A 9 ∧ (119 : ℤ) = 2^7 - 9
```

Remaining proposal (not implemented, in priority order):
(a) discrete-log reformulation lemma
`p ∣ 2^q - k ↔ q ≡ ind_p(k) [MOD ord_p(2)]` under $2$ a unit mod $p$ and
$k\in\langle2\rangle$, via `ZMod.unitOfCoprime`, `orderOf_units`,
`pow_eq_pow_iff_modEq` — the exact bridge to Chebotarev language;
(b) squarefree-block generalization of `trackF_mem_mul_prime_iff` (AGP-style
subset products) with the inhomogeneous congruences
$mQ\equiv\ell_p\pmod{\operatorname{ord}_p(2)}$;
(c) any future analytic theorem must enter as a new **proved** theorem
discharging `TrackFPairHypothesis`/`TrackFDynStepHypothesis` for a specific
$k$ — not as an added axiom (forbidden by `AGENTS.md`).

**Verification (exact).**
`lake env lean ProofGen/Erdos479/TrackFAnalyticDynamics.lean` → exit `0`,
no warnings/errors. Standalone axiom audit (importing only this module)
→ exit `0`; all 12 declarations
(`trackF_prime_dvd_two_sub_k`, `trackF_finite_prime_mem_A`,
`trackF_tk_mem_iff_pow_eq_one`, `trackF_orderOf_two_dvd_sub_of_prime_dvd`,
`trackF_tk_prime_image_not_mem`, `trackF_pair_mem_A`,
`trackF_infinite_of_pairHypothesis`,
`trackF_solutionSet_infinite_of_pairHypothesis`, `trackF_mem_mul_prime_iff`,
`trackF_infinite_of_dynStepHypothesis`, `trackF_tk_counterexample_nine`,
`trackF_tk_positive_example`) depend only on
`[propext, Classical.choice, Quot.sound]`; the same names were added to
`erdos-479-research/formal/AxiomAudit.lean`. No `sorry`/`admit`/`axiom`/
`native_decide` tokens in the module.
**Full `lake build` → exit `1`**, solely from the unrelated parallel-track
file `ProofGen/Erdos479/BridgeLiftingTransfer.lean` (errors e.g. unknown
`Nat.dvd_sub'`, unknown `ℓ`, unsolved goals at lines 264–660), while
`TrackFAnalyticDynamics` itself reported `Built`. Full-project sign-off
therefore remains blocked by that file; Track F claims above are verified at
module level only. `Erdos479Statement` remains **OPEN** on
$K_{\mathrm{remaining}}$.
