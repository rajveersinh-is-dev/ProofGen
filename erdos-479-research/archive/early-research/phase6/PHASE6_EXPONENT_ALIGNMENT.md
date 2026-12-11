# Phase 6 — Track D: Exponent Alignment, Refutation of Bare `NAP`, & Recurrence Criteria

## 1. Refutation of Bare Non-AP Condition (`NAPBare`)
During Phase 6 Cycle 1, `W1_SubQ_TrackD_Alignment` proposed a weakened non-arithmetic-progression exponent alignment property `NAP(k)` asking for an infinite set $S \subseteq \mathbb N$ of exponents such that every $s \in S$ admits some odd $Q$ with $Q \mid 2^s - k$ and $\forall p^e \mid Q,\, Q \equiv s \pmod{\mathrm{ord}_{p^e}(2)}$.

Independent auditing by Antigravity immediately caught a fatal circularity/degeneracy if $Q$ is not forced unbounded (`NAPBare`):
- **`bare_NAP_of_odd_mem_A` (`ProofGen/Erdos479/Phase6MonomialAndAlignment.lean`)**:
  Whenever $A(k)$ contains **even a single** odd element $Q_0$ (for example $Q_0 = 1$ or any single prime $p \mid 2 - k$), setting constant $Q_s := Q_0$ on the infinite arithmetic progression $s_t := Q_0 + t \cdot \mathrm{ord}_{Q_0}(2)$ witnesses `NAPBare k` **regardless of whether $A(k)$ is infinite**.

## 2. Repaired Criteria: `NAPUnbounded` & `RecurrenceAlign`
Antigravity and Tinsel Alpha's Track E/D framework repaired the definition into two non-circular, genuinely sufficient criteria (`ProofGen/Erdos479/Phase6MonomialAndAlignment.lean`):

1. **`NAPUnbounded k`**:
   $$\forall B : \mathbb N,\; \exists s,\, Q : \mathbb N,\quad \mathrm{Odd}(Q) \land B < Q \land Q \mid 2^s - k \land \forall p^e \mid Q,\, Q \equiv s \pmod{\mathrm{ord}_{p^e}(2)}.$$
   - **`ExpFamAP_implies_NAPUnbounded`**: Phase 5's arithmetic-progression criterion `ExpFamAP k` implies `NAPUnbounded k`.
   - **`NAPUnbounded_implies_infinite`**: `NAPUnbounded k → (solutionSet k).Infinite` (via `odd_mem_A_of_prime_pow_align`).

2. **`RecurrenceAlign k`** (Repaired SubQ recursive alignment $R(k)$):
   Sequences $(s_t, Q_t)$ starting at odd $Q_0 > 1$ with $Q_0 \mid 2^{s_0} - k$, $Q_0 \equiv s_0 \pmod{\mathrm{ord}_{Q_0}(2)}$, and at each step $t \ge 0$ a fresh odd prime $q \nmid Q_t$ satisfying:
   - $s_{t+1} = s_t + \mathrm{ord}_{Q_t}(2)$, $Q_{t+1} = Q_t \cdot q$,
   - $q \mid 2^{s_{t+1}} - k$,
   - $q \equiv 1 \pmod{\mathrm{ord}_{Q_t}(2)}$, and $Q_t \equiv s_{t+1} \pmod{\mathrm{ord}_q(2)}$.
   - **`RecurrenceAlign_implies_infinite`**: Proves inductively that $Q_t \in A(k)$, $Q_t < Q_{t+1}$, and $Q_t \equiv s_t \pmod{\mathrm{ord}_{Q_t}(2)}$ using `Nat.lcm (orderOf (2 : ZMod (Q t))) (orderOf (2 : ZMod q))`, yielding `(solutionSet k).Infinite`.

## 3. Dynamical Prime & Squarefree Block Step Formulation (`Track F`)
Extending `mem_A_mul_prime_iff` (`GoodPrimeStep`):
- **`GoodPrimeStep k m p`**: for odd $m \in A(k)$ and prime $p \nmid m$, $m p \in A(k) \iff p \mid 2^m - k \land p \equiv 1 \pmod{\mathrm{ord}_{m_{\mathrm{odd}}}(k)}$.
- **`GoodBlockStep k m Q`** (`mem_A_mul_of_goodBlockStep`, `infinite_of_goodBlockStep`): generalizes from single primes to odd squarefree coprime blocks $Q > 1$: if $\mathrm{ord}_{m_{\mathrm{odd}}}(k) \mid Q - 1$ and $p \mid 2^{m(Q/p)} - k$ for each $p \mid Q$, then $m Q \in A(k)$; existence of a `GoodBlockStep` for every $m \in A(k)$ implies `(solutionSet k).Infinite`.

## 4. Open Obstruction
Neither `ExpFamAP k`, `NAPUnbounded k`, `RecurrenceAlign k`, nor universal `GoodBlockStep` existence is known unconditionally for any $k \in K_{\mathrm{remaining}}$: aligning $p \equiv 1 \pmod D$ with the divisor condition $p \mid 2^m - k$ (or $p \mid 2^{s_{t+1}} - k$) on $A(k)$ hits standard Artin / Wieferich / Zsigmondy prime-supply barriers.
