Investigating product compensation for Erdos 479 — no build, hunting a concrete break or the exact obstruction for your even $k_0$.
Exact criterion confirms compensation is real but constrained. Now testing whether $r\ge3$ simultaneous choice or fixed cofactors $C=6,10$ actually beats the $r=2$ supply bottleneck.
First probe hit a bug in my order routine (found and fixing) — the $k=-8$ triple should appear once corrected.
Subset data is revealing: $k=10,p=13$ hits the congruence but fails sharpness, while $k=-8,p=43$ sharpness hinges on excluding $3$. Now classifying the sporadic triples found for other $k\in K_{\rm remaining}$.
All computations reproduce from the repo copies. Now writing the Cycle-2 report with the exact criterion, gcd exclusion, and per-$k_0$ cofactor table.
Delivered to `research/phase10/agent_outputs/wave2/w2_deepen_compensation.md` (8 required sections; no `lake build` run). Computational probes saved as `research/phase10/computational/w2_compensation_probe.py`, `w2_compensation_probe2.py`, `w2_compensation_probe3.py`.

## Verdict: no unconditional break of the bottleneck — exact obstruction proved

**Theorem A (compensated criterion).** For $n=2^cC_{\rm odd}pq$, membership is equivalent to $c\le v_2(k)$ plus $Xq\equiv a_p\pmod{d_p}$, $Xp\equiv a_q\pmod{d_q}$ (with $X=2^{c-1}C_{\rm odd}$) plus the fixed-prime conditions — the pairwise edge $q\equiv a_p$ is replaced by a *scaled* edge.

**Lemma B (gcd exclusion — the key obstruction).** $Xq\equiv a_p\pmod{d_p}$ is solvable iff $\gcd(X,d_p)\mid a_p$. Hence for **admissible** $p$ ($\gcd(a_p,d_p)=1$), if $\gcd(C,d_p)>1$ (e.g. $3\mid d_p$ for $C=3$, $5\mid d_p$ for $C=5$) *no $q$ at all works*. Census $<2000$: e.g. $k=10$ excludes 20/72 admissible $p$ for cofactor 3. Conversely the cofactor can rescue *non-admissible* primes supplying the gcd (e.g. $k=22$, $p=79$: $\gcd(3,39)=3\mid9$).

**Theorem C (exact reduction).** Compensated supply with fixed $C$ is *equivalent* to: prime divisors $q$ of $4^{Cp}-k_0$ in the class $C^{-1}a_p\bmod{d_p}$ (plus fixed-modulus conditions on $pq$). Dirichlet gives primes in that class but not divisors of the fixed integer $4^{Cp}-k_0$ — the same bottleneck, scaled.

**Per-candidate cofactors:**
- $k_0=6$: $C=6$ impossible ($3\mid k$); $C=10$ impossible ($a_5=0$, $c=1$ forces odd $\equiv0\pmod2$). **Both impossible.**
- $k_0=12$: both impossible ($3\mid k$; $12\equiv2\pmod5\notin\langle4\rangle$).
- $k_0=10$: $C=6$ usable in principle — no triple with $p,q\le5000$; $C=10$ impossible.
- $k_0=-6$: $C=10$ usable in principle — none $\le5000$; $C=6$ impossible.
- $-8$ is a control only ($\notin K_{\rm remaining}$).

**Theorem D / Davenport:** one-variable-prime families are finite (e.g. $k=10,C=3$: only odd prime divisor of $4^3-10=54$ is $3$ itself); $\{p:d_p\mid D\}$ is finite, so fixed-exponent subset/Davenport selection over $4^M-k$ yields only finitely many $n$. For growing exponent, subset hit $\ne$ membership: $k=10,p=13$, $M=641\cdot17449\equiv5\pmod6$ hits the target but $\mathrm{ord}_{17449}(4)=4362\nmid13(M-1)$, so $2pM\notin A(10)$ — sharpness is independent, and Davenport alone guarantees product $1$, not $a_p$ (all-ones sequence counterexample).

**Positive controls** (mechanism is real, just not supply): $k=22$, $2\cdot3\cdot29\cdot79=13746\in A(22)$ (fixed cofactor 3, no subpair/cycle); $k=-30$, $17578\in A(-30)$ with *zero* pairwise edges; $k=14$, $61610\in A(14)$. Counts are sporadic (2–3 triples $\le2000$), exactly as for pairs — and zero for $6,10,12,-6$ in range.

**Bottom line:** compensation shifts the target class, exponent, and eligible pool, but hands back a divisor-in-class problem of the same type and difficulty for $4^{Cp}-k_0$ in the growing modulus $d_p$. It does not prove compensated supply false — only that the proposed fixed-cofactor/Davenport mechanisms cannot establish it unconditionally.
