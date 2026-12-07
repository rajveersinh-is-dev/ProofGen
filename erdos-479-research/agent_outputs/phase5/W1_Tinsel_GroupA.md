# Phase 5A: Obstructions to $H_{\mathrm{seeded}}$ and a Sharp Replacement

All claims are tagged. "Baseline" refers to the audited declarations in `SHARED_CONTEXT.md`. Mathematical proofs given here are complete sketches; Lean formalisation status is marked separately in §4.

## 0. Normalisation

$H_{\mathrm{seeded}}(k) \iff$ there is a strict divisibility chain $n_0\mid n_1\mid\cdots$, $n_i\in A(k)$, $n_i<n_{i+1}$. [PROVED: $(\Rightarrow)$ choose $n_0\in P$, iterate the choice of $Q>1$ by dependent choice; $(\Leftarrow)$ take $P$ = range of the sequence.]

$1\in A(k)$ for all $k$. [PROVED: $1\mid 2^1-k$.]

## 1. Universal bounds and exact obstructions

### 1.0 Universal bounds for $k\notin\{-1,0,1\}$

Let $n_i\in A(k)$ be a strict divisibility chain.

- **(U1)** $v_2(n_i)\le v_2(|k|)$ (if $k$ odd, $n_i$ odd). [PROVED: baseline `two_pow_dvd_k_of_mem_A`.]
- **(U2)** For odd prime $p$, $v_p(n_i)\le v_p(k^{p-1}-1)$, a finite bound. [PROVED: baseline `odd_prime_pow_dvd_k_pow_pred_sub_one`; $k^{p-1}-1\ne0$ since $k\notin\{-1,1\}$.] 
- **(U3)** $\omega_{\mathrm{odd}}(n_i)\to\infty$. [PROVED: supports are nested; if size were bounded it stabilises to a fixed finite support, and (U1)+(U2) bound $n_i$, contradicting strict increase.]
- **(U4)** If $n,nQ\in A(k)$ then $k^Q\equiv k\pmod n$, hence $\mathrm{ord}_{\mathrm{oddPart}\,n}(k)\mid Q-1$. [PROVED: $2^n\equiv k\pmod n$ raised to $Q$ gives $2^{nQ}\equiv k^Q$; but $2^{nQ}\equiv k\pmod n$. Matches baseline `pow_modEq_self_mem_A_iff_orderOf`.]
- **(U5)** $\mathrm{ord}_{\mathrm{oddPart}\,n_i}(k)$ is unbounded. [PROVED: otherwise bounded by $D$ along a subsequence; every prime $p\mid n_i$ then divides the fixed nonzero integer $k^{D!}-1$ (order mod $p^e$ divides order mod $\mathrm{oddPart}$), giving finitely many such primes, contradicting (U3).]

Corollaries for $k\notin\{-1,0,1\}$: fixed prime-power steps $Q=p^e$ with $p$ fixed are impossible; steps with $\mathrm{supp}(Q)$ in a fixed finite set are impossible; steps with $Q\le B$ bounded are impossible; bounded $\mathrm{ord}_k$ along a chain is impossible. [PROVED: all reduce to (U1)–(U3),(U5).]

### 1.1 $k=-2^{2^{a}}$ (write $S=2^a$, $a\ge0$; $a=0$ is $k=-2$)

**Aligned level is forbidden.** $n=2^a m$ with $m$ odd $>1$ is never in $A(-2^S)$. [PROVED: for each $p\mid m$, $2^n\equiv-2^S\pmod p$ gives $2^{S(m-1)}\equiv-1\pmod p$. In the cyclic group $\langle2\rangle$, $\mathrm{ord}_p(2)/2\mid t:=S(m-1)$ with odd quotient, so $v_2(\mathrm{ord}_p(2))=v_2(t)+1=a+v_2(m-1)+1$. Hence $2^{a+v_2(m-1)+1}\mid p-1$ for **all** $p\mid m$, forcing $m\equiv1$ mod that power, i.e. $v_2(m-1)\ge a+v_2(m-1)+1$: impossible. This is baseline `two_pow_mul_odd_gt_one_not_mem_neg_two_pow`.]

**Tail restriction.** In any infinite chain, $b_i=v_2(n_i)$ is eventually constant $B\ne a$ (with odd part $>1$ eventually), $B\le S$, and: if $B<a$ then $v_2(m_i-1)\ge B+1$; if $B>a$ then $v_2(m_i-1)\ge a+1$; all odd prime divisors are $\equiv1\pmod{2^{B+1}}$ resp. $\pmod{2^{a+1}}$. A chain cannot land on level $a$ with $m>1$; it must stay on one side or jump over $a$ via $v_2(Q)\ge2$. [PROVED: same argument with $t_i=n_i-S$; $v_2(t_i)=B$ if $B<a$, $=a$ if $B>a$, $=a+v_2(m_i-1)$ if $B=a$.]

Both sides occur: $20\in A(-4)$ ($B=2>a=1$) and $20\mid260\in A(-4)$ via coprime step $Q=13$ (check mod $4,5,13$); $10\in A(-16)$ ($B=1<a=2$). [PROVED by direct modular check.] Hence "$b$ must equal $a$" and "no coprime step exists" are [REFUTED]. The audited `not_H_adjoin_neg_two_pow_pow` refutes the baseline coprime/aligned-seed $H_{\mathrm{adjoin}}$ formalisation [PROVED as audited], but does not settle $H_{\mathrm{seeded}}$ with arbitrary seed and noncoprime steps: $H_{\mathrm{seeded}}(-2^{2^a})$ is [OPEN].

### 1.2 $k=2^{2^{a}}$

The aligned analogue is false: $3\in A(2)$ ($b=0=a$) and $6\in A(4)$ ($b=1=a$). [PROVED by direct check; the §1.1 proof breaks because the congruence is $2^t\equiv1$, not $-1$.] By §1.0, $b\le2^a$, odd exponents are bounded, and $\omega_{\mathrm{odd}}\to\infty$ along any chain; in particular the infinite strata $\{n:\omega_O(n)\le1\}$ (infinite iff $k=2^{2^a}$ among $k\ne0,-1$, baseline `A_le_one_infinite_iff`) and $\{n:\omega_O(n)=2\}$ (infinite, baseline `A_two_pow_two_pow_omegaO_eq_two`) contain no infinite chain. [PROVED.] $A(k)$ is infinite [PROVED, baseline solved cases], but $H_{\mathrm{seeded}}(2^{2^a})$ is [OPEN].

### 1.3 $k=-1$: the genuine exception

$H_{\mathrm{seeded}}(-1)$ holds via $3^a\in A(-1)$. [PROVED: induction on $2^{3^a}\equiv-1\pmod{3^{a+1}}$; cubing $(-1+3^{a+1}t)^3$ kills all terms mod $3^{a+2}$.] Here (U2) is vacuous since $(-1)^{p-1}-1=0$ for all odd $p$, and $n$ is odd. A singleton-support chain $p^a$ exists only for $p=3$: [PROVED: $\mathrm{ord}_p(2)\mid2p^a$, $\mathrm{ord}_p(2)\mid p-1$, $\gcd(\mathrm{ord}_p(2),p^a)=1$ and $2^{p^a}\equiv-1$ force $\mathrm{ord}_p(2)=2$, so $p=3$.] The chain uses noncoprime steps $Q=3$. Any claim of a universal chain obstruction at $k=-1$ is [REFUTED].

### 1.4 General $k\in K_{\mathrm{remaining}}$, restricted $Q$

- **Fixed prime / fixed support / bounded $Q$ / bounded $\mathrm{ord}_k$:** impossible for an infinite chain. [PROVED: §1.0.]
- **Prime-power steps, prime varying:** not ruled out. Necessary conditions for a new prime $p\nmid n$, step $Q=p^e$: $p\mid 2^n-k$ (since $2^{np^e}\equiv2^n\pmod p$), $\mathrm{ord}_{\mathrm{oddPart}\,n}(k)\mid p^e-1$, $p^e\mid k^{p-1}-1$; for a boost $p\mid n$: baseline `adjoin_odd_prime_pow_boost_iff`. [PROVED necessary conditions.] Infinitely many distinct odd primes must occur, each existing prime only finitely boosted. Existence of such a chain for given $k$: [OPEN].
- **Order-aligned outside primes:** indices $\mathrm{ord}_p(2)/\gcd(\mathrm{ord}_p(2),Q-1)$ for outside-support primes cannot stay bounded along a chain. [PROVED from baseline `finite_mem_A_of_bounded_index_outside_support` + (U3), in that lemma's outside-part notation.] Also $k^{Q}\equiv k\pmod n$ forces $d_i\mid Q_i-1$ with $d_i$ unbounded by (U5). [PROVED.]

## 2. $H_{\mathrm{seeded}}$ vs. $A(k)$ infinite

$H_{\mathrm{seeded}}(k)\Rightarrow A(k)$ infinite. [PROVED: $P$ has no maximal element, so $P$ is infinite.]

The converse is [OPEN] for every specific $k$ where $A(k)$ is known infinite but no chain is known ($k=\pm2^{2^a}$), and is [REFUTED] for arbitrary divisibility posets (infinite antichain of primes). Status table: $k=0$ chain $2^b$ [PROVED]; $k=-1$ chain $3^b$ [PROVED]; $k=2^{2^a}$, $k=-2^{2^a}$: $A(k)$ infinite [PROVED, baseline], $H_{\mathrm{seeded}}$ [OPEN]; $k\in K_{\mathrm{remaining}}$: both [OPEN].

**Antichains.** Any infinite subset of $A(k)$, $k\notin\{-1,0,1\}$, with bounded $\omega_O$ contains no infinite chain [PROVED: §1.0]. Hence the $\omega_O=2$ stratum for $k=2^{2^s}$ contains an infinite antichain [PROVED classically: infinite Ramsey on comparability; the homogeneous alternative would be an infinite chain in the stratum]. So $A(k)$ infinite as an antichain-like set is realised at stratum level; whether full $A(k)$ has bounded chain height is [OPEN] for all $k$ (abstractly possible, height $1$ for an antichain). Arbitrarily long finite chains also do not imply $H_{\mathrm{seeded}}$ [PROVED abstractly: disjoint chains of length $\to\infty$, König fails under infinite branching].

**Data.** The context's $21$ values of $k$ with zero divisibility pairs $\le200{,}000$ and longest observed chains (e.g. $k=-24$: $[2,4,8,40,200,1400]$) are empirical only; universal extrapolation is [OPEN]. Inference "no small solution $\Rightarrow$ none" is [REFUTED] by $k=3$: no solution $\le10^6$ but $4700063497\in A(3)$ (baseline).

## 3. Sharpest viable replacement: finite seeds, $\le2$ new primes per step

**Definition.** $\mathrm{Reach}_2(F)$: smallest set containing finite nonempty $F\subseteq A(k)$ and closed under $n\to nQ\in A(k)$ ($Q>1$) with at most $2$ odd primes in $Q$ not dividing $n$ (existing-prime and $2$-boosts allowed, count $0$). $H_{\mathrm{fs2}}(k):=\exists$ finite nonempty $F$, $\mathrm{Reach}_2(F)$ infinite. $H_{\mathrm{alt}}(k):=H_{\mathrm{seeded}}(k)\lor H_{\mathrm{fs2}}(k)$.

- $H_{\mathrm{alt}}(k)\Rightarrow A(k)$ infinite ($k\ne1$). [PROVED: both disjuncts give infinite subsets of $A(k)=\mathrm{solutionSet}\,k$.]
- **Sharpness of $2$.** With $\le1$ new prime per step and $k\notin\{-1,0,1\}$, out-degree is finite (new prime $p\mid2^n-k$: finitely many options at fixed $n$; boosts bounded by (U1)–(U2)), so infinite reachability yields an infinite branch by König: $H_{\mathrm{fs1}}\Rightarrow H_{\mathrm{seeded}}$. [PROVED.] With $0$ bound removed and $F=\{1\}$, reachability is all of $A(k)$: trivial equivalence with infinitude. [PROVED.] Bound $2$ is the first bound allowing infinite branching at a node (two-prime coupling $p\mid2^{nq}-k$, $q\mid2^{np}-k$), and it is realised: $H_{\mathrm{fs2}}(2^{2^s})$ holds with $F=\{1\}$ by the $\omega_O=2$ stratum. [PROVED modulo baseline.] Also $H_{\mathrm{fs2}}$ holds for $k=0$ ($F=\{1\}$, $Q=2$) and $k=-1$ ($F=\{1\}$, $Q=3$). [PROVED.]
- **Not implied by infinitude:** an abstract antichain $\{1\}\cup\{\prod_{p\in B_i}p\}$ with disjoint blocks $|B_i|\to\infty$ is infinite with $H_{\mathrm{alt}}$ false. [PROVED abstract counterexample.] So $H_{\mathrm{alt}}$ for all $k\in K_{\mathrm{remaining}}$ is [CONJECTURED], its truth [OPEN] — it is a genuine pair-construction conjecture, not a tautology like baseline $H_{\mathrm{multi\_pair}}$.
- **Obstruction tests:** aligned level (§1.1) — choose seeds with $B\ne a$ or jumping over $a$; no contradiction [PROVED no refutation]. Fixed support/bounded $\mathrm{ord}_k$/bounded $Q$ — these constrain single chains, not branching reachability ($pq\equiv1$ modulo root order allows infinite pairs) [PROVED no contradiction]. The isolated $\omega=3$ element of $A(3)$ and the zero-pair ranges refute only naive small/witness versions, not $H_{\mathrm{alt}}$ [OPEN].

## 4. Lean 4 signature proposals (uncompiled; formalisation [OPEN])

```lean
def H_fs2 (k : ℤ) : Prop :=
  ∃ F : Finset ℕ, F.Nonempty ∧ (∀ n ∈ F, n ∈ solutionSet k) ∧
    ({n | Reach2 k F n}).Infinite   -- Reach2: inductive, seed + step with
    -- ((m/n).primeFactors \ n.primeFactors \ {2}).card ≤ 2
def H_alt (k : ℤ) : Prop := H_seeded_noncoprime_adjoin k ∨ H_fs2 k

theorem proposal_H_seeded_iff_chain {k : ℤ} :
    H_seeded_noncoprime_adjoin k ↔ ∃ n : ℕ → ℕ,
      (∀ i, n i ∈ solutionSet k) ∧ (∀ i, n i ∣ n (i+1)) ∧ (∀ i, n i < n (i+1))

theorem proposal_omegaO_tendsto_of_chain {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm : k ≠ -1)
    {n : ℕ → ℕ} (hA : ∀ i, n i ∈ solutionSet k)
    (hdvd : ∀ i, n i ∣ n (i+1)) (hlt : ∀ i, n i < n (i+1)) :
    Filter.Tendsto (fun i => omegaO (n i)) Filter.atTop Filter.atTop

theorem proposal_ord_dvd_step {k : ℤ} {n Q : ℕ} (hn : n ∈ solutionSet k)
    (hm : n * Q ∈ solutionSet k) :
    orderOf (k : ZMod (oddPart n)) ∣ Q - 1   -- baseline oddPart notation

theorem proposal_H_alt_infinite {k : ℤ} (hk : k ≠ 1) (h : H_alt k) :
    (solutionSet k).Infinite

theorem proposal_H_alt_erdos
    (h : ∀ k : ℤ, k ≠ 0 → k ≠ -1 → k ≠ 1 →
      (∀ i : ℕ, 0 < i → k ≠ (2:ℤ)^i ∧ k ≠ -(2:ℤ)^i) → H_alt k) :
    Erdos479Statement
```

Mathematical content of the first four: [PROVED] as sketched in §§0–3; Lean proofs: [OPEN]. The tail $v_2$-lemma of §1.1 and the König lemma $H_{\mathrm{fs1}}\Rightarrow H_{\mathrm{seeded}}$ ($k\notin\{-1,0,1\}$) are additional formalisation targets: [PROVED] mathematically, [OPEN] in Lean.
