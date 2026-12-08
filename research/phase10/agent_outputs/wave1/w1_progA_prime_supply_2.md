Investigating reciprocal-order prime pairs for Erdős 479 — inspecting your Phase 9 constructions to test stronger relations, composite partners, and the size obstruction.
Found the files under `ProofGen/ProofGen/Erdos479/` (not `ProofGen/Erdos479/`). The current supply reduction needs a prime $q\equiv a_p\pmod{d_p}$ dividing $4^p-k$; now checking neighbouring Phase 9 files for existing composite/lifting attempts before testing mine.
Existing pure-congruence obstruction (Phase9Obstructions) shows product congruences alone can't force a prime factor. I'll test computationally whether composite divisors of $4^p-k$ hit $a_p \bmod d_p$ where primes fail, and whether the extra order condition is the real blocker.
Small-factor search up to 50,000: composite *relaxed* hits ($M\equiv a_p$) occur where no prime works, but the sharp order condition $ \operatorname{ord}_r(4)\mid p(M-1)$ killed every composite-only example. Inspecting those failures to see if it's a genuine modulus conflict or just too-small search bound.
Found composite-only examples (e.g. $k=2,p=23,M=4681$) where no prime divisor works but a sharp composite does. Verifying them directly and checking whether they extend to $K_{remaining}$ values like $6,10,12$.
## (1) Precise research question

Inspect `Phase9ReciprocalOrders.lean` and `Phase9PrimePairConstruction.lean` (actual path: `ProofGen/ProofGen/Erdos479/…`) and resolve, for Programme A:

- **Q1 (discrete logs).** For odd prime $p\nmid k$, put $d_p=\operatorname{ord}_p(4)$ and, when $k\in\langle4\rangle\bmod p$, let $a_p\in[0,d_p)$ be defined by $4^{a_p}\equiv k\pmod p$. What exactly does $p\mid 4^x-k$ say about $x$? When is $p$ “admissible”, i.e. $\operatorname{ord}_p(k)=d_p$?
- **Q2 (stronger prime relation).** The current prime-first reduction needs, for infinitely many $p>B$,
  $$q\mid 4^{p}-k\quad\text{and}\quad q\equiv a_p\pmod{d_p}\tag{PS}$$
  for a prime $q>p$. Can a *stronger* prime-pair relation replace $q\equiv a_p\pmod{d_p}$ while preserving infinitude?
- **Q3 (composite partner).** Can a prime $q$ be replaced by a composite odd $M>1$, coprime to $p$, with e.g.
  $$p\mid 4^{M}-k,\qquad M\mid 4^{p}-k,\qquad 2pM\in A(k),$$
  without losing infinitude of $A(k)$? If the naïve version fails, what is the exact extra condition, and is it necessary and sufficient?
- **Q4 (size bound).** The bound $p\le 2^{d_p}+1$ (`prime_le_two_pow_orderOf_four_add_one`) — is it an obstruction, or a usable sieve constraint?

**Answer in one line:** Q1 is completely settled by the existing discrete-log `iff`; Q2: no natural strengthening helps — several are provably finite-only, and the congruence is necessary; Q3: the naïve composite claim is **false** (explicit counterexample below), but there is a sharpnecessary-and-sufficient composite version (Theorem C), which is strictly weaker than prime supply at fixed $p$ (explicit example) yet still not known unconditionally for $K_{\rm remaining}$; Q4: the bound is not a logical obstruction to infinitude, but it kills all fixed-modulus/fixed-pool methods and is usable only as a “favourable $p$” sieve filter whose infinite supply is itself unproven.

## (2) Definitions and assumptions used

- $A(k)=\{n>0:n\mid 2^n-k\}$, $\mathrm{solutionSet}(k)=\{n:2^n\equiv k\bmod n\}$; for $k\ne1$ they coincide (`Statement.lean:30–35,60–73`).
- **Scope/assumptions:** $k$ is a fixed **even** $k\ne0$ (anchor $n_0=2$; odd $k$ needs a different anchor), $p$ ranges over odd primes with $p\nmid k$. $k=4$ is the exceptional homogeneous case (Bang), $k=-4$ is a known anchor-2 obstruction (see §4).
- $d_p=\operatorname{ord}_p(4)$ in $(\mathbf Z/p)^\times$; $k\in\langle4\rangle$ iff $\operatorname{ord}_p(k)\mid d_p$ (cyclic group), iff $k^{d_p}\equiv1\pmod p$.
- `admissibleFourPrimes k` $=\{p>2\text{ prime}:p\nmid k,\ \operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}$ (`Phase9PrimePairConstruction.lean:40–41`); proved infinite iff $k\notin\{-1,0,1\}$ (`:111–380,383–461`).
- `ReciprocalTwoPair`/`ReciprocalTwoHypothesis` (`Phase9ReciprocalOrders.lean:64–70`): distinct odd primes $p,q$, $p\mid2^{2q}-k$, $q\mid2^{2p}-k$, for every bound $B$ some pair with $B<p$; implies $2pq\in A(k)$ (`reciprocalTwo_mem_A :73–112`) and infinitude (`:115–118`).
- `ReciprocalFourPrimeSupply` (`Phase9PrimePairConstruction.lean:468–472`): $\forall B\,\exists p<q$ primes $>2$, $a<d_p$, $4^a\equiv k\pmod p$, $q\mid4^p-k$, $q\equiv a\pmod{d_p}$. It implies `ReciprocalTwoHypothesis` unconditionally (`:475–501`) and is equivalent to it for $k\notin\{4^i\}$ (`:505–541`).
- **New (proposed) composite notions (§3.3):** a composite partner $M$ satisfying the *sharp* condition $\operatorname{ord}_{s}(4)\mid p(M-1)$ for every maximal prime power $s\Vert M$; and `ReciprocalCompositeSupply` = unbounded supply of such pairs $(p,M)$.

## (3) Complete mathematical argument / explicit failed attempts

### 3.1 Discrete logs: exact statement, admissibility = $\gcd(a_p,d_p)=1$

Already formalised in the repo, and correct:

- `four_pow_sub_dvd_iff_discreteLog` (`Phase9ReciprocalOrders.lean:352–385`): for odd prime $r$,
  $$r\mid4^x-k\iff r\nmid k\ \wedge\ \operatorname{ord}_r(k)\mid\operatorname{ord}_r(4)\ \wedge\ \exists a<d_r,\ 4^a\equiv k,\ x\equiv a\pmod{d_r}.$$
- Uniqueness of $a$: `four_discreteLog_unique :217–231`; existence from the order condition: `exists_discreteLog_four_of_orderOf_dvd :235–346`; $r\nmid k$ is automatic: `not_dvd_k_of_dvd_four_pow_sub :194–204`.
- Since $\operatorname{ord}_r(k)=\operatorname{ord}_r(4^a)=d_r/\gcd(d_r,a)$ (`orderOf_pow'`, used at `:412,488`), we get the clean criterion
  $$\text{$p$ admissible}\iff k\in\langle4\rangle\bmod p\ \wedge\ \gcd(a_p,d_p)=1.$$
  Also $a_p=0\iff p\mid k-1$; $a_p=1\iff p\mid k-4$.
- **Necessity of the exact modulus.** If $x\not\equiv a_p\pmod{d_p}$ then $4^x\not\equiv k\pmod p$, by uniqueness. Hence *any* sufficient condition for $p\mid4^q-k$ must imply $q\equiv a_p\pmod{d_p}$; a congruence modulo a proper divisor $d'\mid d_p$ does not suffice. Concrete: $k=6,p=19$: $d_{19}=9$, $a_{19}=7$ (since $4^7\equiv6\pmod{19}$). Take $q=13$: $13\equiv7\pmod 3$ but $13\equiv4\not\equiv7\pmod9$, and indeed $4^{13}\equiv4^4\equiv9\not\equiv6\pmod{19}$.
- In a pair $p<q$: $p$ admissible is *forced* (`reciprocal_two_smaller_prime_orderOf_four_eq :391–412`, because $\gcd(d_p,q)=1$ as $d_p\mid p-1<q$); for $q$, $\operatorname{ord}_q(k)=d_q/\gcd(d_q,p)$, so $q$ admissible $\iff p\nmid d_q$ (`:479–488`). Legendre consequences $(k/p)=+1$, $(2k/p)=(2/p)$ are at `:431–444` — automatic, no extra supply power.
- Also, (PS) itself forces $\gcd(a_p,d_p)=1$: if a prime $\ell\mid\gcd(a_p,d_p)$ then $\ell\mid q$, so $\ell=q$, contradicting $\ell\le d_p\le p-1<q$.

### 3.2 Stronger prime relations: obstructions

Any strengthening must still imply $q\equiv a_p\pmod{d_p}$ for the $p$-side. The natural candidates either collapse to finiteness or shrink supply:

1. **$q\equiv1\pmod{d_p}$ (hence also $\operatorname{ord}_p(2)\mid q-1$, since $d_p\mid\operatorname{ord}_p(2)$).** Then $a_p\equiv1$, so $a_p=1$ (as $a_p<d_p$; the case $d_p=1$ is $p=3$), i.e. $p\mid k-4$. For fixed $k\ne4$ only finitely many such $p$. **Obstructed** (except the homogeneous case $k=4$, where $a_p=1$ always).
2. **$d_q\mid p-1$.** Then $p\equiv1\pmod{d_q}$, but $p\equiv a_q\pmod{d_q}$, so $a_q=1$ (or $d_q=1$, i.e. $q=3$): $q\mid k-4$, finite for $k\ne4$. **Obstructed.**
3. **Both $p,q$ admissible.** Strictly stronger, and *not necessary*: $k=14$, $(p,q)=(5,101)$ is a genuine anchored reciprocal pair ($101\mid4^5-14=1010$; $101\equiv a_5=1\pmod2$, and $4^{101}\equiv4\equiv14\pmod5$; hence $1010=2\cdot5\cdot101\in A(14)$), but $d_{101}=50$, $a_{101}=5$, $\gcd(5,50)=5\ne1$, so $q$ is not admissible ($\operatorname{ord}_{101}(14)=10\ne50$). Requiring both admissible therefore excludes real pairs; whether it still holds infinitely often is unknown and it cannot help supply.
4. **$a_q=p$ exactly (i.e. $d_q>p$).** Not necessary: $k=12$, $(p,q)=(239,263)$ is a verified pair (`Phase9DirectSeed.lean:406–458`), but $d_{263}=131<239$ and $a_{263}=108=239\bmod131\ne239$.
5. **Lift to $\operatorname{ord}_p(2)$.** Since $4^q\equiv k$ is a condition modulo $d_p$ only, replacing it by a specific lift modulo $\operatorname{ord}_p(2)\in\{d_p,2d_p\}$ merely discards half the admissible residue classes. No benefit.

**Conclusion on Q2:** there is no stronger prime-pair relation that can *replace* $q\equiv a_p\pmod{d_p}$ while preserving supply. The only genuine weakening of the existential is to replace the prime $q$ by a composite $M$ — next.

### 3.3 Composite partner: naïve claim is false; sharp version is exact

**Failed attempt (disproof).** The prime proof of `reciprocalTwo_mem_A` uses $x^q\equiv x\pmod q$. For composite $M$ this is false in general, and indeed:

> **Counterexample.** $k=10$, $p=71$, $M=2307=3\cdot769$. Here $d_{71}=35$, $a_{71}=32$, and $M\bmod35=32$, so $71\mid4^{M}-10$; also $3,769\mid4^{71}-10$, so $M\mid4^{71}-10$. Nevertheless $2\cdot71\cdot2307=327594\notin A(10)$ (verified by modular arithmetic, §6). The failure is at $r=769$: $\operatorname{ord}_{769}(4)=192\nmid71\cdot2306$ ($71\cdot2306\equiv142\pmod{192}$), so $4^{71M}\not\equiv4^{71}\equiv10\pmod{769}$.

So ``$p\mid4^M-k$ and $M\mid4^p-k$'' does **not** imply $2pM\in A(k)$ for composite $M$. The exact repair is:

> **Theorem C (sharp composite criterion — proposed).** Let $k$ be even, $p$ an odd prime, $M>1$ odd with $\gcd(p,M)=1$, and assume $p\mid4^M-k$ and $M\mid4^p-k$. Then, writing $s=r^e$ for the maximal prime powers dividing $M$,
> $$2pM\in A(k)\iff \forall\,s\Vert M:\ \operatorname{ord}_{s}(4)\mid p(M-1),$$
> where $\operatorname{ord}_s$ is taken in $(\mathbf Z/s\mathbf Z)^\times$ (legitimate since $s$ is odd). Consequently the unbounded hypothesis “$\forall B\,\exists p>B,M$ satisfying the three displayed conditions” implies $(A(k))$ infinite, via $2pM$.

*Proof.* ($\Leftarrow$) It suffices to show $2$, $p$, and each $s\Vert M$ divide $2^{2pM}-k=4^{pM}-k$ (pairwise coprime, combine by CRT/`mul_dvd`). Mod $2$: $k$ even. Mod $p$: $(4^M)^p\equiv4^M\equiv k$ by Fermat, using $p\mid4^M-k$. Mod $s$: $4^{pM}-k=(4^{pM}-4^p)+(4^p-k)$; the second term is $0$ since $s\mid M\mid4^p-k$; the first is $0$ since $\operatorname{ord}_s(4)\mid p(M-1)$ gives $4^{p(M-1)}\equiv1\pmod s$. ($\Rightarrow$) If $2pM\in A(k)$ then $s\mid4^{pM}-k$ and $s\mid4^p-k$, so $4^{pM}\equiv4^p\pmod s$; cancelling the unit $4^p$ gives $4^{p(M-1)}\equiv1$, i.e. $\operatorname{ord}_s(4)\mid p(M-1)$. ∎

Corollaries:

- **Prime case embeds:** $M=q$ prime gives $\operatorname{ord}_q(4)\mid q-1\mid p(q-1)$ automatically. So `ReciprocalFourPrimeSupply` $\Rightarrow$ `ReciprocalCompositeSupply`.
- **Korselt is sufficient but not necessary:** squarefree $M$ with $r-1\mid M-1$ for all $r\mid M$ implies sharpness (since $\operatorname{ord}_r(4)\mid r-1$), but sharpness is strictly weaker — e.g. $M=4681$ below has $150=151-1\nmid4680$, yet is sharp.
- **Dominant-factor obstruction (squarefree case).** Let $r\mid M$ prime, $M=rM'$, $d_r=\operatorname{ord}_r(4)$. Sharpness at $r$ is equivalent to $\frac{d_r}{\gcd(d_r,p)}\mid M'-1$ (because $r\equiv1\pmod{d_r}$). Hence if $1<M'<d_r/\gcd(d_r,p)$ this $r$ can **never** occur in a working composite partner: the cofactor must be at least as large as the (reduced) order. Prime $M=r$ escapes only via $M'=1$.
- **Strictness at fixed $p$ (composite-only example).** $k=2$, $p=23$: $d_{23}=11$, $a_{23}=6$. The odd prime divisors of $4^{23}-2$ are $7,31,73,151,631,23311$, with residues $7,9,7,8,4,2\bmod11$ — none is $6$, so **no prime $q$ works for this $p$**. But $M=31\cdot151=4681\equiv6\pmod{11}$, $\operatorname{ord}_{31}(4)=5$ and $\operatorname{ord}_{151}(4)=15$ both divide $23\cdot4680$, and directly $215326=2\cdot23\cdot4681\in A(2)$ (verified, §6). Similar composite-only examples were found for $k=16$ (e.g. $p=31$, $M=59\cdot233=13747$). No composite-only example for $k\in K_{\rm remaining}$ was found in the ranges searched (§4/§6) — that is a gap, not a disproof.

Why composite supply is still hard to prove unconditionally: a working $M\mid4^p-k$ must simultaneously satisfy $M\equiv a_p\pmod{d_p}$ **and** $M\equiv1\pmod{\operatorname{ord}_s(4)/\gcd(\operatorname{ord}_s(4),p)}$ for every prime power $s\Vert M$ — a self-referential system depending on the support of $M$. Two independent barriers:

- *Pure congruence:* knowing $N_p:=(4^p-k)_{\rm odd}\bmod d_p$ cannot force a prime factor in class $a_p$ — this is exactly `pure_congruence_obstruction_units`/`_zmod_units` (`Phase9Obstructions.lean:262–295`): in $(\mathbf Z/d)^\times$ with $\varphi(d)\ge3$, any target $g$ factors as $xy$ with $x,y\ne a$.
- *Scarcity/balance:* the number of candidate divisors is $\tau(N_p)$, which can be as small as $2$ (if $N_p$ is prime, composite collapses to prime), and the dominant-factor lemma forbids most subsets containing a prime with large order and small cofactor. In the computed ranges, *relaxed* hits $M\equiv a_p$ with $M\mid4^p-k$ do occur where no prime works (e.g. $(k,p)=(10,71),(10,467),(14,107),(-6,59)$), but in **every** such case sharpness failed — the order conditions, not the congruence $M\equiv a_p$, are the real obstruction.

### 3.4 The bound $p\le2^{d_p}+1$: obstruction to methods, usable as a filter

Proof (repo, `prime_le_two_pow_orderOf_four_add_one :449–474`): $p\mid4^{d_p}-1=(2^{d_p}-1)(2^{d_p}+1)$, so $p$ divides one factor. Hence
$$\log_2(p-1)\ \le\ d_p\ \le\ p-1,\qquad d_p\to\infty\ \text{as }p\to\infty,\qquad \varphi(d_p)\to\infty.$$
Sharpness: equality $p=2^{d_p}+1$ at Fermat primes $(p,d_p)=(3,1),(5,2),(17,4),(257,8),(65537,16)$; near-equality e.g. $(31,5)$, $(73,9)$.

- **Not an obstruction to infinitude:** admissible primes are already unconditionally infinite, necessarily with $d_p\to\infty$; large $d_p$ does not preclude pairs (e.g. $k=6$, $p=211$, $d_p=105$, $q=15667$; `Phase9DirectSeed.lean:272–328`).
- **Obstruction to fixed-modulus methods:** $d_p$ cannot be bounded for large $p$; likewise a prime $r$ with $\operatorname{ord}_r(4)\le D$ satisfies $r\le2^D+1$, so the pool of “easy” prime factors with bounded order is **finite**. AGP/Dirichlet-style constructions with a fixed modulus/primorial pool therefore cannot work: the modulus $d_p$ (at least $\varphi(d_p)$ residue classes) grows with $p$.
- **Usable sieve constraint (heuristic, not a theorem):** for admissible $p$, $\omega(4^p-k)$ is heuristically $\sim\log p$, so the expected number of prime divisors in the single class $a_p\bmod d_p$ is $\approx(\log p)/\varphi(d_p)$. This favours “favourable” $p$ with $d_p$ close to its lower bound $\log_2 p$ (i.e. $p$ a large prime divisor of $2^{d_p}\pm1$). But unconditional existence of infinitely many admissible $p$ with $d_p=O(\log p)$ is **not** known — it is a greatest-prime-factor problem for cyclotomic values $\Phi(4)$-type numbers, where published lower bounds are subexponential in $d_p$. The bound thus gives a precise filter to impose, not a proof that the filter is inhabited infinitely often. It also feeds the dominant-factor lemma only weakly ($d_r\ge\log_2(r-1)$).

## (4) Counterexamples and edge cases examined

- **Naïve composite false:** $(k,p,M)=(10,71,2307)$ above; also relaxed-but-not-sharp hits $(10,467,14001)$, $(14,107,112706695)$, $(-6,59,13478573)$: in each case $M\mid4^p-k$ and $M\equiv a_p\pmod{d_p}$, yet $2pM\notin A(k)$ by direct modular check.
- **Composite-only sharp works (outside $K_{\rm remaining}$):** $(2,23,4681)$, $215326\in A(2)$; $(16,31,13747)$, $852314\in A(16)$. In a full-factorisation scan (admissible $p<44$, even $k\in[-30,30]$) these were the only composite-only cases; **none** for $k\in\{6,10,12,14,18,-6,\dots\}$ in that range.
- **Both-admissible not necessary:** $(14,5,101)$ (§3.2(3)). Conversely $a_q=p$ not necessary: $(12,239,263)$ (§3.2(4)). Known pairs $(6,211,15667)$, $(10,13,641)$, $(12,239,263)$ all happen to have both primes admissible.
- **Small-divisor search:** for admissible $p\le500$ ($k=6,10,12,14,18,-6$) with prime divisors of $4^p-k$ up to $5\cdot10^4$, prime supply succeeded only rarely (e.g. $1$–$3$ values of $p$ per $k$), and every sharp composite found was already a working prime. Relaxed composite hits were more frequent but never sharp without a prime.
- **Edge cases:** $d_p=1$ ($p=3$, $a_p=0$, congruence trivial); $p\mid k$ (no discrete log, $4^x\not\equiv0$); $k\notin\langle4\rangle\bmod p$ ($p\mid4^x-k$ impossible for all $x$); $a_p=0$, $d_p>1$ (then $q\equiv0\pmod{d_p}$ impossible for prime $q>p$ — supply forces $\gcd=1$, §3.1); $M=1$ gives $2p\in A(k)\iff p\mid4^p-k\iff p\mid k-4$ (FLT) — finite dead end; $M$ divisible by $p$ or even (CRT combination fails); prime powers $r^e$, $e\ge2$, in $M$ (order can lift by a factor $r$, making sharpness harder — squarefree is the natural first case); $k=4$ (exceptional, Bang-unconditional, `Phase9PrimePairConstruction.lean:557–611`); $k=-4$ (`ReciprocalTwoHypothesis` false, `Phase9Obstructions.lean:104–149` — admissible primes still infinite, so prime-supply and even composite anchor-2 supply cannot be universal over all even $k$); $k=4^i$ (equivalence with supply needs the hypothesis $k\notin\{4^i\}$, `:505–541`).

## (5) Sources consulted

Repo files (workspace `…\ProofGen\`, module root `ProofGen\Erdos479\`; the prompt path omits the inner `ProofGen\`):

- `ProofGen/Erdos479/Statement.lean:29–35,60–73` — definitions of `solutionSet`, `A`.
- `ProofGen/Erdos479/Phase9ReciprocalOrders.lean` — `ReciprocalTwoPair/Hypothesis :64–70`; `reciprocalTwo_mem_A :73–112`; $2^a$-anchor `:124–189`; `not_dvd_k_of_dvd_four_pow_sub :194–204`; `orderOf_k_dvd… :207–214`; `four_discreteLog_unique :217–231`; `exists_discreteLog… :235–346`; `four_pow_sub_dvd_iff_discreteLog :352–385`; smaller-prime collapse `:391–412`; Legendre `:431–444`; `prime_le_two_pow_orderOf_four_add_one :449–474`; larger-prime order `:479–502`.
- `ProofGen/Erdos479/Phase9PrimePairConstruction.lean` — `admissibleFourPrimes :40–41`; `admissibleFourPrimes_infinite :111–380`; `_iff :383–461`; `ReciprocalFourPrimeSupply :468–472`; implications/equivalence `:475–549`; $k=4$ Bang case `:557–611`.
- `ProofGen/Erdos479/Phase9Obstructions.lean:104–149` ($k=-4$), `:262–295` (pure congruence); `Phase9DirectSeed.lean:272–328` ($k=6$ pair), `:330–358` ($k=10$), `:406–458` ($k=12$); `PrimeAdjoining.lean:27–60` (coprime adjoining: $k^M\equiv k$ condition); `Phase8SeedAndObstructions.lean:364–412` (anchor-2 bridge); `reports/erdos-479/phase9/PHASE9_PRIME_SUPPLY.md:42–51`; `research/phase9/computational/phase9_verify_suite.py:87–135`.
- Computational artifacts generated for this analysis (uncommitted, in `C:\Users\davea\AppData\Local\Temp\opencode\`): `prime_supply2.py` (full factorisation, $p\le43$), `prime_supply2b.py` (admissible census $p<2000$), `prime_supply2c.py` (pair/admissibility checks, pair search), `prime_supply2d.py` (small-divisor search $\le5\cdot10^4$, $p\le500$), `prime_supply2e.py` (relaxed-hit failures), `prime_supply2f.py` (composite-only scan), `prime_supply2g.py` (verification of composite-only examples), `prime_supply2h.py` (all prime-ok pairs from factorisation; found $(14,5,101)$ non-admissible $q$).
- No external literature was fetched; greatest-prime-factor heuristics in §3.4 are labelled as such and rely on general knowledge, not a verified citation.

## (6) Lean declarations / computational artifacts proposed

Not yet formalised — proposed next formalisation unit (`Phase10CompositeReciprocal.lean`, importing `Phase9PrimePairConstruction`):

```lean
def CompositeSharp (p M : ℕ) : Prop :=
  ∀ r e : ℕ, r.Prime → 1 ≤ e → r^e ∣ M →
    orderOf (4 : ZMod (r^e)) ∣ p * (M - 1)

def ReciprocalCompositeSupply (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p M : ℕ, B < p ∧ p.Prime ∧ 2 < p ∧ 1 < M ∧ Odd M ∧
    Nat.Coprime p M ∧ (p : ℤ) ∣ (4 : ℤ)^M - k ∧ (M : ℤ) ∣ (4 : ℤ)^p - k ∧
    CompositeSharp p M

theorem two_mul_p_mul_M_mem_A_of_composite {k : ℤ} (hk : Even k)
    {p M : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hM : 1 < M) (hModd : Odd M)
    (hcop : Nat.Coprime p M) (hpdvd : (p:ℤ) ∣ (4:ℤ)^M - k)
    (hMdvd : (M:ℤ) ∣ (4:ℤ)^p - k) (hsharp : CompositeSharp p M) :
    2*p*M ∈ A k   -- proof: prime-power factorisation of M, cf. Finset induction pattern at Phase9PrimePairConstruction:163-202

theorem mem_A_iff_sharp_of_dvd … : 2*p*M ∈ A k ↔ CompositeSharp p M  -- under the two divisibilities
theorem reciprocalCompositeSupply_implies_infinite … : (solutionSet k).Infinite
theorem reciprocalFourPrimeSupply_implies_composite … -- M := q, orderOf ∣ q-1 ∣ p*(q-1)
theorem sharp_dvd_cofactor_sub_one … -- squarefree dominant-factor lemma: orderOf(4:ZMod r)/gcd … ∣ M/r - 1
theorem admissible_iff_coprime_discreteLog … -- ord_p(k)=d_p ↔ 4^a≡k ∧ Coprime a d_p
```

Concrete certificate lemmas (proofs by `ZMod` computation / `decide` on residues, following the witness style in `Phase9DirectSeed`):

- `naive_composite_counterexample : ¬ (327594 ∈ A 10)` via $769\mid4^{71}-10$, $\operatorname{ord}_{769}(4)=192\nmid71\cdot2306$.
- `composite_only_two : 215326 ∈ A 2 ∧ ¬ ∃ q, q.Prime ∧ q ∣ (4:ℤ)^23-2 ∧ q ≡ 6 [MOD 11]` via $4^{23}-2=2\cdot7\cdot31\cdot73\cdot151\cdot631\cdot23311$ (`norm_num`) plus residue check.
- `pair_fourteen_nonadmissible : (1010 ∈ A 14)` and $\neg$`admissibleFourPrimes 14` at $101$ (small `decide`/`norm_num`).

Computational artifact: consolidate the temp scripts into `research/phase10/computational/prime_supply2_verify.py` (deterministic Miller–Rabin + Pollard–Rho + modular checks) reproducing: admissible census, pair data, the $(10,71,2307)$ failure, composite-only examples, and the small-divisor search tables quoted in §4. No `lake build` was run for this report; nothing here is claimed as a completed Lean proof.

## (7) Remaining gaps

1. **Composite supply for $K_{\rm remaining}$ is unproven.** Theorem C is a conditional reduction; no unconditional theorem produces $M$ satisfying $M\equiv a_p$ and sharpness simultaneously. Searches found no composite-only example for remaining $k$ in the ranges covered ($p<44$ full factorisation; small divisors $\le5\cdot10^4$ for $p\le500$).
2. **Prime supply itself remains open** — composite supply is weaker at fixed $p$ but may be equally hard quantified over $B$, because sharpness imposes $\approx\omega(M)$ extra congruences.
3. **Favourable-$p$ existence:** infinitely many admissible $p$ with $d_p=O(\log p)$ (near-equality in $p\le2^{d_p}+1$) is related to greatest prime factors of cyclotomic values and is not established; exact published bounds were not verified here.
4. **Both-admissible strengthening:** refuted as necessary by $(14,5,101)$, but whether it holds infinitely often for remaining $k$ is open; likewise pairs with $p\mid d_q$ beyond small examples were not searched exhaustively.
5. **Anchor $2^a$ variant:** for $2^a\mid k$ the $p$-condition becomes $2^{a-1}M\equiv a_p\pmod{d_p}$ (solvable iff $\gcd(2^{a-1},d_p)\mid a_p$) and sharpness becomes $\operatorname{ord}_s(4)\mid2^{a-1}p(M-1)$ — potentially easier (2-part cancellation), especially for $4\mid k$; not analysed here beyond the formula.
6. **$k=-4$:** anchor-2 prime supply is false; whether anchor-2 *composite* supply is also false (generalised 2-adic descent) is unproved.
7. **Lean work:** prime-power combining for general (non-squarefree) $M$, `CompositeSharp` equivalence, and the arithmetic certificates in §6 remain to be formalised; heuristic expectations ($\omega$, $\tau$, hit probabilities) are not theorems for the sequence $4^p-k$.

## (8) Candid confidence assessment

- **Very high ($\gtrsim95\%$):** the discrete-log reformulation and necessity of $q\equiv a_p\pmod{d_p}$ (already machine-checked in the repo); the finiteness obstructions to $q\equiv1\pmod{d_p}$ / $d_q\mid p-1$ strengthenings; the disproof of naïve composite adjoining via $(10,71,2307)$ (direct modular verification); Theorem C as a mathematical equivalence (standard order/CRT argument; formalisation risk only).
- **High ($\sim85\%$) on computations as stated:** composite-only example $(2,23,4681)$ and non-admissible-$q$ pair $(14,5,101)$ — both verified by direct modular arithmetic and factorisation certificates that are independently recomputable; the $k=2,16$ examples lie outside $K_{\rm remaining}$, so transfer to remaining $k$ is *not* claimed.
- **Moderate ($\sim50\%$):** that composite supply is genuinely easier than prime supply *in practice* for remaining $k$ — in all searches for those $k$, sharp composite hits never beat prime hits, and the dominant-factor lemma explains why.
- **Low ($\lesssim20\%$):** that either supply hypothesis can be proved unconditionally for $K_{\rm remaining}$ without substantial new analytic input (Chebotarev/sieve control of prime divisors of $4^p-k$ in residue classes modulo the growing $d_p$, or a greatest-prime-factor theorem in the favourable regime). The bound $p\le2^{d_p}+1$ is, with high confidence, **not** a logical obstruction to infinitude, but it is a real obstruction to fixed-modulus methods and only a heuristic filter otherwise.

**Bottom line:** Theorem C (sharp composite criterion) is the precise usable candidate; the obstruction is that its simultaneous congruence + order conditions are, provably in the pure-congruence sense and empirically in the searched ranges, as uncontrolled as the original prime-in-class problem.
