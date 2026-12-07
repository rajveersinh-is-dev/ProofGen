# Track F: Analytic NT \& dynamical systems for $A(k)=\{n>0:n\mid 2^n-k\}$

## 1. The correct dynamical object

- For odd $M$, $(2\bmod M)$ is a unit, so $2^n\bmod M$ depends only on $n\bmod \operatorname{ord}_M(2)$. **[PROVED]**
- Hence $T_k(n)=2^n-k$ does **not** descend to a function $\mathbb Z/M\mathbb Z\to\mathbb Z/M\mathbb Z$. **[PROVED]**
- Counterexample to descent: $M=31$, $k=2$, $n=1$ and $n=32$ are congruent mod $31$, but $T_2(1)=0$ while $T_2(32)\equiv2\pmod{31}$. **[REFUTED]**
- The correct finite state is therefore the augmented state $(n\bmod M,\ n\bmod\operatorname{ord}_M(2))$, equivalently $n\bmod \operatorname{lcm}(M,\operatorname{ord}_M(2))$ for odd $M$. **[PROVED]**
- For fixed odd $M$ and a tower $a_{t+1}=2^{a_t}-k$ with positive iterates, $a_t\bmod M$ is eventually constant after $O(\log M)$ steps, by iterating $M\mapsto\operatorname{ord}_M(2)\mapsto\cdots$ until reaching $1$. **[PROVED]**
- The limit $L_M$ satisfies an augmented fixed-point relation $L_M\equiv 2^{L_{\operatorname{ord}_M(2)}}-k\pmod M$, not the solution condition $M\mid 2^M-k$. **[PROVED]**
- Counterexample to “tower limit $\Rightarrow M\in A(k)$”: for $k=2$, $M=15$, $a_0=3$ gives $a_t\bmod15 = 3,6,2,2,\dots$, so the limit $2$ satisfies $2\equiv2^2-2\pmod{15}$, but $15\notin A(2)$ because $2^{15}\equiv3\not\equiv2\pmod5$. **[REFUTED]**

## 2. Exact CRT / fixed-point coupling

- Let $m$ be odd, $m\in A(k)$, so $\gcd(k,m)=1$ and $\operatorname{ord}_m(k)$ is defined in $(\mathbb Z/m\mathbb Z)^\times$. **[PROVED]**
- For squarefree $Q$ coprime to $m$, $mQ\in A(k)$ iff  
  $Q\equiv1\pmod{\operatorname{ord}_m(k)}$ and, for every $p\mid Q$, $k\in\langle2\rangle\bmod p$ and $mQ\equiv\ell_p\pmod{\operatorname{ord}_p(2)}$, where $2^{\ell_p}\equiv k\pmod p$. **[PROVED]**
- Proof of the preservation part: $2^{mQ}=(2^m)^Q\equiv k^Q\pmod m$, so $2^{mQ}\equiv k\pmod m$ iff $k^{Q-1}\equiv1\pmod m$ iff $\operatorname{ord}_m(k)\mid Q-1$. **[PROVED]**
- Specialising to $Q=p$ prime: for odd $m\in A(k)$ and prime $p\nmid m$,  
  $mp\in A(k)\iff p\mid 2^m-k\ \text{and}\ p\equiv1\pmod{\operatorname{ord}_m(k)}$. **[PROVED]**
- Proof of the one-prime criterion: $p\equiv1\pmod{\operatorname{ord}_p(2)}$ since $\operatorname{ord}_p(2)\mid p-1$, so $mp\equiv\ell_p\pmod{\operatorname{ord}_p(2)}$ iff $m\equiv\ell_p\pmod{\operatorname{ord}_p(2)}$ iff $p\mid2^m-k$. **[PROVED]**
- Consequently, at a fixed seed $m$, one-prime adjoinable primes are exactly suitable prime divisors of the single integer $2^m-k$. **[PROVED]**
- A prime $p\in A(k)$ must divide $k-2$, because $2^p\equiv2\pmod p$; hence prime solutions are finite unless $k=2$. **[PROVED]**
- For odd prime powers, $p^e\mid n\in A(k)$ forces $p^e\mid k^{\operatorname{ord}_p(k)}-1$, so exponents are capped by $v_p(k^{\operatorname{ord}_p(k)}-1)$. **[PROVED]**
- Counterexample to arbitrary prime-power lifting: $31^2\notin A(2)$, since $\operatorname{ord}_{31}(2)=5$ and $31^2\nmid2^5-1=31$. **[REFUTED]**

## 3. Counterexamples to naive orbit claims

- Naive claim “$n\in A(k)\Rightarrow T_k(n)=2^n-k\in A(k)$” is false: $341\in A(2)$, but $2^{341}-2\notin A(2)$. **[REFUTED]**
- Proof: $31\mid 2^{341}-2$ since $341\equiv1\pmod5=\operatorname{ord}_{31}(2)$, whereas $(2^{341}-2)\equiv0\pmod5$, so $2^{2^{341}-2}\not\equiv2\pmod{31}$. **[PROVED]**
- Naive claim “every new prime divisor of $2^m-k$ can be adjoined” is false: for $m=341$, $k=2$, $3\mid2^{341}-2$, but $341\cdot3\notin A(2)$ because the exponent is $3\bmod10$ modulo $11$. **[REFUTED]**
- Naive claim “adjoining $p$ requires $\operatorname{ord}_p(2)\mid m$” is false: $341\cdot41\in A(2)$ although $\operatorname{ord}_{41}(2)=20\nmid341$. **[REFUTED]**
- The correct one-prime obstruction is exactly $p\mid2^m-k$ plus $p\equiv1\pmod{\operatorname{ord}_m(k)}$. **[PROVED]**
- Universal stepwise continuation from $m=1$ is false for $k=3$: $1\in A(3)$ but $2^1-3=-1$ has no prime divisor. **[REFUTED]**

## 4. Comparison with Erdős–Kiss, Pomerance/AGP, and Alekseyev-type methods

- Erdős–Kiss-style generation by prime divisors of dynamical values supplies candidates $p\mid2^m-k$, but alignment $p\equiv1\pmod{\operatorname{ord}_m(k)}$ is an extra condition. **[PROVED]**
- Alekseyev-type cyclic blocks are exactly finite squarefree blocks $Q$ satisfying the CRT criterion in §2, where $\operatorname{ord}_p(2)$ may be supported by other primes in $Q$. **[PROVED]**
- Constructing such cyclic blocks for $k\in K_{\mathrm{remaining}}$ requires simultaneous control of $\operatorname{ord}_p(2)$, the discrete logarithm $\ell_p$, and $Q\bmod\operatorname{ord}_p(2)$. **[OPEN]**
- AGP/Pomerance-type proofs for Carmichael numbers use smooth $p-1$ and subset-product forcing $n\equiv1\pmod{p-1}$. **[PROVED]**
- Transplanting AGP to $A(k)$ is not automatic, because the conditions become inhomogeneous congruences $mQ\equiv\ell_p\pmod{\operatorname{ord}_p(2)}$ with possibly incompatible $\ell_p$. **[PROVED]**
- A smooth-order transplant would require many primes with $\operatorname{ord}_p(2)$ smooth, $k\in\langle2\rangle\bmod p$, and CRT-compatible $\ell_p$; this is not supplied by smooth $p-1$ alone. **[OPEN]**

## 5. Analytic hypothesis that suffices, and what is unconditional

- Define the dynamical step hypothesis $(H_{\mathrm{dyn}})$: for every odd $m>1$ in $A(k)$, there is a prime $p\nmid mk$ with $p\mid2^m-k$ and $p\equiv1\pmod{\operatorname{ord}_m(k)}$. **[CONJECTURED]**
- $(H_{\mathrm{dyn}})$ plus one seed $m_0>1$ in $A(k)$ implies $A(k)$ is infinite by iterating the one-prime criterion. **[PROVED]**
- The block version $(H_{\mathrm{block}})$, asserting a squarefree block $Q>1$ satisfying §2 at every stage, is weaker than $(H_{\mathrm{dyn}})$ and also implies infinitude by iteration. **[PROVED]**
- In $(H_{\mathrm{dyn}})$, $D_m=\operatorname{ord}_m(k)\le\varphi(m)<m$ while $|2^m-k|\approx2^m$, so the modulus is $O(\log X)$ for $X\approx2^m$. **[PROVED]**
- Bombieri–Vinogradov or Dirichlet in arithmetic progressions does not imply $(H_{\mathrm{dyn}})$, because it produces primes in an AP but does not force $p\mid2^m-k$ or $\ell_p\equiv m\pmod{\operatorname{ord}_p(2)}$. **[REFUTED]**
- GRH for Dirichlet $L$-functions alone likewise gives AP primes without order/discrete-log control. **[REFUTED]**
- Effective Chebotarev under GRH in a fixed Kummer extension such as $\mathbb Q(\zeta_D,2^{1/D},k^{1/D})$ controls fixed power-residue symbols. **[PROVED]**
- Deriving $(H_{\mathrm{dyn}})$ or $(H_{\mathrm{block}})$ from GRH-Chebotarev uniformly as $D=D_m$ grows is not established here, because $p\mid2^m-k$ is a condition on a prime divisor of one exponential integer, not a fixed Frobenius class. **[OPEN]**
- Unconditionally, Dirichlet/Linnik gives a small prime in any coprime AP mod $D$. **[PROVED]**
- Unconditionally, Zsigmondy gives a primitive prime divisor of $2^d-1$, hence $p\equiv1\pmod d$, except for $d=1,6$. **[PROVED]**
- Unconditionally, the set of prime divisors of $\{2^{s+Dt}-k:t\ge0\}$ is infinite for suitable $s,D$, by an Euclid/LTE argument. **[PROVED]**
- None of those unconditional statements simultaneously gives $p\mid2^m-k$, $p\equiv1\pmod{\operatorname{ord}_m(k)}$, and $\ell_p$ control. **[OPEN]**

## 6. Lean 4 formalization target

- Formalize `GoodPrimeStep k m p := p.Prime ∧ ¬p∣m ∧ (p:ℤ)∣2^m-k ∧ p≡1 [MOD orderOf (k : ZMod m)]` as the exact one-prime dynamical step. **[OPEN]**
- Prove `mem_A_mul_prime_iff : m∈A k → Odd m → Prime p → ¬p∣m → (m*p∈A k ↔ GoodPrimeStep k m p)` from CRT and `orderOf` in `ZMod`. **[OPEN]**
- Formalize the squarefree block criterion `mem_A_mul_block_iff` generalising §2. **[OPEN]**
- Prove `infinite_of_block_hypothesis` by dependent choice: from a block at every stage construct a strictly increasing sequence in $A(k)$. **[OPEN]**
- Formalize the concrete computations $341\in A(2)$, $341\cdot41\in A(2)$, $341\cdot3\notin A(2)$, and $2^{341}-2\notin A(2)$ using kernel-checkable `ZMod`/`Nat.ModEq` reductions, not `native_decide`. **[OPEN]**
- Formalize eventual constancy of towers modulo odd $M$ in the augmented state $(\mathbb Z/M\mathbb Z)\times(\mathbb Z/\operatorname{ord}_M(2)\mathbb Z)$. **[OPEN]**
