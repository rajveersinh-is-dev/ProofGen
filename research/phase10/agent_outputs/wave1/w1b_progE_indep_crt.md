Independent CRT attempt for Erdős 479 — searching the local context for the target definition, then testing elementary constructions for a remaining $k$.
The 8 sections are: (1) question, (2) definitions/assumptions, (3) argument/failed attempt, (4) counterexamples/edge cases, (5) sources, (6) Lean/script proposals, (7) gaps, (8) confidence. Now probing small $k$ computationally to test fixed-template CRT families against real solutions.
For $k=-6$, $10\to1030$ is a genuine adjoining step; checking whether the next step's required prime divisor exists at all.
No new eligible divisor $\le 5\cdot10^7$ for the $-6$ step; checking all small prime divisors of $2^{1030}+6$ to see what the obstruction looks like.
# Independent Approach A — Elementary & CRT Constructions for Erdős Problem 479

## 1. Precise research question

Can elementary CRT/congruence constructions, independently of Phase 9’s reciprocal-prime route, prove that

\[
A(k)=\{n>0:n\mid 2^n-k\}
\]

is infinite for at least one fixed

\[
k\in K_{\mathrm{remaining}}
=\mathbb Z\setminus\bigl(\{0,-1,1\}\cup\{\pm 2^i:i\ge1\}\bigr)?
\]

The concrete subquestions investigated here are:

1. When can a squarefree solution \(n\in A(k)\) be enlarged to \(nq\in A(k)\), where \(q\) is a new odd prime?
2. Does solving CRT congruences at a prescribed finite set of primes produce solutions, or only an arithmetic progression satisfying those finitely many local conditions?
3. Which natural CRT templates are provably impossible: fixed cofactor \(n=cp\), bounded multiplicative orders, or an unchanging finite congruence template?
4. For the test case \(k=-6\), what exactly remains after the successful step \(10\mapsto1030\)?

**Outcome.** I prove an exact squarefree prime-adjoining criterion and a conditional infinite-chain criterion. I do **not** prove unconditional infinitude for a specific \(k\). The sequential CRT implementation reduces exactly to finding, at every step, a new prime divisor \(q\mid 2^n-k\) in a prescribed residue class modulo an explicitly defined adjoining modulus. That existence statement is the precise obstruction for this implementation. It does not rule out variable-order CRT, simultaneous multi-prime CRT, or non-elementary prime-supply methods.

No use is made of Phase 9’s `ReciprocalTwoPair`, \(P_k\), or anchored reciprocal-prime construction.

## 2. Definitions and assumptions used

Let \(k\in\mathbb Z\), and define

\[
A(k)=\{n\ge1:2^n\equiv k\pmod n\}.
\]

For an odd prime \(p\), let

\[
\operatorname{ord}_p(2)
\]

be the multiplicative order of \(2\) modulo \(p\).

For squarefree \(n\), define the **adjoining modulus**

\[
L^*(n)=
\operatorname{lcm}_{\substack{p\mid n\\ p\ {\rm odd}}}
\frac{\operatorname{ord}_p(2)}
{\gcd(\operatorname{ord}_p(2),n)},
\]

with \(L^*(n)=1\) if \(n\) has no odd prime factor. Thus \(L^*(1)=L^*(2)=1\).

The main adjoining theorem assumes:

- \(n\) is squarefree and \(n\in A(k)\);
- \(q\) is an odd prime with \(q\nmid n\);
- \(N=nq\).

The case \(q=2\), repeated prime factors, and prime powers are outside that theorem.

For a finite set of prescribed odd primes \(p_1,\dots,p_r\nmid k\), suppose \(k\in\langle2\rangle\bmod p_i\) for every \(i\). Let

\[
a_i=\operatorname{ord}_{p_i}(2),
\qquad
2^{r_i}\equiv k\pmod{p_i},
\]

where \(r_i\) is taken modulo \(a_i\).

The principal test parameter is \(k=-6\), which lies in \(K_{\mathrm{remaining}}\).

## 3. Complete mathematical argument or explicit failed attempt

### 3.1 Exact squarefree prime-adjoining criterion

**Theorem 1 (adjoining criterion).**  
Let \(n\in A(k)\) be squarefree, and let \(q\) be an odd prime not dividing \(n\). Then

\[
nq\in A(k)
\]

if and only if both of the following hold:

\[
q\mid 2^n-k\quad\text{in }\mathbb Z,
\]

and

\[
L^*(n)\mid q-1.
\]

**Proof.** Put \(N=nq\). Since \(n\) is squarefree and \(q\nmid n\), \(N\) is squarefree. It is therefore enough to check \(2^N\equiv k\) modulo \(2\) if \(2\mid N\), and modulo every odd prime dividing \(N\).

First consider an old odd prime \(p\mid n\). Since \(n\in A(k)\),

\[
2^n\equiv k\pmod p.
\]

Hence \(2^N\equiv k\pmod p\) if and only if \(2^N\equiv2^n\pmod p\), equivalently

\[
\operatorname{ord}_p(2)\mid N-n=n(q-1).
\]

Writing \(a=\operatorname{ord}_p(2)\) and \(d=\gcd(a,n)\), this is equivalent to

\[
\frac{a}{d}\mid q-1.
\]

Thus all old odd prime conditions together are equivalent to \(L^*(n)\mid q-1\).

Now consider the new prime \(q\). Its order \(a_q=\operatorname{ord}_q(2)\) divides \(q-1\), so \(a_q\mid n(q-1)=N-n\). Therefore

\[
2^N\equiv2^n\pmod q.
\]

Consequently,

\[
2^N\equiv k\pmod q
\quad\Longleftrightarrow\quad
2^n\equiv k\pmod q
\quad\Longleftrightarrow\quad
q\mid2^n-k.
\]

The possible factor \(2\) causes no difficulty: if \(n\) is even and \(n\in A(k)\), then \(k\) is even, and both sides are \(0\bmod2\) for \(N\ge1\); if \(n\) and \(q\) are odd, \(N\) is odd. Hence the two displayed conditions are necessary and sufficient. ∎

A useful immediate consequence is:

**Corollary (infinite adjoining chain).**  
Suppose \(n_0<n_1<\cdots\), with each \(n_t\) squarefree, \(n_{t+1}=n_tq_t\) for an odd prime \(q_t\nmid n_t\), and every step satisfies

\[
q_t\mid2^{n_t}-k,
\qquad
q_t\equiv1\pmod{L^*(n_t)}.
\]

If \(n_0\in A(k)\), then every \(n_t\in A(k)\); in particular, \(A(k)\) is infinite.

This is a genuine conditional CRT construction, but the existence of an infinite chain is not proved here.

### 3.2 Why a fixed CRT progression is not enough

The naive fixed-prime CRT attempt is as follows. Prescribe primes \(p_i\) such that \(2^{r_i}\equiv k\pmod{p_i}\), where \(r_i\) is modulo \(a_i=\operatorname{ord}_{p_i}(2)\). Impose

\[
n\equiv0\pmod{p_i},
\qquad
n\equiv r_i\pmod{a_i}
\qquad\text{for all }i.
\]

For generalized CRT, the compatibility conditions include:

- if \(i\ne j\) and \(p_i\mid a_j\), then \(p_i\mid r_j\);
- \(\gcd(a_i,a_j)\mid r_i-r_j\) for all \(i,j\).

When these hold, there are infinitely many integers \(n\) satisfying the whole system. For each prescribed \(p_i\),

\[
2^n\equiv2^{r_i}\equiv k\pmod{p_i}.
\]

However, \(n\in A(k)\) also requires the same congruence modulo every other prime dividing \(n\). CRT at the prescribed primes gives no control over the cofactor \(n/(p_1\cdots p_r)\). This is the exact failure point of the one-step fixed-template CRT method.

### 3.3 Fixed-cofactor one-prime families are finite

**Theorem 2.** Fix \(c\ge1\) and \(k\). If \(p\) is an odd prime and \(cp\in A(k)\), then

\[
p\mid2^c-k.
\]

The same conclusion holds for \(n=cp^e\), \(e\ge1\).

**Proof.** Modulo \(p\), Fermat’s little theorem gives \(2^p\equiv2\). Raising to the \(c\)-th power gives

\[
2^{cp}=(2^p)^c\equiv2^c\pmod p.
\]

If \(cp\in A(k)\), then \(2^{cp}\equiv k\pmod p\), hence \(p\mid2^c-k\). For \(cp^e\), iterate \(2^p\equiv2\) \(e\) times in the exponent. ∎

For fixed \(c,k\), this is decisive unless \(2^c-k=0\). That exceptional case means \(k=2^c\), expressly excluded from \(K_{\mathrm{remaining}}\) for \(c\ge1\). Therefore a fixed-cofactor family \(n=cp\) cannot be infinite. The theorem limits the possible \(p\) for \(cp^e\) as well, although by itself it does not bound \(e\) for a fixed allowable \(p\).

### 3.4 Bounded-order squarefree templates are finite

**Theorem 3.** Fix \(L\ge1\). There are only finitely many squarefree \(n\in A(k)\) such that

\[
\operatorname{ord}_p(2)\mid L
\]

for every odd prime \(p\mid n\).

**Proof.** For every such odd \(p\mid n\), \(\operatorname{ord}_p(2)\mid L\) implies \(p\mid2^L-1\). A fixed nonzero integer has only finitely many prime divisors. A squarefree \(n\) is determined by its set of prime divisors, with \(2\) as the only additional possible factor. Hence there are only finitely many such \(n\). ∎

Thus any infinite squarefree family in \(A(k)\) must have unbounded orders \(\operatorname{ord}_p(2)\) in the following weak sense: no fixed \(L\) can bound all of them. A CRT construction whose moduli/orders remain bounded cannot work.

### 3.5 Explicit failed attempt for \(k=-6\)

Start with \(n=10\in A(-6)\). Here

\[
\operatorname{ord}_5(2)=4,
\qquad
L^*(10)=\frac4{\gcd(4,10)}=2.
\]

Also

\[
2^{10}+6=1030=2\cdot5\cdot103.
\]

The new prime \(q=103\) divides \(2^{10}-(-6)\) and satisfies \(103\equiv1\pmod2\). Theorem 1 therefore gives \(1030\in A(-6)\), as is directly checked.

At the next step,

\[
L^*(1030)
=
\operatorname{lcm}\left(
\frac4{\gcd(4,1030)},
\frac{\operatorname{ord}_{103}(2)}{\gcd(\operatorname{ord}_{103}(2),1030)}
\right)
=
\operatorname{lcm}(2,51)=102,
\]

since \(\operatorname{ord}_{103}(2)=51\). Hence another single-prime adjoining step exists if and only if \(2^{1030}+6\) has a prime divisor

\[
q\nmid1030,
\qquad q\equiv1\pmod{102}.
\]

Elementary Dirichlet arguments do not supply such a \(q\): Dirichlet chooses primes in an arithmetic progression, but here \(q\) must also divide the already fixed number \(2^{1030}+6\). The quantifier order is wrong for Dirichlet. Zsigmondy-type results for homogeneous sequences \(x^n-y^n\) likewise do not directly apply to \(2^n-k\) when \(k\) is not a power of \(2\). This is where the elementary sequential attempt stops.

## 4. Counterexamples and edge cases examined

### \(k=18,\ n=14\): adjoining is impossible, though \(A(18)\) is nontrivial

Indeed \(14\in A(18)\), and

\[
L^*(14)=3.
\]

But

\[
2^{14}-18=16366=2\cdot7^2\cdot167.
\]

The only new odd prime divisor is \(167\), and \(167\equiv2\pmod3\), not \(1\pmod3\). By Theorem 1, there is no single-prime squarefree adjoining step from \(14\). This does not imply that \(A(18)\) is finite: for example \(35,77\in A(18)\), but they are not obtained by multiplying \(14\) by one eligible prime.

### \(k=10,\ n=6\): no new prime divisor at all

Here \(6\in A(10)\), but

\[
2^6-10=54=2\cdot3^3.
\]

There is no new odd prime divisor, so one-prime adjoining from \(6\) is impossible. Nevertheless,

\[
16666=2\cdot13\cdot641\in A(10).
\]

Modulo \(13\), the relevant discrete logarithm is \(10\), and \(16666\equiv10\pmod{12}\); modulo \(641\), the discrete logarithm residue is \(26\), and \(16666\equiv26\pmod{64}\). Thus simultaneous multi-prime CRT can succeed where sequential one-prime adjoining from the chosen seed fails. This example is important for scope: failure of one implementation does not rule out CRT in general.

### Naive progression counterexample for \(k=18\)

Take the single prescribed prime \(p=7\). Since \(2^2\equiv18\pmod7\) and \(\operatorname{ord}_7(2)=3\), the CRT conditions are

\[
n\equiv0\pmod7,\qquad n\equiv2\pmod3,
\]

equivalently \(n\equiv14\pmod{21}\). The integer \(119\) satisfies these conditions, so \(2^{119}\equiv18\pmod7\). But \(119=7\cdot17\), and modulo \(17\),

\[
2^{119}\equiv2^7\equiv9\not\equiv1\equiv18\pmod{17}.
\]

Hence \(119\notin A(18)\). The extra prime \(17\) is precisely the uncontrolled cofactor obstruction.

### \(k=-6\): one successful step, then a sharp unresolved condition

As shown above, \(10\mapsto1030\) works. Computationally, the prime divisors of \(2^{1030}+6\) up to \(2\cdot10^7\) are

\[
2,\ 5,\ 103,\ 1879.
\]

A sieve search over primes \(q\equiv1\pmod{102}\) up to \(5\cdot10^7\) found only the old prime \(103\). This does **not** prove that no eligible prime divisor exists, since \(2^{1030}+6\) could have a larger prime divisor in the required class. It does show that the next step is not supplied by any small prime divisor.

### Edge cases

- If \(k=2^c\), Theorem 2’s conclusion \(p\mid2^c-k\) becomes vacuous. This is exactly why powers of \(2\) are excluded from \(K_{\mathrm{remaining}}\).
- For \(n=1\), \(L^*(1)=1\). An odd prime divisor \(q\mid2-k\) then gives \(q\in A(k)\), provided \(q\) is odd.
- The prime \(q=2\) is excluded from Theorem 1 because the new-prime argument uses \(\operatorname{ord}_q(2)\mid q-1\) in the odd-prime unit group.
- Prime powers are excluded. For example, powers of \(7\) occur at the beginning of the \(k=18\) solutions, but adjoining a repeated prime requires congruences modulo \(p^e\), not merely modulo \(p\).

## 5. Sources consulted

Contextual sources consulted in this session were limited, as instructed:

- `erdos-479-research/README.md:5-9` — statement \(2^n\equiv k\pmod n\) and definition of \(A(k)\).
- `erdos-479-research/STATUS.md:3-5` — formal statement and the set \(K_{\mathrm{remaining}}\).
- `research/phase10/computational/wave1b_manifest.json:50-54` — assignment as Independent Approach A, Programme E, and the required eight-section format.

The mathematical facts used are standard elementary results: Fermat’s little theorem, multiplicative order, generalized CRT compatibility, and finiteness of prime divisors of a fixed nonzero integer.

Computational checks were run ad hoc in Python during this session, including:

- verification of \(1030\in A(-6)\);
- factorization checks for \(2^{14}-18\) and \(2^6-10\);
- verification that \(16666\in A(10)\) and \(119\notin A(18)\);
- searches described in Section 4 for prime divisors of \(2^{1030}+6\).

No `lake build` was run, per instructions. No large Lean files were read.

## 6. Lean declarations or computational artifacts proposed

The following are **proposals only**; they have not been formalized or machine-checked in this session.

### Proposed Lean declarations

With a local predicate such as

```text
memSolSet k n ↔ n > 0 ∧ (n : ℤ) ∣ 2^n - k
```

and a definition

```text
ordTwo p := orderOf ((2 : ZMod p)ˣ)
adjoiningModulus n :=
  n.primeFactors.filter (· ≠ 2) |>.lcm
    (fun p => ordTwo p / Nat.gcd (ordTwo p) n)
```

the proposed declarations are:

1. `squarefree_mul_adjoin_prime_mem_iff`  
   For squarefree \(n\in A(k)\), odd prime \(q\nmid n\):
   \[
   nq\in A(k)
   \iff
   (q\mid2^n-k)\land L^*(n)\mid q-1.
   \]

2. `infinite_of_adjoining_chain`  
   If a strictly increasing squarefree chain satisfies the two conditions in Theorem 1 at every step, then \(A(k)\) is infinite.

3. `fixed_cofactor_prime_dvd`  
   If \(cp\in A(k)\) for odd prime \(p\), then \(p\mid2^c-k\).

4. `bounded_order_squarefree_finite`  
   For fixed \(L\), the squarefree elements of \(A(k)\) all of whose odd prime divisors satisfy \(\operatorname{ord}_p(2)\mid L\) form a finite set.

5. `crt_progression_primewise`  
   A solution of the prescribed CRT system satisfies \(2^n\equiv k\) modulo each prescribed prime, with no claim about other prime divisors of \(n\).

### Proposed computational artifact

A reproducible script, tentatively `search_adjoining.py`, should:

- factor \(2^n-k\) exactly for small \(n\);
- compute \(L^*(n)\);
- test every new prime divisor \(q\mid2^n-k\) against \(q\equiv1\pmod{L^*(n)}\), \(q\nmid n\);
- sieve primes \(q\equiv1\pmod{L^*(n)}\) and test `pow(2, n, q) == k % q` up to a stated bound;
- verify the benchmark examples \(k=18,n=14\); \(k=10,n=6,16666\); \(k=-6,n=10,1030\).

## 7. Remaining gaps

1. **The main infinitude problem remains open in this approach.**  
   Theorem 1 characterizes one adjoining step, but I do not prove that eligible prime divisors exist repeatedly for any \(k\in K_{\mathrm{remaining}}\).

2. **Prime divisors in the required residue class are uncontrolled.**  
   For \(k=-6\), \(n=1030\), the next step is equivalent to a new prime divisor \(q\mid2^{1030}+6\) with \(q\equiv1\pmod{102}\). No elementary argument given here guarantees such a prime at this or later steps.

3. **Dirichlet does not directly solve the divisor problem.**  
   It produces primes in residue classes, but those primes need not divide a prescribed exponential value \(2^n-k\).

4. **Zsigmondy does not directly apply.**  
   The sequence \(2^n-k\) is not homogeneous when \(k\) is not a power of \(2\), so the usual primitive-divisor theorem for \(a^n-b^n\) is unavailable without substantial additional transformation.

5. **Simultaneous multi-prime CRT is not developed into an infinite family.**  
   The example \(16666\in A(10)\) shows that simultaneous constructions can bypass a failed one-prime step, but controlling all discrete logarithms \(r_i\) while the orders \(a_i\) grow appears to require methods beyond elementary CRT alone.

6. **Prime powers are untreated.**  
   The adjoining theorem is squarefree. A complete CRT programme would still need a separate analysis of prime-power exponents.

## 8. Candid confidence assessment

- **Conficence in Theorem 1:** High, approximately \(95\%\), under the stated squarefree and odd-prime hypotheses. The proof is a direct order/CRT equivalence and agrees with the \(k=-6\) and \(k=18\) examples.
- **Confidence in Theorems 2 and 3:** High, approximately \(95\%\). They are elementary consequences of Fermat’s little theorem and finiteness of prime divisors.
- **Confidence in the scope verdict:** High, approximately \(90\%\). The results rule out fixed-cofactor, bounded-order, fixed-template, and seed-specific one-prime implementations. They do **not** rule out the whole CRT method, because variable-modulus adjoining and simultaneous multi-prime constructions evade those hypotheses.
- **Confidence that the present sequential method proves infinitude for some \(k\in K_{\mathrm{remaining}}\) without a new prime-supply theorem:** Low. The exact missing statement is repeated existence of prime divisors \(q\mid2^n-k\) with \(q\equiv1\pmod{L^*(n)}\).
- **Lean verification confidence:** None claimed. In accordance with the instruction not to run `lake build`, the Lean items in Section 6 are proposals only and should not be described as verified.
