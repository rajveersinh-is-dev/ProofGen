Adversarial referee review — attacking both Cycle 1 candidates for counterexamples, edge cases and circularity. No build will be run.
Core computations check out so far — the k=-6 cycle failure, k=-8 non-cycle example, and both composite examples reproduce. Now probing prime-power M and the c>1 neutral-rest scope, where a careless restatement breaks.
## 1. Executive verdict

**Overall verdict: CONDITIONAL PASS.**

| Candidate | Verdict |
|---|---|
| Squarefree Network Theorem 1 | **PASS**, under the exact hypotheses in the source file |
| Neutral-Rest Cycle Criterion | **CONDITIONAL PASS**: requires the intended \(c=1\) normalization, or weighted edges for general \(c\) |
| Unbounded \(X(n)\) Theorem 3 | **PASS**, provided \(k\ne0\) and every member has \(r\ge2\) |
| Sharp Composite Partner Theorem C | **PASS**, under its stated coprimality and parity hypotheses |
| Dominant-Factor Obstruction | **CONDITIONAL PASS** in the squarefree case; **fails if generalized naïvely to prime powers** |

No mathematical counterexample was found to Theorem 1 or Theorem C as properly scoped. The failures below concern stripped slogans that omit hypotheses present, at least contextually, in the source files.

No `lake build` was run. Independent modular-arithmetic checks were performed instead; those are not Lean verification.

---

## 2. Audited statements and definitions

Let
\[
A(k)=\{n\ge1:2^n\equiv k\pmod n\}.
\]

For odd prime \(p\), put \(d_p=\operatorname{ord}_p(4)\). If
\(k\bmod p\in\langle4\rangle\), let \(a_p\in\{0,\ldots,d_p-1\}\) be the unique exponent satisfying \(4^{a_p}\equiv k\pmod p\). Then
\[
p\mid4^E-k\iff E\equiv a_p\pmod{d_p}.
\]

The audited form of Theorem 1 is:

> For even \(k\ne0\), \(c\ge1\), distinct odd primes \(p_1,\ldots,p_r\), and \(n=2^c\prod_i p_i\),
> \[
> n\in A(k)\iff c\le v_2(k)
> \]
> and, for every \(i\), \(a_{p_i}\) exists and
> \[
> 2^{c-1}\prod_{j\ne i}p_j\equiv a_{p_i}\pmod{d_{p_i}}.
> \]

The additional condition \(p_i\nmid k\) is redundant once \(k\in\langle4\rangle\bmod p_i\) is required, because \(0\) is not in the unit subgroup \(\langle4\rangle\). It is harmless and useful for formalization.

For Theorem C, \(s\Vert M\) means \(s=r^e\) is the exact maximal \(r\)-power dividing \(M\). The audited statement is:

> If \(k\) is even, \(p\) is an odd prime, \(M>1\) is odd, \(\gcd(p,M)=1\), \(p\mid4^M-k\), and \(M\mid4^p-k\), then
> \[
> 2pM\in A(k)\iff
> \forall s\Vert M,\quad \operatorname{ord}_s(4)\mid p(M-1).
> \]

---

## 3. Audit of Theorem 1 and the neutral-rest criterion

### Theorem 1

The proof is sound.

- Modulo \(2^c\), if \(n\in A(k)\), then \(2^n\equiv0\pmod{2^c}\), since \(n\ge2^c\ge c\). Hence \(2^c\mid k\), so \(c\le v_2(k)\) for \(k\ne0\).
- Modulo \(p_i\), since \(n\) is even,
  \[
  4^{n/2}\equiv k\pmod{p_i}.
  \]
  Thus \(a_{p_i}\) exists and \(n/2\equiv a_{p_i}\pmod{d_{p_i}}\).
- Because \(d_{p_i}\mid p_i-1\), \(p_i\equiv1\pmod{d_{p_i}}\). Therefore
  \[
  n/2=2^{c-1}p_i\prod_{j\ne i}p_j
  \equiv2^{c-1}\prod_{j\ne i}p_j\pmod{d_{p_i}},
  \]
  giving necessity.
- Conversely, the congruence modulo \(2^c\) follows from \(c\le v_2(k)\), and the congruence modulo each \(p_i\) follows from the displayed product condition. CRT completes the proof because the moduli are pairwise coprime and their product is \(n\).

### Edge cases

- **\(p_i=3\):** \(d_3=1\) and the subgroup is \(\{1\}\). The congruence modulo \(1\) is trivial, but existence still requires \(k\equiv1\pmod3\). Thus \(6\in A(4)\) and \(6\in A(10)\), but \(6\notin A(2)\). No failure.
- **\(r=1,c=1\):** The condition becomes \(1\equiv a_p\pmod{d_p}\). This is correctly restrictive; it does not imply that every \(2p\) works.
- **\(c>1\):** The factor \(2^{c-1}\) is essential and correctly included.

### Neutral-rest criterion

For \(c=1\), fix a designated predecessor \(\operatorname{pred}(p)\), and let \(M_p\) be the product of the remaining primes. If \(\operatorname{pred}(p)\equiv a_p\pmod{d_p}\), then
\[
\operatorname{pred}(p)M_p\equiv a_p
\iff a_p(M_p-1)\equiv0\pmod{d_p}
\iff M_p\equiv1\pmod{d_p/\gcd(a_p,d_p)}.
\]
This includes \(a_p=0\): then \(d_p/\gcd(a_p,d_p)=1\), and neutrality is vacuous, correctly.

The \(k=-6\) table is arithmetically correct:

- at \(103\), \(d=51\), \(a=5\), product of others \(\equiv38\not\equiv5\);
- at \(79\), \(d=39\), \(a=25\), product of others \(\equiv8\not\equiv25\);
- hence \(81370\notin A(-6)\), although \(1030\in A(-6)\).

The claim that a directed cycle is not necessary is also correct. For \(k=-8\),
\[
2838=2\cdot3\cdot11\cdot43\in A(-8),
\]
by direct modular verification, but no pairwise edge enters either \(11\) or \(43\) from the other two primes. Membership comes from products, not from a Hamiltonian pairwise cycle.

### Scope failure if \(c=1\) is omitted

The neutral-rest criterion as an unweighted cycle statement is false for \(c>1\).

Take \(k=4\) and primes \(11,31,41\). The cycle of predecessors
\[
41\to11,\qquad 11\to31,\qquad31\to41
\]
satisfies the \(c=1\) edge congruences, and every rest product is neutral. Indeed \(2\cdot11\cdot31\cdot41\in A(4)\). But for \(c=2\),
\[
4\cdot11\cdot31\cdot41\notin A(4),
\]
already at \(11\), where the required congruence is \(1\bmod5\), while
\[
2\cdot31\cdot41\equiv2\pmod5.
\]

Thus the criterion must explicitly say either \(c=1\), or replace the edge condition by the weighted condition
\[
2^{c-1}\operatorname{pred}(p)\equiv a_p\pmod{d_p}.
\]

---

## 4. Audit of Unbounded \(X(n)\), Theorem 3

For squarefree \(n=2^c\prod_i p_i\), define
\[
E_i(n)=2^{c-1}\prod_{j\ne i}p_j,\qquad X(n)=\max_iE_i(n).
\]

The scoped theorem is correct:

> If \(\mathcal N\) is infinite, every \(n\in\mathcal N\) is squarefree with \(c\ge1\) and \(r\ge2\), and \(k\ne0\) is fixed, then \(X(n)\) is unbounded on \(\mathcal N\).

Membership implies \(p_i\mid4^{E_i(n)}-k\), because
\[
n/2=E_ip_i\equiv E_i\pmod{d_{p_i}}.
\]
If \(X(n)\le B\) and \(4^{E_i}\ne k\) as an integer, then \(p_i\) divides the fixed nonzero integer \(4^{E_i}-k\). If \(4^{E_i}=k\), choose another prime divisor \(p_j\), using \(r\ge2\). Then \(p_i\mid E_j\), so \(p_i\le E_j\le B\). Hence all prime divisors come from a finite pool. Together with \(c\le v_2(k)\), there are only finitely many possible squarefree \(n\), contradiction.

### Essential quantifiers

The condition \(r\ge2\) is indispensable. Without it, Theorem 3 is false: for \(k=4\), \(c=1\), and every odd prime \(p\),
\[
2p\in A(4),\qquad X(2p)=1.
\]
This is exactly the degenerate \(r=1\) exception identified in the source.

The proof’s finite bound \(c\le v_2(k)\) also requires \(k\ne0\). For \(k=0\), the scoped conclusion is vacuous for \(r\ge2\), since no such \(n\) is in \(A(0)\), but the proof as written does not cover that case.

Minor formal patch: assume \(B\ge1\), or replace \(B\) by \(\max(B,1)\), and use prime divisors of \(|4^E-k|\).

No circularity was found. The argument uses only elementary exponent reduction and finiteness.

---

## 5. Audit of Theorem C and the dominant-factor obstruction

### Theorem C

The proof is sound in both directions.

For sufficiency, \(2\), \(p\), and the maximal prime powers \(s\Vert M\) are pairwise coprime.

- Modulo \(2\): \(k\) is even.
- Modulo \(p\):
  \[
  4^{pM}=(4^M)^p\equiv4^M\equiv k\pmod p
  \]
  by Fermat’s little theorem and \(p\mid4^M-k\).
- Modulo \(s\):
  \[
  4^{pM}-k=(4^{pM}-4^p)+(4^p-k).
  \]
  The second term vanishes because \(s\mid M\mid4^p-k\). The first vanishes if
  \(\operatorname{ord}_s(4)\mid p(M-1)\).

For necessity, membership gives
\[
4^{pM}\equiv4^p\equiv k\pmod s.
\]
Cancelling the unit \(4^p\) modulo the odd modulus \(s\) gives
\(4^{p(M-1)}\equiv1\pmod s\), hence
\(\operatorname{ord}_s(4)\mid p(M-1)\).

The hypotheses are all used:

- \(k\) even handles the factor \(2\);
- \(M\) odd ensures \(4\) is a unit modulo \(s\);
- \(\gcd(p,M)=1\) ensures the CRT decomposition has product \(2pM\);
- maximal prime powers are needed, as shown below.

### Prime-power \(M\)

No edge-case failure occurs. If \(M=r^e\), there is one condition, namely
\(\operatorname{ord}_{r^e}(4)\mid p(M-1)\). For example, the searched cases
\[
(k,p,M)=(-14,13,9),\;(-14,13,27),\;(16,11,27)
\]
satisfy the two divisibility hypotheses, have sharpness false, and indeed \(2pM\notin A(k)\).

### Naïve composite strengthening is false

The example
\[
k=10,\qquad p=71,\qquad M=2307=3\cdot769
\]
satisfies both divisibilities but \(327594\notin A(10)\). At \(769\),
\(\operatorname{ord}_{769}(4)=192\nmid71\cdot2306\). This correctly refutes the naïve composite claim and supports Theorem C.

### Dominant-factor obstruction

In the squarefree case, let \(r\mid M\), \(M=rM'\), and \(d_r=\operatorname{ord}_r(4)\). Since \(r\equiv1\pmod{d_r}\),
\[
d_r\mid p(M-1)
\iff
\frac{d_r}{\gcd(d_r,p)}\mid M'-1.
\]
Therefore, if \(1<M'<d_r/\gcd(d_r,p)\), sharpness at \(r\) is impossible. This proof is correct.

It does **not** generalize by replacing \(\operatorname{ord}_{r^e}(4)\) with \(\operatorname{ord}_r(4)\). For example,
\[
k=-14,\qquad p=13,\qquad M=9
\]
satisfies \(13\mid4^9-k\) and \(9\mid4^{13}-k\). Here \(\operatorname{ord}_3(4)=1\), so the prime-level condition is trivial, but
\[
\operatorname{ord}_9(4)=3\nmid13\cdot8=104,
\]
and \(234\notin A(-14)\). Thus the squarefree hypothesis, or at least the use of \(\operatorname{ord}_s(4)\) for \(s=r^e\), is essential.

---

## 6. Counterexample hunt and computational checks

Independent modular checks found no mismatch in the following ranges:

- **Theorem 1:** \(16{,}920\) cases with even \(k\ne0\), \(-12\le k\le12\), \(c\in\{1,2,3\}\), \(r\le3\), and odd primes up to \(47\).
- **Theorem C:** \(90\) triples satisfying both divisibility hypotheses in the searched box \(-20\le k\le20\) even, odd primes \(p\le31\), and odd \(M<5000\), coprime to \(p\).

Specific edge probes:

| Edge case | Result |
|---|---|
| \(p=3,\ d_p=1\) | Passes once existence \(k\equiv1\pmod3\) is retained |
| \(r=1\) | Theorem 1 passes; Theorem 3 fails without \(r\ge2\), as in \(k=4\), \(n=2p\) |
| \(c=1\) | Pair and neutral-rest formulations pass |
| \(c>1\) | Theorem 1 passes with \(2^{c-1}\); unweighted neutral cycle fails, e.g. \(k=4\), \((11,31,41)\) |
| \(k=0\) | Excluded by the source hypotheses; finite-\(v_2\) proof breaks |
| \(M\) prime | Sharpness automatic because \(\operatorname{ord}_M(4)\mid M-1\) |
| \(M\) prime power | Theorem C passes with \(\operatorname{ord}_{r^e}(4)\); prime-order replacement fails |
| \(k=-6\) directed 3-cycle | Correctly fails at \(103\) and \(79\) |
| \(k=-8\), \(n=2838\) | Genuine non-cycle product-compensation example |

The composite-only example
\[
k=2,\quad p=23,\quad M=31\cdot151=4681
\]
also checks: \(4^{23}-2=2\cdot7\cdot31\cdot73\cdot151\cdot631\cdot23311\), no odd prime divisor is \(6\bmod11\), but \(M\equiv6\bmod11\), both order conditions hold, and \(215326\in A(2)\).

---

## 7. Hidden assumptions, circularity, and required repairs

No circularity was found in the core proofs. The following scope repairs are required for unconditional statements:

1. **Theorem 1:** State that \(a_{p_i}\) is conditional on \(k\in\langle4\rangle\bmod p_i\). Keep \(k\ne0\) when using finite \(v_2(k)\).
2. **Neutral-rest criterion:** Add \(c=1\), or use weighted edges \(2^{c-1}\operatorname{pred}(p)\equiv a_p\). Also state that every node has its designated predecessor from the cycle.
3. **Theorem 3:** State \(k\ne0\) and, for every \(n\in\mathcal N\), \(r_n\ge2\). The degenerate \(r=1\) families for \(k=4^{2^{c-1}}\) must remain excluded.
4. **Theorem C:** Retain \(k\) even, \(p\) odd prime, \(M>1\) odd, and \(\gcd(p,M)=1\).
5. **Dominant-factor obstruction:** Retain squarefree \(M\), or formulate the necessary prime-divisor condition without claiming it characterizes sharpness at a prime-power block.
6. **Formalization:** The proposed Lean predicate quantifying over all \(r^e\mid M\) is equivalent to quantifying over maximal prime powers, but that equivalence requires the lemma that order modulo a divisor divides order modulo the larger prime power. It should be proved explicitly.
7. **Formalization:** Negative \(k\) and \(v_2(k)\) must be handled through \(|k|\) or an integer valuation; \(k=0\) must not be silently included under a convention for \(v_2(0)\).

These are statement-scope and formalization issues, not counterexamples to the correctly scoped mathematical equivalences.

---

## 8. Final disposition

**CONDITIONAL PASS.**

Accept Theorem 1 and Theorem C as mathematically correct under their intended hypotheses. Accept Theorem 3 with \(k\ne0\) and \(r\ge2\) for every member. Accept the neutral-rest and dominant-factor statements only with their \(c=1\)/weighted-edge and squarefree qualifications, respectively.

The unqualified slogans—neutral cycle for arbitrary \(c\), unbounded \(X(n)\) without \(r\ge2\), or dominant-factor equivalence using \(\operatorname{ord}_r(4)\) for prime powers—should be rejected.
