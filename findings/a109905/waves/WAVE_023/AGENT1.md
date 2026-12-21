## A109905 Wave 23 Agent 1

Let \(v_p(n)\) be the \(p\)-adic valuation and
\[
\operatorname{survFactor}(n)
=2^{\max(v_2(n)-1,0)}
\prod_{\substack{p\mid n\\ p\text{ odd}}}
p^{v_p(n)-1}(p-2).
\]

### 1. Multiplicativity on support

**Lemma.** If \(m,n\ge1\) and every prime factor of \(m\) divides \(n\), then
\[
\operatorname{survFactor}(mn)=m\,\operatorname{survFactor}(n).
\]

**Proof.** For every prime \(p\mid m\), \(p\mid n\), hence
\(v_p(mn)=v_p(m)+v_p(n)\). In the \(p\)-primary factor of
\(\operatorname{survFactor}(mn)\), this contributes exactly
\(p^{v_p(m)}\) times the corresponding factor of
\(\operatorname{survFactor}(n)\): for \(p=2\) this is
\(2^{v_2(m)}\); for odd \(p\) it is \(p^{v_p(m)}\). Primes not dividing
\(m\) are unchanged. Multiplying over \(p\mid m\) gives
\[
\prod_{p\mid m}p^{v_p(m)}=m. \qquad\square
\]

Taking \(m=n/\operatorname{rad}(n)=q\) and \(n=\operatorname{rad}(n)=r\)
gives the exact splitting
\[
\operatorname{survFactor}(n)
= q\,\operatorname{survFactor}(r),
\qquad
r=\operatorname{rad}(n),\quad q=\frac n r .
\]
Indeed every prime factor of \(q\) divides \(r\), and \(qr=n\).

Checks:
\[
\operatorname{survFactor}(54)
=9\,\operatorname{survFactor}(6)=9\cdot1=9,
\]
\[
\operatorname{survFactor}(240)
=8\,\operatorname{survFactor}(30)=8\cdot3=24.
\]

### 2. Exact lifting of \(|S(n)|\)

For \(n\ge2\), put \(r=\operatorname{rad}(n)\), \(q=n/r\),
\(A=\operatorname{survFactor}(r)\), and \(\delta=1\) if \(4\mid n\),
else \(0\). Since \(r\) is squarefree, \(4\nmid r\), so
\(|S(r)|=(A-1)/2\). Therefore
\[
\begin{aligned}
|S(n)|
&=\frac{qA-1+\delta}{2}\\
&=q|S(r)|+\frac{q-1+\delta}{2}.
\end{aligned}
\]

Thus:

- **Case 1** (\(2\mid r\), \(4\nmid n\), so \(q\) odd):
  \[
  |S(n)|=q|S(r)|+\frac{q-1}{2}.
  \]
  For \(54\): \(9\cdot0+4=4\).

- **Case 2** (\(4\mid n\), so \(q\) even):
  \[
  |S(n)|=q|S(r)|+\frac q2.
  \]
  For \(240\): \(8\cdot1+4=12\), matching
  \((24-1+1)/2=12\).

- **Case 3** (\(n\) odd): again
  \[
  |S(n)|=q|S(r)|+\frac{q-1}{2}.
  \]

If \(q\ge2\), then
\[
|S(n)|-|S(r)|=\frac{q-1+\delta}{2}>0.
\]
Indeed, if \(q\) is odd then \(q\ge3\); if \(q\) is even then \(\delta=1\).
Hence every non-squarefree \(n\) satisfies
\(|S(n)|>|S(\operatorname{rad}(n))|\).

### 3. Programme B implication

The equality
\[
|S(n)|=q\,|S(\operatorname{rad}(n))|
\]
is **false** in general. It is the exact identity for
\(\operatorname{survFactor}\) (and hence for the associated density), but
for \(|S|\) there is the additive correction
\((q-1+\delta)/2\). For example,
\(|S(54)|=4\neq9\cdot0\), and
\(|S(240)|=12\neq8\cdot1\). Adding a factor of \(2\) when \(q=2\) forces
\(4\mid n\), so the correction is \(q/2=1\): a genuinely new residue class
appears. The extra prime powers multiply the surviving classes, but do not
preserve the exact cardinality without that boundary term.

Consequently, under the displayed Lean-verified formula, if \(|S(n)|=0\),
then both terms vanish, forcing \(q=1\) and \(\delta=0\). Thus \(n\) is
squarefree and \(\operatorname{rad}(n)=n\). The claimed “NO” is not supported:
for zeros of \(|S|\), the implication is actually **YES**. The examples
\(\operatorname{rad}(54)=6\) and \(\operatorname{rad}(30)=30\) are not
counterexamples, since \(54\) and \(30\) are not zeros.

**Summary**
1. \(\operatorname{survFactor}(mn)=m\operatorname{survFactor}(n)\) when \(\operatorname{supp}(m)\subseteq\operatorname{supp}(n)\).
2. \(|S(n)|=q|S(\operatorname{rad}n)|+(q-1+1_{4\mid n})/2\), not \(q|S(\operatorname{rad}n)|\).
3. Non-squarefree \(n\) always has \(|S(n)|>|S(\operatorname{rad}n)|\); zeros of \(|S|\) therefore propagate to radicals.