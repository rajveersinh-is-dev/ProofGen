# A109905 Wave 18 Agent 1

## Exact CRT proof of `survFactor n = N_n`

Define
\[
N_n=\#\{k\in \mathbb Z/n\mathbb Z:\ \forall p\mid n,\ p\nmid k(n-k)+1\}.
\]

## 1. Prime-power count

Fix \(p\mid n\) and \(e=v_p(n)\ge 1\). For \(k\in \mathbb Z/p^e\mathbb Z\), since \(n\equiv 0\pmod p\),
\[
k(n-k)+1\equiv 1-k^2 \pmod p.
\]
Hence
\[
p\nmid k(n-k)+1 \iff k^2\not\equiv 1 \pmod p.
\]

If \(p=2\), then \(k^2\equiv 1\pmod 2\iff k\equiv 1\pmod 2\). Thus the surviving residues are exactly the **even** residues modulo \(2^e\), of which there are
\[
2^{e-1}.
\]

If \(p\) is odd, then \(\mathbb F_p\) is a field and
\[
k^2\equiv 1\pmod p \iff (k-1)(k+1)\equiv 0\pmod p \iff k\equiv \pm 1\pmod p.
\]
Since \(p\ge 3\), the two classes \(+1\) and \(-1\) are distinct. Each class modulo \(p\) has exactly \(p^{e-1}\) lifts modulo \(p^e\). Therefore the surviving count is
\[
p^{e-1}(p-2).
\]

## 2. CRT bijection

The Chinese remainder theorem gives a ring isomorphism
\[
\mathbb Z/n\mathbb Z \;\simeq\; \prod_{p\mid n}\mathbb Z/p^{v_p(n)}\mathbb Z,
\qquad k\mapsto (k_p)_{p\mid n}.
\]
For each \(p\mid n\), \(k_p\equiv k\pmod p\). Therefore
\[
p\nmid k(n-k)+1
\iff 1-k_p^2\not\equiv 0\pmod p.
\]
Thus the predicate \(\forall p\mid n,\ p\nmid k(n-k)+1\) is exactly the conjunction of independent coordinate conditions. Counting the product set gives
\[
N_n
=
\left(\text{if }2\mid n\text{ then }2^{v_2(n)-1}\text{ else }1\right)
\prod_{\substack{p\mid n\\ p\text{ odd}}}p^{v_p(n)-1}(p-2)
=
\operatorname{survFactor} n.
\]
The case \(n=1\) is the empty product: \(N_1=1=\operatorname{survFactor}1\).

## 3. Parity and the final corollary

In the product formula, every odd prime factor \(p^{e-1}(p-2)\) is odd. Hence
\[
N_n\equiv \operatorname{survFactor} n \text{ is even}
\iff v_2(n)\ge 2
\iff 4\mid n.
\]
Equivalently, \(N_n\) is odd exactly when \(4\nmid n\).

Now suppose \(n>0\), \(a(n)=0\), and \(n\notin\{1,6,30,54\}\). By `no_zero_with_survFactor_le_nine`,
\[
10\le \operatorname{survFactor} n=N_n.
\]
Using `surv_half_card_eq`,
\[
|S(n)|=\frac{N_n-1+\mathbf 1_{4\mid n}}2.
\]
If \(4\mid n\), then \(N_n\) is even, so \(N_n\ge 10\) and
\[
|S(n)|=\frac{N_n}{2}\ge 5.
\]
If \(4\nmid n\), then \(N_n\) is odd, so \(N_n\ge 11\), and
\[
|S(n)|=\frac{N_n-1}{2}\ge 5.
\]
The boundary case \(N_n=10\) is possible only when \(4\mid n\), where it gives \(|S(n)|=5\); it cannot occur when \(4\nmid n\). Therefore
\[
a(n)=0\ \land\ n\notin\{1,6,30,54\}
\implies 5\le |S(n)|.
\]

---
- Prime powers contribute \(2^{e-1}\) for \(p=2\) and \(p^{e-1}(p-2)\) for odd \(p\).
- CRT makes the local conditions independent, so \(N_n=\operatorname{survFactor} n\).
- Parity \(N_n\) even \(\iff 4\mid n\), giving \(5\le |S(n)|\) in both parity cases.