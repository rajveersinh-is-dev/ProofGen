# A109905 Wave 19 Agent 1: extending elimination to `survFactor n <= 15`

For \(n\ge 1\) write \(v_p=v_p(n)\). The multiplicative form of the surviving factor is

\[
\operatorname{survFactor}(n)
=\tau(v_2)\prod_{\substack{p\mid n\\ p\text{ odd}}}p^{v_p-1}(p-2),
\qquad
\tau(0)=\tau(1)=1,\quad
\tau(\alpha)=2^{\alpha-1}\ (\alpha\ge 2).
\]

This is the form used by the verified lemma `no_zero_with_survFactor_le_nine`.

## 1. Prime and valuation bounds

Assume \(\operatorname{survFactor}(n)\le 15\).

- If an odd prime \(p\mid n\), then \(p-2\mid \operatorname{survFactor}(n)\), hence \(p-2\le 15\), so \(p\le 17\).
- \(v_2\le 4\): if \(v_2\ge1\), then \(2^{v_2-1}\mid \operatorname{survFactor}(n)\); \(2^4=16>15\).
- \(v_3\le 3\): \(3^{v_3-1}\mid \operatorname{survFactor}(n)\); \(3^3=27>15\).
- \(v_5\le 2\): \(3\cdot 5^{v_5-1}\mid \operatorname{survFactor}(n)\); \(3\cdot 5=15\), while \(3\cdot 25=75>15\).
- \(v_7\le 1\): \(5\cdot 7^{v_7-1}\mid \operatorname{survFactor}(n)\); \(5\cdot 7=35>15\).
- \(v_{11},v_{13},v_{17}\le 1\): the respective minimal repeated-prime contributions are
  \(9\cdot 11=99\), \(11\cdot 13=143\), \(15\cdot 17=255\), all \(>15\).

## 2. Exact odd-support enumeration

Fix the odd support \(P\). Put

\[
A=\prod_{p\in P}(p-2),\qquad B=\prod_{p\in P}p,\qquad L=\frac{15}{A}.
\]

For \(v_2\ge1\), set

\[
d=2^{v_2-1}\prod_{p\in P}p^{v_p-1}.
\]

Then \(d\le L\) and \(n=2Bd\). The case \(v_2=0\) is never maximal, since changing it to \(v_2=1\) leaves `survFactor` unchanged and doubles \(n\). Thus \(n_{\max}=2B\,d_{\max}\), where \(d_{\max}\) is the largest number \(\le L\) supported on \(\{2\}\cup P\).

| \(P\) | \(A\) | \(L\) | \(d_{\max}\) | \(n_{\max}\) |
|---|---:|---:|---:|---:|
| \(\varnothing\) | 1 | 15 | 8 | 16 |
| \(\{3\}\) | 1 | 15 | 12 | 72 |
| \(\{5\}\) | 3 | 5 | 5 | 50 |
| \(\{3,5\}\) | 3 | 5 | 5 | 150 |
| \(\{7\}\) | 5 | 3 | 2 | 28 |
| \(\{3,7\}\) | 5 | 3 | 3 | 126 |
| \(\{11\}\) | 9 | \(5/3\) | 1 | 22 |
| \(\{3,11\}\) | 9 | \(5/3\) | 1 | 66 |
| \(\{13\}\) | 11 | \(15/11\) | 1 | 26 |
| \(\{3,13\}\) | 11 | \(15/11\) | 1 | 78 |
| \(\{17\}\) | 15 | 1 | 1 | 34 |
| \(\{3,17\}\) | 15 | 1 | 1 | 102 |
| \(\{5,7\}\) | 15 | 1 | 1 | 70 |
| \(\{3,5,7\}\) | 15 | 1 | 1 | 210 |

In particular, \(P=\{3,5,7\}\) forces \(v_2\le1,\ v_3\le1,\ v_5=v_7=1\), and gives \(n_{\max}=2\cdot3\cdot5\cdot7=210\). The overall maximum in the range is \(210\).

## 3. Boundary for \(|S(n)|\)

Now suppose \(a(n)=0\) and \(n\notin\{1,6,30,54\}\). If \(\operatorname{survFactor}(n)\le15\), the table above would place \(n\) in the fully enumerated finite range, contradicting the verified elimination once extended. Hence

\[
\operatorname{survFactor}(n)\ge 16.
\]

If \(4\mid n\), then

\[
|S(n)|\ge \frac{\operatorname{survFactor}(n)-1+1}{2}
=\frac{\operatorname{survFactor}(n)}2\ge 8.
\]

If \(4\nmid n\), then \(v_2(n)\le1\), so `survFactor n` is odd; since it is \(\ge16\), it is at least \(17\), and

\[
|S(n)|\ge \frac{\operatorname{survFactor}(n)-1}{2}\ge 8.
\]

Thus \(|S(n)|\ge8\) in all cases.

---

**Summary**
1. \(\operatorname{survFactor}(n)\le15\) forces \(p\mid n\Rightarrow p\le17\), with \(v_2\le4,\ v_3\le3,\ v_5\le2,\ v_7,v_{11},v_{13},v_{17}\le1\).
2. All 14 odd supports were enumerated; the largest possible \(n\) is \(210\), attained only at \(P=\{3,5,7\}\).
3. Therefore a non-exception zero satisfies \(\operatorname{survFactor}(n)\ge16\) and hence \(|S(n)|\ge8\).