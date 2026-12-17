Let \(d_m=\operatorname{ord}_m(2)\), \(i_m=[(\mathbb Z/m\mathbb Z)^\times:\langle2\rangle]=\varphi(m)/d_m\), and let \(\ell_m(k)\) denote the discrete logarithm of \(k\) to base \(2\) mod \(m\), when it exists.

**(1) [PROVED]** Write \(n=2^a m\), \(m\) odd \(>1\).
- \(2^a\mid 2^n-k\): if \(k\ne0\), this is exactly \(a\le v_2(k)\) (in particular \(a=0\) for odd \(k\)); if \(k=0\), it is automatic.
- \(m\mid 2^n-k\): since \(2\) is invertible mod \(m\), this is equivalent to
  \[
  k\in\langle2\rangle\subseteq(\mathbb Z/m\mathbb Z)^\times
  \quad\text{and}\quad
  n\equiv \ell_m(k)\pmod{d_m}.
  \]
  Equivalently, when the congruence holds,
  \[
  \operatorname{ord}_m(k)=\frac{d_m}{\gcd(d_m,n)}
  =\frac{\operatorname{ord}_m(2)}{\gcd(\operatorname{ord}_m(2),n)}.
  \]
  For \(m=\prod p_i^{e_i}\), CRT gives \(d_m=\operatorname{lcm}_i d_{p_i^{e_i}}\), and the congruences \(n\equiv\ell_{p_i^{e_i}}(k)\pmod{d_{p_i^{e_i}}}\) must be compatible. The index \(i_m\) measures the density of the exponent residues available in \(\langle2\rangle\).
- For \(k=0\), \(m>1\) is impossible, since \(m\nmid 2^n\). Hence Group C occurs only for \(k\ne0\).

**(2) [REFUTED]** Bounding the index does **not** force finiteness. Take \(k=-1\) and \(n=3^a\), \(a\ge1\). By LTE,
\[
v_3\!\left(2^{3^a}+1\right)=v_3(2+1)+v_3(3^a)=1+a\ge a,
\]
so \(3^a\mid 2^{3^a}+1\); thus \(3^a\in A(-1)\) for every \(a\). The only odd prime divisor is \(p=3\), and \(\langle2\rangle=(\mathbb Z/3\mathbb Z)^\times\), so
\[
[(\mathbb Z/3\mathbb Z)^\times:\langle2\rangle]=1\le B
\]
for every \(B\ge1\). Therefore \(A(-1)\) is infinite while the bounded-index hypothesis holds for all \(n=3^a\). Hence bounded index is compatible with infinitude.

This counterexample has \(k=-1\notin K_{\rm remaining}\); the argument settles the question as stated, without an additional \(k\in K_{\rm remaining}\) restriction.
