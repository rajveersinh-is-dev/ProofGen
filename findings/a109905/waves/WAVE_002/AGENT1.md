# Project A109905 Wave 2 Agent 1  
## Real Quadratic Fields and the Norm-\((-1)\) Unit

### 1. Norm identity and fundamental-unit checks

Let \(D=n^{2}+4\), \(K=\mathbb Q(\sqrt D)\), and
\[
\varepsilon=\frac{n+\sqrt D}{2}.
\]
Then \(\varepsilon\) has minimal polynomial \(x^{2}-nx-1\), so \(N_{K/\mathbb Q}(\varepsilon)=-1\). For \(k\in\mathbb Z\),
\[
\begin{aligned}
N(\varepsilon-k)
&=N\!\left(\frac{n-2k+\sqrt D}{2}\right)
=\frac{(n-2k)^{2}-D}{4}\\
&=\frac{n^{2}-4nk+4k^{2}-n^{2}-4}{4}
=k^{2}-nk-1\\
&=-\bigl(k(n-k)+1\bigr)=-P_n(k).
\end{aligned}
\]
Also \(N(k-\varepsilon)=N(-(\varepsilon-k))=N(\varepsilon-k)\). Hence the correct identity is
\[
\boxed{P_n(k)=-N(\varepsilon-k)=-N(k-\varepsilon)}.
\]
The requested identity \(P_n(k)=N(\varepsilon-k)=-N(k-\varepsilon)\) is false as written: for \(n=1,k=1\), \(P_1(1)=1\) while \(N(\varepsilon-1)=N((\sqrt5-1)/2)=-1\).

Squarefree kernels:

| \(n\) | \(D=n^2+4\) | \(d=\operatorname{sf}(D)\) |
|---:|---:|---:|
| 1 | 5 | 5 |
| 2 | 8 | 2 |
| 3 | 13 | 13 |
| 6 | 40 | 10 |
| 30 | 904 | 226 |
| 54 | 2920 | 730 |

For \(n=2,6,30,54\), writing \(n=2m\) gives \(d=m^{2}+1\) (respectively \(2,10,226,730\)). Since \(d=a^{2}+1\) with \(a=m\),
\[
(\sqrt d-a)(\sqrt d+a)=1,
\]
so \(\sqrt d=[a;\overline{2a}]\), and the continued-fraction unit theorem gives fundamental unit \(a+\sqrt d=\varepsilon\).

For \(n=1,3\), \(d=5,13\) and \(\mathcal O_K=\mathbb Z[(1+\sqrt d)/2]\). For \(d=5\), \(\varepsilon=(1+\sqrt5)/2\); any unit is \((u+v\sqrt5)/2\) with \(u\equiv v\pmod2\) and \(u^{2}-5v^{2}=\pm4\). For \(v=1\), \(u=1\) or \(3\), giving \(\varepsilon\) or \(\varepsilon^{2}\), so \(\varepsilon\) is fundamental. For \(d=13\), \(v=1\) gives \(u^{2}=9\) or \(17\), so \(\varepsilon=(3+\sqrt{13})/2\); \(v=2\) gives no square, and \(v=3\) gives \(\varepsilon^{2}\). Thus \(\varepsilon\) is fundamental. **Yes for all six listed \(n\).**

### 2. Continued-fraction periods of \(\sqrt{n^{2}+4}\)

Use the standard algorithm: \(a_0=\lfloor\sqrt D\rfloor=n\), \(m_0=0,d_0=1\),
\[
m_{j+1}=d_ja_j-m_j,\quad
d_{j+1}=\frac{D-m_{j+1}^{2}}{d_j},\quad
a_{j+1}=\left\lfloor\frac{a_0+m_{j+1}}{d_{j+1}}\right\rfloor .
\]

**Even \(n=2m\).** The algorithm gives

| \(j\) | 0 | 1 | 2 |
|---|---:|---:|---:|
| \(m_j\) | 0 | \(2m\) | \(2m\) |
| \(d_j\) | 1 | 4 | 1 |
| \(a_j\) | \(2m\) | \(m\) | \(4m\) |

Since \((m_3,d_3)=(m_1,d_1)=(2m,4)\), the period is \([m,4m]\), i.e.
\[
\sqrt{n^{2}+4}=[n;\overline{n/2,\,2n}].
\]

**Odd \(n=2m+1\).** Here

| \(j\) | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| \(m_j\) | 0 | \(2m+1\) | \(2m-1\) | 2 | \(2m-1\) | \(2m+1\) |
| \(d_j\) | 1 | 4 | \(2m+1\) | \(2m+1\) | 4 | 1 |
| \(a_j\) | \(2m+1\) | \(m\) | 1 | 1 | \(m\) | \(4m+2\) |

Since \((m_6,d_6)=(m_1,d_1)=(2m+1,4)\), the period is
\[
[m,1,1,m,4m+2],
\]
i.e.
\[
\sqrt{n^{2}+4}=[n;\overline{(n-1)/2,\,1,\,1,\,(n-1)/2,\,2n}].
\]

### 3. Ideal-theoretic gcd

For a prime ideal \(\mathfrak p\triangleleft\mathcal O_K\),
\[
\mathfrak p\mid(\varepsilon-k_1),\quad \mathfrak p\mid(\varepsilon-k_2)
\]
implies \(\varepsilon-k_1,\varepsilon-k_2\in\mathfrak p\), hence
\[
k_2-k_1=(\varepsilon-k_1)-(\varepsilon-k_2)\in\mathfrak p.
\]
Thus \(\mathfrak p\mid(k_2-k_1)\). In fact
\[
(\varepsilon-k_1,\varepsilon-k_2)=(\varepsilon-k_1,k_2-k_1),
\]
so the common prime divisors are exactly the prime divisors of that gcd ideal.

The brief does not define \(a(n)\), so no definition-specific conclusion is asserted. If \(a(n)\) counts \(k\) for which \(P_n(k)\) is prime, then \(a(n)=0\) says no principal ideal \((\varepsilon-k)\) has prime norm. It does **not** say that prime ideals cannot divide \((\varepsilon-k)\): a composite \(P_n(k)\) may still have prime ideal factors. Rabinowitsch’s criterion is an imaginary-quadratic prime-value criterion; real-quadratic analogues (Mollin–Williams, Yokoi) involve continued fractions and exceptional units and do not turn \(a(n)=0\) into a class-number-one statement. The real-quadratic class-number-one problem is open; no barrier is claimed here.

### 4. Corrected Theorem 4.3

If \(g,q\in\mathbb Q[X]\) and \(g^{2}+4=q^{2}\), then
\[
(q-g)(q+g)=4.
\]
Since \(\mathbb Q[X]\) is an integral domain and \(4\neq0\), both factors are nonzero constants. Hence \(g\) is constant; if \(g\neq0\), \(\deg g=0\) (and \(g=0\) is also possible).

If \(g,q\in\mathbb Z[X]\), the previous part makes \(g\) a constant integer \(c\), and \(q^{2}=c^{2}+4\) is an integer; a rational whose square is an integer is an integer, so \(q\in\mathbb Z\). Thus \((q-g)(q+g)=4\) with integer factors of the same parity. The only same-parity factor pairs of \(4\) are \((2,2)\) and \((-2,-2)\), giving \(g=0\). \(\boxed{g=0}\).

### 5. Ranked lemma table

| Lemma | Class | Diff | Status |
|---|---:|---:|---|
| Norm identity \(P_n(k)=-N(\varepsilon-k)\) | 5 | 1 | Proved; requested sign corrected |
| Theorem 4.3, \(\mathbb Q[X]\) and \(\mathbb Z[X]\) | 5 | 1 | Proved |
| Ideal gcd \((\varepsilon-k_1,\varepsilon-k_2)\) | 4 | 2 | Proved |
| Fundamental unit checks for \(n=1,2,3,6,30,54\) | 4 | 2 | Proved |
| Continued-fraction period formulas | 3 | 3 | Proved |
| \(a(n)=0\) versus class-number criteria | 2 | 5 | Open/problem-dependent; no claim |

**Three-line summary.**  
1. The norm computation is correct only with a sign: \(P_n(k)=-N(\varepsilon-k)=-N(k-\varepsilon)\).  
2. The unit \(\varepsilon\) is fundamental for all six listed \(n\), and the stated continued-fraction periods follow from the explicit algorithm tables.  
3. The ideal gcd statement is proved; \(a(n)=0\) cannot by itself settle real-quadratic class-number questions.