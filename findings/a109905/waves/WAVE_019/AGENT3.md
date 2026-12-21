**A109905 Wave 19 Agent 3: literature and structural audit**

Set \(P_N(k)=k(N-k)+1\). For \(N=2m\) and \(j=m-k\),
\[
P_N(k)=(m^2+1)-j^2.
\]
For general \(N\), with \(x=N-2k\),
\[
4P_N(k)=(N^2+4)-x^2.
\]
Also
\[
P_N(k)=uv+1,\qquad u=k,\quad v=N-k,\quad u+v=N.
\]
The last identity is decisive: for fixed \(N\) there is one free variable; when \(N\) varies, \((u,v)\) lies on a line and the polynomial is affine-linear in \(N\).

1. **Friedlander–Iwaniec (1998): \(x^2+y^4\).** Exact hypotheses: two free variables, positive definite form, weighted degree \(4\), multiplicative norm structure, sieve in a thin set. For fixed \(N\), \((m^2+1)-j^2\) is indefinite in the single variable \(j\); after homogenizing, \(N^2-x^2+4\) is an indefinite binary form plus a constant. There is no positive definiteness, no second free variable, and no uniformity in \(N\). **DOES_NOT_APPLY.**

2. **Heath-Brown (2001): \(x^3+2y^3\).** Exact hypotheses: two variables, homogeneous degree \(3\), cubic norm-form geometry, circle-method input. \(P_N\) is degree \(2\) in \(k\), has a constant term, and has no cubic norm structure. **DOES_NOT_APPLY.**

3. **Maynard (2020): incomplete norm forms.** Exact hypotheses: a homogeneous norm form of degree \(d\) with enough variables (in the intended range, at least three), and a conclusion of infinitude for that form. Binary quadratic forms are classical (Gauss/Dirichlet/Iwaniec), but they are genuine binary forms, not the affine slice \(uv+1\) with \(u+v=N\). Homogenizing gives \(uv+w^2\) restricted to \(w=1\); fixing \(w=1\) destroys the extra variable. **DOES_NOT_APPLY.**

4. **Merikoski-type sparse quadratic theorems.** Same obstruction: they treat a fixed positive-definite quadratic polynomial in at least two free variables and conclude infinitely many primes. They do not give a pointwise-in-\(N\) result. **DOES_NOT_APPLY.**

The apparent “two-variable quadratic in \((k,N)\)” is a mirage. In Outcome A, \(N\) is fixed and only \(k\) moves, so the quantifier is \(\forall N\,\exists k\). Treating \(N\) as a variable weakens this to infinitely many pairs \((N,k)\), which is far short of positivity for every large \(N\). For Outcome B one needs many distinct \(N\), not many pairs.

The genuinely relevant known statement is the pair count for \(uv+1\) with \(u+v\le X\), which is \(\sim CX\). This does **not** fix \(N\): each pair gives \(N=u+v\), many pairs collide, and a prime count among pairs gives no lower bound for the number of distinct \(N\) represented. It is at best a **CITATION_GAP** for Outcome B and cannot prove Outcome A.

**Structural diagnosis.** Every landmark theorem concerns one fixed polynomial \(f(x_1,\dots,x_s)\) with \(s\ge2\) free variables and concludes “infinitely many primes,” possibly with a box density. A109905 needs, for each large \(N\), some \(k\in[1,N/2]\) with \(-k^2+Nk+1\) prime; equivalently a divisor pair \((u,v)\) of \(p-1\) with \(u+v=N\). That is a uniform-in-parameter one-variable prime theorem, or a covering theorem for divisors of \(p-1\). No known method gives uniformity in \(N\) without averaging over \(N\). Outcome A is **OPEN**. Outcome B above \(25\%\) is **OPEN**; even \(50\%\) or \(100\%\) would require the same missing uniformity plus a distinct-\(N\) covering argument.

**Three-line summary**
1. A109905: Friedlander–Iwaniec, Heath-Brown, Maynard, and Merikoski are all **DOES_NOT_APPLY**.
2. The \(uv+1\) pair count is a **CITATION_GAP**, not an \(N\)-density theorem; Outcome A is **OPEN**.
3. Outcome B above \(25\%\) is **OPEN**; the missing theorem is uniform-in-\(N\) prime representation by \(-k^2+Nk+1\).