# A109905 Wave 3 Agent 1: Exact Jacobsthal Sum & Complete p-adic Lifting

*(Report only; no repository tools were run. The Lean sketches in §4 are uncompiled fragments and must not be read as verified proofs.)*

**Setup.** $P_n(k)=k(n-k)+1=-(k^2-nk-1)$, $a(n)=\sup\{P_n(k):1\le k\le\lfloor n/2\rfloor,\ P_n(k)\ \text{prime}\}$, known zeros $\{1,6,30,54\}$. $\chi_p(x)=(x/p)$ is the Legendre symbol extended by $\chi_p(0)=0$. $c_{p^e}(n)=\#\{k \bmod p^e:\ p^e\mid P_n(k)\}$.

## 1. The exact Jacobsthal sum

**Claim.** For every odd prime $p$: $\sum_{n\in\mathbb F_p}\chi_p(n^2+4)=-1$.

**Proof (conic).** Let $S=\{(n,y)\in\mathbb F_p^2: y^2=n^2+4\}$. Since $2$ is invertible mod $p$, $(n,y)\mapsto(a,b)=(y-n,\,y+n)$ is a bijection $S\to T=\{(a,b):ab=4\}$, with inverse $(a,b)\mapsto\big((b-a)/2,(b+a)/2\big)$, because $(y-n)(y+n)=y^2-n^2$. As $4\ne0$, $T$ has one point $(a,4/a)$ per $a\in\mathbb F_p^\times$, so $|T|=p-1$. Counting $S$ fibre by fibre over $n$, using $\#\{y:y^2=a\}=1+\chi_p(a)$ (valid also for $a=0$), gives $|S|=\sum_n(1+\chi_p(n^2+4))=p+\sum_n\chi_p(n^2+4)$. Hence the sum equals $-1$. $\blacksquare$

**Exact counts.** $n^2+4=0$ is solvable iff $-4$ is a square iff $p\equiv1\pmod4$, and then there are exactly two roots $n=\pm2i$ ($i^2=-1$). With $z=\#(\chi=0)$, $a_+=\#(\chi=1)$, $a_-=\#(\chi=-1)$: $z+a_++a_-=p$ and $a_+-a_-=-1$.

| $p$ | $z$ | $a_+$ | $a_-$ |
|---|---|---|---|
| $p\equiv1\ (4)$ | $2$ | $(p-3)/2$ | $(p-1)/2$ |
| $p\equiv3\ (4)$ | $0$ | $(p-1)/2$ | $(p+1)/2$ |

**Expectation.** With $n$ uniform on $\mathbb F_p$ and $S_p(n)=1-\chi_p(n^2+4)/(p-1)$:
$$\mathbb E[S_p]=1-\tfrac{1}{p-1}\cdot\tfrac{-1}{p}=1+\tfrac{1}{p(p-1)}.$$
Since $\sum p^{-2}$ converges, the product converges, and
$$1+\tfrac1{p(p-1)}=\tfrac{p^2-p+1}{p(p-1)}=(1-p^{-2})^{-1}(1-p^{-3})^{-1}(1-p^{-6}),$$
using $p^6-1=(p^2-1)(p^2+p+1)(p^2-p+1)$ and $p^3-1=(p-1)(p^2+p+1)$. Taking the product over all primes ($p=2$ gives $3/2$, consistent) yields
$$\prod_p\mathbb E[S_p]=\zeta(2)\zeta(3)/\zeta(6).$$

## 2. Complete count $c_{p^e}(n)$

Let $p$ be odd, $e\ge1$, $D=n^2+4$, $s=v_p(D)\in\{0,1,\dots,\infty\}$. The congruence $P_n(k)\equiv0$ is the monic quadratic $f(k)=k^2-nk-1=0$ with $f'=2k-n$ and discriminant $D$.

- **$s=0$ (non-singular).** Two distinct roots mod $p$ if $\chi_p(D)=1$, each lifting uniquely (Hensel), so $c=2$; if $\chi_p(D)=-1$, $c=0$.
- **$1\le s<e$.** Substituting $k=n/2+t$ gives $t^2=D/4$, with $v_p(D/4)=s$. If $s$ is odd there is no solution ($t^2$ has even valuation). If $s$ is even, $t=p^{s/2}u$ with $u^2\equiv D/(4p^s)\pmod{p^{e-s}}$: two solutions mod $p^{e-s}$ when $D/(4p^s)$ is a square mod $p$ (Hensel), each with $p^{s/2}$ lifts to mod $p^{e-s/2}$, so $c=2p^{s/2}$.
- **$s\ge e$.** Then $t^2\equiv0\pmod{p^e}$, i.e. $t\equiv0\pmod{p^{\lceil e/2\rceil}}$, so $c=p^{\lfloor e/2\rfloor}$.

**Boxed formula.** $c_{p^e}(n)=2$ if $s=0,\chi_p(D)=1$; $0$ if $s=0,\chi_p(D)=-1$; $p^{\lfloor e/2\rfloor}$ if $s\ge e$; $0$ if $s<e$, $s$ odd; $2p^{s/2}$ if $s<e$, $s$ even.

**Check.** $\sum_{n\bmod p^e}c_{p^e}(n)=p^e-p^{e-1}$: for $p\nmid k$ exactly one $n\equiv k-k^{-1}$ works, and none for $p\mid k$. For $e=1$ the formula gives $2a_++z=p-1$ in both parity cases, matching §1. The case $s=1<e$ is an unliftable double root ($c=1$ only at $e=1$).

## 3. Odd vs even $n$

For $n=2t+1$, one of $k,n-k$ is even, so $P_n(k)$ is always odd; hence $c_2=0$, the 2-adic density is 1, and $S_2=2$ in the paper's normalization. For even $n$ and odd $k$ both factors are odd, so $P_n(k)$ is even, and $P_n(k)>2$ once $n\ge6$: those $k$ are automatic composite witnesses. That is the whole dichotomy: odd $n$ carries no 2-adic obstruction; even $n$ loses half its $k$ to parity.

**Identity.** $P_{2t+1}(k)=t(t+1)+1-(t-k)(t+1-k)=N-m(m+1)$, with $N=(n^2+3)/4$ and $m=t-k\ge0$. Thus the values on $1\le k\le t$ are exactly $N-m(m+1)$, $m=0,\dots,t-1$, and $a(n)$ is the largest prime among them.

**Congruences.** (i) mod 3: $P\equiv1-k^2$ if $3\mid n$, and $P\not\equiv0\pmod3$ for all $k$ if $3\nmid n$; so when $3\mid n$ a prime value forces $3\mid k$. (ii) mod 4: $P$ is odd, $P\equiv1$ iff $4\mid k(n-k)$, else $3$. (iii) mod 8: $P\equiv1$ iff $8\mid k(n-k)$ (equivalently $8\mid k$ or $8\mid n-k$, since exactly one of $k,n-k$ is even); otherwise $P\equiv3,5$ or $7$.

**Odd zeros?** No algebraic identity forces $P_{2t+1}(k)$ composite for all $k$. When $3\mid n$ the top value $N$ is divisible by 3 (indeed $N\equiv3\pmod9$, so $N=3\cdot$odd) and exceeds 3 for $n>3$, so the maximum is never prime, but smaller $m$ can be. Empirically $a(n)>0$ for every odd $n>1$ tested ($a(3)=3,a(5)=7,a(7)=13,a(9)=19,a(11)=31$), consistent with the known zeros being even except the trivial $n=1$. This is evidence, not proof.

## 4. Lean 4 sketches

```lean
-- uncompiled sketch; lemma names must be checked against the vendored Mathlib
theorem sum_legendreSym_n_sq_add_four (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∑ n : ZMod p, legendreSym p ((n : ℤ) ^ 2 + 4) = -1 := by
  -- (1) bijection (n, y) ↦ (y - n, y + n) : {y ^ 2 = n ^ 2 + 4} ≃ {a * b = 4}  (inverse uses 2⁻¹)
  -- (2) card = ∑ n, (1 + legendreSym p ((n : ℤ) ^ 2 + 4))   -- #roots of y ^ 2 = a
  -- (3) cast to ℤ: p + Σχ = p - 1, then linarith

theorem card_survivor_classes (p e : ℕ) [Fact p.Prime] (hp : p ≠ 2) (he : 1 ≤ e)
    (n : ℤ) (hD : ¬ (p : ℤ) ∣ n ^ 2 + 4) :
    Nat.card {k : ZMod (p ^ e) // k * ((n : ZMod (p ^ e)) - k) + 1 = 0}
      = if legendreSym p (n ^ 2 + 4) = 1 then 2 else 0 := by
  -- f = X ^ 2 - n * X - 1; D = n ^ 2 + 4 is a unit mod p
  -- Hensel: roots mod p ^ e ≃ roots mod p via the Newton step k ↦ k - f k / f' k
  -- roots mod p: 2 if χ D = 1, 0 if χ D = -1 (distinct since D ≠ 0)
```

## 3-line summary

- **Sum:** $\sum_{n\in\mathbb F_p}\chi_p(n^2+4)=-1$ exactly; counts $(2,\frac{p-3}2,\frac{p-1}2)$ for $p\equiv1(4)$ and $(0,\frac{p-1}2,\frac{p+1}2)$ for $p\equiv3(4)$; hence $\prod_p\mathbb E[S_p]=\zeta(2)\zeta(3)/\zeta(6)$.
- **Lifting:** $c_{p^e}(n)\in\{2,\ 0,\ p^{\lfloor e/2\rfloor},\ 2p^{s/2}\}$ determined by $s=v_p(n^2+4)$ and $\chi_p(D)$, with $\sum_n c=p^e-p^{e-1}$.
- **Parity:** for odd $n$ all $P_n(k)$ are odd ($S_2=2$) and $P=(n^2+3)/4-m(m+1)$; no identity yet excludes odd zeros $>1$ (evidence only); Lean sketches are uncompiled.