Independent Approach B — group-theoretic route, no lake build. Scanning the workspace layout to locate the 8-section template, then attempting a concrete algebraic construction.
Found a clean squarefree cross-criterion and a $p\equiv1\pmod L$ adjoining lemma. Now testing whether norm-form prime divisors can supply the needed congruence — starting with the seed $29\in A(-27)$ and factoring $2^{29}+27$.
For $k=125$ the adjoining steps work twice: $3\to39\to29991$, but $L$ jumps $12\to384$. Checking the exact quotient and order data before assembling the obstruction.
The cubic norm factor only forces $p\equiv1\pmod3$ — $2239\equiv7\pmod{12}$ in the same factor is a sharp counterexample to any stronger guarantee. Now searching directly for a next prime $p\equiv1\pmod{384}$ with $2^{29991}\equiv125\pmod p$.
## 1. Mandate, independence, and verification status

Work independently of Phase 9's reciprocal-prime route, using finite group theory, multiplicative orders, and norm/cyclotomic forms, toward infinitude of

\[
A(k)=\{n>0:n\mid 2^n-k\}
\]

for some \(k\in K_{\mathrm{remaining}}
=\mathbb Z\setminus(\{0,-1,1\}\cup\{\pm2^i:i\ge1\})\).

**Status:** No `lake build` was run, per instruction. Nothing here is claimed as Lean-verified, and no axiom audit is claimed. The conditional theorem in §2 is proved mathematically on paper; the remaining unproved prime-supply statement is identified exactly in §6.

The concrete candidate developed below is

\[
k=125\in K_{\mathrm{remaining}}.
\]

## 2. Concrete target theorem

For odd squarefree \(n\), let

\[
L(n)=\operatorname{lcm}\{\operatorname{ord}_p(2):p\mid n\},
\]

where \(\operatorname{ord}_p(2)\) is the multiplicative order of \(2\) in \(\mathbb F_p^\times\).

### Prime-Supply Property \(\mathrm{PSP}(k,n)\)

There exists a prime \(p\nmid n\) such that

\[
p\mid 2^n-k
\qquad\text{and}\qquad
L(n)\mid p-1.
\]

### Theorem B — conditional infinitude criterion

Let \(k\) be odd, and let \(n_0>1\) be odd, squarefree, and in \(A(k)\). Suppose primes \(p_j\) can be chosen recursively so that

\[
p_j\nmid n_j,\qquad p_j\mid 2^{n_j}-k,\qquad L(n_j)\mid p_j-1,
\]

and put \(n_{j+1}=n_jp_j\). Then every \(n_j\in A(k)\), the \(n_j\) are strictly increasing, and consequently \(A(k)\) is infinite.

Thus the whole construction is reduced to proving \(\mathrm{PSP}(k,n_j)\) at every stage.

## 3. Group-theoretic reduction: the squarefree cross-criterion

**Lemma 1.** Let \(n\) be odd and squarefree. Then

\[
n\in A(k)
\iff
\forall p\mid n,\quad 2^{n/p}\equiv k\pmod p.
\]

**Proof.** Since the distinct primes dividing \(n\) are pairwise coprime, \(n\mid2^n-k\) iff \(p\mid2^n-k\) for every \(p\mid n\).

Fix \(p\mid n\). Since \(\operatorname{ord}_p(2)\mid p-1\) and

\[
n-\frac np=\frac np(p-1),
\]

we have \(n\equiv n/p\pmod{\operatorname{ord}_p(2)}\). As \(2\) is prime to \(p\),

\[
2^n\equiv2^{n/p}\pmod p.
\]

Hence \(p\mid2^n-k\) iff \(2^{n/p}\equiv k\pmod p\). ∎

This is the finite-group input: exponentiation in \(\mathbb F_p^\times\) depends only on the exponent modulo \(\operatorname{ord}_p(2)\).

## 4. Proof of Theorem B

Assume \(n_j\in A(k)\) is odd squarefree and \(p=p_j\) satisfies the hypotheses. Put \(n_{j+1}=n_jp\). It is odd and squarefree. Apply Lemma 1.

- **Old primes \(q\mid n_j\).** The new cross-exponent is

  \[
  \frac{n_{j+1}}q=\frac{n_j}q\cdot p.
  \]

  Since \(\operatorname{ord}_q(2)\mid L(n_j)\mid p-1\), we have \(p\equiv1\pmod{\operatorname{ord}_q(2)}\). Therefore

  \[
  2^{(n_j/q)p}\equiv2^{n_j/q}\equiv k\pmod q
  \]

  by the induction hypothesis and Lemma 1.

- **The new prime \(p\).** Its cross-exponent is \(n_{j+1}/p=n_j\), and by assumption

  \[
  2^{n_j}\equiv k\pmod p.
  \]

Hence \(n_{j+1}\in A(k)\) by Lemma 1. Since \(p\ge3\), \(n_{j+1}>n_j\). An infinite strictly increasing sequence in \(A(k)\) proves \(A(k)\) infinite. ∎

## 5. Norm-form attempt for \(k=125\): two successful steps

Use \(125=5^3\). If \(3\mid n\), write \(n=3m\) and \(X=2^m\). Then

\[
2^n-125=X^3-5^3=(X-5)(X^2+5X+25),
\]

where

\[
X^2+5X+25=(X-5\omega)(X-5\omega^2),
\qquad \omega=e^{2\pi i/3},
\]

is the Eisenstein norm factor.

**Norm lemma.** If \(p\mid X^2+5X+25\) and \(p\ne3\), then \(p\equiv1\pmod3\).

Indeed \(p\nmid 5X\), so \(t\equiv X\cdot5^{-1}\pmod p\) satisfies \(t^2+t+1\equiv0\). Thus \(t\) has order \(3\) in \(\mathbb F_p^\times\) (for \(p\ne3\)), so \(3\mid p-1\).

Start the adjoining process:

1. \(n_0=3\in A(125)\), since \(2^3-125=-117=-3^2\cdot13\).
   Here \(L(n_0)=\operatorname{ord}_3(2)=2\), and \(13\equiv1\pmod2\). Hence
   \[
   n_1=39\in A(125).
   \]

2. \(L(n_1)=\operatorname{lcm}(\operatorname{ord}_3(2),\operatorname{ord}_{13}(2))
   =\operatorname{lcm}(2,12)=12\), and
   \[
   2^{39}-125=3^2\cdot13\cdot769\cdot2239\cdot2729.
   \]
   The prime \(769\equiv1\pmod{12}\) satisfies PSP, giving
   \[
   n_2=39\cdot769=29991\in A(125).
   \]

Directly: \(\operatorname{ord}_{769}(2)=384\) (since \(2^{384}\equiv1\), \(2^{192}\equiv-1\), \(2^{128}\equiv360\pmod{769}\)), so \(L(n_2)=384\). Lemma 1 gives the three checks:
mod \(3\): \(2^{9997}\equiv2\equiv125\); mod \(13\): \(9997\) is replaced by \(2307\equiv3\pmod{12}\), \(2^3=8\equiv125\); mod \(769\): \(2^{39}\equiv125\). Thus \(29991\in A(125)\) by finite arithmetic.

But the norm lemma is sharp: \(2239\) divides the same Eisenstein factor \(X^2+5X+25\) for \(X=2^{13}\), yet \(2239\equiv7\pmod{12}\). So the cubic norm form forces only \(p\equiv1\pmod3\), not \(p\equiv1\pmod{12}\), let alone modulo \(384\).

## 6. Exact obstruction

### 6.1 Fixed-norm barrier

**Proposition.** Fix \(D\). One cannot run Theorem B indefinitely while keeping \(L(n_j)\mid D\) for all \(j\).

Indeed, if every prime \(q\mid n_j\) has \(\operatorname{ord}_q(2)\mid D\), then \(q\mid2^D-1\). There are only finitely many such primes, so only finitely many squarefree \(n_j\) can be formed.

For \(k=125\), the cubic norm form has fixed modulus \(D=3\). It guarantees \(p\equiv1\pmod3\) only. But already \(769\) has order \(384\), so \(L\) escapes \(D=3\) immediately. At the next stage PSP requires

\[
\exists\,p\nmid29991:\quad
p\mid2^{29991}-125,\qquad p\equiv1\pmod{384}.
\]

No fixed-degree norm argument (here degree \(3\)) can force the growing modulus \(384\).

### 6.2 Primitive cyclotomic barrier

A stronger sufficient route would seek \(p\mid\gcd(\Phi_{sn}(2),2^n-k)\) with \(p\nmid sn\), forcing \(\operatorname{ord}_p(2)=sn\) and hence \(p\equiv1\pmod{sn}\).

**Lemma.** In that situation, \(p\mid\Phi_s(k)\).

Indeed \(\bar k\equiv2^n\) has order \(s\) in \(\mathbb F_p^\times\), so \(\bar k\) is a root of \(\Phi_s\bmod p\), i.e. \(p\mid\Phi_s(k)\).

For fixed \(s\) and \(k=125\), \(\Phi_s(125)\ne0\) has only finitely many prime divisors. The exceptional escapes are \(\Phi_2(-1)=0\) and \(\Phi_1(1)=0\), corresponding to the excluded cases \(k=-1,1\). For \(k=125\), letting \(s\) grow gives no existence theorem: one still needs a common prime divisor of \(\Phi_{sn}(2)\) and \(2^n-125\).

### 6.3 Algebraic type of the missing prime

For \(n=3m\), \(2^n-125=8^m-125\): an inhomogeneous binary sequence \(A\alpha^m-B\beta^m\) with \((A,B)=(1,125)\), not the homogeneous Lucas sequence \(\alpha^m-\beta^m\) to which Bang–Zsigmondy primitive-divisor theorems apply. That is the precise missing input.

A direct search over primes \(p<10^8\) with \(p\equiv1\pmod{384}\) and \(2^{29991}\equiv125\pmod p\) found only the already-used \(p=769\); this does not settle PSP, since \(2^{29991}-125\) may have prime factors \(>10^8\). It shows small-prime supply is not available.

## 7. Lean formalization sketch and status

Schematically, the formalizable parts are:

- `cross_criterion`: odd squarefree \(n\), using `orderOf (2 : (ZMod p)ˣ) ∣ p - 1` and exponent reduction;
- `adjoin_of_one_mod_L`: the induction step of §4;
- `infinite_of_PSP`: Theorem B with PSP as an explicit hypothesis.

PSP itself is **not** proved. No Lean file was created or checked in this approach, no `lake build` was run, and therefore—per the project rules—no theorem here is represented as machine-verified.

## 8. Conclusion and next concrete step

Approach B proves a genuine conditional theorem: squarefree cross-criterion plus \(p\equiv1\pmod{L(n)}\) adjoining reduces infinitude of \(A(k)\) to prime supply. For \(k=125\in K_{\mathrm{remaining}}\) it produces \(3\to39\to29991\in A(125)\), but the next modulus jumps to \(L=384\), requiring a prime divisor \(p\equiv1\pmod{384}\) of \(2^{29991}-125\).

The exact obstruction is that fixed norm/cyclotomic forms supply only a fixed congruence (here mod \(3\)), primitive-divisor arguments collapse to divisors of \(\Phi_s(k)\), and \(2^n-125\) is not a homogeneous Lucas sequence. A new theorem must either control \(\operatorname{ord}_p(2)\) 2-adically for Eisenstein prime divisors, or prove PSP for inhomogeneous sequences \(2^n-k\) with \(p\equiv1\pmod{L(n)}\). Computationally, the next test is to find any prime factor \(>10^8\) of \(2^{29991}-125\) (e.g. by ECM) and test it modulo \(384\); theoretically, PSP at \(n=29991,L=384\) is the first unresolved instance of this route.
