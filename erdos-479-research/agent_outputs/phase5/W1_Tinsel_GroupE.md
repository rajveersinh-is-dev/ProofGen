# Phase 5 Group E: coupled, shift, Bang, tower and rational-exponential templates

**Convention.** $[{\rm PROVED}]$ means a complete mathematical proof is given below, using the already verified baseline lemmas recorded in `SHARED_CONTEXT.md` §2. Lean re-verification of the new reductions in this no-tools turn is $[{\rm OPEN}]$. No new infinite family is claimed; the main assertion on $K_{\rm remaining}$ remains $[{\rm OPEN}]$.

Write $k\ne 0$ as $k=2^{s}u$, where $s=v_2(|k|)$ and $u$ is odd. For $k\notin\{0,-1,1\}$, one has $k\notin\{\pm2^i:i\ge1\}$ iff $|u|>1$; hence $K_{\rm remaining}$ is, apart from $0,-1,1$, exactly the case $|u|>1$. $[{\rm PROVED}]$

## 1. Shift on $n$, and the Ngai–Lam–Wong mechanism

Fix $k\ne0$ and consider the shift
\[
S_k(n)=2^n-k .
\]

**Theorem 1 (exact one-step shift criterion) $[{\rm PROVED}]$.**
Let $n>s$, $N=S_k(n)>0$, $d=n-s$, and $M=2^{d}-u$. Then $N=2^sM$, $M$ is odd, $v_2(N)=s$, and
\[
N\in A(k)\quad\Longleftrightarrow\quad \operatorname{ord}_M(2)\mid N-n .
\]
Indeed $M\mid 2^n-k$, so $k\equiv2^n\pmod M$; since $\gcd(2,M)=1$, $2^N\equiv k\pmod M$ iff $2^N\equiv2^n\pmod M$ iff $\operatorname{ord}_M(2)\mid N-n$. The $2^s$-part is automatic because $N\ge s$ and $2^s\mid k$. The two parts combine by coprimality.

**Theorem 2 (NGW order bound is special to $|u|=1$) $[{\rm PROVED}]$.**
With $M,d$ as above, $\gcd(u,M)=1$ and $u\equiv2^d\pmod M$.

1. If $u=1$, then $\operatorname{ord}_M(2)\mid d$; if $u=-1$, then $\operatorname{ord}_M(2)\mid2d$. Thus for $k=\pm2^s$ the shift condition in Theorem 1 follows from the auxiliary divisibility $d\mid N-n$, resp. $2d\mid N-n$. $[{\rm PROVED}]$
2. If $|u|>1$ and $\operatorname{ord}_M(2)\mid D$ for some $D\ge1$, put $D'=D/\gcd(D,d)$ and $I=\operatorname{ord}_M(2)/\gcd(\operatorname{ord}_M(2),d)=\operatorname{ord}_M(u)$. Then $I\mid D'$, hence
   \[
   M\mid u^{D'}-1,\qquad |M|\le |u|^{D'}+1 .
   \]
   This uses $I\mid D/\gcd(D,d)$, checked prime-by-prime from $\operatorname{ord}_M(2)\mid D$. $[{\rm PROVED}]$
3. In particular, if $D=Ld$ with fixed $L$, then $D'=L$ and $M\mid u^L-1$. Since $M=2^d-u\to\infty$ as $d\to\infty$, this is impossible for large $d$ when $|u|>1$. $[{\rm PROVED}]$
4. The algebraic identity $\operatorname{ord}_M(2)\mid2d$ is false in general for $|u|>1$: for $u=3,d=5$, $M=29$ and $\operatorname{ord}_{29}(2)=28\nmid10$. $[{\rm PROVED}]$

**Corollary 2.1 $[{\rm REFUTED}]$.** The NGW-type coupled certification “$\operatorname{ord}_{M_t}(2)\mid L(n_t-s)$ plus $L(n_t-s)\mid S_k(n_t)-n_t$”, with fixed $L$, cannot produce an unbounded shift sequence for any $k\in K_{\rm remaining}$. More generally, for each fixed $L$ there are only finitely many $t$ with $\operatorname{ord}_{M_t}(2)\mid L d_t$. $[{\rm PROVED}]$

**Theorem 2′ (sharp coupled threshold) $[{\rm PROVED}]$.**
In a coupled-shift pair $(n_t,m_t)$ whose certification is $\operatorname{ord}_{M_t}(2)\mid D_t$ and $D_t\mid S_k(n_t)-n_t$, with $n_t\to\infty$, necessarily
\[
\frac{D_t}{\gcd(D_t,d_t)}\ \ge\ d_t\frac{\ln2}{\ln|u|}-O(1),
\qquad d_t=n_t-s .
\]
Hence $D_t=Ld_t$ $[{\rm REFUTED}]$, and $D_t=O(\log n_t)$ or $D_t=O(n_t^\alpha)$ with $\alpha<1$ $[{\rm REFUTED}]$ for the whole-modulus shift template. By contrast $D_t=d_t+b$ with fixed $b\ne0$ is not refuted by size alone when $\gcd(d_t,b)$ is small; its existence infinitely often is $[{\rm OPEN}]$.

The same proof gives the per-prime version: if $p\mid M_t$ and $\operatorname{ord}_p(2)\mid D_t$, then $p\mid u^{D_t'}-1$ with $D_t'=D_t/\gcd(D_t,d_t)$; for $D_t=Ld_t$ all such primes divide the fixed integer $u^L-1$. $[{\rm PROVED}]$

### Coupled exponent pairs

**Theorem 3 $[{\rm PROVED}]$.** If $n\in A(k)$, $m\ge1$, and $n\mid2^m-k$, then for every odd $p\mid n$,
\[
\operatorname{ord}_p(2)\mid m-n,
\]
so $\operatorname{ord}_{\operatorname{rad}(\mathrm{oddPart}\,n)}(2)\mid m-n$. Proof: modulo $p$, $2^m\equiv2^n\equiv k$.

Consequences:

- If $m-n=\Delta\ne0$ is fixed on an infinite set, every odd prime divisor has order dividing $\Delta$, hence divides $2^{|\Delta|}-1$; the prime support is finite and the set is finite by `finite_mem_A_of_primeFactors_subset`. $[{\rm PROVED}]$
- If $m=an+b$ with fixed $a\ge2$ and $n$ is squarefree, then $\operatorname{ord}_{\mathrm{oddPart}\,n}(2)\mid (a-1)n+b$, so the baseline linear-order theorem gives finiteness under its stated hypotheses. $[{\rm PROVED}]$
- If $m=P(n)$ has degree $\ge2$, the difference argument alone gives no baseline finiteness theorem. $[{\rm OPEN}]$

## 2. Alekseyev-type power shifts on $k$

The baseline transfer lemmas send $t\in A(c)$ to a solution for $c^m$ (and similarly for odd prime powers). Formalize a power-shift sequence by
\[
c_{t+1}=c_t^{\,m_t},\qquad m_t\ge1\ \text{integers},
\]
each step being transfer-realizable.

**Theorem 4 (no nontrivial power-shift cycle) $[{\rm PROVED}]$.**
If $|c_0|>1$ and $c_T=c_0$ for some $T\ge1$, then $|c_0|^{\prod m_t}=|c_0|$, hence $\prod m_t=1$ and every $m_t=1$. Therefore no nontrivial Alekseyev power-shift can fix a $k\in K_{\rm remaining}$, return to it after a finite cycle, or cycle inside $K_{\rm remaining}$ with some $m_t\ge2$. The only possible cycles for pure powers are the trivial ones at $c\in\{0,1\}$ and the sign ambiguity at $c=-1$, none in $K_{\rm remaining}$. $[{\rm PROVED}]$

For the shift on $n$, a fixed point of $S_k$ solves $k=2^n-n$; the function $n\mapsto2^n-n$ is strictly increasing for $n\ge1$, so there is at most one positive fixed point for given $k$. $[{\rm PROVED}]$ Outside a finite initial segment $S_k(n)>n$, so large cycles of $S_k$ are impossible; in any case a cycle gives only finitely many $n$’s. $[{\rm PROVED}]$ Whether an infinite $S_k$-chain exists for some $k\in K_{\rm remaining}$ without a small order-bound certificate is $[{\rm OPEN}]$; Theorem 2 rules out the small-auxiliary NGW certificate, not every conceivable chain.

## 3. Bang/Zsigmondy constructions

Consider a one-prime adjoin step $n\in A(k)$, $p\nmid n$ odd prime, $np\in A(k)$. Baseline `adjoin_coprime_iff` and `pow_modEq_self_mem_A_iff_orderOf` give
\[
\operatorname{ord}_{\mathrm{oddPart}\,n}(k)\mid p-1,
\qquad p\mid2^{np}-k .
\]
$[{\rm PROVED}\text{ baseline}]$
Call $p$ Bang for $2^e-1$ if $e=\operatorname{ord}_p(2)$.

**Theorem 5 (Bang index bound) $[{\rm PROVED}]$.**
In such a step with $|k|>1$, $p\nmid k$ (otherwise $p\mid2^{np}$), $\gcd(e,p)=1$, and
\[
I:=\operatorname{ord}_p(k)=\frac{e}{\gcd(e,np)}=\frac{e}{\gcd(e,n)},\qquad p\mid k^{I}-1,\qquad e\mid p-1 .
\]

**Corollary 5.1 $[{\rm REFUTED}]$.** If $e\mid Ln$ for a fixed $L$ at every step, then $I\mid L$, so $p\mid k^L-1$. Only finitely many primes can ever be adjoined; with finite prime support the resulting values in $A(k)$ are finite by `finite_mem_A_of_primeFactors_subset`. The classical aligned case $e\mid n$ gives $p\mid k-1$. Hence fixed-multiple Bang templates, including primitive divisors of $2^n-1$ adjoined at the same $n$, cannot give an infinite family on $K_{\rm remaining}$. The same divisibility argument extends to two-prime steps with exponent $np_2$, since the index only divides the one-prime index. $[{\rm PROVED}]$

**Theorem 6 (Mersenne–Bang residue bound) $[{\rm PROVED}]$.**
Let $r\equiv n\pmod e$, $0\le r<e$. Since $p\equiv1\pmod e$, $np\equiv n\equiv r\pmod e$, so the adjoin condition is equivalent to
\[
p\mid2^{r}-k .
\]
For $k\in K_{\rm remaining}$, $2^r-k\ne0$ ($k$ is not a positive power of $2$, and the negative case is clear), hence $p\le2^r+|k|$. With $p\ge e+1$ this forces $2^r\ge e+1-|k|$. If $e>n$, then $r=n$ and the condition is exactly $p\mid2^n-k$ with $\operatorname{ord}_p(2)=e>n$. $[{\rm PROVED}]$

Bang existence alone does not imply adjoinability: for $k=3,e=5,p=31$ (primitive for $2^5-1$) and $r=1$, one has $2^{np}-3\equiv2^1-3\not\equiv0\pmod{31}$. $[{\rm PROVED}]$ So the implication “primitive divisor of $2^e-1$ $\Rightarrow$ adjoinable” is $[{\rm REFUTED}]$.

There is also no general Bang theorem for $2^e-u$ when $|u|>1$: for $u=3,e=5$, $2^5-3=29$ has $\operatorname{ord}_{29}(2)=28\ne5$, so no prime divisor has order exactly $5$. $[{\rm PROVED}]$ The statement that such an $e$-primitive divisor always exists is $[{\rm REFUTED}]$.

**Whole-factor Mersenne version $[{\rm REFUTED}]$.** If a template multiplies by the whole integer $2^e\pm1$ rather than by one prime divisor $p$, the baseline `mersenne_fermat_multiple_not_mem_A` forbids this in $A(k)$ once $|k|+1<2^{e-1}$. $[{\rm PROVED}\text{ baseline}]$ Adjoining a single prime $p\mid2^e-1$ is not excluded by that lemma. $[{\rm PROVED}]$

**Necessary escape for Bang chains $[{\rm PROVED}]$.** If distinct Bang primes $p_t\to\infty$ are adjoined, then $I_t=e_t/\gcd(e_t,n_t)=\operatorname{ord}_{p_t}(k)\to\infty$ along a subsequence; otherwise $p_t\mid k^{I_t}-1$ stays in a finite set. Also $e_t\to\infty$. A Bang step with $e_t$ prime $>n_t$, $e_t\nmid n_t$, and $p_t\mid2^{n_t}-k$, $\operatorname{ord}_{\mathrm{oddPart}\,n_t}(k)\mid p_t-1$, is not refuted by these bounds; its infinitude for some fixed $k\in K_{\rm remaining}$ is $[{\rm OPEN}]$.

## 4. Rational-exponential, polynomial and tower templates

**Theorem 7 $[{\rm PROVED}]$.** The pure geometric template $n_t=Mb^t$ ($M\ge1$, $b\ge2$ integers) takes only finitely many values in $A(k)$ for $k\notin\{-1,0,1\}$, by `finite_mem_A_of_geometric_progression`; hence it is $[{\rm REFUTED}]$ on $K_{\rm remaining}$. If the ratio $\rho=a/b$ is rational in lowest terms with $b>1$, then $M\rho^t$ is not an integer for all large $t$, by $q$-adic valuation at any $q\mid b$; that exact rational-geometric template is $[{\rm REFUTED}]$ as an infinite integer sequence. $[{\rm PROVED}]$

Affine geometric sequences $Cb^t+B$ and general linear recurrences are not covered by the pure-geometric lemma as recorded. $[{\rm OPEN}]$ They become $[{\rm REFUTED}]$ only under extra baseline hypotheses such as $\operatorname{ord}_{\mathrm{oddPart}\,n_t}(2)\mid An_t+B_0$ with fixed $A,B_0$ (`finite_mem_A_of_linear_order_dvd_iff`), fixed outside-support alignment (`finite_mem_A_of_order_aligned_outside_support`), or the bounded-index/`mul_pow` finiteness classes. $[{\rm PROVED}\text{ conditional on those hypotheses}]$

For tower steps $N_t=2^{rn_t+a}-k$ with fixed integers $r\ge1$, $a\ge s$, Theorem 2 applied with $d_t^*=rn_t+a-s$ gives the necessary threshold
\[
\frac{D_t}{\gcd(D_t,d_t^*)}\ge d_t^*\frac{\ln2}{\ln|u|}-O(1)
\]
for any whole-modulus order certificate $\operatorname{ord}_{\mathrm{oddPart}\,N_t}(2)\mid D_t$. Thus $D_t=O(\log n_t)$, $D_t=O(n_t^\alpha)$ with $\alpha<1$, or $\limsup D_t/n_t<r\ln2/\ln|u|$ are $[{\rm REFUTED}]$ for certified tower templates. $[{\rm PROVED}]$ An uncertified tower chain on $K_{\rm remaining}$ is $[{\rm OPEN}]$.

Polynomial value sequences $P(t)$ in general are $[{\rm OPEN}]$: the baseline does not refute all of them. The refuted subcases are exactly those falling into finite support, $\omega_o\le1$, geometric, linear-order, aligned, or bounded-index classes above. $[{\rm PROVED}]$

## 5. What any successful construction must escape

**Theorem 8 (necessary escape profile) $[{\rm PROVED}]$.** Let $T\subseteq A(k)$ be infinite, $k\in K_{\rm remaining}$. Then:

1. $\bigcup_{n\in T}\operatorname{primeFactors}(n)$ is infinite; otherwise $T$ is finite by `finite_mem_A_of_primeFactors_subset`. $[{\rm PROVED}]$
2. $T$ cannot have an infinite subset with $\omega_o(n)\le1$, by `A_le_one_infinite_iff`. Whether an infinite subset with $\omega_o(n)=2$ exists for a given $k\in K_{\rm remaining}$ is $[{\rm OPEN}]$; unbounded $\omega_o$ is necessary only for one-prime chains that adjoin a new prime at every step. $[{\rm PROVED}]$
3. $\operatorname{ord}_{\mathrm{oddPart}\,n}(k)$ is unbounded along $T$, by `unbounded_orderOf_k_mod_oddPart_of_infinite`. $[{\rm PROVED}]$
4. $T$ is not eventually contained in any fixed aligned or bounded-index outside-support class, nor in a fixed $\operatorname{ord}\mid An+B$ class, nor in a fixed-support class. $[{\rm PROVED}]$
5. For a Bang one-prime chain, $I_t=\operatorname{ord}_{p_t}(k)\to\infty$ on a subsequence and $r_t=n_t\bmod e_t$ satisfies $2^{r_t}\ge e_t+1-|k|$ for large $e_t$. $[{\rm PROVED}]$
6. For a whole-modulus shift chain, Theorem 2′ forces the displayed lower bound on $D_t/\gcd(D_t,d_t)$ for every valid order multiple $D_t$. $[{\rm PROVED}]$

The reported computation that $21$ values of $k$ in $[-40,40]\cap K_{\rm remaining}$ have no divisibility chain up to $200{,}000$, while other listed $k$ have only short chains up to $1{,}000{,}000$, is consistent with early termination of naive one-prime chains. $[{\rm PROVED}\text{ as reported data}]$ The interpretation that single-prime chains generally terminate while non-chain multi-prime sets are needed is $[{\rm CONJECTURED}]$, but it is not a proof for any individual $k$. $[{\rm OPEN}]$

| Template on $K_{\rm remaining}$ | Verdict |
|---|---|
| Fixed finite prime support; $\omega_o\le1$ infinitely often | $[{\rm REFUTED}]$ |
| Pure geometric $Mb^t$; non-integer rational ratio exact sequence | $[{\rm REFUTED}]$ |
| Linear-order / aligned / bounded-index fixed classes | $[{\rm REFUTED}]$ |
| NGW shift with $\operatorname{ord}_{M_t}\mid L(n_t-s)$, fixed $L$ | $[{\rm REFUTED}]$ |
| Coupled exponent $n\mid2^m-k$ with fixed difference $m-n\ne0$ | $[{\rm REFUTED}]$ |
| Alekseyev power cycle $c\mapsto c^m$, $m\ge2$ somewhere | $[{\rm REFUTED}]$ |
| Bang with $e\mid Ln$, fixed $L$; in particular $e\mid n$ | $[{\rm REFUTED}]$ |
| Multiplying by whole $2^e\pm1$ for large $e$ | $[{\rm REFUTED}]$ |
| Bang with prime $e>n$, $e\nmid n$, $p\mid2^n-k$ | $[{\rm OPEN}]$ |
| Polynomial coupled exponent of degree $\ge2$; affine geometric without alignment | $[{\rm OPEN}]$ |
| Uncertified tower/shift chain | $[{\rm OPEN}]$ |

**Conclusion.** The sharp boundary is alignment: templates whose new prime orders divide a fixed multiple of the current exponent, or whose auxiliary order modulus shares a large gcd with $n-s$, are impossible for $|u|>1$ by the size bound $M\mid u^{D'}-1$. Any successful construction on $K_{\rm remaining}$ must use essentially unaligned, unbounded-index new primes satisfying the baseline adjoin congruences; proving existence of such primes infinitely often is the remaining open core. $[{\rm PROVED}\text{ for the impossibility/boundary statements; }{\rm OPEN}\text{ for existence}]$
