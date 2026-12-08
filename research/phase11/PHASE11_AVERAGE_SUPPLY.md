# Phase 11 --- Average Supply for Erdős 479

**Status.** Research note, not a proof. Nothing below proves Erdős 479, `ReciprocalFourPrimeSupply k`, or `(A k).Infinite` for any `k` in \(K_{\rm remaining}\). Every item is labelled *unconditional*, *conditional*, *open*, or *heuristic*. The open problem is never assumed.

## 1. Notation and exact target

### 1.1 Parameters

Fix an even \(k\in K_{\rm remaining} = \mathbb Z\setminus(\{0,-1,1\}\cup\{\pm 2^i:i\ge 1\})\). Evenness is what the \(2pq\) construction (`reciprocalTwo_mem_A`) uses; odd \(k\) is outside this reduction. Set
\[
A(k)=\{n\ge 1:n\mid 2^n-k\},\qquad
P_k=\{p>2\text{ prime}:p\nmid k,\ \operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}.
\]
For \(p\in P_k\),
\[
d_p:=\operatorname{ord}_p(4)=\operatorname{ord}_p(k),\qquad
a_p\in[0,d_p),\quad 4^{a_p}\equiv k\pmod p,
\]
where \(a_p\) is unique (`four_discreteLog_unique`); also \(N_p:=4^p-k>0\) for \(p\gg\log_4|k|\). The Lean definition is
```lean
def admissibleFourPrimes (k : ℤ) : Set ℕ :=
  { p : ℕ | p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ k ∧ orderOf (k : ZMod p) = orderOf (4 : ZMod p) }
```

### 1.2 Elementary facts about \(d_p,a_p\)

- **(F1) \(d_p\mid (p-1)/2\).** *Unconditional.* Since \(4^{(p-1)/2}=(2^2)^{(p-1)/2}=2^{p-1}\equiv1\pmod p\), `orderOf_dvd_iff_pow_eq_one` gives \(d_p\mid(p-1)/2\). (Lean has \(d_p\mid p-1\) as `ZMod.orderOf_dvd_card_sub_one`; the factor \(2\) is elementary.)
- **(F2) \(\log_2 (p-1)\le d_p\le (p-1)/2\).** *Unconditional.* The upper bound is (F1); the lower bound follows from \(p\le 2^{d_p}+1\) (`prime_le_two_pow_orderOf_four_add_one`), i.e. \(p-1\le 2^{d_p}\). The stronger form \(\log_2 p\le d_p\) is FALSE (e.g. \(p=5\), \(d_p=2\), \(\log_2 5>2\); likewise \(p=3,17,257\)); it was withdrawn after the Phase 12 red-team audit.
- **(F3) \(\gcd(a_p,d_p)=1\).** *Unconditional.* \(d_p=\operatorname{ord}_p(k)=\operatorname{ord}_p(4^{a_p})=d_p/\gcd(a_p,d_p)\).
- **(F4) \(a_p\) and \(d_p-a_p\) escape every bound.** *Unconditional.* For every \(A\), all but finitely many \(p\in P_k\) satisfy \(a_p>A\) and \(d_p-a_p>A\): this is Lemma U, `admissibleFourPrimes_discreteLog_endpoint_finite`, plus infinitude of \(P_k\). It uses \(k\ne 4^a\) for every \(a\), which holds on \(K_{\rm remaining}\) because \(4^a=2^{2a}\).
- **(F5) \(d_p\) can be linear in \(p\).** \(d_p=(p-1)/2\) occurs e.g. at \(p=5,13,19,29\); whether this happens infinitely often is open (it would follow from Artin's primitive-root conjecture). So no argument may assume \(d_p=o(p)\).
- **(F6) The smaller prime of a reciprocal pair is admissible.** *Unconditional* (`reciprocal_two_smaller_prime_orderOf_four_eq`): for odd primes \(p<q\), \(p\mid 4^q-k\) forces \(\operatorname{ord}_p(k)=\operatorname{ord}_p(4)\). The larger prime need not be admissible: \(k=14\), \(p=5\), \(q=101\) gives \(1010\in A(14)\) while \(\operatorname{ord}_{101}(14)=10\ne 50=\operatorname{ord}_{101}(4)\).
- **(F7) Divisor dichotomy.** *Unconditional.* Let \(q\) be an odd prime with \(q\mid 4^p-k\), \(q\ne p\), \(q\nmid k\). Put \(e=\operatorname{ord}_q(4)\), \(f=\operatorname{ord}_q(k)\). From \(4^p\equiv k\pmod q\), \(f\mid e\) and \(e/\gcd(e,p)=f\). As \(p\) is prime, either \(\gcd(e,p)=1\), so \(f=e\) and \(q\in P_k\), or \(p\mid e\mid q-1\), so \(q\equiv1\pmod p\).

### 1.3 The target statements, quoted exactly

Anchored reciprocal pair at the \(2\)-anchor:
```lean
def ReciprocalTwoPair (k : ℤ) (B : ℕ) : Prop :=
  ∃ p q : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 < p ∧ 2 < q ∧
    (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - k ∧ (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - k

def ReciprocalTwoHypothesis (k : ℤ) : Prop :=
  ∀ B : ℕ, ReciprocalTwoPair k B
```
The minimal prime-supply statement:
```lean
def ReciprocalFourPrimeSupply (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p q a : ℕ,
    B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧
    a < orderOf (4 : ZMod p) ∧ (4 : ZMod p) ^ a = (k : ZMod p) ∧
    (q : ℤ) ∣ (4 : ℤ) ^ p - k ∧ q ≡ a [MOD orderOf (4 : ZMod p)]
```
The exact equivalence (`Phase9PrimePairConstruction.lean`):
```lean
theorem reciprocalFourPrimeSupply_iff_reciprocalTwoHypothesis {k : ℤ}
    (hk4 : ∀ i : ℕ, k ≠ (4 : ℤ) ^ i) :
    ReciprocalFourPrimeSupply k ↔ ReciprocalTwoHypothesis k
```
Closure (`reciprocalFourPrimeSupply_implies_infinite`): for even \(k\ne0\), `ReciprocalFourPrimeSupply k` implies `(solutionSet k).Infinite`. At one pair, `reciprocalTwo_mem_A` gives \(2pq\in A(k)\) from \(p\mid 2^{2q}-k\) and \(q\mid 2^{2p}-k\) (even \(k\), primes \(p\ne q>2\)).

### 1.4 Meaning

`ReciprocalFourPrimeSupply k` says: for every \(B\) there are primes \(B<p<q\) and \(a<d_p\) with \(4^a\equiv k\pmod p\), \(q\mid 4^p-k\), and \(q\equiv a\pmod{d_p}\). Then \(p\mid 4^q-k\), so \((p,q)\) is a reciprocal pair and \(2pq\in A(k)\). For \(k\notin\{4^i\}\), the equivalence says this is exactly `ReciprocalTwoHypothesis k`. Dirichlet already gives infinitely many primes \(q\equiv a_p\pmod{d_p}\); the missing input is that one of them divides the *specific* integer \(4^p-k\).

## 2. Average supply hypotheses

Fix even \(k\in K_{\rm remaining}\). Define
\[
\omega(p):=\#\{q\text{ prime}:q\mid N_p,\ q>p,\ q\nmid d_p\},\qquad
\nu(p):=\#\{q\text{ prime}:q\mid N_p,\ q>p,\ q\equiv a_p\ (d_p)\},
\]
and \(D(X):=\sum_{p\in P_k,\ p\le X}1/d_p\). Every \(q\) counted by \(\nu(p)\) gives \(p\mid 4^q-k\), hence \(2pq\in A(k)\) with \(p\) the smaller prime. Thus \(\sum_{p\le X}\nu(p)\) is the number of mutual pairs whose smaller prime is \(\le X\).

### 2.1 H1 --- averaged residue count
\[
\mathbf{H1}:\qquad
\limsup_{X\to\infty}\frac{\sum_{p\in P_k,\,p\le X}\nu(p)}{D(X)}>0.
\]
**Bridge 2.1 (H1 + divergence \(\Rightarrow\) R4PS).** *Conditional on H1.* If H1 holds and \(D(X)\to\infty\), then `ReciprocalFourPrimeSupply k` holds, hence \(A(k)\) is infinite for even \(k\ne0\). *Proof.* If \(\nu(p)>0\) for only finitely many \(p\), then \(\sum_{p\le X}\nu(p)\le\sum_{\nu(p)>0}\nu(p)<\infty\) (each \(\nu(p)\le\log_2 N_p\le 2p+\log_2(1+|k|)\)) while \(D(X)\to\infty\), so the ratio tends to \(0\), contradicting H1. Hence infinitely many \(p\) carry a witness, and for every \(B\) one is \(>B\). \(\square\)

**Remark 2.2 (divergence and non-concentration).** \(D(X)\to\infty\) is open; it would follow from \(\sum_{p\in P_k}1/p=\infty\) because \(d_p\le(p-1)/2\), and that in turn would follow from positive density of \(P_k\), which is not known. Heuristically \(P_k\) may have density zero: \(p\in P_k\) is an exact-order condition in an infinite Kummer tower, and Chebotarev density for the exact character there is \(0\) (`w1_progA_algebraic_nt.md` §3.6). This is a heuristic, not a theorem. Conversely `ReciprocalFourPrimeSupply` does not by itself give H1: the witnesses might be so sparse that their \(1/d_p\)-weight is negligible. If for infinitely many \(X\)
\[
\text{(NC)}\qquad \sum_{\substack{p\le X,\ \nu(p)>0}}1/d_p\ \ge\ \delta\,D(X),
\]
then R4PS \(\Rightarrow\) H1 (since \(\#\{p\le X:\nu(p)>0\}\ge\sum_{\nu>0}1/d_p\)). So H1 is equivalent to R4PS modulo (NC) and divergence of \(D\). Both are open. The unweighted variant \(\limsup_X\sum\nu(p)/\#(P_k\cap[1,X])>0\) implies R4PS with no divergence input, because \(\#(P_k\cap[1,X])\to\infty\).

**Assessment.** *Open, not currently provable.* The numerator is a count of \(n=2pq\in A(k)\), so any proof that it is unbounded is at least as hard as the original problem; and the denominator's divergence is itself open.

### 2.2 H2 --- divisor-spectrum form
Let \(\mathrm{Sp}_p:=\{r\bmod d_p: r\text{ odd prime},\ r\mid N_p,\ r\nmid d_p\}\subseteq(\mathbb Z/d_p\mathbb Z)^\times\), and let \(\mathrm{Sg}_p\) be the multiplicative semigroup it generates.
\[
\mathbf{H2}:\qquad
\limsup_{X}\frac{\#\{p\in P_k:p\le X,\ a_p\in\mathrm{Sg}_p\}}{\#\{p\in P_k:p\le X\}}>0,
\]
\[
\mathbf{H2^\sharp}:\qquad
\limsup_{X}\frac{\#\{p\in P_k:p\le X,\ \exists M\ \text{odd},\ 1<M\mid N_p,\ M\equiv a_p\ (d_p),\ \mathrm{CompositeSharp}(p,M)\}}{\#\{p\in P_k:p\le X\}}>0,
\]
where `CompositeSharp p M` is \(\forall r^e\|M,\ \operatorname{ord}_{r^e}(4)\mid p(M-1)\) (`Phase10ReciprocalNetworks.lean`).

**Bridge 2.3 (H2\(^\sharp\Rightarrow\) H2).** *Unconditional.* If \(M\equiv a_p\) is a unit mod \(d_p\) and \(M\mid N_p\), then \(\gcd(M,d_p)=1\), so each \(r\mid M\) has \(r\nmid d_p\) and \(M\equiv\prod r^{e_r}\in\mathrm{Sg}_p\).

**Bridge 2.4 (H2\(^\sharp\Rightarrow A(k)\) infinite).** *Unconditional implication.* For such \(p,M\): \(M\equiv a_p\pmod{d_p}\) gives \(p\mid 4^M-k\); \(M\mid 4^p-k\); and for all but finitely many \(p\) (those with \(p\nmid k-4\)) \(p\nmid M\) and \(p>2\). `two_mul_prime_mul_composite_mem_A_iff` then gives \(2pM\in A(k)\). Positive upper density makes the set of \(p\) infinite, so \(2pM\ge4p\) is unbounded.

**Bridge 2.5 (R4PS \(\Rightarrow\) H2\(^\sharp\), on \(P_k^\natural\)) — WITHDRAWN AS STATED.** The Phase 12 red team is right: R4PS is an unboundedness statement (\(\forall B\,\exists p>B\)), while H2\(^\sharp\) is a positive-density \(\limsup\); an unbounded witness set can have upper density \(0\), so no density conclusion follows. What is correct is the *unbounded* version \(\mathbf{H2^\sharp_\infty}\): for every \(B\) there are \(p>B\) and a sharp \(M\). Then R4PS \(\Rightarrow\) H2\(^\sharp_\infty\) \(\Rightarrow\) \(A(k)\) infinite over \(P_k^\natural\). Let \(P_k^\natural:=\{p>2\text{ prime}:p\nmid k,\ k\in\langle4\rangle\bmod p\}\supseteq P_k\). An R4PS witness gives \(p\in P_k^\natural\), \(q\mid 4^p-k\), and \(q\equiv a_p\pmod{d_p}\). Take \(M=q\): it is odd, \(>1\), and `CompositeSharp p q` holds because \(\operatorname{ord}_q(4)\mid q-1\mid p(q-1)\). H2\(^\sharp\) (density form) is *not* implied by R4PS, but it does imply infinitude. As a mechanism H2\(^\sharp_\infty\) is a genuine weakening of R4PS: for \(k=2\) (outside \(K_{\rm remaining}\)), `composite_only_two_witness` gives \(215326=2\cdot23\cdot4681\in A(2)\) with \(4681=31\cdot151\), whereas the prime divisors of \(4^{23}-2\) are \(2,7,31,73,151,631,23311\) and none is \(\equiv 6=a_{23}\pmod{11}\). For \(k\in K_{\rm remaining}\) no composite-only sharp example is known.

**Assessment.** *Open, not currently provable.* Proving that the divisor residues generate enough of \((\mathbb Z/d_p)^\times\) to contain \(a_p\) is an equidistribution statement of the same difficulty; the sharpness in H2\(^\sharp\) is an independent condition (Phase 10: \(k=10,p=13,M=641\cdot17449\equiv5\pmod6\) hits the class but fails sharpness at \(17449\), `PHASE10_PRIME_SUPPLY_ATTACKS.md` §4).

### 2.3 H3 --- character-sum form
For a character \(\chi\bmod d_p\), let \(T_p(\chi):=\sum_{q\mid N_p,\ q>p}\chi(q)\), with \(\chi(q)=0\) when \((q,d_p)>1\). Orthogonality gives
\[
\nu(p)=\frac1{\varphi(d_p)}\sum_{\chi\bmod d_p}\overline{\chi(a_p)}\,T_p(\chi),
\qquad T_p(\chi_0)=\omega(p).
\]
The hypothesis is a tail-uniform \(\ell^1\) cancellation:
\[
\mathbf{H3}:\quad
\forall\varepsilon>0\ \exists X_0\ \forall X>X_0:\quad
\sum_{X_0<p\le X,\ p\in P_k}\frac{1}{\varphi(d_p)}\sum_{\chi\ne\chi_0}|T_p(\chi)|
\ \le\ \varepsilon\!\!\sum_{X_0<p\le X,\ p\in P_k}\!\!\frac{\omega(p)}{\varphi(d_p)} .
\]
The trivial bound is \(\sum_{\chi\ne\chi_0}|T_p(\chi)|\le(\varphi(d_p)-1)\omega(p)\), so H3 asks for a saving tending to \(0\) uniformly. It follows from a sup-norm bound \(|T_p(\chi)|\le\eta_p\,\omega(p)\) for all \(\chi\ne\chi_0\) with \(\eta_p\varphi(d_p)\to0\).

**Bridge 2.6 (H3 \(\Rightarrow\) R4PS).** *Unconditional implication, one non-degeneracy caveat.* Take \(\varepsilon<1\) and suppose \(\nu(p)=0\) for all \(p>B\); choose \(X_0>B\) from H3. If \(\nu(p)=0\), orthogonality gives \(\sum_{\chi\ne\chi_0}\overline{\chi(a_p)}T_p(\chi)=-\omega(p)\), hence \(\sum_{\chi\ne\chi_0}|T_p(\chi)|\ge\omega(p)\). Then the left side of H3 is at least the right side over \(X_0<p\le X\), contradicting \(\varepsilon<1\) whenever the right side is positive. So H3 implies infinitely many witnesses, *unless* \(\omega(p)=0\) for all large \(p\), i.e. \(4^p-k\) is \(p\)-smooth up to a fixed factor supported on primes dividing \(k-4\). Excluding that alternative is a non-degeneracy input (it would follow from \(P(4^p-k)>p\) for all large \(p\)); it is not known here.

**Assessment.** *Open, not currently provable.* H3 is an analytic sufficient certificate, not a logical weakening of R4PS (it actually implies it in the non-degenerate case). It requires equidistribution of the prime divisors of \(4^p-k\) modulo \(d_p\) with a saving, while \(d_p\) varies and \(a_p\) is a discrete logarithm. No method gives even one fixed saving.

### 2.4 Logical relations, and in what sense "weaker"

| Hypothesis | Implies | Implied by | Status for \(k\in K_{\rm remaining}\) |
|---|---|---|---|
| H1 | R4PS if \(D(X)\to\infty\) | R4PS + (NC) | open |
| H2 | --- | H2\(^\sharp\) | open |
| H2\(^\sharp\) | H2, and \(A(k)\) infinite | R4PS only for the unbounded form H2\(^\sharp_\infty\) (the density form is NOT implied) | open |
| H3 | R4PS (mod \(\omega\)-degeneracy) | uniform divisor equidistribution | open |

The common feature is that none demands a witness at a prescribed \(p\) or a prescribed scale: they average over \(p\). H2\(^\sharp_\infty\) (unbounded form) is a literal weakening (R4PS \(\Rightarrow\) H2\(^\sharp_\infty\Rightarrow\) infinitude); the density form H2\(^\sharp\) is stronger and is **not** implied by R4PS. H1 and H3 are averaged/analytic reorganisations: H1 is equivalent to R4PS modulo two open conditions, and H3 is a sufficient certificate. None of them is proved, and none evades the discrete-log correlation described in §3.7.

## 3. Obstruction analysis

### 3.1 Shared structural facts
- **(S1) Growing modulus.** \(d_p\mid(p-1)/2\), \(d_p\ge\log_2(p-1)\), and \(d_p\) can be \((p-1)/2\). Hence \(\varphi(d_p)\gg d_p/\log\log d_p\), and \(\varphi(d_p)\to\infty\). The class \(a_p\bmod d_p\) has no fixed conductor.
- **(S2) Endpoint escape (Lemma U).** `exists_admissible_gt_and_log_far`: for every \(B,A\) there is \(p>B\) in \(P_k\) with \(A<a_p\) and \(A<d_p-a_p\). In particular \(a_p\equiv\pm1\pmod{d_p}\) only finitely often on \(K_{\rm remaining}\).
- **(S3) No density for \(P_k\).** The only unconditional distribution input is infinitude (`admissibleFourPrimes_infinite`, via Dirichlet). There is no known periodic density mod \(m\), no Fourier decay, and even \(\sum_{p\in P_k}1/p=\infty\) is open. Every sieve, large-sieve, or Chebotarev application must contend with this.

### 3.2 Brun and Selberg sieves
The sifting set \(\{q:q\equiv a_p\pmod{d_p}\}\) depends on the sieved index \(p\) itself; \(P_k\) is not periodic; and the sifting modulus \(d_p\to\infty\) with \(\varphi(d_p)\gg(\log p)/\log\log p\). The heuristic expected count in the class is \((\log p)/\varphi(d_p)\), which is not uniformly bounded below, so the sieve dimension tends to \(0\); the parity barrier prevents detecting a prime divisor (as opposed to an almost-prime). See `PHASE10_PRIME_SUPPLY_ATTACKS.md` §3 and `w1b_progA_analytic_nt.md` §3.

### 3.3 Large sieve, Pólya--Vinogradov, Burgess, Weil
To encode \(q\mid 4^p-k\) by characters mod \(q\) one needs the modulus range \(Q\) to reach witnesses \(q\le 4^{p}\), far beyond \(N=p\) of the summand range, so \(Q^2\gg N\) and the large sieve is worse than trivial. Encoding \(q\equiv a_p\pmod{d_p}\) needs characters mod \(d_p\) twisted by \(\overline{\chi}(a_p)\), but \(a_p\) is a discrete logarithm mod \(p\), not a value \(\chi(p)\) of a fixed-conductor character; the modulus depends on the summand. Pólya--Vinogradov/Burgess need intervals long relative to the modulus: here the interval in \(p\) has length \(\asymp p\) while the character modulus can be \(q\asymp4^p\). Weil bounds apply to complete sums over a finite field or a fixed variety, not to a thin set of primes with no Fourier decay. See `w1b_progA_analytic_nt.md` §4.

### 3.4 Bombieri--Vinogradov and Barban--Davenport--Halberstam
BV/BDH count *all* primes in arithmetic progressions, whereas the problem needs one prime divisor of the specific integer \(4^p-k\). In the \(q\)-aspect the range \(d_p\le p\ll X^{1/2}\) is comfortable (Siegel--Walfisz even applies), but the divisor primes are an astronomically thin subset of \(\pi(X;d_p,a_p)\). In the \(p\)-aspect the relevant moduli \(\operatorname{ord}_q(4)\) can exceed \(x^{1/2}\), and \(P_k\) is not an arithmetic progression. BDH averages over all classes and allows exceptional ones; the sequence \((d_p,a_p)\) is a single, specific sequence. See `w1b_progA_analytic_nt.md` §5.

### 3.5 Fixed-field and varying-field Chebotarev
In a fixed field, Frobenius encodes power-residue symbols, not the exact order: \(4^{(p-1)/d}\equiv k^{(p-1)/d}\) can hold while \(\operatorname{ord}_p(4)\ne d\); exact order \(d\) is \(p\mid\Phi_d(4)\), finite for fixed \(d\). In the varying field \(L_d=\mathbb Q(\zeta_d,4^{1/d},k^{1/d})\), \(\log\Delta_{L_d}\gg\varphi(d)^2\log\varphi(d)\gg\log x\) already at the minimal \(d_p\asymp\log x\), outside unconditional effective ranges; and Frobenius detects only that \(k/4^p\) is a \(d\)-th power mod \(q\), not \(4^p\equiv k\pmod q\). See `w1b_progA_analytic_nt.md` §6 and `w1_progA_algebraic_nt.md` §3.6.

### 3.6 Cyclotomic and Aurifeuillean primitive divisors
A primitive prime divisor \(q\mid\Phi_e(4)\) satisfies \(q\equiv1\pmod e\) (or \(q\mid e\)). *If in addition \(d_p\mid e\)*, then matching \(q\equiv a_p\pmod{d_p}\) would force \(a_p\equiv1\pmod{d_p}\), i.e. \(p\mid k-4\) by (F4), only finitely often. The hypothesis \(d_p\mid e\) is essential: without it the inference is invalid, as the project's own data show (\(k=-30\), \(p=79\), \(a_p=23\), \(d_p=39\), \(q=179\) is primitive for \(e=89\), yet \(179\equiv23\pmod{39}\)). Aurifeuillean/Sophie--Germain/Gaussian factors give at most fixed-modulus information (\(q\equiv1\pmod4\), \(q\equiv\pm1\pmod n\) with \(n\) fixed), also killed by Lemma U. The \(k=4\) case works precisely because \(a_p\equiv1\) identically there (`reciprocalTwoHypothesis_four`). See `PHASE10_PRIME_SUPPLY_ATTACKS.md` §2 and `w1_progA_algebraic_nt.md` §3.3--3.4.

### 3.7 The exact obstruction
The conditions form a correlation of discrete logarithms in two different fields:
\[
4^{a_p}\equiv k\ (\mathrm{mod}\ p),\qquad
4^p\equiv k\ (\mathrm{mod}\ q),\qquad
q\equiv a_p\ (\mathrm{mod}\ d_p),\qquad
d_p\mid (p-1)/2 .
\]
No fixed Dirichlet character, finite Chebotarev field, or complete finite-field character sum encodes this joint condition with uniformity in \(p,q,d_p\). By (F7), a divisor \(q\mid4^p-k\) is either admissible or \(\equiv1\pmod p\); the target class \(a_p\) is neither fixed nor of bounded conductor by (F1)--(F5).

## 4. Ranked next lemmas

Ranked by (value for the average-supply programme) \(\times\) (readiness for Lean 4). Each is independent of the open problem.

1. **`orderOf_four_dvd_half`** *(unconditional, immediate)*. For odd prime \(p\), \(d_p\mid(p-1)/2\). *Sketch:* \(4^{(p-1)/2}=2^{p-1}=1\), then `orderOf_dvd_iff_pow_eq_one`. This is the exact modulus bound behind all normalisations.
2. **`gcd_discreteLog_orderOf`** *(unconditional, immediate)*. For \(p\in P_k\), \(\gcd(a_p,d_p)=1\). *Sketch:* \(d_p=\operatorname{ord}_p(k)=\operatorname{ord}_p(4^{a_p})=d_p/\gcd(a_p,d_p)\). Makes \(a_p\) a unit, so every \(q\equiv a_p\) is coprime to \(d_p\).
3. **`selfLog_iff`** *(unconditional)*. For \(p,q\) odd primes, \(p\ne q\), \(p\nmid k\): \(q\mid 4^p-k\) and \(q\equiv a_p\pmod{d_p}\) iff \(q\mid4^p-k\) and \(p\mid4^q-k\). *Sketch:* apply `four_pow_sub_dvd_iff_discreteLog` at \(p\) to \(p\mid4^q-k\). This is the self-log pair criterion: supply = mutual divisibility = a mutual pair \(2pq\in A(k)\).
4. **`sharp_spectrum_mem_A`** *(unconditional)*. For even \(k\), prime \(p>2\), odd \(M>1\), \(p\nmid k-4\), \(M\mid4^p-k\), \(M\equiv a_p\pmod{d_p}\), `CompositeSharp p M`: \(2pM\in A(k)\). *Sketch:* \(M\equiv a_p\) gives \(p\mid4^M-k\); apply `two_mul_prime_mul_composite_mem_A_iff`. Formalises H2\(^\sharp\Rightarrow\) infinitude.
5. **`char_orthogonality_class` and `zero_hit_char_l1`** *(unconditional)*. \(1_{q\equiv a\ (d)}=\frac1{\varphi(d)}\sum_\chi\overline{\chi(a)}\chi(q)\) for \((q,d)=1\); if \(\nu(p)=0\) then \(\sum_{\chi\ne\chi_0}|T_p(\chi)|\ge\omega(p)\). *Sketch:* orthogonality, with \(T_p(\chi_0)=\omega(p)\). These are exactly the two steps of Bridge 2.6.
6. **`divisor_dichotomy`** *(unconditional)*. (F7): \(q\mid4^p-k\), \(q\ne p\), \(q\nmid k\) odd \(\Rightarrow\) \(q\in P_k\) or \(q\equiv1\pmod p\). *Sketch:* \(f\mid e\) and \(e/\gcd(e,p)=f\). Gives a structural split of the witness set and explains the \(k=14,p=5,q=101\) exception.
7. **`average_supply_bridge`** *(unconditional combinatorics)*. H1 + \(D(X)\to\infty\) \(\Rightarrow\) R4PS. *Sketch:* monotone integer numerator, bounded finite prefix, contradiction as in Bridge 2.1. Pure order theory; no number theory.
8. **`lemmaU_for_subgroup_set`** *(unconditional, medium)*. Lemma U holds with \(P_k\) replaced by \(P_k^\natural=\{p>2:p\nmid k,\ k\in\langle4\rangle\bmod p\}\). *Sketch:* the proof of `admissibleFourPrimes_discreteLog_endpoint_finite` uses only the existence of \(a<d_p\) with \(4^a\equiv k\), which follows from \(\operatorname{ord}_p(k)\mid d_p\). Extends the endpoint escape to every \(p\) where \(a_p\) is defined, the natural ambient set for H1--H3.

*Descent route (not counted above).* A backward edge, i.e. primes \(p>q>2\) with \(q\mid4^p-k\) and \(q\equiv a_p\pmod{d_p}\), already gives \(2pq\in A(k)\). Since primes are well-founded, any search that always descends terminates; the obstruction is that the witness \(q\) may be larger than \(p\). Both the backward-edge lemma and the termination argument are formalizable, but the existence of a backward edge is open.

## 5. What would falsify this direction

These are computational signatures for Phase 11 probes; none is a proof, but each would remove empirical support or refute a specific \(H\) at the probed \(p\).

- **Subgroup probe (H2).** For each \(p\le X\) in \(P_k\), compute the subgroup \(H_p\le(\mathbb Z/d_p)^\times\) generated by the residues of the prime divisors \(q\mid N_p\) and test \(a_p\in H_p\). If \(a_p\notin H_p\) for a long run of \(p\), H2 is empirically false there.
- **Quadratic character sign (H2/H3).** If for all probed \(p\) the quadratic character satisfies \(\chi_2(a_p)=-1\) while \(\chi_2(q)=+1\) for every \(q\mid N_p\), then \(a_p\notin\mathrm{Sg}_p\); a single such \(p\) shows H2 fails at that \(p\), and a long run would make H2's positive-density form implausible.
- **Edge count (H1).** Compute \(E(X)=\sum_{p\le X}\nu(p)\). If \(E(X)=0\) over a long range while \(D(X)\) grows, the numerator of H1 is identically zero there. Phase 10 data already show \(k=6,12\) have no hit for \(p<50\), while \(k=10\) has hits at \(p=3,13\).
- **Weight profile (H1).** Measure \(d_p/p\) and \(\sum_{p\le X}1/d_p\). If \(d_p\approx p/2\) typically and \(P_k\) is sparse, \(D(X)\) converges, and H1 loses bridging power without (NC). If \(D(X)\) diverges, H1 remains the right average.
- **Smoothness probe (H3).** Count \(p\) with \(\omega(p)=0\), i.e. all prime divisors of \(4^p-k\) are \(\le p\) (up to the fixed \(k-4\) factor). Frequent occurrences signal the degenerate case of Bridge 2.6.
- **Composite-only sharp partners (H2\(^\sharp\)).** Search for \(p,M\) with \(M\equiv a_p\pmod{d_p}\), `CompositeSharp p M`, and no prime divisor of \(N_p\) in the class. Phase 10 found none in range for \(k\in K_{\rm remaining}\); finding some supports H2\(^\sharp\); finding that every sharp \(M\) is prime means composites add nothing.
- **Backward edges (descent).** Look for \(p>q\) with \(q\mid4^p-k\) and \(q\equiv a_p\pmod{d_p}\). A long chain would support the descent route; none would leave it unsupported.
- **Character ratio (H3).** Empirically evaluate \(\big(\sum\frac1{\varphi(d_p)}\sum_{\chi\ne\chi_0}|T_p(\chi)|\big)/\big(\sum\frac{\omega(p)}{\varphi(d_p)}\big)\). If it stays near \(1\), there is no cancellation and H3 is false in practice.

## 6. Bottom line

The frontier is a discrete-log correlation: a prime divisor \(q\) of \(4^p-k\) must land in the class \(a_p\pmod{d_p}\), where \(d_p\mid(p-1)/2\) is itself the order of \(4\) modulo \(p\). Average-supply statements re-encode this as a count of mutual pairs \(2pq\in A(k)\), as divisor-spectrum membership, or as character-sum cancellation; they organise the problem but do not bypass any of the uniformity failures in §3. H2\(^\sharp_\infty\) (the unbounded form) is the cleanest literal weakening of the prime-supply target; the density form H2\(^\sharp\) is stronger and not implied by R4PS. H1 and H3 are respectively the averaged and analytic shadows of the same obstruction. The only unconditional structural inputs remain \(P_k\) infinite (Dirichlet), Lemma U (endpoint escape), and the elementary order facts (F1)--(F3); no hypothesis above is proved for any \(k\in K_{\rm remaining}\), and none is claimed to be.
