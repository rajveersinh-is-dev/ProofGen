Searching for a direct odd-seed construction — first checking the repo's K_remaining / required-section template, then testing prime-power and CRT recursions without a full build.
Cross-criterion verified on small cases, and k=125 already has the chain 3→39→29991. Now scanning larger ranges and computing X(n)=Λ/gcd(Λ,n) for the candidate seeds to see if X can stay small.
2⁴⁹−125-adjoining from 39 factors completely, with 769 and 2729 both ≡1 mod X(39)=4. Testing whether the next step from 29991 (X=128) has any small prime divisor ≡1 mod 128.
## 1. Precise research question

Let
\[
A(k)=\{n>0:n\mid 2^n-k\},\qquad 
K_{\mathrm{remaining}}=\mathbb Z\setminus\bigl(\{0,-1,1\}\cup\{\pm2^i:i\ge1\}\bigr).
\]

The question is:

> Is there an odd \(k_0\in K_{\mathrm{remaining}}\), for example
> \(k_0\in\{3,5,9,21,27,125,-3,-29\}\), for which one can prove
> unconditionally, by a direct prime-power, composite, CRT, algebraic,
> or recursive construction, that \(A(k_0)\) is infinite?

**Verdict.** No such unconditional proof was found. The direct routes
above encounter a proved finite-candidate obstruction. In particular:

1. fixed-prime powers are impossible for every
   \(k_0\in K_{\mathrm{remaining}}\);
2. adjoining one prime to a squarefree \(n\in A(k_0)\) is possible
   exactly when there is a prime divisor \(p\mid2^n-k_0\) satisfying
   \(p\equiv1\pmod{X(n)}\);
3. adjoining several primes simultaneously still reduces, for the last
   prime chosen, to choosing a divisor of a fixed nonzero integer;
4. bounded \(X\) is impossible for an infinite squarefree family, so
   \(X(n)\) must grow, strengthening the congruence in (2).

This does **not** prove \(A(k_0)\) finite for any \(k_0\). It proves that
the listed direct constructions cannot currently supply the required
prime divisors.

No `lake build` was run and no Lean file was changed, as instructed.
Thus no Lean-verified claim is made below.

---

## 2. Definitions and assumptions used

Let \(k\) be odd, \(k\in K_{\mathrm{remaining}}\). In particular
\(k\ne\pm1\).

### 2.1. Oddness

Every \(n\in A(k)\), \(n>1\), is odd. Indeed, for \(n\ge1\),
\(2^n-k\) is odd, whereas a positive even integer cannot divide a
nonzero odd integer.

Also \(\gcd(k,n)=1\) for \(n>1\) in \(A(k)\): a common prime divisor
would divide \(2^n\).

### 2.2. Squarefree cross-criterion

Let \(n>1\) be odd and squarefree. For \(p\mid n\),
\[
2^n=2^{n/p}\bigl(2^{p-1}\bigr)^{n/p}\equiv2^{n/p}\pmod p
\]
by Fermat. Hence
\[
p\mid2^n-k\quad\Longleftrightarrow\quad 2^{n/p}\equiv k\pmod p.
\]
By CRT for distinct primes,
\[
\boxed{\;
n\in A(k)\iff
\forall p\mid n,\;2^{\,n/p}\equiv k\pmod p.
\;}
\]

Squarefreeness is essential: the congruences modulo prime divisors
only test the radical of a non-squarefree \(n\).

For a prime \(p\) which can occur, put
\[
d_p=\operatorname{ord}_p(2),
\]
and, when \(k\in\langle2\rangle\subseteq\mathbb F_p^\times\), let
\(\alpha_p\in\mathbb Z/d_p\mathbb Z\) be the unique class such that
\[
2^{\alpha_p}\equiv k\pmod p.
\]
The cross-criterion is then
\[
\frac np\equiv\alpha_p\pmod{d_p}\qquad(p\mid n).
\]

### 2.3. The \(X(n)\) diagnostic

For odd squarefree \(n>1\), define
\[
\Lambda(n)=\operatorname{lcm}_{p\mid n}d_p,
\qquad
X(n)=\frac{\Lambda(n)}{\gcd(\Lambda(n),n)}.
\]
Then \(\operatorname{ord}_n(2)=\Lambda(n)\). If \(n\in A(k)\), then
\(k\equiv2^n\pmod n\), so the standard order formula for a power gives
\[
\operatorname{ord}_n(k)
 =\operatorname{ord}_n(2^n)
 =\frac{\Lambda(n)}{\gcd(\Lambda(n),n)}
 =X(n).
\]

Only elementary number theory is used in the proved obstructions:
Fermat’s little theorem, CRT, finite-group orders, and,
where explicitly flagged as insufficient, Dirichlet/Chebotarev ideas.
No GRH, Artin-type hypothesis, or unproved prime-supply lemma is assumed.

---

## 3. Complete mathematical argument or explicit failed attempt

### 3.1. Fixed prime powers are impossible

**Theorem PP.** Let \(k\ne\pm1\) and let \(p\) be an odd prime. Then
\[
\{a\ge1:p^a\in A(k)\}
\]
is finite. The only possible exceptional pair with infinitely many
such powers is \((k,p)=(-1,3)\).

**Proof.** Suppose \(p^a\in A(k)\) for arbitrarily large \(a\).
Modulo \(p\), \(p^a\equiv1\pmod{p-1}\), so
\[
2^{p^a}\equiv2\pmod p,
\]
hence \(p\mid k-2\), though the stronger argument below does not need
to isolate this first.

Fix \(b\ge1\), and choose \(a\ge b\) with \(p^a\in A(k)\). Then
\[
2^{p^a}\equiv k\pmod{p^b}.
\]
Also \(\operatorname{ord}_{p^b}(2)\mid\varphi(p^b)=p^{b-1}(p-1)\).
Since \(a\ge b-1\),
\[
p^{b-1}(p-1)\mid (p-1)p^a.
\]
Therefore
\[
1\equiv2^{(p-1)p^a}
 =\bigl(2^{p^a}\bigr)^{p-1}
 \equiv k^{p-1}\pmod{p^b}.
\]
Thus \(p^b\mid k^{p-1}-1\) for every \(b\), forcing
\(k^{p-1}=1\), so \(k=\pm1\). Together with \(p\mid k-2\), this leaves
only \(k=-1\), \(p=3\). ∎

Consequently, for odd \(k\in K_{\mathrm{remaining}}\), there are only
finitely many prime-power elements of \(A(k)\) altogether: any prime
base must divide \(k-2\), giving finitely many \(p\), and each fixed
\(p\) admits only finitely many exponents. The same proof excludes
\(Cp^a\) with fixed \(C\) coprime to \(p\) and \(a\to\infty\).

The excluded case is genuinely exceptional: for \(k=-1\),
\(v_3(2^{3^a}+1)=a+1\ge a\), so \(3^a\in A(-1)\) for all \(a\).

### 3.2. Bounded \(X\) gives finiteness in the squarefree case

**Lemma BX.** For fixed \(k\ne\pm1\) and \(B\ge1\),
\[
\{n\in A(k):n\text{ odd squarefree},\ X(n)\le B\}
\]
is finite.

**Proof.** For \(n\in A(k)\) squarefree,
\(\operatorname{ord}_n(k)=X(n)=\operatorname{lcm}_{p\mid n}
\operatorname{ord}_p(k)\). Hence every
\(\operatorname{ord}_p(k)\) divides \(X(n)\le B\), and therefore divides
\(L=\operatorname{lcm}(1,\dots,B)\). Thus
\[
k^L\equiv1\pmod p\qquad(p\mid n),
\]
so every \(p\mid n\) divides the fixed nonzero integer \(k^L-1\).
There are only finitely many squarefree products of such primes. ∎

Hence an infinite squarefree subfamily must have unbounded \(X(n)\).

### 3.3. Exact one-prime adjoining criterion

**Theorem AP.** Let \(n>1\) be odd squarefree and \(n\in A(k)\); let
\(p\nmid n\) be prime. Then
\[
np\in A(k)
\iff
p\mid2^n-k\ \text{and}\ X(n)\mid p-1.
\]

**Proof.** Modulo \(p\),
\[
2^{np}=(2^n)^p\equiv2^n\pmod p,
\]
so the new congruence is exactly \(p\mid2^n-k\).
Modulo \(n\), since \(2^n\equiv k\),
\[
2^{np}\equiv k^p\pmod n.
\]
Thus the old congruences hold iff \(k^p\equiv k\pmod n\). Since
\(\gcd(k,n)=1\), this is iff
\(\operatorname{ord}_n(k)=X(n)\mid p-1\). ∎

Moreover, when adjoining succeeds,
\[
X(np)=\operatorname{lcm}\!\left(X(n),\,
\frac{d_p}{\gcd(d_p,n)}\right),
\]
because \(\operatorname{ord}_p(k)=\operatorname{ord}_p(2^n)\).

This is the central obstruction. For fixed \(n\), the possible new
primes are not produced by CRT: they must be prime divisors of the
fixed integer \(2^n-k\), and additionally lie in the class
\(1\bmod X(n)\). Dirichlet’s theorem produces many primes
\(\equiv1\pmod{X(n)}\), but those primes also have to divide
\(2^n-k\); that second condition leaves only finitely many candidates.

The exact missing lemma for a one-prime chain is therefore:

\[
\forall\text{ stages }n,\quad
\exists p\mid2^n-k,\ p\nmid n,\ p\equiv1\pmod{X(n)},
\]
with \(X\) eventually unbounded. No proved theorem supplies this.

### 3.4. Composite adjoining and product compensation

Let \(n\) be as above and let \(Q>1\) be odd, squarefree, coprime to
\(n\). Put \(N=nQ\). Then \(N\in A(k)\) iff

\[
X(n)\mid Q-1
\]
and, for every \(q\mid Q\),
\[
2^{\,n(Q/q)}\equiv k\pmod q.
\]

Indeed, modulo \(n\), \(2^{nQ}\equiv k^Q\), giving
\(k^Q\equiv k\pmod n\), equivalent to \(X(n)\mid Q-1\).

For \(|Q|=2\), say \(Q=pq\), with \(p,q\mid2^n-k\), the conditions
weaken formally to
\[
X(n)\mid pq-1,\qquad
k^q\equiv k\pmod p,\qquad
k^p\equiv k\pmod q.
\]
This product compensation is real for a *fixed proposed pair*, but it
does not create an unconditional supply theorem. For general \(q\mid Q\),
the condition is \(q\mid2^{\,n(Q/q)}-k\). Once all other prime factors
are fixed, \(Q/q\) is fixed, so the last prime must again divide a
fixed nonzero integer.

Thus simultaneous CRT choice does not remove the last-prime
finiteness. In any squarefree solution \(N\) and any \(q\mid N\),
\[
q\mid 2^{N/q}-k.
\]
Choosing the other primes first makes \(q\) a divisor of an already
fixed integer; choosing \(q\) first makes its \(\alpha_q,d_q\)
uncontrolled parameters to which the other primes must adapt.

### 3.5. Bounded discrete logarithms cannot give infinitely many primes

**Lemma BL.** Fix odd \(k\in K_{\mathrm{remaining}}\) and \(A\ge0\).
There are only finitely many primes \(p\) for which \(k\in\langle2\rangle
\pmod p\) and
\[
\min(\alpha_p,d_p-\alpha_p)\le A,
\]
where \(\alpha_p\) is represented in \([0,d_p)\).

**Proof.** If \(\alpha_p=a\le A\), then \(p\mid2^a-k\).
If \(d_p-\alpha_p=b\le A\) with \(\alpha_p>0\), then
\(k\equiv2^{-b}\pmod p\), so \(p\mid k2^b-1\).
For odd \(k\ne\pm1\), none of these finitely many integers is zero.
∎

Therefore a construction cannot make \(\alpha_p\) a fixed integer, or
\(d_p-\alpha_p\) a fixed integer, for infinitely many new primes.
Finite-modulus Chebotarev prescriptions can control only finitely
many projections, such as discrete-log data modulo a fixed \(M\);
the required congruence is modulo the generally growing \(d_p\).
A prescription strong enough to imply \(p\mid2^M-k\) for fixed \(M\)
has only finitely many possible \(p\).

### 3.6. Algebraic identities

Let \(k=c^s\) be a perfect power, e.g. \(9,27,125\). If \(s\mid n\),
\(n=st\), then
\[
2^n-k=(2^t)^s-c^s
=(2^t-c)\prod_{d\mid s}\Phi_d(2^t,c),
\]
with the usual cyclotomic interpretation. Prime divisors of
\(\Phi_s(2^t,c)\), except for small primes dividing \(s\), typically
force only \(s\mid p-1\): the order of \(2^t/c\) modulo \(p\) is \(s\).
Aurifeuillean-type refinements similarly produce factors of a fixed
integer with congruences only modulo the cyclotomic index.

For adjoining at stage \(n\), the exponent is already fixed. The
factorization merely lists divisors of \(2^n-k\); it does not prove
that one is \(1\bmod{X(n)}\), where \(X(n)\) grows by Lemma BX.
Applying Zsigmondy with variable \(t\) changes the exponent \(n=st\),
so it does not solve the self-referential congruence at the required
fixed stage.

### 3.7. Recursive maps

For \(n\in A(k)\), put \(m=|2^n-k|\). For a prime \(q\mid m\), one knows
\(2^n\equiv k\pmod q\), but \(m\in A(k)\) would require
\(2^{m/q}\equiv k\pmod q\). This is another instance of the same
cross-system for the new modulus \(m\). If \(m\) itself is prime, then
\(m\in A(k)\) would force \(m\mid k-2\), impossible for large \(n\).
If \(m\) is composite, its prime factors are again a finite check.
The recursion therefore does not bypass Theorem AP.

---

## 4. Counterexamples and edge cases examined

Exact modular searches using Python’s integer `pow(2,n,n)` were run
for \(n\le200{,}000\). Omitting the universal element \(1\):

| \(k\) | solutions \(\le200{,}000\) |
|---:|---|
| \(3\) | none |
| \(5\) | \(3,\ 19147=41\cdot467\) |
| \(9\) | \(7\) |
| \(21\) | \(19\) |
| \(27\) | \(5\) |
| \(125\) | \(3,9,39,41,387,29991,57441,106431\) |
| \(-3\) | \(5,917,3223,62911\) |
| \(-29\) | \(31\) |

The large \(k=3\) example recorded in the repository was independently
checked:
\[
4700063497=19\cdot47\cdot5263229\in A(3),
\]
with \(\Lambda=47369052\) and \(X=2493108\).

### Prime powers

For \(a\le6\) and
\(p\in\{3,5,7,11,13,19,31,41\}\), the only prime-power solutions among
the candidates were:

- \(k=5:\ 3^1\);
- \(k=9:\ 7^1\);
- \(k=21:\ 19^1\);
- \(k=27:\ 5^1\);
- \(k=125:\ 3^1,3^2,41^1\);
- \(k=-3:\ 5^1\);
- \(k=-29:\ 31^1\).

This agrees with Theorem PP.

### Failed one-prime extensions

- \(k=27,\ n=5\): \(X(5)=4\), but \(2^5-27=5\), so there is no new
  prime divisor at all.
- \(k=9,\ n=7\): \(X(7)=3\), and \(2^7-9=7\cdot17\), but
  \(17\not\equiv1\pmod3\).
- \(k=-3,\ n=5\): \(X(5)=4\), and \(2^5+3=5\cdot7\), but
  \(7\not\equiv1\pmod4\).

### The \(k=125\) chain and its next obstruction

There are genuine iterated extensions
\[
3\longrightarrow39\longrightarrow29991=3\cdot13\cdot769.
\]
Here \(X(3)=2\), \(X(39)=4\), \(X(29991)=128\). Complete factorization:
\[
2^{39}-125=3^2\cdot13\cdot769\cdot2239\cdot2729.
\]
Both \(769\) and \(2729\) are \(\equiv1\pmod4\), giving respectively
\(29991\) and \(106431=39\cdot2729\) in \(A(125)\).

For \(n=29991\), the new prime divisors of \(2^n-125\) below
\(20{,}000{,}000\) are
\[
997,\ 2711,\ 3319,\ 148721,\ 5297867,
\]
with residues modulo \(128\)
\[
101,\ 23,\ 119,\ 113,\ 75.
\]
None is \(1\bmod128\). All ten pairwise products also fail to be
\(1\bmod128\). This is not a proof that no extension exists—prime
divisors exceeding \(20{,}000{,}000\) were not ruled out—but it shows
the finite candidate obstruction occurring immediately after the
successful chain.

### Cross-criterion edge case

Squarefreeness matters. For \(n=9,\ k=5\), the only prime-divisor
congruence \(2^{9/3}=2^3\equiv5\pmod3\) holds, but
\(9\nmid2^9-5\). Thus the cross-criterion cannot be used for
non-squarefree \(n\) without additional prime-power congruences.

---

## 5. Sources consulted

- Targeted repository context in
  `research/phase10/PHASE10_BASELINE_AUDIT.md`: definition of
  \(K_{\mathrm{remaining}}\).
- `research/phase10/computational/wave2_manifest.json`: the odd
  squarefree cross-criterion prompt and the \(k=125\) witnesses
  \(3,39,29991\); these were independently reproved/verified here.
- `erdos-479-research/agent_outputs/phase6/SHARED_CONTEXT.md`:
  repository formulation of \(\Lambda(n)\) and \(X(n)\), and the
  identity \(\operatorname{ord}_{\mathrm{oddPart}(n)}(k)=X(n)\) on
  \(A(k)\). The squarefree cases needed here are proved directly in
  §2–§3 above.
- Standard elementary results used explicitly: Fermat’s little
  theorem, CRT, multiplicative orders in \((\mathbb Z/n\mathbb Z)^\times\),
  and standard cyclotomic-divisor facts in the algebraic discussion.
- Computations in this session: exact Python modular exponentiation
  for solution scans, complete factorization of \(2^{39}-125\),
  prime-divisor searches below \(20{,}000{,}000\) for
  \(2^{29991}-125\), and verification of the large \(k=3\) example.

No external analytic theorem is invoked as a proof step.

---

## 6. Lean declarations or computational artifacts proposed

No Lean code was written or checked in this task. The following are
proposed formalization targets if the argument is later entered into
the repository:

```lean
theorem odd_squarefree_cross_iff {k : ℤ} {n : ℕ}
    (hnodd : Odd n) (hnsf : Squarefree n) :
    n ∈ A k ↔ ∀ p ∈ n.primeFactors, (2 : ZMod p) ^ (n / p) = k

theorem prime_pow_finite_of_ne_pm_one {k : ℤ} {p : ℕ}
    (hp : p.Prime) (hpodd : Odd p) (hk : k ≠ 1 ∧ k ≠ -1) :
    {a : ℕ | p ^ a ∈ A k}.Finite

theorem squarefree_prime_adjoin_iff {k : ℤ} {n p : ℕ}
    (hn : n ∈ A k) (hnsf : Squarefree n) (hp : p.Prime) (hpn : ¬p ∣ n) :
    n * p ∈ A k ↔ (p : ℤ) ∣ 2 ^ n - k ∧ outsideOrderIndex n ∣ p - 1

theorem finite_squarefree_of_outsideOrderIndex_le {k : ℤ} {B : ℕ}
    (hk : k ≠ 1 ∧ k ≠ -1) :
    {n ∈ A k | Squarefree n ∧ outsideOrderIndex n ≤ B}.Finite
```

Useful computational artifact to add later:

```text
research/phase10/computational/direct_seed_odd_scan.py
```

containing exact functions for:

1. enumerating \(A(k)\) up to a bound by `pow(2,n,n)`;
2. factoring squarefree solutions;
3. computing \(d_p,\alpha_p,\Lambda(n),X(n)\);
4. listing admissible one-prime extensions;
5. testing prime divisors below a stated bound via modular exponentiation.

Any future claim of Lean verification must follow the project rules:
run `lake build` after the final edit and audit `#print axioms`.

---

## 7. Remaining gaps

1. **Prime-divisor supply gap.** The missing statement is existence,
   at infinitely many stages, of a prime divisor
   \(p\mid2^n-k_0\) with \(p\equiv1\pmod{X(n)}\), or an analogous
   simultaneous composite \(Q\) satisfying the exact system in §3.4.
   This is essentially the original infinitude problem in divisor form.

2. **Composite compensation gap.** Pairs or triples may succeed where
   single primes fail, but no theorem is known giving such prime
   tuples inside the values \(2^{nt}-k_0\) with the required product
   and cross-order congruences.

3. **Non-squarefree gap.** The proved finite-candidate theorem is
   sharpest for squarefree adjoining. General \(n\) with squared prime
   factors involves orders modulo \(p^e\), Wieferich-type behaviour,
   and the repository’s more general \(X(n)\); a direct construction
   using unbounded prime exponents is not supplied by the arguments
   here. Fixed-prime and fixed-cofactor exponent growth is nevertheless
   excluded by Theorem PP.

4. **Large-factor gap.** For \(k=125,\ n=29991\), only prime divisors
   \(\le20{,}000{,}000\) were checked. A large prime divisor
   \(\equiv1\pmod{128}\) could exist; finding or excluding it would
   require factoring part of the roughly \(9000\)-digit integer
   \(2^{29991}-125\).

5. **Analytic gap.** Sieve, Chebotarev, or character-sum methods would
   need to control prime divisors of exponential values in residue
   classes modulo the growing \(X(n)\), simultaneously with
   discrete-log conditions modulo the growing \(d_p\). No unconditional
   theorem checked here gives that control.

---

## 8. Candid confidence assessment

- **High confidence** in Theorem PP, the squarefree adjoining
  criterion, Lemma BX, and Lemma BL: they are elementary, their edge
  cases were checked, and small cases agree with computation.
- **High confidence** that no direct unconditional proof was found in
  the investigated prime-power, squarefree adjoining, composite CRT,
  perfect-power algebraic, or recursive \(2^n-k\) routes for the listed
  candidate values.
- **Low confidence** in any inference that \(A(k_0)\) is finite for a
  particular candidate. The obstructions are method-specific and isolate
  the missing prime-divisor lemma; they do not disprove infinitude.

**Final conclusion:** the exact obstruction to the direct odd-seed
construction is the finite set of prime divisors of \(2^n-k_0\),
combined with the growing requirement \(p\equiv1\pmod{X(n)}\). A proof
of infinitude for some odd \(k_0\) would require a new unconditional
prime-supply theorem for those divisors; CRT, Dirichlet, algebraic
factorization, and recursion alone do not provide it.
