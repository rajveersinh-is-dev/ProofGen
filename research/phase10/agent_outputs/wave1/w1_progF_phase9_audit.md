Auditing Phase 9 for Erdős 479 — inspecting all eight source files and tracing the nine named theorems for hidden hypotheses, casts, and circularity.
I've read the eight listed files; now tracing the imported definitions (`outsideOrderIndex`, `oddPart`) and checking for forbidden placeholders or hidden dependencies.
`lake build` succeeded (8246 jobs). Now running an axiom audit on the nine theorems and scanning the build log for any `sorry` warnings.
# Phase 9 Auditor Report — ProofGen Erdős Problem 479

## (1) Precise research question

The audited question is not directly “prove Erdős Problem 479.” It is the narrower formal audit question:

> For the nine specified declarations, do the Lean statements say exactly what their documentation claims, without hidden hypotheses, unintended coercions, vacuity, weakening, or circularity; and what do they establish—or still leave open—toward  
> \[
> \forall k\ne 1,\quad \{n:(2:\mathbb Z)^n\equiv k \pmod n\}\text{ is infinite}?
> \]

In particular:

1. Does infinitude of \(A_k\) exactly correspond to unboundedness of `outsideOrderIndex` for \(k\notin\{-1,0,1\}\)?
2. Do unbounded anchored reciprocal prime pairs at anchor \(2\) imply infinitude?
3. Are there unconditionally infinitely many “admissible smaller primes” \(p\) satisfying  
   \(\operatorname{ord}_p(k)=\operatorname{ord}_p(4)\) and \(p\nmid k\)?
4. Is \(r\mid 4^x-k\) exactly a discrete-logarithm condition modulo an odd prime \(r\)?
5. Is the proposed four-prime supply condition genuinely equivalent to the reciprocal-pair hypothesis, after excluding \(k=4^i\)?
6. Does the growth bound \(p\le 2^{\operatorname{ord}_p(4)}+1\) follow as stated?
7. Does a preseed/cofactor membership really pin the multiplying prime power to a unique residue class modulo `outsideOrderIndex M`?

A global machine check was also performed:

- Command: `lake build`
- Result: **Build completed successfully (8246 jobs)**.
- No `declaration uses 'sorry'` warnings were found in the build output.
- An external axiom-audit file importing the relevant modules and applying `#print axioms` to all nine declarations showed that each depends only on:
  \[
  [\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}].
  \]
- Linter warnings in the audited files are stylistic/flexible-tactic/unused-variable warnings, including the unused `hpM` and `he` hypotheses in `preseed_cofactor_residue_pinning`; they are not soundness errors.

---

## (2) Definitions and assumptions used

### Core Erdős 479 definitions

In `ProofGen/Erdos479/Statement.lean`:

- `solutionSet k` at lines 30–31:
  \[
  \{n:\mathbb N\mid (2:\mathbb Z)^n\equiv k \pmod{(n:\mathbb Z)}\}.
  \]
- \(A(k)\), through `A k` at lines 34–35:
  \[
  \{n:\mathbb N\mid 0<n\land (n:\mathbb Z)\mid (2:\mathbb Z)^n-k\}.
  \]
- The exact target is stored at lines 42–47, and `solutionSet_eq_A`, lines 61–73, proves
  \[
  \texttt{solutionSet }k=A(k)\qquad(k\ne1).
  \]
  The exclusion matters because for \(k=1\), \(0\in\texttt{solutionSet }1\) under modulo \(0\), whereas \(0\notin A(1)\).

### Order-index definitions

These definitions are imported rather than located in the eight principal files:

- `oddPart n = n / 2^(n.factorization 2)`  
  `ProofGen/Erdos479/MultiPrimeExtensions.lean:215-216`.
- `oddPrimeSupport n = n.primeFactors.filter (· ≠ 2)`  
  `ProofGen/Erdos479/BoundedSupport.lean:41-42`.
- `oddPrimeOrderLcm n = (oddPrimeSupport n).lcm (fun p => orderOf (2 : ZMod p))`  
  `ProofGen/Erdos479/OrderLiftingAndShift.lean:101-102`.
- `outsideOrderIndex n = oddPrimeOrderLcm n / Nat.gcd (oddPrimeOrderLcm n) n`  
  `ProofGen/Erdos479/OrderLiftingAndShift.lean:109-110`.

Thus, informally,
\[
X(n)=\frac{\operatorname{lcm}_{p\mid n,\ p\ \mathrm{odd}}\operatorname{ord}_p(2)}
{\gcd\!\left(\operatorname{lcm}_{p\mid n,\ p\ \mathrm{odd}}\operatorname{ord}_p(2),n\right)}.
\]

For \(n=1\) or a power of \(2\), the odd support is empty, the lcm is \(1\), and \(X(n)=1\).

### Reciprocal-pair definitions

In `ProofGen/Erdos479/Phase9ReciprocalOrders.lean`:

- `ReciprocalTwoPair k B`, lines 64–66, requires distinct odd primes \(p,q\), with \(B<p\), but no direct lower bound \(B<q\), satisfying
  \[
  p\mid 2^{2q}-k,\qquad q\mid 2^{2p}-k.
  \]
- `ReciprocalTwoHypothesis k`, lines 69–70, is \(\forall B,\ \texttt{ReciprocalTwoPair }k\ B\).

### Admissible primes and prime supply

In `ProofGen/Erdos479/Phase9PrimePairConstruction.lean`:

- `admissibleFourPrimes k`, lines 40–41:
  \[
  \{p\mid p\text{ prime},\ 2<p,\ (p:\mathbb Z)\nmid k,\
  \operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}.
  \]
  Here `(k : ZMod p)` is the integer cast of \(k\), while `(4 : ZMod p)` is the ring literal \(4\) in `ZMod p`.

- `ReciprocalFourPrimeSupply k`, lines 468–472:
  for every \(B\), there are \(p<q\), an integer \(a<\operatorname{ord}_p(4)\), such that
  \[
  B<p,\quad p,q\text{ prime},\quad 2<p,\quad
  4^a\equiv k\pmod p,\quad q\mid4^p-k,\quad
  q\equiv a\pmod{\operatorname{ord}_p(4)}.
  \]
  The forward condition \(p\mid4^q-k\) is encoded through the discrete-logarithm equivalence, rather than being written as a separate conjunct in the definition.

---

## (3) Complete mathematical audit / findings

### 3.1 `infinite_A_iff_unbounded_outsideOrderIndex`

**Location:** `ProofGen/Erdos479/Phase6LiftingDichotomy.lean:342-360`.

Exact form:
```lean
theorem infinite_A_iff_unbounded_outsideOrderIndex {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    (A k).Infinite ↔ ∀ B : ℕ, ∃ n ∈ A k, B < outsideOrderIndex n
```

**Verdict: PASS as formalized.**

- The forward direction uses `finite_mem_A_of_outsideOrderIndex_le`, lines 303–337. For \(k\notin\{-1,0,1\}\), every \(C\ge1\) satisfies \(k^C-1\ne0\); hence
  \[
  2^{v_2(n)}\mid k,\qquad
  \operatorname{oddPart}(n)\mid k^{X(n)}-1
  \]
  give an explicit finite bound on all \(n\in A_k\) with \(X(n)\le B\).
- The reverse direction is also correctly proved. Given \(M\), it takes
  \[
  B=\sup_{n\le M}X(n)
  \]
  over `Finset.Iic M` and chooses \(n\in A_k\) with \(B<X(n)\). Such an \(n\) cannot satisfy \(n\le M\), proving unboundedness in \(\mathbb N\).
- No parity, primality, non-power-of-two, or other hidden assumptions are present.
- The three exclusions are explicit. They are needed by the given finiteness argument: for general \(C\), \(k^C-1\ne0\) is derived from \(k\notin\{-1,0,1\}\).
- The \(B=0\) case is not vacuous in an unsound way: the proof shows \(X(n)>0\) for \(n\in A_k\), so \(X(n)\le0\) has no solutions.

**Interpretive limitation:** this is an equivalence/reduction, not a proof that \(X(n)\) is unbounded for any remaining \(k\).

---

### 3.2 `anchored_reciprocal_two_implies_infinite`

**Location:** `ProofGen/Erdos479/Phase8SeedAndObstructions.lean:364-412`.

Exact form:
```lean
theorem anchored_reciprocal_two_implies_infinite {k : ℤ}
    (hk_even : Even k) (_hk0 : k ≠ 0)
    (hrec : ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
      2 < p ∧ 2 < q ∧
      (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - k ∧
      (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - k) :
    (solutionSet k).Infinite
```

**Verdict: PASS as a conditional bridge.**

- From \(p\mid2^{2q}-k\) and \(q\mid2^{2p}-k\), the proof derives
  \[
  p\mid2^{2pq}-k,\qquad q\mid2^{2pq}-k
  \]
  by raising to the \(p\)-th and \(q\)-th powers in `ZMod p` and `ZMod q`, using `ZMod.pow_card`.
- Evenness of \(k\) gives \(2\mid2^{2pq}-k\).
- Distinctness gives coprimality of \(2,p,q\), hence
  \[
  2pq\in A_k
  \]
  by coprime product divisibility.
- Although only \(B<p\) is assumed, \(B<p\le2pq\), so the constructed elements are unbounded.
- Conversion from `solutionSet k` to `A k` is legitimate because evenness implies \(k\ne1\), invoking `solutionSet_eq_A`.
- `_hk0` is explicitly present but unused. Mathematically it is redundant in context: for \(k=0\), the reciprocal hypothesis itself is impossible for odd primes \(p>2\), since \(p\mid2^{2q}\) would force \(p=2\). This does not weaken the theorem for its intended domain \(k\) even and nonzero, but the hypothesis is not sharp.
- No circularity: the proof directly constructs elements of \(A_k\); it does not assume infinitude.

---

### 3.3 `admissibleFourPrimes_infinite`

**Location:** `ProofGen/Erdos479/Phase9PrimePairConstruction.lean:111-380`, with the set defined at lines 40–41.

Exact form:
```lean
theorem admissibleFourPrimes_infinite {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    (admissibleFourPrimes k).Infinite
```

**Verdict: PASS, with reliance on Mathlib’s Dirichlet theorem.**

This is the most elaborate audited proof. For arbitrary \(B\), it constructs a prime \(p>B\) in `admissibleFourPrimes k`.

The proof strategy is mathematically coherent:

1. Put \(c=1-4k\), \(a=v_2(|k|)\), and choose a large modulus \(M\) assembled from the odd prime powers dividing \(c\), with a one-higher exponent, times the corresponding \(r-1\) factors.
2. Use Dirichlet’s theorem at `Nat.forall_exists_prime_gt_and_zmodEq`, line 137, to obtain a prime
   \[
   q\equiv-1\pmod M
   \]
   larger than an explicitly chosen bound involving \(D=2^a|c|\), \(|k|\), \(a\), and \(B\).
3. Show \(2^a\mid4^q-k\) from the exact 2-adic valuation of \(k\).
4. Show \(|c|\mid4^q-k\) prime-power by prime-power using Euler’s theorem:
   \[
   4^{r^e(r-1)}\equiv1\pmod{r^{e+1}}.
   \]
   The auxiliary lemmas at lines 45–106 handle the exact lifting from \(q+1\).
5. Combine these to write \(4^q-k=D\,N_q\) with \(N_q>1\).
6. Prove every prime divisor \(p\) of \(N_q\) exceeds \(B_1\ge B\):
   - \(p=2\) is excluded by exact 2-adic valuation of \(k\);
   - an odd \(p\le B_1\) would force one higher power of \(p\) to divide \(4^q-k\) than is compatible with the exact exponent in \(c\).
7. Prove \(N_q\not\equiv1\pmod q\), using \(4^q\equiv4\pmod q\) and a bound ensuring \(4-k-D\ne0\) but is too small for \(q\) to divide it. Therefore some prime divisor \(p\mid N_q\) satisfies \(p\not\equiv1\pmod q\).
8. Since \(\operatorname{ord}_p(4)\mid p-1\), \(q\nmid p-1\) implies
   \(\gcd(\operatorname{ord}_p(4),q)=1\).
9. From \(4^q\equiv k\pmod p\), the order formula gives
   \[
   \operatorname{ord}_p(k)=\operatorname{ord}_p(4).
   \]
   Also \(p\nmid k\) follows from \(p\mid4^q-k\) and \(p\) odd.

Cast-sensitive points were checked:

- `q ≡ -1 [ZMOD M]` is correctly converted to \(M\mid q+1\) in lines 141–145.
- Natural subtraction \(p-1\) is only converted to \((p:\mathbb Z)-1\) where primality gives \(p\ge2\).
- `Nat.cast`/`Int.natAbs` conversions for \(D\), \(c\), and \(4^q-k\) are explicit and kernel-checked.

**Important scope limitation:** this proves infinitude of admissible *smaller-prime candidates* \(p\). It does **not** prove the supply condition
\[
\exists q>p,\qquad q\mid4^p-k,\quad q\equiv a_p\pmod{\operatorname{ord}_p(4)},
\]
and therefore does not, by itself, construct reciprocal pairs.

---

### 3.4 `admissibleFourPrimes_infinite_iff`

**Location:** `ProofGen/Erdos479/Phase9PrimePairConstruction.lean:383-461`.

Exact form:
```lean
theorem admissibleFourPrimes_infinite_iff (k : ℤ) :
    (admissibleFourPrimes k).Infinite ↔ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1
```

**Verdict: PASS.**

- If \(k\ne0,1,-1\), infinitude is exactly the previous theorem.
- If \(k=0\), the set is empty because the defining condition \(\neg(p:\mathbb Z)\mid0\) is always false.
- If \(k=1\), every admissible \(p\) satisfies \(\operatorname{ord}_p(4)=1\), hence \(4\equiv1\pmod p\), so \(p\mid3\) and \(p=3\). The proof shows inclusion in \(\{3\}\), enough for finiteness.
- If \(k=-1\), \(\operatorname{ord}_p(-1)=2\) for odd \(p\), so \(\operatorname{ord}_p(4)=2\), hence \(p\mid4^2-1=15\). The case \(p=3\) is excluded because \(\operatorname{ord}_3(4)=1\); therefore \(p=5\). The proof shows inclusion in \(\{5\}\).

There are no hidden hypotheses. This characterization is sharp for the defined set.

---

### 3.5 `four_pow_sub_dvd_iff_discreteLog`

**Location:** `ProofGen/Erdos479/Phase9ReciprocalOrders.lean:352-385`.

Exact form:
```lean
theorem four_pow_sub_dvd_iff_discreteLog {k : ℤ} {r x : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) :
    ((r : ℤ) ∣ (4 : ℤ) ^ x - k) ↔
      ¬ (r : ℤ) ∣ k ∧
      orderOf (k : ZMod r) ∣ orderOf (4 : ZMod r) ∧
      ∃ a : ℕ, a < orderOf (4 : ZMod r) ∧
        (4 : ZMod r) ^ a = (k : ZMod r) ∧
        x ≡ a [MOD orderOf (4 : ZMod r)]
```

**Verdict: PASS; this is one of the cleanest statements in the audit.**

- Forward: from \(4^x\equiv k\pmod r\), take \(a=x\bmod d\), where \(d=\operatorname{ord}_r(4)\). Then \(4^a=k\) in `ZMod r`.
- \(r\nmid k\) follows because \(r\nmid4^x\) for odd prime \(r\).
- \(\operatorname{ord}_r(k)\mid\operatorname{ord}_r(4)\) follows from \(k\equiv4^x\).
- Reverse: the first two conjuncts are ignored, correctly, because the existence of \(a<d\) with \(4^a=k\) and \(x\equiv a\pmod d\) already implies \(4^x=k\) in `ZMod r`.
- The odd-prime hypothesis is essential: for \(r=2\), \(d=\operatorname{ord}_2(4)=0\), the bounded-exponent existential is empty, while the divisibility can hold.
- No restriction such as \(k\ne0\), \(x>0\), or \(r\nmid k\) is hidden; the \(r\nmid k\) condition is part of the proved equivalence.

The nearby cyclic-group discrete-log existence lemma at lines 235–346 is not needed for this equivalence proof as written; the main iff uses the elementary reduction \(a=x\bmod d\) and the two direct helper lemmas at lines 194–214.

---

### 3.6 `reciprocalFourPrimeSupply_iff_reciprocalTwoHypothesis`

**Location:** `ProofGen/Erdos479/Phase9PrimePairConstruction.lean:505-541`; definition at lines 468–472.

Exact form:
```lean
theorem reciprocalFourPrimeSupply_iff_reciprocalTwoHypothesis {k : ℤ}
    (hk4 : ∀ i : ℕ, k ≠ (4 : ℤ) ^ i) :
    ReciprocalFourPrimeSupply k ↔ ReciprocalTwoHypothesis k
```

**Verdict: PASS as formalized, with the explicit \(k\ne4^i\) restriction doing real work in the reverse normalization.**

Forward supply \(\Rightarrow\) reciprocal pair:

- The supply provides \(p<q\), \(4^a\equiv k\pmod p\), \(q\equiv a\pmod{\operatorname{ord}_p(4)}\), and \(q\mid4^p-k\).
- The discrete-log iff gives \(p\mid4^q-k\).
- Since \((4:\mathbb Z)^x=(2:\mathbb Z)^{2x}\), these become
  \[
  p\mid2^{2q}-k,\qquad q\mid2^{2p}-k.
  \]
- This direction is unconditional; it is proved separately at lines 475–501.

Reverse reciprocal pair \(\Rightarrow\) supply:

- Given \(B\), the proof applies the reciprocal hypothesis not merely at \(B\), but at
  \[
  B_1=\max(B,4^B+|k|).
  \]
- It then splits into \(p<q\) and \(q<p\) cases. In the second case the pair is swapped, so the smaller prime becomes the existential “small” prime in the supply definition.
- To show that the larger prime also exceeds \(B\), it uses
  \[
  p\le |4^q-k|\le4^B+|k|
  \]
  in the case \(q\le B\), contradicting \(B_1<p\).
- This step requires \(4^q-k\ne0\), equivalently \(k\ne4^q\) for the particular \(q\). The global hypothesis `hk4` supplies this.

Hence `hk4` is not a hidden hypothesis; it is explicit and is used exactly at the ordering-normalization step.

**Boundary caution:** the iff must not be cited for \(k=4^i\). In particular, `reciprocalTwoHypothesis_four` at lines 557–611 proves the reciprocal hypothesis for \(k=4\), but that does not imply `ReciprocalFourPrimeSupply 4` through this theorem.

---

### 3.7 `reciprocalFourPrimeSupply_implies_infinite`

**Location:** `ProofGen/Erdos479/Phase9PrimePairConstruction.lean:545-549`.

Exact form:
```lean
theorem reciprocalFourPrimeSupply_implies_infinite {k : ℤ}
    (hk_even : Even k) (hk0 : k ≠ 0)
    (hs : ReciprocalFourPrimeSupply k) :
    (solutionSet k).Infinite
```

**Verdict: PASS as a composition of previously audited bridges.**

- Supply implies reciprocal-two hypothesis unconditionally.
- `reciprocalTwoHypothesis_implies_infinite`, `Phase9ReciprocalOrders.lean:115-118`, applies the anchored theorem from Phase 8.
- Evenness and \(k\ne0\) are explicit.
- `hk0` is again redundant given an even \(k\) and the impossibility of the supply/reciprocal antecedent at \(k=0\), but it causes no logical problem.

This theorem does **not** establish the supply hypothesis for any general remaining \(k\). Its strength is exactly the strength of its antecedent.

---

### 3.8 `prime_le_two_pow_orderOf_four_add_one`

**Location:** `ProofGen/Erdos479/Phase9ReciprocalOrders.lean:449-474`.

Exact form:
```lean
theorem prime_le_two_pow_orderOf_four_add_one {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    p ≤ 2 ^ orderOf (4 : ZMod p) + 1
```

**Verdict: PASS.**

Let \(d=\operatorname{ord}_p(4)\). Then
\[
2^{2d}=(2^2)^d=4^d\equiv1\pmod p,
\]
so
\[
p\mid2^{2d}-1=(2^d-1)(2^d+1).
\]
Since \(p\) is prime, it divides one factor. Positivity of \(2^d-1\) uses \(d>0\), proved from \(4\ne0\) in `ZMod p\). Hence
\[
p\le2^d+1.
\]

Audit notes:

- The odd-prime assumption is used for the helper that \(4\) is a unit modulo \(p\) and for \(d>0\); the statement is not asserted for \(p=2\).
- Natural subtraction in \(2^{2d}-1\) and \(2^d-1\) is handled with explicit positivity/cast facts.
- The word “sharp” in the docstring is informal. The formal theorem is only the inequality. It is nevertheless tight at least at \(p=3\) (\(d=1\), bound \(3\)) and \(p=5\) (\(d=2\), bound \(5\)) on direct inspection.

The immediate corollary that \(\operatorname{ord}_p(4)\) is unbounded as \(p\to\infty\) is not itself the named theorem, although it follows easily from the bound.

---

### 3.9 `preseed_cofactor_residue_pinning`

**Location:** `ProofGen/Erdos479/Phase9DirectSeed.lean:610-812`.

Exact form:
```lean
theorem preseed_cofactor_residue_pinning {k : ℤ} {M p e : ℕ}
    (hM : 1 ≤ M) (hp : p.Prime) (hpM : ¬ p ∣ 2 * M)
    (he : 1 ≤ e) (hmem : M * p ^ e ∈ A k) :
    orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M ∧
      (∀ r : ℕ, (2 : ZMod (oddPart M)) ^ (M * r) =
          (k : ZMod (oddPart M)) →
        p ^ e ≡ r [MOD outsideOrderIndex M])
```

**Verdict: PASS as a formal conditional pinning theorem; the broader interpretive claim in the docstring is stronger than the formal statement alone.**

Mathematical audit:

- Let \(X=\texttt{outsideOrderIndex }M\).
- The first equality is proved in two directions:
  - \(X\) is a multiple of the exponent needed for \(2^{MX}\equiv1\pmod{\operatorname{oddPart}M}\), using prime-power lifting through `modEq_pow_prime_pow_from_ge` at `TransferAndMultiplicity.lean:83-85`; this gives  
    \(\operatorname{ord}((2\bmod\operatorname{oddPart}M)^M)\mid X\).
  - Each per-prime order
    \[
    \operatorname{ord}_q(2)/\gcd(\operatorname{ord}_q(2),M)
    \]
    divides the order modulo `oddPart M` by projection `oddPart M → q`; taking the lcm and using `lcm_div_gcd_eq` gives \(X\mid\operatorname{ord}((2\bmod\operatorname{oddPart}M)^M)\).
- Membership \(M p^e\in A_k\) gives
  \[
  ((2\bmod\operatorname{oddPart}M)^M)^{p^e}\equiv k
  \pmod{\operatorname{oddPart}M}.
  \]
- If any \(r\) satisfies the same congruence, unit cancellation in the cyclic subgroup generated by \((2\bmod\operatorname{oddPart}M)^M\) gives
  \[
  p^e\equiv r\pmod{\operatorname{ord}((2\bmod\operatorname{oddPart}M)^M)}.
  \]
  Rewriting the order as \(X\) gives the stated pinning.

Qualifications:

- `hpM` and `he` are explicit but unused in the proof; Lean’s unused-variable linter flags both at line 611. The theorem is therefore formally more restrictive than the proof needs. This is not a soundness issue.
- `hp` is used only marginally through positivity of \(p^e\) in an auxiliary order calculation; the pinning argument itself mainly uses membership and coprimality of \(2\) with `oddPart M`.
- The first equality is essentially a general identity for \(M\ge1\), not a consequence peculiar to \(M p^e\in A_k\).
- The formal theorem does not by itself prove the docstring’s global assertion that all “non-reciprocal CRT / \(r\)-prime bypasses” are blocked. It proves a precise residue constraint conditional on the assumed membership. Any global obstruction interpretation requires additional finiteness/primes-in-residue-class arguments not packaged as a separate formal conclusion here.

Degenerate case \(M\) a power of two: `oddPart M = 1`, `ZMod 1` is the zero ring, both sides of the first equality are handled by the proof’s general lcm/projection argument, and congruence modulo \(1\) is trivial. No division-by-zero or `ZMod 0` issue arises because \(M\ge1\) implies `oddPart M > 0`.

---

## (4) Counterexamples and edge cases examined

### Excluded values \(k=0,1,-1\)

- **\(k=0\), `infinite_A_iff...`:** Dropping \(k\ne0\) would make the equivalence false. For \(n=2^t\) with \(t\ge1\),
  \[
  n\mid2^n-0
  \]
  because \(t\le2^t\); hence \(A_0\) is infinite. But \(\operatorname{oddPart}(2^t)=1\) and \(X(2^t)=1\), so \(X\) is bounded. Thus infinitude does not imply unbounded \(X\) at \(k=0\).
- **\(k=1\):** `Statement.lean:76-118` proves \(A(1)=\{1\}\). For admissible primes, the proof shows the set is contained in \(\{3\}\).
- **\(k=-1\):** For admissible primes, the proof shows the set is contained in \(\{5\}\). In particular, the \(p=3\) possibility for \(p\mid15\) is correctly excluded because \(\operatorname{ord}_3(4)=1\ne2=\operatorname{ord}_3(-1)\).
- **\(k=0\), admissible primes:** the set is empty because \(\neg(p:\mathbb Z)\mid0\) is false.

These cases confirm that the different exclusions in the various theorems are meaningful and not interchangeable.

### Powers of two and empty odd support

For \(n=1\) or \(n=2^a\):

- `oddPrimeSupport n = ∅`;
- `oddPrimeOrderLcm n = 1`;
- `outsideOrderIndex n = 1`.

This checks the empty-lcm branch in `orderOf_k_mod_oddPart_eq_outsideOrderIndex` and in residue pinning. The audited proofs handle it without assuming that `oddPart n > 1`.

For `preseed_cofactor_residue_pinning`, \(M=2^a\) gives `oddPart M = 1`; the congruence conclusion is modulo \(1\), hence trivial but valid.

### Bound variable edge cases

- In `infinite_A_iff...`, \(B=0\) is harmless because \(X(n)>0\) for \(n\in A_k\).
- In the reverse direction, \(B\) is the finite supremum of \(X\) on `Finset.Iic M`, including \(0\), so the finite-sup argument is valid even for small \(M\).
- In `anchored_reciprocal_two_implies_infinite`, only \(B<p\) is assumed. The construction still works because \(2pq>p>B\).

### Prime \(2\) exclusions

- The discrete-log iff cannot be extended verbatim to \(r=2\). Counterexample: \(k=0\), \(x=1\), \(r=2\). The divisibility \(2\mid4^1-0\) holds, but \(\operatorname{ord}_2(4)=0\), so no \(a<0\) exists.
- The prime bound proof excludes \(p=2\). The displayed inequality happens to hold at \(p=2\) as equality \(2\le2^0+1\), but the given proof route requires \(4\) to be a unit modulo an odd prime and \(d>0\). This is a proof-domain restriction, not a counterexample to the numerical inequality at \(p=2\).

Equality cases for the odd-prime bound were checked directly:

- \(p=3\): \(\operatorname{ord}_3(4)=1\), bound \(3\).
- \(p=5\): \(\operatorname{ord}_5(4)=2\), bound \(5\).

### Ordering and the \(k=4^i\) exclusion in prime supply

The reverse supply proof must allow both \(p<q\) and \(q<p\) in a reciprocal pair and then swap names. The nontrivial step is proving that the larger prime exceeds the arbitrary bound \(B\).

If \(k=4^q\) for the relevant \(q\), then \(4^q-k=0\); divisibility by \(p\) gives no size bound \(p\le|4^q-k|\). Thus the proof step genuinely fails at \(k=4^i\). This does not prove that the equivalence is false for every \(k=4^i\); it shows why the formal theorem excludes them.

Related boundary: `reciprocalTwoHypothesis_four` is proved unconditionally in `Phase9PrimePairConstruction.lean:557-611`, but the supply iff cannot be applied at \(k=4\) because \(4=4^1\).

### The \(k=-4\) obstruction to universality of reciprocal pairs

In `ProofGen/Erdos479/Phase9Obstructions.lean:104-149`, the project proves that no odd primes \(p,q\) satisfy both
\[
p\mid2^{2q}+4,\qquad q\mid2^{2p}+4,
\]
and therefore `¬ ReciprocalTwoHypothesis (-4)` at lines 145–149.

This is not a counterexample to the conditional anchored theorem. It is a counterexample to any claim that `ReciprocalTwoHypothesis k` holds for all even \(k\ne0\), and it shows that anchor-\(2\) reciprocal pairs cannot be a universal proof route.

### Distinctness \(p\ne q\)

In the anchored construction, distinctness is used for coprimality of \(p\) and \(q\). If \(p=q\), the two divisibilities collapse to a single prime divisibility and do not by themselves give \(p^2\mid2^{2p^2}-k\) through the product-of-coprimes step. The formal hypotheses correctly exclude this.

### Discrete-log edge cases

Checked:

- \(x=0\): reduction modulo \(d\) forces the relevant residue to be consistent with \(4^0=1\).
- \(k\equiv0\pmod r\): both sides fail for odd prime \(r\); left side because \(r\nmid4^x\), right side because \(r\mid k\).
- \(d=1\): represented by \(a=0\); for odd \(r\), \(d>0\), so `x % d` is always available.
- Multiple apparent logarithms: the proof uses \(x\bmod d\) directly, avoiding any need for a separate uniqueness assumption in the iff.

### Residue-pinning edge cases

- \(M=1\): `oddPart M=1`, \(X=1\), congruence modulo \(1\).
- \(M\) a power of two: same degenerate odd-part behavior.
- \(r\) arbitrary: if no \(r\) satisfies the displayed congruence, the ∀\(r\) implication is vacuous, but under `hmem`, \(r=p^e\) is in fact such a witness.
- \(p\mid 2M\) and \(e=0\) are excluded formally even though the proof does not use those hypotheses. This makes the theorem non-sharp as a formal implication, but not unsound.

---

## (5) Sources consulted (exact file paths and line numbers)

All paths are relative to the repository root `C:\Users\davea\OneDrive\Desktop\ProofGen`.

### Requested principal files

1. `ProofGen/Erdos479/Statement.lean`
   - Lines 1–120 read in full.
   - `solutionSet`: 30–31.
   - `A`: 34–35.
   - Target statements and canonical form: 42–50.
   - `solutionSet_eq_A`: 61–73.
   - `mem_A_one_iff`: 76–118.

2. `ProofGen/Erdos479/Phase6LiftingDichotomy.lean`
   - Lines 1–895 read.
   - `lcm_div_gcd_eq`: 126–141.
   - `orderOf_k_mod_oddPart_eq_outsideOrderIndex`: 168–291.
   - `oddPart_dvd_k_pow_outsideOrderIndex_sub_one`: 294–300.
   - `finite_mem_A_of_outsideOrderIndex_le`: 303–337.
   - `infinite_A_iff_unbounded_outsideOrderIndex`: 342–360.

3. `ProofGen/Erdos479/Phase8SeedAndObstructions.lean`
   - Lines 1–958 read.
   - Pre-seed cofactor theorem: 90–202.
   - Finiteness with bounded cofactor index: 208–273.
   - `outsideOrderIndex_mul_prime_eq_lcm`: 278–342.
   - `even_mem_A_two`: 345–359.
   - `anchored_reciprocal_two_implies_infinite`: 364–412.

4. `ProofGen/Erdos479/Phase9ReciprocalOrders.lean`
   - Lines 1–504 read.
   - Unit/order helpers: 42–58.
   - `ReciprocalTwoPair`, `ReciprocalTwoHypothesis`: 64–70.
   - `reciprocalTwo_mem_A`: 73–112.
   - `reciprocalTwoHypothesis_implies_infinite`: 115–118.
   - Generalized \(2^a\)-anchor theorem: 124–189.
   - Discrete-log helpers: 194–346.
   - `four_pow_sub_dvd_iff_discreteLog`: 352–385.
   - Smaller-prime order collapse: 391–412.
   - `prime_le_two_pow_orderOf_four_add_one`: 449–474.

5. `ProofGen/Erdos479/Phase9PrimePairConstruction.lean`
   - Lines 1–613 read.
   - Exact-valuation auxiliary lemmas: 45–106.
   - `admissibleFourPrimes`: 40–41.
   - `admissibleFourPrimes_infinite`: 111–380.
   - `admissibleFourPrimes_infinite_iff`: 383–461.
   - `ReciprocalFourPrimeSupply`: 468–472.
   - Supply \(\Rightarrow\) reciprocal hypothesis: 475–501.
   - Supply iff reciprocal hypothesis: 505–541.
   - Supply \(\Rightarrow\) infinitude: 545–549.
   - `reciprocalTwoHypothesis_four`: 557–611.

Dirichlet input used at line 137:
`Nat.forall_exists_prime_gt_and_zmodEq`.

6. `ProofGen/Erdos479/Phase9DirectSeed.lean`
   - Lines 1–814 read, with emphasis on lines 601–814.
   - `preseed_cofactor_residue_pinning`: 610–814.
   - Residue-pinning proof components: odd-part divisibility 646–747, order-divides-index 748–752, index-divides-order 753–790, equality 791–792, exponent congruence 793–812.

7. `ProofGen/Erdos479/Phase9TransferExtensions.lean`
   - Lines 1–625 inspected.
   - No declaration with any of the nine audited names occurs in this file. It was checked for possible alternative formulations or hidden dependencies affecting the audited statements; none of the nine named theorems is proved there.

8. `ProofGen/Erdos479/Phase9Obstructions.lean`
   - Lines 1–507 inspected, with emphasis on boundary counterexamples.
   - 2-adic refutation of \(R_{-4}\): 104–149.
   - General anchor obstruction: 153–213.
   - These are relevant because they delimit where reciprocal-pair methods cannot be universal.

### Imported definition/helper sources needed to audit casts and meanings

- `ProofGen/Erdos479/MultiPrimeExtensions.lean:215-216` — `oddPart`.
- `ProofGen/Erdos479/BoundedSupport.lean:41-42` — `oddPrimeSupport`.
- `ProofGen/Erdos479/OrderLiftingAndShift.lean:101-110` — `oddPrimeOrderLcm`, `outsideOrderIndex`.
- `ProofGen/Erdos479/TransferAndMultiplicity.lean:83-85` — `modEq_pow_prime_pow_from_ge`, used in residue pinning.

---

## (6) Lean declarations inspected

All are in namespace `ProofGen.Erdos479`.

| Declaration | Location | Signature audited |
|---|---|---|
| `infinite_A_iff_unbounded_outsideOrderIndex` | `Phase6LiftingDichotomy.lean:342` | \(k\ne0,1,-1\Rightarrow ((A k).\mathrm{Infinite}\iff \forall B,\exists n\in A k,\ B<X(n))\) |
| `anchored_reciprocal_two_implies_infinite` | `Phase8SeedAndObstructions.lean:364` | Even \(k\ne0\) plus unbounded anchored reciprocal pairs \(\Rightarrow(\texttt{solutionSet }k).\mathrm{Infinite}\) |
| `admissibleFourPrimes_infinite` | `Phase9PrimePairConstruction.lean:111` | \(k\ne0,1,-1\Rightarrow(\texttt{admissibleFourPrimes }k).\mathrm{Infinite}\) |
| `admissibleFourPrimes_infinite_iff` | `Phase9PrimePairConstruction.lean:383` | Infinitude iff \(k\ne0,1,-1\) |
| `four_pow_sub_dvd_iff_discreteLog` | `Phase9ReciprocalOrders.lean:352` | For odd prime \(r\), \(r\mid4^x-k\) iff non-divisibility, order divisibility, and bounded discrete log with congruence |
| `reciprocalFourPrimeSupply_iff_reciprocalTwoHypothesis` | `Phase9PrimePairConstruction.lean:505` | If \(\forall i,k\ne4^i\), supply iff reciprocal-two hypothesis |
| `reciprocalFourPrimeSupply_implies_infinite` | `Phase9PrimePairConstruction.lean:545` | Even \(k\ne0\) plus supply \(\Rightarrow(\texttt{solutionSet }k).\mathrm{Infinite}\) |
| `prime_le_two_pow_orderOf_four_add_one` | `Phase9ReciprocalOrders.lean:449` | For odd prime \(p\), \(p\le2^{\operatorname{ord}_p(4)}+1\) |
| `preseed_cofactor_residue_pinning` | `Phase9DirectSeed.lean:610` | \(M\ge1\), \(p\) prime not dividing \(2M\), \(e\ge1\), \(Mp^e\in A_k\) \(\Rightarrow\) order equality and residue pinning modulo \(X(M)\) |

Supporting declarations/definitions specifically inspected:

- `solutionSet`, `A`, `solutionSet_eq_A` — `Statement.lean`.
- `finite_mem_A_of_outsideOrderIndex_le`, `orderOf_k_mod_oddPart_eq_outsideOrderIndex`, `oddPart_dvd_k_pow_outsideOrderIndex_sub_one`, `lcm_div_gcd_eq` — `Phase6LiftingDichotomy.lean`.
- `reciprocalTwo_mem_A`, `reciprocalTwoHypothesis_implies_infinite` — `Phase9ReciprocalOrders.lean`.
- `not_dvd_k_of_dvd_four_pow_sub`, `orderOf_k_dvd_orderOf_four_of_dvd` — `Phase9ReciprocalOrders.lean:194-214`.
- `four_discreteLog_unique`, `exists_discreteLog_four_of_orderOf_dvd` — inspected as nearby helpers, though the main discrete-log iff does not depend on the cyclic-group existence proof.
- `four_pow_sub_dvd_of_congr_neg_one`, `four_pow_sub_not_dvd_succ` — `Phase9PrimePairConstruction.lean:45-106`.
- `reciprocalFourPrimeSupply_implies_reciprocalTwoHypothesis` — `Phase9PrimePairConstruction.lean:475-501`.
- `modEq_pow_prime_pow_from_ge` — `TransferAndMultiplicity.lean:83-85`.

Forbidden-placeholder scan: no `sorry`, `admit`, `native_decide`, custom `axiom`, `postulate`, `Unsafe.cast`, or comparable bypass markers were found in the eight requested files. The axiom audit independently confirms that all nine named theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

---

## (7) Remaining gaps

1. **Erdős Problem 479 is not proved by these nine theorems.**  
   The chain establishes reductions and one unconditional prime-supply result for admissible smaller primes, but it does not establish, for general remaining \(k\):
   - unboundedness of `outsideOrderIndex n` for \(n\in A_k\);
   - `ReciprocalTwoHypothesis k`;
   - `ReciprocalFourPrimeSupply k`.

2. **Admissible primes are not yet reciprocal pairs.**  
   `admissibleFourPrimes_infinite` gives infinitely many \(p\) with \(\operatorname{ord}_p(k)=\operatorname{ord}_p(4)\). The missing step is a prime \(q>p\) such that
   \[
   q\mid4^p-k,\qquad q\equiv a_p\pmod{\operatorname{ord}_p(4)},
   \]
   where \(4^{a_p}\equiv k\pmod p\). Dirichlet’s theorem alone, in the form used, does not supply such a \(q\) dividing the specific number \(4^p-k\) in the prescribed residue class.

3. **The supply equivalence is partly a reformulation, not a solution.**  
   For \(k\ne4^i\), `ReciprocalFourPrimeSupply k` is equivalent to `ReciprocalTwoHypothesis k`; this is useful because it isolates the smaller-prime congruence and cross-divisibility conditions, but neither side is proved for the general remaining case.

4. **The \(k=4^i\) boundary is excluded from the supply iff.**  
   This is deliberate and proof-driven. Even though the reciprocal hypothesis is proved for \(k=4\), the equivalence theorem cannot be applied there.

5. **Anchor-\(2\) reciprocal pairs are not universal.**  
   The \(k=-4\) obstruction shows that the reciprocal-two antecedent is false for at least one even nonzero \(k\). Other anchors or non-pair constructions would be needed for such cases; the file also contains a generalized \(2^a\)-anchor bridge, but that is not one of the nine declarations audited here.

6. **Growth of \(\operatorname{ord}_p(4)\) is necessary information, not a construction.**  
   The bound \(p\le2^{\operatorname{ord}_p(4)}+1\) shows that the order must grow as \(p\) grows, but it does not produce the required second prime \(q\) or the reciprocal divisibilities.

7. **Residue pinning is conditional and local.**  
   It proves that if \(Mp^e\in A_k\), then \(p^e\) is constrained modulo \(X(M)\). It does not, as a standalone formal theorem, classify all possible \(M\), prove nonexistence of suitable prime powers in the pinned class, or close the unboundedness problem.

8. **Some hypotheses are non-sharp.**
   - `_hk0` in the anchored theorem is redundant given evenness plus the reciprocal antecedent.
   - `hpM` and `he` in residue pinning are unused.
   These do not create unsoundness, but they mean the formal statements are slightly more restrictive than their proofs require.

9. **Docstring language occasionally exceeds the formal theorem.**
   Examples:
   - “Sharp” for the prime bound is not formalized as an equality/classification theorem.
   - The residue-pinning docstring’s claim about blocking CRT/\(r\)-prime bypasses is an interpretation combining the theorem with other finiteness results, not a separate formal impossibility theorem.

No remaining *formal* gap was found inside the nine named statements themselves: they compile, have only standard axioms, and their formal contents match their names and principal mathematical claims after the qualifications above.

---

## (8) Candid confidence assessment

**Overall confidence: High for the formal audit; low that Phase 9, as captured by these nine declarations, completes Erdős Problem 479.**

- **Very high confidence** in:
  - `four_pow_sub_dvd_iff_discreteLog`;
  - `prime_le_two_pow_orderOf_four_add_one`;
  - `anchored_reciprocal_two_implies_infinite`;
  - `infinite_A_iff_unbounded_outsideOrderIndex`;
  - `reciprocalFourPrimeSupply_iff_reciprocalTwoHypothesis`;
  - `reciprocalFourPrimeSupply_implies_infinite` as a compositional bridge.

  These proofs are comparatively direct, their hypotheses are explicit, and the cast/order manipulations are elementary.

- **High confidence** in:
  - `admissibleFourPrimes_infinite`;
  - `admissibleFourPrimes_infinite_iff`.

  The construction is intricate and uses Dirichlet’s theorem, exact valuations, and several cast-sensitive steps. Nevertheless, the full project builds, the axiom audit is clean, and the mathematical strategy checks out line by line. The main caveat is scope: infinitude of admissible primes is not the same as constructibility of reciprocal pairs.

- **High formal confidence, medium interpretive confidence** in:
  - `preseed_cofactor_residue_pinning`.

  The formal order equality and congruence implication are sound. The broader slogan that this “blocks” all non-reciprocal bypasses goes beyond the isolated theorem and should be treated as a research interpretation rather than a proved global obstruction.

**Bottom line:** I found no hidden weakening, circular proof, unsound cast, or vacuous formulation that invalidates the nine formal statements. The principal risk is over-reading them: together they provide a precise reduction to an unbounded reciprocal/supply problem, plus an unconditional classification of admissible smaller primes, but they do not yet supply the missing second prime in the required congruence and divisibility conditions for the remaining cases of Erdős Problem 479.
