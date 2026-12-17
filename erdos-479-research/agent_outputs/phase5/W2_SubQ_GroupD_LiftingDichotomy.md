**Convention:** A(k) := {n ≥ 2 : k^(n−1) ≡ 1 (mod n)}. This is the only reading under which (1) can hold: for the k^n-based variant, k=3, n=100 satisfies 3^100 ≡ 1 (mod 100), yet ord_25(3)=20 ≠ 4=ord_5(3). For n ∈ A(k), p | n ⇒ p ∤ k.

**[PROVED] Lifting lemma:** for odd p, e ≥ 1, ord_{p^e}(k) = ord_p(k)·p^(s(e)) with 0 ≤ s(e) ≤ e−1; also ord_p(k) | p−1.
*Proof:* ord_{p^e} | ord_{p^{e+1}}; from k^{ord_{p^e}} = 1+p^e t we get (k^{ord_{p^e}})^p ≡ 1 (mod p^{e+1}), so ord_{p^{e+1}} | p·ord_{p^e}; the quotient is a p-power dividing p, hence 1 or p. ∎

**1.** **[PROVED]** Let n ∈ A(k), p^e ‖ n, p odd, e ≥ 1. Then ord_{p^e}(k) | n−1; since p | n, p ∤ n−1, so p ∤ ord_{p^e}(k). The lemma gives s(e)=0, i.e. ord_{p^e}(k) = ord_p(k) | p−1.

**[PROVED]** Hence k^(p−1) ≡ 1 (mod p^e). Logical direction matters: k^(n−1) ≡ 1 is used once (to get ord | n−1); k^(p−1) ≡ 1 is the conclusion, not a hypothesis.

**[PROVED]** Also p^e | k^{ord_p(k)}−1, so e ≤ v_p(k^{ord_p(k)}−1); and v_p(k^{ord_p(k)}−1) ≤ v_p(k^{p−1}−1) by LTE, the difference being v_p((p−1)/ord_p(k)). Thus e ≤ v_p(k^{p−1}−1) − v_p((p−1)/ord_p(k)).

**[PROVED]** k ∉ {−1,0,1} excludes k^{ord_p(k)} = 1 and hence v_p(0)=∞; for |k| ≥ 2, k^m − 1 ≠ 0.

**[PROVED]** Odd p cannot be dropped: for odd k, ord_{2^e}(k) is a 2-power; if n is even it must be odd, hence 1, forcing k ≡ 1 (mod 2^e) and e ≤ v_2(k−1). (If k is even, n is odd.)

**Sharpness [PROVED]:** in general v_p(ord_{p^e}(2)) ≤ v_p(ord_p(2)) + e − 1 = e − 1 (since ord_p(2) | p−1), and equality occurs: p=3 gives ord_3(2)=2, ord_9(2)=6, ord_27(2)=18. On A(k), part 1 gives the stronger v_p(ord_{p^e}(2)) = v_p(ord_p(2)) = 0 for every odd p | n; the excess e−1 is possible off A(k), never on it.

**2.** **[PROVED]** On A(2): ord_{oddPart n}(2) = lcm_{p^a‖n} ord_{p^a}(2) = lcm_p ord_p(2) = Λ(n), hence U(n) = 1 identically there; U carries no information on A(2).

**[REFUTED]** U(n)=1 on A(k) for k ≠ 2: Λ, U are base-2 while A(k), W_k^* are base-k, and part 1 gives ord_{p^e}(k)=ord_p(k), not its base-2 analogue. Concrete counterexample: k=8, n=9 ∈ A(8) (8^8 ≡ 1 mod 9), yet ord_9(2)=6, Λ(9)=2, U(9)=3.

**[PROVED]** For k=2: Λ(n) | n−1, hence gcd(Λ(n),n)=1 and X(n)=Λ(n).

**[PROVED]** For k=2, A(2) infinite ⇒ X unbounded on A(2): if Λ ≤ B, every p | n has ord_p(2) ≤ B, so p | ∏_{m≤B}(2^m−1) (finite set), exponents are bounded by v_p(2^{ord_p(2)}−1), and the 2-part is bounded as above; then A(2) would be finite, contradiction.

**[PROVED]** Thus for k=2 the first disjunct always holds: Tinsel's dichotomy is true, but the W_2^* disjunct is vacuous (never needed).

**[OPEN]** W_2^* = {p odd : p^2 | 2^{ord_p(2)}−1} = {p : p^2 | 2^{p−1}−1} (LTE: v_p(2^{p−1}−1) = v_p(2^{ord_p}−1) + v_p((p−1)/ord_p), last term 0) = the base-2 Wieferich primes. Infinitude is open; only 1093 and 3511 are known.

**[PROVED]** "Occurs in A(k)": if A(k) contains primes, every p ∤ k is in A(k) by Fermat, so the clause is automatic; if A(k) is composite-only, "p ∈ A(k)" is impossible and the clause is ambiguous (p | n? infinitely often?).

**[OPEN]** For k ≠ 2 the dichotomy is not verified: X(n) ≤ B means ∏ q^{max(0,v_q(Λ)−v_q(n))} ≤ B, i.e. Λ | n·B, not Λ ≤ B; the k=2 argument needs Λ | n−1, which fails. The implication "X bounded ⇒ W_k^* infinite" is missing.

**Verdict:** N2 = (1) [PROVED]; N3 for k=2 [PROVED, second disjunct vacuous]; N3 for k ≠ 2 [OPEN], with the base mismatch and the missing bounded-X lemma as the two gaps.
