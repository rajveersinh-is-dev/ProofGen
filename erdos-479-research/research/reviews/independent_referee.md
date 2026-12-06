# Independent Mathematical Referee Report — Erdős Problem 479

**Referee:** Agent I2 (`opencode/iceman-free`, Cycle 3 independent mathematical referee; full session log in `erdos-479-research/agent_outputs/cycle3_independent_referee.md`).

**Scope:** Independent source-level reconstruction and verification of `ProofGen/Erdos479/{Statement,PrimeAdjoining,LocalObstructions,SpecialCases,NegTwoPow,StructuralTheorems,Main}.lean` and `research/literature_review.md`.

## Summary of Referee Reconstruction & Findings

1. **Prime-Adjoining Lemma (`adjoin_prime_of_dvd`, `adjoin_coprime_of_dvd`):**
   - Verified without assuming $\gcd(k, n) = 1$: coprimality is only needed between $n$ and $p$ ($p \nmid n$). Modulo $n$ uses $(2^n)^p \equiv k^p \equiv k \pmod n$; modulo $p$ uses Fermat's Little Theorem $(2^n)^p \equiv 2^n \equiv k \pmod p$.
2. **Global Valuation Bound & Finite-Prime-Support Barrier (`odd_prime_pow_dvd_k_pow_pred_sub_one`, `finite_mem_A_of_primeFactors_subset`):**
   - Verified cleanly: for odd prime $p$ and $p^a \mid n \in A(k)$, $\varphi(p^a) = p^{a-1}(p-1) \mid n(p-1)$ implies $k^{p-1} \equiv (2^n)^{p-1} \equiv 1 \pmod{p^a}$. Combined with $2^a \mid k$ at $p = 2$, every $n \in A(k)$ supported on a finite prime set $S$ is bounded by $|k| \cdot \prod_{p \in S \setminus \{2\}} |k^{p-1} - 1|$ whenever $k \notin \{-1, 0, 1\}$.
   - Boundary cases $k = -1, 0, 1$ are explicitly and properly excluded.
3. **Fixed-Cofactor Barrier (`finite_fixed_cofactor_prime_of_not_two_pow`):**
   - Verified cleanly: for $k \notin \{2^i : i \ge 0\}$, any prime $p$ with $Mp \in A(k)$ divides $2^M - k \neq 0$, bounding $p \le |2^M - k|$.
4. **Universal Non-Triviality (`exists_gt_one_mem_A`):**
   - Verified across all cases: $k$ even ($n = 2$), $k$ odd $\notin \{1, 3\}$ ($p = \mathrm{minFac}(|2 - k|)$), and $k = 3$ ($n = 4700063497 = 19 \cdot 47 \cdot 5263229$ via explicit modular congruences).
5. **Known Infinite Families (`erdos_479_known_infinite`):**
   - $k = 0$, $k = 2$, $k = -1$, $k = 2^i$ ($i \ge 1$ via `Nat.exists_prime_gt_modEq_one`), and $k = -2^i$ ($i \ge 1$ via Bang's theorem).

## Referee Verdict

**APPROVED — ACCURATE CLASSIFICATION (`PARTIAL RESULTS`):**
- Zero unproved conjectures or hidden assumptions appear in any proved theorem.
- The target conjecture `erdos_479` is faithfully preserved (`Erdos479Statement` + `erdos479Statement_iff`) and accurately classified as **OPEN** outside $k \in \{0, -1, 2^i, -2^i : i \ge 1\}$.
- Note from referee: source-level audit did not itself execute `lake build` or `#print axioms`; both were independently executed by the orchestrator (`lake build` exit `0`, 6516 jobs; `AxiomAudit.lean` exit `0` confirming `[propext, Classical.choice, Quot.sound]` only).
