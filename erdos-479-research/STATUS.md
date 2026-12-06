# Erdős Problem 479 — Research Status

**Overall Status:** `PARTIAL RESULTS`

**Last Updated:** 2026-12-06 (Cycle 3 — Verification & Audit)

## Current Theorem Status
- **Target Theorem (`erdos_479`):** `OPEN` for general $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$.
- **Lean Toolchain (`ProofGen`):** `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`), full `lake build` exited `0` (6516 jobs).
- **Axiom Footprint (`#print axioms`):** Verified `[propext, Classical.choice, Quot.sound]` (or subset) across all 24 theorems in `ProofGen.Erdos479`; zero `sorryAx`, zero custom axioms.

## New Proved & Formalized Lemmas
- `erdos_479_known_infinite` (`Main.lean`): unified infinitude for $k \in \{0, -1\} \cup \{2^i : i \ge 1\} \cup \{-2^i : i \ge 1\}$.
- `erdos_479_non_trivial` / `exists_gt_one_mem_A` (`LocalObstructions.lean`): $\forall k \neq 1, \exists n > 1, n \in A(k)$ (including verified witness $4700063497 \in A(3)$).
- `adjoin_prime_of_dvd` & `adjoin_coprime_of_dvd` (`PrimeAdjoining.lean`): general Track 1 extension without assuming $\gcd(k, n) = 1$.
- `odd_prime_pow_dvd_k_pow_pred_sub_one` & `finite_mem_A_of_primeFactors_subset` (`StructuralTheorems.lean`): $p^a \mid n \in A(k) \implies p^a \mid k^{p-1} - 1$ for odd $p$, forcing finiteness of $\{n \in A(k) : \operatorname{primeFactors}(n) \subseteq S\}$ for any finite prime set $S$ when $k \notin \{-1, 0, 1\}$.
- `finite_fixed_cofactor_prime_of_not_two_pow` (`StructuralTheorems.lean`): fixed-cofactor $n = M p$ cannot produce infinitely many solutions for any $k \neq 2^i$.
- `zero_not_mem_solutionSet`, `solutionSet_eq_A`, `mem_A_one_iff`, `erdos479Statement_iff` (`Statement.lean`).

## Computational Results and Bounds
- Exhaustive Python scan up to $N = 200{,}000$ for $k \in [-30, 30] \setminus \{1\}$ (`baseline_scan.json`, 0.62s) and $N = 500{,}000$ (`explore_patterns.json`).
- Counterexamples verified against over-strong conjectures (`946` for bare $2^n + 2$, `1030` for $k = -6$, `16394` for $k = -10$, `Extras = {2, 3, 59}` for direct Zsigmondy CRT).

## Approaches Rejected and Why
- Pure $p$-power towers $p^m u$ ($k \notin \{-1, 0, 1\}$): ruled out by $p^a \mid k^{p-1} - 1$ (and $p$-adic convergence to $\omega(2^u)$).
- Fixed-cofactor $n = M p$ ($k \neq 2^i$): ruled out by $p \mid 2^M - k \neq 0$.
- Bare recursive map $n \mapsto 2^n - k$: fails at $n = 946$ ($k = -2$), $1030$ ($k = -6$), $16394$ ($k = -10$).
- Carmichael $\lambda(n) \mid n - c$: forces $n \mid 2^c - k$, impossible for large $n$ when $k \neq 2^c$.
- Direct Zsigmondy CRT on preselected primes: uncontrolled discrete logs $r_j$ and extra prime factors in CRT moduli.

## Remaining Mathematical Bottleneck
- For fixed $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$, no known unconditional mechanism forces $2^n - k$ to produce a new prime factor $p \nmid n$ lying in the required residue class $k^p \equiv k \pmod n$ (or constructs squarefree $n = \prod p_j$ matching $n/p_j \equiv \operatorname{ind}_2(k) \pmod{\operatorname{ord}_{p_j}(2)}$ without uncontrolled extra prime factors).

## Open Reviewer Objections
- None on the proved & formalized results (`Cycle 3` independent referee verdict: accurate classification, zero unproved assumptions). Final adversarial Lean auditor report pending integration.

## Next Research Directions
- Investigate quantitative lower bounds / counting functions for $A(2^i)$ ($i \ge 2$) and $A(-2^i)$ ($i \ge 2$).
- Study conditional proofs of Erdős 479 under GRH / Artin-type hypotheses or Elliott–Halberstam-type assumptions, and test whether $|A(k)| \ge 3$ holds unconditionally for all $k \neq 1$.
