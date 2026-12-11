# Phase 8 — Direct Prime & Composite Divisor Supply (`Track E`)

## 1. Prime-Adjoining Route (`n ↦ n * p`)

By `adjoin_prime_of_dvd` (`PrimeAdjoining.lean`) and `pow_modEq_self_mem_A_iff_orderOf` (`MultiPrimeExtensions.lean`), for $n \in A(k_0)$ and odd prime $p \nmid n$:
$$n \cdot p \in A(k_0) \iff p \mid 2^n - k_0 \quad\land\quad X(n) \mid p - 1,$$
where $X(n) = \mathrm{outsideOrderIndex}(n) = \mathrm{ord}_{\mathrm{oddPart}(n)}(k_0)$.

Phase 8 proved two new structural theorems in [Phase8SeedAndObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase8SeedAndObstructions.lean):
1. **`outsideOrderIndex_mul_prime_eq_lcm`**:
   Whenever $n, n p \in A(k_0)$ ($p \nmid 2n$ prime),
   $$X(np) = \mathrm{lcm}\bigl(X(n),\; \mathrm{ord}_p(k_0)\bigr).$$
2. **`dead_end_prime_adjoin_examples`**:
   Universal 1-step prime-adjoining (`∀ n ∈ A(k_0), ∃ p ∤ n, n p ∈ A(k_0)`) is **false**, with machine-verified dead ends across top candidates:
   - $k_0 = 12$: $n \in \{2, 4, 5\}$ (all three smallest solutions $> 1$ have zero adjoinable primes);
   - $k_0 = -26$: $n = 7$ ($X(7) = 3$, $2^7 + 26 = 2 \cdot 7 \cdot 11$, $11 \equiv 2 \pmod 3$);
   - $k_0 = 18$: $n = 14$ ($X(14) = 3$, $2^{14} - 18 = 2 \cdot 7^2 \cdot 167$, $167 \equiv 2 \pmod 3$);
   - $k_0 = 53$: $n = 15$ ($X(15) = 4$, $2^{15} - 53 = 3^2 \cdot 5 \cdot 727$, $727 \equiv 3 \pmod 4$).

---

## 2. Composite-Adjoining & Pre-Seed Cofactor Unboundedness

### Pre-Seed Repair (`M ↦ M * p^e`, $M$ not required in $A(k_0)$)
Phase 8 tested whether dropping $M \in A(k_0)$ allows a non-solution cofactor $M$ to be repaired by adjoining one prime power $p^e$ ($p \nmid 2M$). **`preseed_cofactor_orderOf_k_dvd_outsideOrderIndex`** and **`finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`** prove this still cannot bypass unbounded `outsideOrderIndex`:
- Any $M \cdot p^e \in A(k_0)$ ($p \nmid 2M, e \ge 1$) forces $\mathrm{ord}_q(k_0) \mid X(M)$ for all odd primes $q \mid M$, $\mathrm{oddPart}(M) \mid k_0^{X(M)} - 1$, $2^{v_2(M)} \mid k_0$, and $p \mid 2^M - k_0$.
- Consequently, for all $k_0 \in K_{\mathrm{remaining}}$ (indeed all $k_0 \notin \{-1, 0, 1\} \cup \{2^i\}$) and every $B$, $\{M \cdot p^e \in A(k_0) : X(M) \le B\}$ is **finite**.

### Anchored 2-Prime Composite Route (`anchored_reciprocal_two_implies_infinite`)
For even $k_0 \ne 0$, **`even_mem_A_two`** proves $2 \in A(k_0)$ with $X(2) = 1$, removing the anchor modulus completely (`anchored_reciprocal_two_implies_infinite`):
$$\Bigl(\forall B,\; \exists p \ne q,\; B < p \land 2 < p \land 2 < q \land p \mid 2^{2q} - k_0 \land q \mid 2^{2p} - k_0\Bigr) \Longrightarrow \bigl(\mathrm{solutionSet}\; k_0\bigr).\mathrm{Infinite}.$$

---

## 3. Mathlib Prime-Existence Audit & Precise Unresolved Obstruction

- **Available in Mathlib v4.36.0**: `Nat.exists_infinite_primes` (Euclid) and `Nat.exists_prime_gt_modEq_one` (elementary cyclotomic proof of infinitely many primes $p \equiv 1 \pmod m$, used in `erdos_479_two_pow`). Full Dirichlet's theorem in general residue classes is not needed for $p \equiv 1 \pmod m$, and `NegTwoPow.lean` proves Bang's theorem (`exists_prime_orderOf_two_eq`) for $\Phi_N(2)$.
- **Why Mathlib / elementary prime theorems do not close $K_{\mathrm{remaining}}$**:
  For $k_0 \in K_{\mathrm{remaining}}$, $2^n - k_0$ is non-cyclotomic ($k_0 \ne \pm 2^i$). Any local-to-global CRT construction $n = 2^a \prod_{i=1}^r p_i^{e_i}$ requires simultaneous satisfaction of $n \equiv t_i \pmod{\mathrm{ord}_{p_i}(2)}$ where $2^{t_i} \equiv k_0 \pmod{p_i}$, coupling $n$ nonlinearly in both base modulus and exponent. No known unconditional theorem produces arbitrarily large primes $p \mid 2^n - k_0$ satisfying $p \equiv 1 \pmod{X(n)}$ (or reciprocal pairs $p \mid 2^{2q} - k_0 \land q \mid 2^{2p} - k_0$).
