# Phase 8 — Unresolved Mathematical Obligations

After Phase 8, **Erdős Problem 479 remains OPEN** on
$$K_{\mathrm{remaining}} = \mathbb{Z} \setminus \bigl(\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\}\bigr).$$
No fixed parameter $k_0 \in K_{\mathrm{remaining}}$ has an unconditional proof of $(A(k_0)).\mathrm{Infinite}$. Phase 8 sharpened and collapsed the transfer graph, eliminated pre-seed cofactor repair (`finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`), proved dead-end counterexamples against universal prime-adjoining, and isolated the exact irreducible obligations below.

---

## 1. Primary Unresolved Obligation: First Unconditional Infinite Seed

- **Exact Missing Theorem**:
  $$\exists k_0 \in K_{\mathrm{remaining}},\quad \bigl(A(k_0)\bigr).\mathrm{Infinite}.$$
  Equivalently (by `infinite_A_iff_unbounded_outsideOrderIndex`), for at least one fixed $k_0 \in K_{\mathrm{remaining}}$:
  $$\forall B \in \mathbb{N},\quad \exists n \in A(k_0),\quad B < \mathrm{outsideOrderIndex}(n).$$
- **Smallest Concrete Minimal Gaps Isolated in Phase 8**:
  1. **Even-Base Anchored Reciprocal Pair ($\mathsf{H}_{\mathrm{rec},2}(k_0)$ for even $k_0 \in K_{\mathrm{remaining}}$, e.g. $k_0 \in \{6, -6, 10, -10, 18, -26\}$)**:
     $$\forall B \in \mathbb{N},\; \exists p \ne q > B \text{ odd primes}:\quad p \mid 2^{2q} - k_0 \ \land\ q \mid 2^{2p} - k_0.$$
     Proved sufficient in `anchored_reciprocal_two_implies_infinite` (using $n_0 = 2 \in A(k_0)$ with $X(2) = 1$).
  2. **Odd-Base Reciprocal Pair (`TrackFPairHypothesis k_0` for odd $k_0 \in K_{\mathrm{remaining}}$, e.g. $k_0 \in \{3, 5, -7, 53\}$)**:
     $$\forall B \in \mathbb{N},\; \exists p \ne q > B \text{ odd primes}:\quad p \mid 2^q - k_0 \ \land\ q \mid 2^p - k_0.$$
- **Why Unresolved**: For $k_0 \notin \{\pm 2^i\}$, $2^n - k_0$ is non-cyclotomic, so Bang/Zsigmondy primitive-divisor theorems do not constrain prime divisors $q \mid 2^{2p} - k_0$ or $q \mid 2^p - k_0$ into the required residue class modulo $\mathrm{ord}_p(4)$ or $\mathrm{ord}_p(2)$.
- **What Would Close It**: An unconditional prime-existence or sieve/exponential-divisor theorem producing infinitely many compatible pairs $(p, q)$ or unbounded $X(n)$ for a single fixed $k_0$ (e.g., $k_0 = 18$, $k_0 = -26$, or $k_0 = 53$).

---

## 2. Unbounded Multi-Prime / Carmichael Alignment Without Circularity

- **Exact Missing Lemma**: Producing a non-circular sequence $(s_t, n_t)$ ($n_t \to \infty$ odd) with $n_t \mid 2^{s_t} - k_0$ and $\mathrm{ord}_{n_t}(2) \mid |n_t - s_t|$, or unbounded `GoodBlockStep` / `RecurrenceAlign` steps.
- **Why Unresolved**: `exists_aligned_s_iff_mem_A` proves existential $s$ is equivalent to $n \in A(k_0)$, `finite_carmichael_alignment_fixed_s` blocks fixed $s$, and `preseed_cofactor_orderOf_k_dvd_outsideOrderIndex` forces $X(M) \to \infty$ even for pre-seed cofactors $M \notin A(k_0)$.
- **What Would Close It**: A deterministic construction of composite divisors $n_t \mid 2^{s_t} - k_0$ satisfying $n_t \equiv s_t \pmod{\mathrm{ord}_{n_t}(2)}$ along an explicit sequence $s_t \to \infty$.

---

## 3. Unreachable Parameter Classes in the Transfer Graph

- **Exact Missing Lemmas**:
  1. **Transfer out of $c \equiv 1, 3 \pmod 6$**: `odd_universal_transfer_obstruction` and `three_base_no_nontrivial_power_transfer` prove universal $t \mapsto m t$ ($m > 1$) is impossible for $c = 3$ and constrained on all $t \in A(c)$ for $c \equiv 1, 3 \pmod 6$.
  2. **Negative targets $-(c^m)$ ($m \ge 2$)**: `finite_neg_power_transfer_domain` rules out $t \mapsto m t$ universally, and `even_order_power_transfer_forces_even_m` proves even-base transfers with $m > 1$ always yield $c^m > 0$.
  3. **Direct proof for each remaining $k \in K_{\mathrm{remaining}}$ not in $\bigcup_{k_0} R(k_0)$**: Even after finding a first seed $k_0$, only its reachable orbit $R(k_0)$ propagates via `even_order_power_transfer_infinite` or `odd_order_power_transfer_infinite`; prime bases and $c \equiv 1, 3 \pmod 6$ require either new non-multiplicative transfer maps or independent seed proofs.

---

## 4. Sporadic Prime-Power-Gap Multiplicity (`k = 3, 9, -11, 27, -29, 33, -39, 73`)

- **Exact Missing Lemma**: Proving $|A(k) \cap \mathbb{N}_{>1}| \ge 2$ for the remaining prime-power-gap parameters (Phase 8 resolved $k = 21$ via `gap_twenty_one_second_witness`: `3175999 ∈ A(21)`).
- **What Would Close It**: A systematic search/construction for reciprocal pairs or 3-prime witnesses in each remaining gap case, or a uniform theorem proving $\exists n > p,\, n \in A(2 \pm p^e)$.
