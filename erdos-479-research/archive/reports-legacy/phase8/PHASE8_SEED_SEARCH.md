# Phase 8 — Seed Search & Candidate Prioritization (`Track A`)

## 1. Computational Methodology

To identify candidate seeds $k_0 \in K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$ without bias toward single-witness accidents, we implemented [seed_search_and_score.py](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/seed_search_and_score.py):
- **Scanned domain**: $113$ parameters in $K_{\mathrm{remaining}}$ ($|k| \le 60$ plus $\{73, 85, 123, 125, -125\}$).
- **Witness range**: All $2 \le n \le 500{,}000$ via exact modular residue inversion $2^n \bmod n$.
- **Extracted invariants**: Prime factorization, $\mathrm{oddPart}(n)$, $\omega_o(n)$, $\Lambda(n) = \mathrm{lcm}_{p \mid n_{\mathrm{odd}}} \mathrm{ord}_p(2)$, exact `outsideOrderIndex` $X(n) = \Lambda(n)/\gcd(\Lambda(n), n)$, `liftingExcess` $U(n) = \mathrm{ord}_{n_{\mathrm{odd}}}(2)/\Lambda(n)$, $\mathrm{ord}_p(k)$, and transfer compatibility.
- **Transparent Heuristic Score** *(observational only, never evidence of infinitude)*:
  $$\mathrm{score}(k) = 3\min(W, 25) + 5\cdot \#\{X(n)\} + 2\log_2(\max X(n)+1) + 1.5\cdot \#\{p \mid n_{\mathrm{odd}}\} + B_{\mathrm{transfer}} - P_{\mathrm{gap}},$$
  where $B_{\mathrm{transfer}} = 20$ if $k$ is even or $k \equiv 5 \pmod 6$ (else $5$), and $P_{\mathrm{gap}} = 10$ if $k$ lies in the $p \ge 5$ prime-power gap.

Full outputs are archived in [seed_search_results.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/seed_search_results.json).

---

## 2. Candidate Ranking & Small-$|k|$ Table ($n \le 500{,}000$)

### 2.1 Top Computational Candidates
| Rank | $k_0$ | $k_0 \bmod 6$ | Witnesses $>1$ ($\le 500\text{k}$) | $\max X(n)$ | Distinct $X(n)$ | Score | Smallest Witnesses | Structural Explanation (Observed) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| 1 | $-26$ | $4$ | $24$ | $2{,}662$ | $13$ | $200.76$ | `2, 6, 7, 10, 18, 30, 50, 54, 70` | Valuation burst ($3^3 \mid (-26)^1 - 1$, $5^2 \mid (-26)^2 - 1$) + even transfer |
| 2 | $18$ | $0$ | $17$ | $24{,}702$ | $14$ | $197.18$ | `2, 14, 35, 77, 98, 686, 1715` | $18 = 2 \cdot 3^2$ (squares mod $p$) + $7^3 \mid 18^3 - 1$ + even transfer |
| 3 | $-54$ | $0$ | $15$ | $19{,}116$ | $14$ | $188.95$ | `2, 7, 58, 91, 247, 403, 1273` | $7$ reciprocal pairs $\le 3000$; $3 \nmid n$ for all $n \in A(-54)$ |
| 4 | $-56$ | $4$ | $18$ | $5{,}180$ | $11$ | $173.18$ | `2, 4, 6, 8, 10, 12, 24, 29` | $2^3 \mid -56$ enables $2,4,8$ + small primes $3,5$ |
| 5 | $-24$ | $0$ | $19$ | $543$ | $10$ | $160.17$ | `2, 4, 8, 13, 14, 20, 40, 56` | $2^3 \mid -24$ + $5 \mid (-24)^1 - 1$ |
| 6 | $-52$ | $2$ | $14$ | $1{,}909$ | $12$ | $158.80$ | `2, 3, 4, 14, 15, 35, 68` | $2^2 \mid -52$ + $3,5,7$ small factors |
| 7 | $34$ | $4$ | $13$ | $73{,}986$ | $9$ | $152.85$ | `2, 6, 10, 30, 110, 330` | $\{2,3,5,11\}$ burst + high $X(n)$ witness |
| 8 | $53$ | $5$ | $13$ | $7{,}436$ | $9$ | $144.72$ | `3, 9, 15, 17, 27, 35` | Best $c \equiv 5 \pmod 6$ candidate; $3^3 \mid 53^2 - 1$; $(106/7)=+1$ |

### 2.2 Small-$|k|$ Candidates ($|k| \le 15$)
| $k_0$ | $k_0 \bmod 6$ | Sols $\le 500\text{k}$ | $\max X(n)$ | Smallest Witnesses $>1$ | Notes |
|---:|---:|---:|---:|---|---|
| $3$ | $3$ | $0$ | $0$ | `[]` | Smallest $>1$ is `4700063497 = 19 * 47 * 5263229` (`witness_4700063497_mem_A_three`) |
| $-3$ | $3$ | $6$ | $195{,}900$ | `5, 917, 3223, 62911, 326329, 395819` | Gap case ($|2 - (-3)| = 5$) |
| $5$ | $5$ | $2$ | $4{,}660$ | `3, 19147` | $c \equiv 5 \pmod 6$ transfer class |
| $-5$ | $1$ | $4$ | $1{,}854$ | `7, 133, 1517, 11761` | Gap case ($|2 - (-5)| = 7$) |
| $6$ | $0$ | $2$ | $5{,}198$ | `2, 10669` | Even transfer class; $3 \nmid n$ |
| $-6$ | $0$ | $3$ | $102$ | `2, 10, 1030` | Even transfer class; $3 \nmid n$ |
| $7$ | $1$ | $3$ | $260$ | `5, 25, 1727` | Gap case ($|2 - 7| = 5$) |
| $-7$ | $5$ | $3$ | $4$ | `3, 15, 75` | $c \equiv 5 \pmod 6$ transfer class |
| $9$ | $3$ | $1$ | $3$ | `7` | Gap case ($|2 - 9| = 7$) |
| $-9$ | $3$ | $5$ | $27{,}592$ | `11, 121, 323, 117283, 432091` | Gap case ($|2 - (-9)| = 11$) |
| $10$ | $4$ | $5$ | $809$ | `2, 6, 18, 16666, 262134` | Even transfer class; $487 \in W_{10}^*$ yet $487 \nmid n$ |
| $-10$ | $2$ | $9$ | $1{,}980$ | `2, 3, 9, 14, 161, 261, 5727, 12127, 16394` | Even transfer class |
| $12$ | $0$ | $6$ | $15{,}589$ | `2, 4, 5, 3763, 125714, 167716` | Even transfer class; `2, 4, 5` all dead ends for prime-adjoining |
| $-13$ | $5$ | $6$ | $19{,}972$ | `3, 5, 21, 105, 3345, 419433` | $c \equiv 5 \pmod 6$ transfer class |

---

## 3. Observed Patterns vs. Proven Conclusions

### Observed Patterns (Empirical Only)
1. **Valuation-Burst Phenomenon**: Every top-ranked candidate ($-26, 18, -54, 34, 53$) derives its high witness count below $500{,}000$ from accidental high $p$-adic valuations $v_p(k^{\mathrm{ord}_p(k)} - 1) \ge 2$ on small primes ($p \in \{3, 5, 7\}$), enabling short finite LTE chains (e.g., `2, 6, 18, 54` and `2, 10, 50` in $A(-26)$; `2, 14, 98, 686` in $A(18)$; `3, 15, 75` in $A(-7)$).
2. **Gap-Case Second Witness Discovery (`k = 21`)**: The Phase 8 reciprocal-pair probe discovered `1069 * 2971 = 3175999 ∈ A(21)` (a second witness $> 1$ for $k = 21$, previously flagged as having only `19` below $300{,}000$).

### Proven Conclusions (Machine-Verified in Lean 4)
1. **All valuation bursts terminate**: `single_prime_exponent_le_factorization` (`BridgeLiftingTransfer.lean`) and `padic_teichmuller_prime_pow_cap` ([Phase8SeedAndObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase8SeedAndObstructions.lean)) unconditionally bound $v_p(n) \le v_p(k^{\mathrm{ord}_p(k)} - 1)$ for every odd prime $p$.
2. **Pre-seed cofactor unboundedness**: `preseed_cofactor_orderOf_k_dvd_outsideOrderIndex` and `finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le` ([Phase8SeedAndObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase8SeedAndObstructions.lean)) prove that even without requiring $M \in A(k)$, any infinite sequence $M_j p_j^{e_j} \in A(k)$ ($k \in K_{\mathrm{remaining}}$) must satisfy $X(M_j) \to \infty$.
3. **Dead-end prime-adjoining counterexamples**: `dead_end_prime_adjoin_examples` proves unconditionally that `(12, 2), (12, 4), (12, 5), (-26, 7), (18, 14), (53, 15)` have **no** prime $p \nmid n$ with $n p \in A(k)$.
4. **Gap witness `k = 21`**: `gap_twenty_one_second_witness` machine-verifies `19 ∈ A 21 ∧ 3175999 ∈ A 21 ∧ 19 ≠ 3175999`.

---

## 4. Rejected Candidates & Algebraic Specializations

Every special algebraic parameter family tested as a potential shortcut to a fixed-$k_0$ proof was rejected for lack of an unbounded-degree cyclotomic identity:
- **$k_0 = \pm 2^a 3^b$ ($b \ge 1$)**: `not_dvd_of_mem_A_of_odd_prime_dvd_k` forces $3 \nmid n$; `two_pow_dvd_k_of_mem_A` caps $v_2(n) \le a$. When $k_0 = \pm 3^b$, $\gcd(n, 6) = 1$. When $k_0 = 2 \cdot 3^{2c}$ (e.g., $k_0 = 18$), $2^{2t+1} - 2\cdot 3^{2c} = 2(2^t - 3^c)(2^t + 3^c)$ still has fixed non-unit constant term $3^c \ne \pm 1$.
- **$k_0 = 1 + 2^a$, $k_0 = 2^a - 2^b$**: Weight-3 binary expressions $2^n - 2^a \mp 2^b$ lack cyclotomic factorization; for $b = 0$, $2^a - 1 \equiv 1, 3 \pmod 6$ lies in the $\gcd(n, 6) = 1$ class (`gap_coprime_six_mem_A`); for $b \ge 1$, linear shifts are blocked by `finite_ngw_linear_shift_of_not_two_pow`.
- **$k_0 = 2 \pm p^e$ ($p \ge 5$)**: `gap_coprime_six_mem_A` forces $\gcd(n, 6) = 1$; $p$ is the unique prime $> 1$ in $A(k_0)$, and `erdos_479_fixed_cofactor_barrier` caps $p q \in A(k_0)$ at finitely many $q \mid 2^p - k_0$.
- **$k_0 = 3$**: `three_base_no_nontrivial_power_transfer` proves $m \in A(3^m) \implies m = 1$, and $2 - 3 = -1$ leaves zero prime witnesses $> 1$ (`4700063497` is minimal).
