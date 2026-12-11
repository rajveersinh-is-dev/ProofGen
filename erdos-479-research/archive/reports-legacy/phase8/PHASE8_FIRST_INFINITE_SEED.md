# Phase 8 — First Infinite Seed Investigation (`Track A`)

## 1. Status of the Primary Milestone

**Target Milestone**:
$$\exists k_0 \in K_{\mathrm{remaining}},\quad \bigl(A(k_0)\bigr).\mathrm{Infinite}, \qquad K_{\mathrm{remaining}} = \mathbb{Z} \setminus \bigl(\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\}\bigr).$$

**Honest Outcome**: **NO fixed $k_0 \in K_{\mathrm{remaining}}$ currently has an unconditional proof of $(A(k_0)).\mathrm{Infinite}$.** Phase 8 therefore closes under **Classification B (Substantial Partial Progress Without a Seed)** rather than fabricating or assuming a seed proof.

---

## 2. Candidate Selection & Leading Strategic Seeds

Combining computational witness profiling ([seed_search_and_score.py](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/seed_search_and_score.py)) with verified transfer reachability ([transfer_graph_audit.py](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/transfer_graph_audit.py)):

| Rank | Candidate $k_0$ | $K_{\mathrm{remaining}}$? | Witnesses $\le 500\text{k}$ | Proposed Construction | Required Missing Lemma | Conditional Transfer Reachability $R(k_0)$ *(requires $(A(k_0)).\mathrm{Infinite}$)* | Difficulty Assessment |
|---:|---:|---|---:|---|---|---|---|
| 1 | **$18 = 2 \cdot 3^2$** | Yes | $17$ (`2, 14, 35, 77, 98, 686, ...`) | Anchored 2-prime reciprocal ($n_0 = 2$) via `anchored_reciprocal_two_implies_infinite` | $\forall B, \exists p \neq q, B < p \land 2 < p \land 2 < q \land p \mid 2^{2q} - 18 \land q \mid 2^{2p} - 18$ | If $(A(18)).\mathrm{Infinite}$: all $18^m$ with $2 \mid m$ (or $m=1$) and $\forall \text{ odd } p \mid m,\, p \neq 3 \land \mathrm{ord}_p(2), \mathrm{ord}_p(18) \mid m$ (incl. $18^{2^r}, 18^{136}$) | **High** (open prime-divisor congruence) |
| 2 | **$-26 = -2 \cdot 13$** | Yes | $24$ (`2, 6, 7, 10, 18, 30, 50, ...`) | Anchored 2-prime reciprocal ($n_0 = 2$) or composite block adjoining | Same $\mathsf{H}_{\mathrm{rec},2}(-26)$ or unbounded `GoodBlockStep` | If $(A(-26)).\mathrm{Infinite}$: all $(-26)^m$ with $2 \mid m$ (or $m=1$) and $\forall \text{ odd } p \mid m,\, p \neq 13 \land \mathrm{ord}_p(2), \mathrm{ord}_p(26) \mid m$ | **High** (bursts at $3^3, 5^2$ are finite caps) |
| 3 | **$53$** | Yes ($53 \equiv 5 \pmod 6$) | $13$ (`3, 9, 15, 17, 27, 35, ...`) | Odd reciprocal pairs (`TrackFPairHypothesis 53`) | $\forall B, \exists p \neq q > B,\; p \mid 2^q - 53 \land q \mid 2^p - 53$ | If $(A(53)).\mathrm{Infinite}$: all $53^m$ with odd $m$ and $\forall q \mid m,\, q \neq 53 \land \mathrm{ord}_q(4), \mathrm{ord}_q(2\cdot 53^{-1}) \mid m$ (e.g. $3^r \cdot 7^a \cdot 19^b \cdot 4523^c$ with $a \ge 1 \Rightarrow r \ge 1$, $b \ge 1 \Rightarrow r \ge 2$, $c \ge 1 \Rightarrow a, b \ge 1$) | **High** (narrowed by $v_2$ parity) |
| 4 | **$-54 = -2 \cdot 3^3$** | Yes | $15$ (`2, 7, 58, 91, 247, 403, ...`) | Anchored reciprocal / 7 reciprocal pairs $\le 3000$ | $\mathsf{H}_{\mathrm{rec},2}(-54)$ or `TrackFPairHypothesis (-54)` | If $(A(-54)).\mathrm{Infinite}$: all $(-54)^m$ with $2 \mid m$ (or $m=1$) and $\forall \text{ odd } p \mid m,\, p \neq 3 \land \mathrm{ord}_p(2), \mathrm{ord}_p(54) \mid m$ | **High** |
| 5 | **$6, -6, 10, -10$** | Yes | $2$–$9$ | Anchored 2-prime reciprocal ($n_0 = 2$) | $\mathsf{H}_{\mathrm{rec},2}(k_0)$ | If $(A(k_0)).\mathrm{Infinite}$: all $k_0^m$ with $2 \mid m$ (or $m=1$) and $\forall \text{ odd } p \mid m,\, p \nmid k_0 \land \mathrm{ord}_p(2), \mathrm{ord}_p(k_0) \mid m$ | **High** |
| 6 | **$3$** | Yes ($3 \equiv 3 \pmod 6$) | $0$ (`4700063497` min $>1$) | Unbounded composite / 3-prime supply | `TrackFPairHypothesis 3` / `GoodBlockStep` | $\{3\}$ only (`three_base_no_nontrivial_power_transfer`) | **Very High** (isolated vertex, $2-3=-1$) |

---

## 3. Formalized Reduction & Structural Results Supporting Future Seed Closure

Even without closing a seed unconditionally, Phase 8 established the cleanest verified seed-reduction and obstruction theorems in [Phase8SeedAndObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase8SeedAndObstructions.lean):
1. **`even_mem_A_two` & `anchored_reciprocal_two_implies_infinite`**: For every even $k_0 \ne 0$, $2 \in A(k_0)$ with $X(2) = 1$, collapsing anchored 2-prime infinitude to the pure prime-pair divisibility condition $p \mid 2^{2q} - k_0 \land q \mid 2^{2p} - k_0$.
2. **`preseed_cofactor_orderOf_k_dvd_outsideOrderIndex` & `finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`**: Proves that relaxing $M \in A(k_0)$ to arbitrary non-solution cofactors $M$ does not bypass $X(M) \to \infty$ for $k_0 \in K_{\mathrm{remaining}}$.
3. **`outsideOrderIndex_mul_prime_eq_lcm` & `dead_end_prime_adjoin_examples`**: Proves $X(np) = \mathrm{lcm}(X(n), \mathrm{ord}_p(k_0))$ and exhibits explicit dead ends across $k_0 \in \{12, -26, 18, 53\}$.
4. **`padic_teichmuller_prime_pow_cap`**: Independent $p$-adic proof that prime-power lifting always terminates at $k_0^{p-1} - 1$.

---

## 4. Referee Status

Because no candidate seed proof of $(A(k_0)).\mathrm{Infinite}$ was claimed, no seed proof was submitted for acceptance; all Phase 8 structural, transfer, and obstruction theorems were audited by the 4-role referee panel (`PHASE8_REFEREE_REVIEWS.md`).
