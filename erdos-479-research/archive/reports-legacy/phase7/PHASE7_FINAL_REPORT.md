# Erdős Problem 479 — Phase 7 Final Research Report (`Operation Unbounded Lift`)

- **Branch**: `erdos-479-phase7` (branched from `erdos-479-phase6` commit `cb7f8764d32847a1ae05f194ffd9c276c77f1855`, preserving all inherited uncommitted files)
- **Target Conjecture**: `ProofGen.Erdos479.Erdos479Statement` ([Statement.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Statement.lean)):
  $$\forall k \in \mathbb{Z},\quad k \neq 1 \implies \{n \in \mathbb{N} : 2^n \equiv k \pmod n\}\text{ is infinite.}$$
- **Final Classification**: **B. SUBSTANTIAL PARTIAL PROGRESS — `Erdos479Statement` remains OPEN on $K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$.**

---

## 1. Covered vs. Uncovered Parameter Domains

- **Fully Proved Infinite (`erdos_479_known_infinite` in [Main.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Main.lean))**:
  $$k \in \{0, -1\} \cup \{2^i : i \ge 1\} \cup \{-2^i : i \ge 1\}, \qquad\text{and } A(1) = \{1\}.$$
- **Uncovered for Fixed-$k$ Infinitude**:
  $$K_{\mathrm{remaining}} = \mathbb{Z} \setminus \bigl(\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\}\bigr).$$
  Conditional infinitude transfers proved in Phases 4–7 propagate $(A(c)).\mathrm{Infinite}$ to $(A(c^m)).\mathrm{Infinite}$ under explicit conditions (including Phase 7's generalized quadratic-chain transfers for $c \equiv 5 \pmod 6$ and sharp order-based transfers for even $c$), but no fixed $k \in K_{\mathrm{remaining}}$ has an unconditional infinitude proof yet.

---

## 2. Genuinely Proved & Machine-Verified Phase 7 Theorems (`24` New + `25` Repaired/Audited Inherited)

1. **Tracks A & E ([Phase7UnboundedLiftAndTrackE.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean))**:
   - `legendre_two_mul_k_eq_one_of_odd_dvd_mem_A`: For odd $k$, every odd prime $p \mid n \in A(k)$ satisfies $((2k : \mathbb{Z}) : \mathrm{ZMod}\; p)^{(p - 1)/2} = 1$.
   - `legendre_two_mul_k_eq_one_of_reciprocal_pair`: For any $k \in \mathbb{Z}$ and reciprocal odd prime pair $(p, q)$ ($q \mid 2^p - k \land p \mid 2^q - k$), both $p$ and $q$ satisfy $((2k : \mathbb{Z}) : \mathrm{ZMod}\; r)^{(r - 1)/2} = 1$.
   - `orderOf_k_dvd_outsideOrderIndex`: For $n \in A(k)$ and odd prime $p \mid n$, $\mathrm{ord}_p(k) \mid \mathrm{outsideOrderIndex}(n)$.
   - `carmichael_alignment_mem_A` & `finite_carmichael_alignment_s_one`: Independent Carmichael-order criterion (`ord_{p^e}(2) ∣ |n - s|`) and finiteness at $s = 1$ ($k \ne 2$).

2. **Track B ([Phase7PrimePowerGap.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7PrimePowerGap.lean))**:
   - `gap_coprime_six_mem_A`: Every $n \in A(k)$ for $k \bmod 6 \in \{1, 3\}$ (covering the entire $|2 - k| = p^e$, $p \ge 5$ gap) satisfies `Nat.Coprime n 6`.
   - `gap_four_way_classification`: Complete 4-case disjoint classification of the $p \ge 5$ prime-power gap across signs $\pm$ and $k \bmod 6 \in \{1, 3\}$.
   - `three_sols_two_sub_five_pow_mod_144` & `three_sols_two_add_five_pow_mod_592`: Infinite parameter progressions in both gap residue classes (`k % 6 = 1` and `k % 6 = 3`) with $\ge 3$ distinct solutions $> 1$ (`{5, 85, 185}` and `{5, 85, 745}`).
   - `mod_six_eq_five_pow_quad_chain_mem_A`, `mod_six_eq_five_pow_quad_chain_infinite`, `mod_six_eq_five_pow_three_mul_seven_infinite`: Unconditional generalization of Phase 6's `3^r` infinitude transfer on $c \equiv 5 \pmod 6$ to arbitrary odd quadratic-residue chains (e.g. $3^r \cdot 7^a$ when $(2c)^3 \equiv 1 \pmod 7$).
   - `even_order_power_transfer_mem_A` & `even_order_power_transfer_infinite`: Sharp even-base transfer using $\mathrm{ord}_p(2), \mathrm{ord}_p(c) \mid m$ instead of $p - 1 \mid m$.
   - `finite_neg_power_transfer_domain`: Complete impossibility proof showing $\{t \in A(c) \mid m t \in A(-(c^m))\}$ is **finite** ($\le |c|$) for all $c \ne 0, m \ge 1$.

3. **Tracks C & D ([Phase7MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7MonomialAndAlignment.lean))**:
   - `excessEdge_lt_and_dvd_outsideOrderIndex`, `excessChain_pairwise_lt`, `excessChain_length_bound_of_mem_A`, `excessChainBound_outsideOrderIndex_of_mem_A`: Any `ExcessChain C n l` in $A(k)$ is strictly increasing, with `l.dropLast` dividing $\gcd(X(n), n_{\mathrm{odd}})$, forcing $3^{l.\mathrm{length}-1} \le X(n)$ and $l.\mathrm{length} \le \omega(X(n)) + 1$.
   - `odd_k_NAPUnbounded_iff_infinite` & `odd_gt_one_exists_lt_aligned`: Exposes the hidden odd-$k$ circularity of `NAPUnbounded` (even under $0 < s < Q$).
   - `mem_A_neg_two_of_odd_eq_one`, `not_NAPUnbounded_neg_two`, `not_ExpFamSeq_neg_two`: Proves every odd $n \in A(-2)$ equals $1$, refuting necessity of `NAPUnbounded` and `ExpFamSeq`.

4. **Inherited Draft Repairs & Wiring**:
   - Repaired `ReductionAudit.lean` (`expFamSeq_neg_one_three_pow`) and `BridgeLiftingTransfer.lean`; wired `ReductionAudit.lean`, `TransferAndMultiplicity.lean`, `BridgeLiftingTransfer.lean`, and `TrackFAnalyticDynamics.lean` into [Main.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Main.lean), [ProofGen.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen.lean), and [AxiomAudit.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/formal/AxiomAudit.lean).

---

## 3. Verification & OpenCode Utilization Summary

- **`lake build`**: **Exit `0`**, **`6,562` jobs**, zero errors, zero `sorry` warnings.
- **`AxiomAudit.lean`**: **Exit `0`**, **`242` audited declarations**, foundational axioms only (`[propext]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`).
- **Forbidden Markers**: Zero code matches across `ProofGen/Erdos479/*.lean`.
- **`Statement.lean` Diff**: Empty against `cb7f876`.
- **Computational Suite**: `phase7_deep_probes.py`, `phase7_focused_probes.py`, `phase7_verify_suite.py` all exit `0`.
- **OpenCode Models**: `0 / 12` completed across Wave 1 and Wave 2 (`6/6` `opencode/subq-savant-1.4-free` and `6/6` `opencode/tinsel-alpha-free` returned `Free usage limit reached`); no substitute models used; independent 4-role refereeing performed by Antigravity subagents (`0f00076b`, `aea09cb2`).

---

## 4. What Remains Open
Constructing unconditionally, for each fixed $k \in K_{\mathrm{remaining}}$, infinitely many $n \in A(k)$ (equivalently $B < X(n)$) via prime/composite divisor supply (`GoodBlockStep`, `RecurrenceAlign`, `ExpFamSeq`, or `TrackFPairHypothesis`), or establishing even one unconditional base case $c \in K_{\mathrm{remaining}}$ for power-transfer propagation. See all 14 Phase 7 reports under [erdos-479-research/research/phase7/](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/).
