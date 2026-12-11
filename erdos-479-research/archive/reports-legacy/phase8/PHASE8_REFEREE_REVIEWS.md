# Phase 8 — Four-Role Adversarial Referee Panel Reviews

Phase 8 formalizations, computational artifacts, and research claims were audited independently by four specialist referees in read-only adversarial contexts:

1. **Referee 1** (`3c814593`) — Quantifier and Logical Audit
2. **Referee 2** (`49cf3665`) — Number-Theoretic Audit
3. **Referee 3** (`7be28471`) — Construction Audit
4. **Referee 4** (`82cfdb79`) — Formalization and Trust-Base Audit

No candidate seed theorem for $(A(k_0)).\mathrm{Infinite}$ ($k_0 \in K_{\mathrm{remaining}}$) was claimed in Phase 8; all four referees explicitly audited Classification **B** honesty, quantifier discipline, number-theoretic rigor, construction validity, and trust-base cleanliness.

---

## 1. Summary Verdicts & Remediation Log

| Role | Initial Verdict | Key Objections / Findings | Disposition After Remediation |
|---|---|---|---|
| **Referee 1 (Quantifiers & Logic)** | **ACCEPT** (`*.lean`); **Tighten Table Prose** (`PHASE8_FIRST_INFINITE_SEED.md`) | (1) `R(k_0)` table cells in `PHASE8_FIRST_INFINITE_SEED.md` omitted inline conditional prefix (`if (A(k_0)).Infinite`) and order-divisibility conditions on shorthand exponent sets (e.g., $k_0 = 53$ thresholds). | **Fixed**: Section 2 table in `PHASE8_FIRST_INFINITE_SEED.md` tightened with explicit conditional qualifiers and exact order-divisibility conditions. |
| **Referee 2 (Number Theory)** | **REJECT** (Audit mismatch; **PASS** on all math) | (1) **Blocking**: `fifty_three_pow_5414031_infinite` cited in `PHASE8_TRANSFER_GRAPH.md` & `AxiomAudit.lean:267` was missing from `Phase8TransferGraph.lean`, causing `AxiomAudit.lean` `EXIT:1`. (2) Duplicate import in `ProofGen.lean`. (3) Three Phase 8 theorems omitted from `AxiomAudit.lean` & docstring. (4) Diagram phrasing at `PHASE8_TRANSFER_GRAPH.md:30`. | **Fixed**: `fifty_three_pow_5414031_infinite` formalized via `mod_six_eq_five_order_power_transfer_infinite`; duplicate import removed from `ProofGen.lean`; all 3 missing theorems added to `AxiomAudit.lean` and docstring; diagram wording updated. |
| **Referee 3 (Constructions)** | **ACCEPT** (with minor doc notes) | (1) `PHASE8_DIVISOR_SUPPLY.md:31` wrote `∃ p ≠ q > B` whereas Lean requires only `B < p ∧ 2 < p ∧ 2 < q ∧ p ≠ q` (stronger Lean statement). (2) `PHASE8_RECIPROCAL_PRIME_CONSTRUCTIONS.md:41` should specify zero *odd* reciprocal pairs for $k=-2$ (since `(2,3)` gives `6 ∈ A(-2)`). (3) Duplicate import in `ProofGen.lean`. | **Fixed**: Corrected quantifier note in `PHASE8_DIVISOR_SUPPLY.md`, specified *odd* reciprocal pairs for $k=-2$ in `PHASE8_RECIPROCAL_PRIME_CONSTRUCTIONS.md`, and removed duplicate import in `ProofGen.lean`. |
| **Referee 4 (Formalization & Trust Base)** | **REJECT** (due to `AxiomAudit.lean:267`; **PASS** on all proofs & trust base) | (1) **Blocking**: Same missing `fifty_three_pow_5414031_infinite` in `AxiomAudit.lean:267`. (2) Duplicate import in `ProofGen.lean:58,60`. (3) Three unlisted Phase 8 theorems in `AxiomAudit.lean`. (4) Informational note on `HigherOrderMonomialChains` barrel visibility and `Main.lean` docstring. | **Fixed**: Blocking and hygiene items (1)–(3) resolved; full post-edit `lake build`, `AxiomAudit.lean`, marker scan, and `Statement.lean` diff re-executed (see [PHASE8_VERIFICATION_REPORT.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/PHASE8_VERIFICATION_REPORT.md)). |

---

## 2. Detailed Referee Findings

### Referee 1 — Quantifier & Logical Audit (`3c814593`)
- **Fixed vs. Varying `k`**: Confirmed all positive transfer, obstruction, and reduction theorems (`odd_order_power_transfer_infinite`, `mod_six_eq_five_order_power_transfer_infinite`, `odd_universal_transfer_obstruction`, `anchored_reciprocal_two_implies_infinite`, `finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`) preserve exact fixed-`k` quantifier discipline; `c = -1` under `Odd m` correctly yields `(-1)^m = -1 ≠ 1`; `∀ i, k ≠ 2^i` in `finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le` is confirmed mathematically necessary (`k = 2^i` gives `M = i`, `i * p ∈ A(2^i)`).
- **Witnesses vs. Infinitude**: Confirmed zero conflation of finite witnesses (`gap_twenty_one_second_witness`, `dead_end_prime_adjoin_examples`, `fifteen_mem_A_two_*`, `gap_prime_pow_two_mem_A`) or heuristic search scores with proofs of `(A(k)).Infinite`.
- **Anti-Circularity**: Confirmed `exists_aligned_s_iff_mem_A` and `finite_carmichael_alignment_fixed_s` act strictly as anti-circularity diagnostics, and `padic_teichmuller_prime_pow_cap` is independent of `outsideOrderIndex` and `A k`.
- **Classification Check**: Explicitly verified **Classification B** over A and C.

### Referee 2 — Number-Theoretic Audit (`49cf3665`)
- **Multiplicative Orders & Edge Cases (PASS)**: Audited `(-1)^m`, `c % 6 = 5` in `ℤ`, `even_order_power_transfer_forces_even_m`, `even_order_power_transfer_mul_closed`, `gap_prime_power_transfer_iff`, and `M = 2^a` / `B = 0` boundary cases in `finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`. No missed exceptional values or sign bugs.
- **Prime Divisibility, CRT, Teichmüller, & Order-Legendre (PASS)**: Audited `preseed_cofactor_orderOf_k_dvd_outsideOrderIndex`, `anchored_reciprocal_two_implies_infinite`, `padic_teichmuller_prime_pow_cap` (`φ(p^e) = p^{e-1}(p-1)`), `reciprocal_smaller_prime_orderOf_eq`, `legendre_two_mul_k_eq_one_of_orderOf_eq`, `odd_exp_dvd_prime_iff_orderOf_quot_odd`, and `even_mem_A_legendre_k_eq_one`.
- **Concrete Separations & Witnesses (PASS after adding `(53, 5414031)`)**: Independently verified `(-91, 657)`, `(53, 5414031)`, `k = 21` witness `3175999 = 1069 * 2971`, and all six dead-end examples in `dead_end_prime_adjoin_examples`.

### Referee 3 — Construction Audit (`7be28471`)
- **Initial Seeds, Recursive Steps & Distinctness**: Verified `odd_order_power_transfer_mem_A` (via `exact_power_transfer_mem_A_iff` and `odd_of_mem_A_of_odd`), `anchored_reciprocal_two_implies_infinite` (via `even_mem_A_two`, Fermat's Little Theorem `ZMod.pow_card`, `IsCoprime.mul_dvd`, and `B < 2 * p * q`), `dead_end_prime_adjoin_examples`, and `gap_twenty_one_second_witness`.
- **Hidden Prime-Existence Check**: Confirmed zero smuggled prime-supply assumptions; all infinite prime/solution assumptions are isolated in explicit theorem hypotheses (`hinf`, `hrec`). Independently cross-checked LTE chains, directed 3-prime cycle non-solutions, and `k = -54` reciprocal pairs numerically.

### Referee 4 — Formalization & Trust-Base Audit (`82cfdb79`)
- **Theorem Statement Fidelity**: Audited every public declaration in `Phase8TransferGraph.lean` and `Phase8SeedAndObstructions.lean` against its mathematical specification, verifying Euclidean `Int.emod` behavior on negative integers, absence of `ℕ`-subtraction underflow (`1 ≤ t` in `t - 1`, odd prime `(p - 1)/2`), and vacuous `oddPart M = 1` behavior.
- **Trust Base & `Statement.lean`**: Confirmed 0 forbidden markers in code across `ProofGen/Erdos479/*.lean`, `ProofGen.lean`, and `AxiomAudit.lean`; confirmed every resolved Phase 8 theorem depends only on `[propext, Classical.choice, Quot.sound]`; confirmed `ProofGen/Erdos479/Statement.lean` is completely unmodified (`git diff` empty).
