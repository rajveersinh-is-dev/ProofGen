# Phase 10 — Literature & Novelty Audit

Synthesized from the Cycle 2 OpenCode Literature Researcher report ([`w2_literature_researcher.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_literature_researcher.md)), `erdos-479-research/research/literature_review.md`, Tang's note (`A_note_on_Erdos_Problem_479.tex`), and `https://www.erdosproblems.com/479`.

> **Search Scope Caveat:** Web search returned HTTP 402 in the OpenCode environment, and no MathSciNet/zbMATH access was available. "Not found in searched literature" records a negative search across Tang's note, `erdosproblems.com/479`, the OEIS `2^n mod n` snapshot, and the local repository; it is **not** a claim of absolute priority in mathematics.

---

## 1. Classification Taxonomy (Section 8)

1. **New mathematical theorem** (not found in searched literature; proof formalized in Lean 4)
2. **New proof of a known theorem**
3. **New formalization of a known theorem**
4. **Strengthening or generalization of an existing result**
5. **Technical helper lemma**
6. **Conditional reduction**
7. **Computational observation** (finite witness or counterexample)
8. **Refuted conjecture or obstruction**

---

## 2. Deduplicated Classification of Phase 10 Results

| Result / Declaration | Class | Literature & Novelty Assessment |
|---|---|---|
| `squarefree_anchored_network_mem_A_iff` | **4 / 1*** | Generalizes Phase 8/9 two-prime `2pq ∈ A(k)` and extends Phase 2 `adjoin_squarefree_finset_iff` to a standalone base-4 product `iff` (`*`not found in searched literature). |
| `neutral_rest_cycle_mem_A_iff` | **1*** | Exact `c = 1` characterization of when a directed `r`-cycle yields `2 ∏ p_i ∈ A(k)` (`*`not found in searched literature). |
| `two_mul_prime_mul_composite_mem_A_iff` (`Theorem C`) | **1*** | Exact sharp `iff` for composite reciprocal partners `M`, strictly weakening `ReciprocalFourPrimeSupply` at fixed `p` (`*`not found in searched literature). |
| `reciprocalCompositeSupply_implies_infinite`, `reciprocalFourPrimeSupply_implies_composite` | **6** | Conditional infinitude bridge and implication from prime supply. |
| `orderOf_two_pow_mod_oddPart_eq_outsideOrderIndex` | **4** | Removes the `M * p^e ∈ A(k)` hypothesis from Phase 9's `preseed_cofactor_residue_pinning`. |
| `preseed_adjoin_prime_iff` | **4** | Generalizes `adjoin_coprime_iff` to arbitrary preseeds `M ≥ 1` (`e = 1`) without assuming `M ∈ A(k)`. |
| `mem_A_le_abs_mul_pow_outsideOrderIndex` | **4** | Sharpens Phase 6 finiteness bound `finite_mem_A_of_outsideOrderIndex_le` to explicit `n ≤ |k|(|k|^{X(n)} + 1)`. |
| `admissibleFourPrimes_discreteLog_endpoint_finite`, `exists_admissible_gt_and_log_far` (`Lemma U`) | **8 / 1*** | Proves discrete-log endpoints `a_p ≤ A` and `d_p - a_p ≤ A` occur finitely often for `k ∉ {4^a : a ≤ A}` (`*`not found in searched literature). |
| `odd_squarefree_cross_criterion` | **3** | Clean Lean 4 formalization of the elementary odd squarefree cross-exponent `iff`. |
| `k_neg_six_three_cycle_not_mem_A`, `k_four_c2_unweighted_cycle_counterexample`, `naive_composite_counterexample_ten` | **8 / 7** | Formally verified counterexamples refuting naive 3-cycle, unweighted `c > 1` cycle, and naive composite-partner claims. |
| `k_neg_eight_non_cyclic_mem_A`, `composite_only_two_witness`, `k_125_witnesses`, `k_neg_six_new_pair_witness`, `k_14_new_pair_witness` | **7** | Formally verified finite witnesses (product compensation, composite-only `k=2`, `k=125` chain, new `k=-6, 14` pairs). |

- **Known solved families (`k = 0, -1, 2^i, -2, -2^i`)** remain as audited in Phase 9 (`erdos_479_known_infinite`), with the provenance note that general `-2^i` rests on an external Lean formalization (`mnn31/erdos-lean`) rather than a located journal paper, and no 479-specific infinitude theorem by Kiss–Phong, Pomerance, or Sun was found in searched sources.
