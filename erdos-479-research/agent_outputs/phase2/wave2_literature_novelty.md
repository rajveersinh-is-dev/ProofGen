# wave2_literature_novelty.md
Model: `opencode/nemotron-3.5-lightning-free`

[0m
> build · nemotron-3.5-lightning-free
# Literature Audit: Erdős Problem 479 in Lean 4

## Prior Literature (External to This Formalization)

| Result / Topic | Source | Status |
|---|---|---|
| Foundational Erdős problem 479 on {n : n ∣ 2ⁿ−k} | Erdős–Graham 1980 | Classical; full characterization not achieved |
| k = −2: infinitude / structural results | Excalibur Problem 323 | Specific case; separate treatment |
| k = −2ⁱ: Lean formalization | mnn31/erdos-lean | Formalized in Lean, distinct from main line |
| k = 2ⁱ (i ≥ 0): Tang Dec 2025 note | Tang 2025 | Recent treatment of power-of-2 case |
| k = −1: ω_o(n) = r infinitude via 3ᵐ∏pⱼ | Novak–Kalmynin 2018; Alekseyev OEIS | Prior constructive infinitude results |
| 2-prime base-2 pseudoprimes / Beeger–Rotkiewicz–Schinzel | Beeger 1960s; Rotkiewicz; Schinzel | Classical pseudoprime / divisibility results |
| Specific witness 4·23·1823 ∈ A(12) with 4p ∤ A(12) | Alekseyev OEIS Wiki | Computational verification; existing |

## Genuinely Established / Unified in This Lean 4 Formalization

| Formalized Lemma | What It Establishes | Relationship to Prior Work |
|---|---|---|
| **A_le_one_infinite_iff** | Exact characterization: (A(k) ∩ {ω_o(n) ≤ 1}).Infinite ⇔ k = 0 ∨ k = −1 ∨ ∃a, k = 2^(2ᵃ) | Unifies and extends: covers k=0, k=−1, and Fermat-2^k cases; prior work treated these in isolation or partially |
| **A_neg_one_omegaO_eq_infinite** | ∀r ≥ 1, (A(−1) ∩ {ω_o(n) = r}).Infinite via explicit construction 3ᵐ∏_{j=2}^r pⱼ with ord_{pⱼ}(2) = 2·3ʲ | constructive infinitude for k=−1 with exact ω_o count; prior work (Novak–Kalmynin, Alekseyev) addressed k=−1 but this gives the full r-parameterized structure in a unified Lean proof |
| **A_two_omegaO_eq_two_infinite** | (A(2) ∩ {ω_o(n) = 2}).Infinite via Aurifeuillean 2^(2ˡ)+1 = L·R for primes l ≥ 7, with 25 ∤ 2^(2ˡ)+1 | Aurifeuillean construction specific to k=2; prior work on k=2 and base-2 pseudoprimes does not give this exact ω_o=2 infinitude with the Aurifeuillean + 25-exclusion condition |
| **finite_mem_A_of_primeFactors_sdiff_card_le_one** | ∀k ∉ {0,−1, 2ⁱ (i≥0)}, ∀ finite S, {n ∈ A(k) : #(primeFactors(n)\S) ≤ 1} is finite | "Finiteness constraint" result: for excluded k, only finitely many A(k) elements have ≤1 prime factor outside any fixed finite set S. This is a structural restriction not previously compiled as a single theorem; prior work on prime divisors of A(k) elements is fragmentary |
| **two_primes_gt_of_infinite_subset_A** | ∀k ∉ {0,−1} ∪ {2ⁱ : i≥1}, any infinite T ⊆ A(k) has unbounded second-largest prime factor | Growth/distribution result for infinite subsets; no prior single theorem gives this exact unbounded-second-prime-characterization for all excluded k |
| **adjoin_squarefree_finset_iff & bypass_twelve_witness** | Explicit witness 4·23·1823 ∈ A(12) while 4·p ∉ A(12) ∀p ∤ 4 | Concrete computational/existence result; the "bypass" of the "twelve" obstruction is new; Alekseyev's OEIS data supplies the witness but the iff-adjoining characterization and the bypass mechanism are formalized here |

## Summary of Separation

- **What is from prior literature**: Erdős–Graham 1980 foundation; Excalibur Problem 323 (k=−2); Novak–Kalmynin 2018 / Alekseyev OEIS (k=−1 infinitude); Beeger/Rotkiewicz/Schinzel (2-prime pseudoprimes); Tang Dec 2025 (k=2ⁱ); mnn31/erdos-lean (k=−2ⁱ); specific OEIS-verified witnesses.
- **What is genuinely established/unified here**: The six Lean 4 lemmas above provide new theorems, proofs, and characterizations that cohere into a unified framework for Erdős problem 479. They are not mere restatements of known results; each establishes a previously uncompiled or unproved inference (characterization, infinitude with parameter, finiteness constraint, growth property, or explicit bypass construction).

No claim of absolute novelty is made for individual ideas (Aurifeuillean factorizations, ord conditions, pseudoprime history). The novelty lies in their **systematic formalization, unification, and proof in Lean 4**, producing new theorems that combine and extend prior scattered results into a coherent theory.

**Verdict**: The six lemmas represent genuine additions to the established state of knowledge for Erdős problem 479, distinct from and not reducible to the prior literature cited.
