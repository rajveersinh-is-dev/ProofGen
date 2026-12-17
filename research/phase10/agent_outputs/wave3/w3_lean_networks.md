Formalizing Phase 10 reciprocal networks — first mapping Phase 1–9 definitions, then building and verifying the new module.
I've mapped the squarefree criterion, neutral-rest cycle, and sharp composite condition. Now checking the existing concrete-witness style for the five counterexamples.
Basic `decide` computations work, but `norm_num` won't evaluate exponents 2307 and 4681 — I'll use order reductions for those two divisibilities.
The cast pattern is clear now. Testing the small helper lemmas (2-power conversion, ZMod-to-divisibility) before writing the full file.
All the pieces check out in scratch tests. Writing the full Phase 10 module now.
Good progress — only a handful of errors. Fixing the prime-power cancellation, the `p^1` conversions, and a few elaboration mismatches.
Applied the unit-cancellation fix. Now fixing the remaining exact/calc mismatches.
Two issues left: a metavariable in the calc step, and `p^1` not reducing for variable `p`. Adding a direct prime-case helper for `(4 : ZMod p) ≠ 0`.
It compiles. Silencing the one unused-variable warning, then running the full verification suite.
Module builds cleanly (two style warnings in my file to fix). Changing `show` to `change`, then doing the axiom audit.
Axiom audit is clean — only `propext`, `Classical.choice`, `Quot.sound` on all ten theorems. Running the full project build as final sign-off.
Created `ProofGen/Erdos479/Phase10ReciprocalNetworks.lean` (the only project file created/edited). All declarations compiled:

**Main results**
- `squarefree_anchored_network_mem_A_iff` — for even `k`, `1 ≤ c`, odd primes in `S`, with `n = 2^c * S.prod id`:  
  `n ∈ A k ↔ ((2^c : ℕ) : ℤ) ∣ k ∧ ∀ p ∈ S, (4 : ZMod p)^(2^(c-1) * (S.erase p).prod id) = (k : ZMod p)`
- `neutral_rest_cycle_mem_A_iff` — at `c = 1`, under `pred p ∈ S.erase p` and `4^(pred p) = k`, membership is equivalent to neutrality of the rest product `(k : ZMod p)^(((S.erase p).erase (pred p)).prod id) = k` for all `p ∈ S`
- `CompositeSharp p M := ∀ r e, r.Prime → 1 ≤ e → r^e ∣ M → orderOf (4 : ZMod (r^e)) ∣ p * (M - 1)`
- `two_mul_prime_mul_composite_mem_A_iff` — under even `k`, prime `p > 2`, `1 < M` odd, `Coprime p M`, `p ∣ 4^M - k`, `M ∣ 4^p - k`: `2*p*M ∈ A k ↔ CompositeSharp p M`
- `ReciprocalCompositeSupply`, `reciprocalCompositeSupply_implies_infinite` (even `k ≠ 0` ⇒ `(solutionSet k).Infinite`), `reciprocalFourPrimeSupply_implies_composite`

**Concrete witnesses/counterexamples**
- `k_neg_six_three_cycle_not_mem_A`: `5 ∣ 4^79+6`, `103 ∣ 4^5+6`, `79 ∣ 4^103+6`, and `81370 ∉ A (-6)`
- `k_neg_eight_non_cyclic_mem_A`: `2838 ∈ A (-8)`
- `k_four_c2_unweighted_cycle_counterexample`: `2*11*31*41 ∈ A 4` and `4*11*31*41 ∉ A 4`
- `naive_composite_counterexample_ten`: `71 ∣ 4^2307 - 10`, `2307 ∣ 4^71 - 10`, and `327594 ∉ A 10`
- `composite_only_two_witness`: `215326 ∈ A 2`

Plus 8 private helper lemmas (ZMod exponent conversion, prime-power nonvanishing/unit cancellation, product-of-primes divisibility, prime-factorization recombination).

**Verification (exact reporting)**
- `lake env lean ProofGen/Erdos479/Phase10ReciprocalNetworks.lean` — exit `0`, no errors/warnings in the new file
- `lake build ProofGen.Erdos479.Phase10ReciprocalNetworks` — exit `0` (“Build completed successfully”, 7709 jobs)
- `lake build` — exit `0` (“Build completed successfully”, 8246 jobs; only pre-existing linter warnings in other files)
- `#print axioms` audit on all 10 public theorems: each depends only on `[propext, Classical.choice, Quot.sound]`; zero `sorry`/`admit`/`native_decide`/custom axioms (verified by scan)
