Building Phase 10 — proving the structural order, adjunction, bound and finiteness lemmas plus the concrete witnesses, with full kernel verification.
The unconditional order identity is extractable from Phase 9's pinning proof. Now checking the exact definitions for `K_remaining` and the discrete-log tools needed for Lemma U.
Lemma U's finite-union argument and the squarefree criterion plan are clear. Now checking the exact Mathlib lemma names for squarefree products and infinite sets.
Factorisations found: $10009593662=2\cdot83\cdot60298757$ and $9227438=2\cdot11\cdot419429$ — both reciprocal pairs. Computing the modular residues needed for their verification chains.
`decide` can't prove `Squarefree` (kernel stuck on `minSqFac`), so I'll find a factorization-based squarefree proof.
The order identity has an elegant shortcut via $M\in A(2^M)$ — verified in scratch. Now drafting the full module.
Most of the file compiles — six errors to fix: two `rw` patterns, a `dvd_mul` orientation, the union precedence in Lemma U, and a `push_cast` blowup in the $-6$ witness.
The module compiles cleanly. Now running the mandatory axiom/trust-base audit and forbidden-marker scan.
Module builds via Lake with no warnings in the new file. Running the final axiom audit on all eight declarations.
Created `ProofGen/Erdos479/Phase10StructuralAndObstructions.lean` — the only project source file created/modified in this session.

**Verification**
- `lake env lean ProofGen/Erdos479/Phase10StructuralAndObstructions.lean` — succeeds, no errors/warnings in the new file.
- `lake build ProofGen.Erdos479.Phase10StructuralAndObstructions` — succeeds (7711 jobs; only pre-existing warnings in dependency files).
- Axiom audit (`#print axioms` on all 9 declarations): each depends only on `[propext, Classical.choice, Quot.sound]`.
- No `sorry`/`admit`/`native_decide`/custom axioms (grep-clean).

**Compiled declarations**
1. `orderOf_two_pow_mod_oddPart_eq_outsideOrderIndex` — unconditional for `1 ≤ M`, via `M ∈ A (2^M)` + Phase 6 collapse identity.
2. `preseed_adjoin_prime_iff` — exact `e = 1` criterion: `M*p ∈ A k ↔ 2^(v₂M) ∣ k ∧ p ∣ 2^M − k ∧ (2^M)^p = k` in `ZMod (oddPart M)`, for prime `p ∤ 2M` (CRT over `2^(v₂M)`, `oddPart M`, `p`).
3. `mem_A_le_abs_mul_pow_outsideOrderIndex` — `n ≤ |k|·(|k|^X(n) + 1)` for `n ∈ A k`, `k ∉ {−1,0,1}`.
4. `admissibleFourPrimes_discreteLog_endpoint_finite` (Lemma U) — endpoint discrete-log admissible primes are finite when `k ≠ 0` and `k ≠ 4^a (a ≤ A)`; plus `exists_admissible_gt_and_log_far` on `K_remaining` (admissible `p > B` with log `A`-far from both endpoints).
5. `odd_squarefree_cross_criterion` — for odd squarefree `n`: `n ∈ A k ↔ ∀ prime p ∣ n, 2^(n/p) = k (mod p)`.
6. Witnesses: `k_125_witnesses` (`3, 39, 29991 ∈ A 125`), `k_neg_six_new_pair_witness` (`10009593662 = 2·83·60298757 ∈ A (−6)`), `k_14_new_pair_witness` (`9227438 = 2·11·419429 ∈ A 14`), the latter two via `reciprocalTwo_mem_A`.
