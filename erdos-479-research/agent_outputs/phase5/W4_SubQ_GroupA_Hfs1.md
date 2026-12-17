**Finite out-degree** [PROVED, paper proof]. Fix n∈A(k), Q>1 with nQ∈A(k); write Q=2^a d p^e, p odd, p∤n, all odd primes of d dividing n.

*2-part*: if k odd then 2^{nQ}-k is odd, so a=0; if k even then v₂(2^{nQ}-k)=v₂(k) once nQ>v₂(k), so a+v₂(d)≤v₂(k).

*New p*: X^{p^e}≡X (mod p), so p|2^{nQ}-k forces p|2^{n·2^a·d}-k. The exponents in d are bounded (below) and a≤v₂(k), so p belongs to the finite prime set of finitely many fixed integers.

*Exponents*: p^e|Q forces v_p(2^{nQ}-k)≥v_p(n)+e. Since 2^{nQ}=(2^{n·2^a·d})^{p^e}, LTE gives v_p(2^{nQ}-k) ≥ min( v_p(2^{n·2^a·d}-k)+e , v_p(k^{p-1}-1)+O(1) ); as p∤(Q-1), the second term is e-independent. For e larger than v_p(k^{p-1}-1)-v_p(n)+O(1) the second term is the minimum, a contradiction. Hence v_p(Q)≤v_p(k^{p-1}-1)-v_p(n)+O(1) for p|n (and ≤v_p(k^{p-1}-1)+O(1) for a new p), and a≤v₂(k). Thus only finitely many Q are admissible.

**König step** [PROVED]. Let T_F be the tree of admissible chains n₀∈F, n_{i+1}=n_iQ_i∈A(k), Q_i>1, with at most one odd prime of Q_i outside n_i; its vertex set is exactly Reach₁(F). Lines 1–5 give finite branching, and F is finite, so every level is finite. By König's lemma, T_F is infinite ⇔ T_F has an infinite branch. Hence Reach₁(F) is infinite ⇔ there is an infinite seeded admissible chain from F.

**Equivalence** [PROVED, definitional] If H_seeded_noncoprime_adjoin(k) is defined as the assertion that every finite nonempty seed F⊆A(k) admits such an infinite chain (unbounded reach), then the previous line is exactly the claimed ↔.

[OPEN] If H asserts a stronger arithmetic or strictly noncoprime-adjoin condition, only the tree-theoretic direction is established above; certifying the reverse needs H's exact definition, which I cannot inspect without tools. No Lean build was run (tool use was forbidden), so these are paper-proof verdicts only.
