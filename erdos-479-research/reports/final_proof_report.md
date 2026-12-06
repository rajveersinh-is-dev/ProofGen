# Final Research Report — Erdős Problem 479 (Phases 1, 2 & 3)

**Overall Status:** `PARTIAL RESULTS` (The full conjecture remains **`OPEN`** for $k \in K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$).

---

## 1. Executive Summary

We executed **Phase 3 — Operation Erdős Closure** across three recursive discovery cycles on isolated branch `erdos-479-phase3` (extending the verified Phase 1 & Phase 2 baseline on `erdos-479-phase2`).

In strict adherence to the Anti-Cheating Protocol and formal verification rules:
- We **do not** claim closure of Erdős Problem 479. Every constructive, algebraic, cyclotomic, Carmichael, and recurrence avenue investigated for generic $k \in K_{\mathrm{remaining}}$ hits genuine obstructions—which we isolated (and formalized in Lean 4 for all finite-support, order-aligned, linear-bridge, fixed-exponent-pool, and 2-adic/gcd-order barriers, alongside committed informal proofs in `research/phase3/informal_obstructions.md`)—leaving the coupled multi-prime / two-prime discrete-log existence problem ($\mathcal{H}_{\mathrm{adjoin}}(k) \vee \mathcal{H}_{\mathrm{pair}}(k)$) genuinely open.
- We **did** expand the Lean 4 + Mathlib (`v4.36.0`) formalization from **40** to **59 audited declarations** across **14 modules** in `ProofGen.Erdos479` (with `lake build` completing **6534 jobs** at exit `0`, zero `sorry`, and standard foundational axioms only).

---

## 2. Phase 3 Formalized Theorems (`ProofGen.Erdos479`)

| Module | New Phase 3 Declarations | Mathematical Content | Axioms |
|---|---|---|---|
| `BoundedSupport.lean` *(refactored)* | `exists_aurifeuillean_primes_gt` | Shared Aurifeuillean prime-pair generator ($\operatorname{ord}_p(2)=\operatorname{ord}_q(2)=4\ell$) | Standard |
| `TwoPrimeStructure.lean` *(Phase 3)* | `A_two_pow_two_pow_omegaO_eq_two`, `finite_fixed_cofactor_prime_ne_two_pow_exp`, `peel_aligned_prime_dvd_two_pow_sub`, `finite_mem_A_of_order_aligned_outside_support`, `finite_mem_A_of_equal_order_outside_support`, `finite_two_pow_equal_order_odd_primes` | $A_{=2}(2^{2^s})$ infinite for all $s \ge 0$; generalized $2^M \neq k$ fixed-cofactor finiteness; Carmichael/order-aligned & equal-order outside-support finiteness barriers; contrast with $k = 2^i$ ($i \neq 2^s$) | Standard |
| `MultiPrimeExtensions.lean` *(Phase 3)* | `odd_prime_pow_dvd_two_pow_mul_sub_iff`, `adjoin_composite_odd_iff`, `pow_modEq_self_mem_A_iff_orderOf`, `unbounded_orderOf_k_mod_oddPart_of_infinite`, `H_adjoin_implies_infinite` | Exact prime-power & composite odd adjoining iff; $k^Q \equiv k \pmod n \iff \operatorname{ord}_{\operatorname{oddPart}(n)}(k) \mid Q - 1$; unboundedness of $\operatorname{ord}_{\operatorname{oddPart}(n)}(k)$ on infinite subsets; $\mathcal{H}_{\mathrm{adjoin}}(k) \implies$ infinitude | Standard |
| `StructuralBarriers.lean` *(Phase 3)* | `two_adic_descent_neg_two_pow_empty`, `gcd_orderOf_dvd_of_mem_A_two_pow`, `gcd_orderOf_dvd_of_mem_A_neg_two_pow`, `finite_mem_A_of_linear_order_dvd`, `finite_mem_A_of_bounded_order_exponent` | No $2^a p^b q^c \in A(-2^{2^a})$; $\gcd(\operatorname{ord}_p(2), \operatorname{ord}_q(2))$ bounds for $A_{=2}(\pm 2^i)$; no linear bridge $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A n + B$ on $K_{\mathrm{remaining}}$; fixed-$L$ prime-pool collapse | Standard |
| `ClosingReductions.lean` *(Phase 3)* | `adjoin_two_primes_iff`, `H_pair_implies_infinite`, `erdos_479_reduced_to_remaining` | Exact two-prime adjoining iff; $\mathcal{H}_{\mathrm{pair}}(k) \implies$ infinitude; full reduction of `Erdos479Statement` to $\mathcal{H}_{\mathrm{adjoin}}(k) \vee \mathcal{H}_{\mathrm{pair}}(k)$ on $K_{\mathrm{remaining}}$ | Standard |

---

## 3. Exact Mathematical Conclusions (Exhausted Avenues vs. Remaining Gap)

1. **Exhausted / Obstructed Routes on $K_{\mathrm{remaining}}$:**
   - **Fixed-support & single-outside-prime:** Proved finite (`StructuralTheorems.lean`, `BoundedSupport.lean`).
   - **Carmichael / AGP order-aligned constructions & equal-order tuples:** Proved finite (`finite_mem_A_of_order_aligned_outside_support`, `finite_mem_A_of_equal_order_outside_support`).
   - **Fixed-exponent prime pools (any residue $R \bmod L$):** Proved finite (`finite_mem_A_of_bounded_order_exponent`).
   - **Linear cyclotomic period bridges & NLW-style shifts:** Proved finite (`finite_mem_A_of_linear_order_dvd`) and obstructed by $\operatorname{ord}_{2^{n-a}-u}(2) = \Omega(n^2/\log|u|)$.
   - **Capelli polynomial factors & exponential-factor shifts $M(2^u - \varepsilon)$:** Formalized in [informal_obstructions.md](../research/phase3/informal_obstructions.md) and verified not to produce infinite families in $A(k)$ for $k \in K_{\mathrm{remaining}}$.
   - **GRH + Artin's conjecture (methodological gap):** Individual prime order density provides no known mechanism for simultaneous discrete-log compatibility across prime factors of $2^n - k$ without shifted-exponential equidistribution.
2. **Sharp Open Bottleneck:** Unconditionally producing either infinitely many coprime multi-prime adjoining jumps ($\mathcal{H}_{\mathrm{adjoin}}(k)$) or unbounded non-aligned coupled prime pairs ($\mathcal{H}_{\mathrm{pair}}(k)$) for $k \in K_{\mathrm{remaining}}$.

---

## 4. Reproducibility

```powershell
lake build
lake env lean erdos-479-research/formal/AxiomAudit.lean
python erdos-479-research/research/computations/phase3_scripts/phase3_cycle1_probes.py
python erdos-479-research/research/computations/phase3_scripts/phase3_cycle2_probes.py
```
