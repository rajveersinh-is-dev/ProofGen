# Phase 277 — Final Report

**Module:** [`Phase277OrderCertificates.lean`](../../ProofGen/Erdos479/Phase277OrderCertificates.lean)
**Plan:** move M4 of `research/wave21/SIGNED_BUDGET_NEXT.md` §M4.

## What was done

Both targets were proved exactly, with no weakening:

```lean
theorem exists_hit_of_no_small_candidate {p e : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) (he : e ∣ p - 1) (he1 : 1 < e)
    (hd : ordFour p ∣ e)
    (hsmall : ∀ q : ℕ, q.Prime → q ≤ p → q ≡ 1 [MOD e] →
      ¬ (q : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (4 : ℤ)) :
    ∃ q : ℕ, q ∈ hitPrimeDivsFour (4 : ℤ) p ∧ orderOf (4 : ZMod q) = e

theorem exists_hit_at_pred_with_order {p : ℕ} (hp : p ∈ admissibleFourPrimes (4 : ℤ)) :
    ∃ q : ℕ, q ∈ hitPrimeDivsFour (4 : ℤ) p ∧ orderOf (4 : ZMod q) = p - 1
```

`exists_hit_of_no_small_candidate`: Bang gives a prime `q` with `ord_q(4) = e`
and `q ∤ e`; then `q ≡ 1 (mod e)`, `q ∣ Φ_e(4)`, so `hsmall` rules out `q ≤ p`;
`q ∤ ord_p(4)` since `ord_p(4) ∣ e`, and `q ∣ 4^p − 4` since `e ∣ p − 1`, hence
`q ∈ bigPrimeDivsFour`, and `mem_hitPrimeDivsFour_four_of_dvd_orderOf255`
finishes.

`exists_hit_at_pred_with_order`: apply the first with `e = p − 1`.  A prime
`q ≤ p` with `q ≡ 1 (mod p−1)` must be `q = p`, and `p ∤ Φ_{p−1}(4)`: otherwise
`ord_p(4) = p−1`, contradicting `ord_p(4) ∣ (p−1)/2` (from `4 = 2²` and Fermat
`2^(p−1) = 1`).  So the Bang class is always certified.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase277OrderCertificates.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19294 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27736 declarations, 0 non-standard.
- Marker scan on the file: 0 hits.

## Remaining obligations

Certificates feed `OrderWitnessSupplyFour255`, and §4 R1 of the memo records
that this input contradicts the tail target; the certificate line is therefore
a move toward the negation of `SignedFourTail252`, not toward it.
`SignedEquidHypFour` remains open.  Erdős 479 remains OPEN.
