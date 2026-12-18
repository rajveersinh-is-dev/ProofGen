# Phase 280 — Final Report

**Module:** [`Phase280CertificateCount.lean`](../../ProofGen/Erdos479/Phase280CertificateCount.lean)
**Plan:** move M4.2 of `research/wave21/SIGNED_BUDGET_NEXT.md` §M4.

## What was done

```lean
theorem orderWitnessCountFour_ge_of_certificates {p : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) {E : Finset ℕ}
    (hE : ∀ e ∈ E, e ∣ p - 1 ∧ 1 < e ∧ ordFour p ∣ e ∧
      ∀ q : ℕ, q.Prime → q ≤ p → q ≡ 1 [MOD e] →
        ¬ (q : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (4 : ℤ)) :
    E.card ≤ orderWitnessCountFour p
```

For each `e ∈ E`, Phase 277's `exists_hit_of_no_small_candidate` produces a
retained prime `q_e` with `ord_{q_e}(4) = e`.  Each `q_e` lies in the witness
set `{q ∈ bigPrimeDivsFour : ord_p(4) ∣ ord_q(4)}` defining
`orderWitnessCountFour`, and `e ↦ q_e` is injective because `e` is recovered
as `ord_{q_e}(4)`.  `Finset.card_le_card_of_injOn` concludes.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase280CertificateCount.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19298 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27738 declarations, 0 non-standard.
- Marker scan on the file: 0 hits.

## Remaining obligations

Per §4 R1, order-witness supply contradicts the tail target, so this is a
move toward the negation of `SignedFourTail252`, not toward it.
`SignedEquidHypFour` remains open.  Erdős 479 remains OPEN.
