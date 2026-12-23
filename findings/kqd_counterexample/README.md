# Expected Kernel Quantile Discrepancy (`e-KQD_p`) Counterexample

Disproof of the conjectured uniform finite-sample rate `O(L^{-1/2} + N^{-1/2})` for `e-KQD_p` when `p > 1` (Naslidnyk, Chau, Briol, and Muandet, ICML 2025, arXiv:2505.20433v1, Appendix C.5, Conjecture 1).

## Artifacts

- [`kqd_counterexample.pdf`](kqd_counterexample.pdf): *Failure of a Conjectured Finite-Sample Rate for Expected Kernel Quantile Discrepancies when `p > 1`* (Rajveersinh Pardeshi, 23 December 2026).
- [`../../ProofGen/KQD/Main.lean`](../../ProofGen/KQD/Main.lean): Complete Lean 4 formalization of:
  - `lemma1_rank_one_reduction`, `neg_rev_monotone`, `lemma1_pop_zero` (Lemma 1)
  - `lemma2_moments` (Lemma 2: exact 2nd and 4th moments on `Fin N → Fin 4`)
  - `holder_moment_lower_bound`, `separated_pairing_lower_bound`, `theorem3_separated_domain` (Theorem 3: `(1/3) N^{-1/(2p)}`)
  - `paley_zygmund_S`, `theorem4_connected_domain` (Theorem 4: `(192^{-β} 4^{-1/p} / 24) N^{-(β + 1/p)/2}`)
  - `conjecture_false_of_theorem3`, `conjecture_false_of_theorem4` (disproof for `L = N`)
- [`audit.lean`](audit.lean): `#print axioms` check for all principal theorems.

## Reproduce

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build ProofGen.KQD.Main
lake env lean findings/kqd_counterexample/audit.lean
```
