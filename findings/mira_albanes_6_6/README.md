# Mira-Albanés Conjecture 6.6 — Real-Rootedness of `Ā(G; x, -1)`

Unconditional proof of Conjecture 6.6 of Jhon Jader Mira-Albanés (*On matching polynomials and matching matrices of graphs*, arXiv:2612.29742v1, 17 December 2026): for every finite simple graph `G`, the labelling-averaged matching polynomial `Ā(G; x, -1)` has only real roots.

## Artifacts

- [`asthana_2026_tensor_lift.pdf`](asthana_2026_tensor_lift.pdf): *Real-Rootedness of the Labelling-Averaged Matching Polynomial and Proof of Mira-Albanés Conjecture 6.6* (Ayan Asthana, 23 December 2026) — tensor-lift and derivative-collapse proof + spectral-radius enclosure (Proposition 12).
- [`discrete_grid_proof.pdf`](discrete_grid_proof.pdf): *Unconditional Proof of Mira-Albanés's Conjecture on the Real-Rootedness of Averaged Matching-Matrix Determinants* — self-contained discrete-grid averaging proof (avoiding Gauss–Lucas and Rouché's theorem).
- [`../../ProofGen/MiraAlbanes66/Main.lean`](../../ProofGen/MiraAlbanes66/Main.lean): Complete Lean 4 formalization of the discrete-grid averaging proof and max-degree root enclosure:
  - `lemma1_hermitian_conj`, `lemma1_hermitian_det_ne_zero` (Lemma 1)
  - `lemma2_gridAvg_ne_zero` (Lemma 2)
  - `lemma3_tie_card_le`, `lemma3_injective_sum_eq` (Lemma 3)
  - `lemma4_cauchy_root_bound`, `lemma4_half_plane_persistence` (Lemma 4)
  - `theorem1_multivariate_real_stability` (Theorem 1)
  - `theorem2_mira_albanes_conj66` (Theorem 2 / Conjecture 6.6)
  - `prop12_root_enclosure` (Proposition 12 / max-degree root enclosure)
- [`../../ProofGen/MiraAlbanes/MainTheorem.lean`](../../ProofGen/MiraAlbanes/MainTheorem.lean) and [`../../ProofGen/MiraAlbanes/Interlacing.lean`](../../ProofGen/MiraAlbanes/Interlacing.lean): complete modular Lean 4 formalization of the PDF proof, including:
  - `theorem1_multivariate_real_stability` (Theorem 1)
  - `corollary1_mira_albanes_conjecture_6_6` (Corollary 1)
  - `vertex_deletion_herglotz` (Herglotz inequality for vertex deletion)
  - `lemma6_interlacing` (Lemma 6 root-counting interlacing criterion)
  - `corollary2_vertex_deletion_interlacing` and `corollary2_graph_vertex_deletion_interlacing` (Corollary 2 vertex-deletion root interlacing)
- [`audit.lean`](audit.lean): `#print axioms` check for all principal theorems.

## Reproduce

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build ProofGen.MiraAlbanes66.Main
lake build ProofGen.MiraAlbanes.Interlacing
lake env lean findings/mira_albanes_6_6/audit.lean
```
