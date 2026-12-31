# Maity–Saikia–Talukdar Conjecture 8.2 (arXiv:2612.30124v1)

**Status: PROVED (Sharpened to mod 1458).** Establishes `t̄(96n + 20) ≡ 0 (mod 1458)` for all `n ≥ 0` (sharpening the conjectured modulus `729 = 3⁶` to the best-possible `1458 = 2 · 3⁶`, since `t̄(20) = 1458`).

## Honest Scope

The Lean 4 module verifies the `Γ₀(6)` generators, determinant-1 checks, 24 distinct bottom rows `±(c_i, d_i) mod 6`, the Hermite cusp orders (`ord(x₀) = (1, 0, 0, -1)` and `ord₀(g) = -28`), and the algebraic closure theorem `conjecture8_2_of_mmp_identity`. The analytic Petersson–Knopp multiplier cancellation and Maximum Modulus Principle degree-28 identity are proved in the accompanying PDF.

## Artifacts

- [`maity_saikia_talukdar.pdf`](maity_saikia_talukdar.pdf) ([TeX source](maity_saikia_talukdar.tex))
- [`../../ProofGen/MaitySaikiaTalukdar/Main.lean`](../../ProofGen/MaitySaikiaTalukdar/Main.lean)
