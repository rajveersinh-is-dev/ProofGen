# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** OPEN
- **Completed Waves:** 1 (all 5 reports received: `AGENT1.md`..`AGENT5.md`, 121 KB total; audited line-by-line by Antigravity)
- **Next Wave:** Wave 2 (5 parallel OpenCode `subquadratic/subq-savant-1.4#high` agents launching)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`)
- **Axiom Audit:** PASS (49 audited theorems in `ProofGen.A109905.*` use only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)

## Lean Modules (`ProofGen/A109905/`)

| Module | Verified Contents | Status |
|---|---|---|
| `Statement.lean` | `P`, `a`, `knownZeros`, `conjecture`, `noAdditionalZeros`, `conjecture_iff_not_noAdditionalZeros` | PASS (std axioms) |
| `BasicLemmas.lean` | `a_eq_zero_iff`, `a_pos_iff`, bounds, monotonicity, `four_mul_P_*`, `a_1`..`a_6`, `a_30`, `a_54`, `a_pos_of_prime`, `not_isSquare_n_sq_add_four`, `P_two_mul_int`, `P_add_sub_P_int`, `P_add_add_P_sub_int`, `P_bezout_int`, `dvd_bezout_of_dvd_P_pair`, `linear_sub_discriminant_int`, `n_sq_add_four_eq_*` | PASS (std axioms) |
| `Divisibility.lean` | Parity, mod-3, `6 ∣ n` reduction, `dvd_P_of_dvd_n_of_sq_modEq_one`, `dvd_P_iff_zmod_sq`, `not_dvd_P_of_not_isSquare` | PASS (std axioms) |
| `Congruences.lean` | `P_six_mul_mod_36`, `P_six_mul_mod_72_of_odd`, `P_six_mul_mod_72_eq_37_iff`, `two_dvd_P_iff`, `four_dvd_P_iff`, `eight_dvd_P_iff`, `dvd_P_iff_sq_modEq_one_of_dvd`, **Theorem C** (`not_dvd_P_of_dvd_k`, `exists_not_dvd_P`, `no_finite_covering`, `no_finite_covering_six_mul`) | PASS (std axioms) |
| `PrimeExistence.lean` | `a_pos_of_three_mul_sub_eight_prime` | PASS (std axioms) |
| `Covering.lean` | `exists_dvd_P_iff_legendreSym` (preserving necessary `p ≤ n`) | PASS (std axioms) |
| `Main.lean` | Re-export barrel | PASS (std axioms) |

## Wave 1 Key Structural Conclusions
1. **Dead routes closed:** All-$\mathbb{Z}$ covering classes (Theorem C, Lean-verified), polynomial/residue-class factorization (Theorem 4.1 + corrected 4.3), singular-series suppression ($\mathfrak{S}(n) \gg 1/\log n$), naive Bertrand/Chebyshev count on $M_n$ (margin $+0.2704n$), bare second-moment quantifier swap ($28/27 > 1$), direct Hough/BBMST/CF-T application.
2. **Exact open targets:**
   - **Programme A (`noAdditionalZeros`):** Parity/quadratic-prime barrier for fixed $n$. New Wave 2 angle: **shifted-prime factorization** $a(n) > 0 \iff \exists$ prime $p,\ u+v=n,\ uv=p-1$, plus **real quadratic field** $K = \mathbb{Q}(\sqrt{n^2+4})$ (norm $-1$ unit $\varepsilon$).
   - **Programme B (`conjecture`):** Interval covering of $[1, \lfloor N/2 \rfloor]$ with $\operatorname{lcm}(Q \cup \{2\}) > N$ and $\forall k, \gcd(M, P_N(k)) > 1$. New Wave 2 angle: **scaling obstruction** of CRT multiplication ($N \mapsto qN$ multiplies interval length by $q$), exact **minimum-cover** theory, and structured families $n = 2 \cdot 3^b$ / $n = M m$.
