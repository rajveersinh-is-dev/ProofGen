# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** OPEN
- **Completed Waves:** 3 (all 15 reports received across Waves 1–3 and audited line-by-line by Antigravity)
- **Next Wave:** Wave 4 (5 parallel OpenCode `subquadratic/subq-savant-1.4#high` agents via JSONL streaming)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`)
- **Axiom Audit:** PASS (**79** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)

## Major Unconditional Progress (Waves 1–3)
- **79 kernel-verified Lean 4 theorems** covering exact formal statement, zero/pos characterizations, `a_1..a_6, a_30, a_54`, `2/4/8`-adic exact iff, mod `36/72`, Theorem C (no finite all-$\mathbb{Z}$ covering), `n^2+4` non-square + corrected Theorem 4.3, shift/pairing/Bézout, pairwise coprimality for `p ≥ n`, multiplicity `≤ 2` for `p > n/2`, `2*3^b` periodic immunity (`5, 7, 11, 13`, plus `7 ∨ 13` always live!), `2*3^b*5^c` exact mod-5 survivors, shifted-prime factorization bridge, exact Jacobsthal sum `∑ χ_p(n²+4) = -1`, `coprime_k_sq_sub_one`, `det_pair_linear_forms_ne_zero`, `prod_covering_gt`, `lcm_covering_primes_gt`.
- **Two Discovery-Class 2 theorems under rigorous assembly in Wave 4:**
  1. **Theorem PD (Positive Lower Density):** `#{n ≤ X : a(n) > 0} ≥ c₀ X` unconditionally (`c₀ ≈ 0.0442`, via Bonferroni + Siegel–Walfisz + 2D Selberg sieve; closing the exact `C_S` average bound!).
  2. **Theorem J2 (2-Class Jacobsthal Bound & Horn I Elimination):** `g₂(M; A) ≪ r^C` unconditionally, killing all large `"all q ∣ N"` zeros and proving `max Q ≫ N^{1/C}`.
