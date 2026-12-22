import ProofGen.MO512339.Defs
import ProofGen.MO512339.UnfairReduction
import ProofGen.MO512339.AsymptoticUpperBound
import ProofGen.MO512339.CaseN1
import ProofGen.MO512339.CaseBinomial
import ProofGen.MO512339.CaseN2

/-!
# MathOverflow Question 512339 — Convolution Uniformity Defect Inequality

Root barrel importing all Lean 4 formalizations for MathOverflow Question 512339:

- `ProofGen.MO512339.case_n1_ineq`, `case_n1_sharp`, `eq_C1Star_of_muellerCubic_eq_zero`,
  `C1Star_bounds`, `case_n1_eight` (Theorem 1: exact sharp constant `C1Star` for non-cyclic `n = 1`)
- `ProofGen.MO512339.cyclic_binom_ineq`, `cyclic_binom_sharp`, `noncyclic_one_m_ineq`
  (Theorem 2: exact sharp constant `4` for cyclic Question 2 at `n = 1`, all `m ≥ 1`, and
  non-cyclic `(1, m)` for all `m ≥ 0`)
- `ProofGen.MO512339.asymptotic_upper_bound_eventually`
  (Theorem 3: `limsup_{n→∞} C_n^* ≤ 1`)
- `ProofGen.MO512339.case_n2_exists`, `unfair_deg2_of_defect_zero`
  (Theorem 4: existence of `C_2 > 0` for non-cyclic `n = 2`)
- `ProofGen.MO512339.unfair_zero_one_of_defect_ineq`
  (Reduction to the unfair 0–1 polynomial conjecture)
-/
